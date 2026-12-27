import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s38815 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 8559964871516177481748) (lf 77978150488493595035746308)) (node (lf 11611234443) (lf 1144037459110920259) (lf 11611234443) (lf 11611234443)) (node (lf 12249124496039062568972) (lf 1080969474289303582) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7986864231) (lf 1008923977160851542) (lf 7986864231) (lf 7986864231))) (node (node (lf 15944059559941) (lf 3539313) (lf 936857585955946544) (lf 15944059559941)) (node (lf 1450033) (lf 12886376464) (lf 1450033) (lf 1450033)) (node (lf 119311307530389) (lf 1144026466813460556) (lf 119311307530389) (lf 119311307530389)) (node (lf 8855504637150434525356) (lf 1062934733606715404) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 2080563219) (lf 1144000075715076124) (lf 2080563219) (lf 2080563219)) (node (lf 1564851) (lf 783718704608559132) (lf 1564851) (lf 1564851)) (node (lf 794713) (lf 9371954890327439704108) (lf 794713) (lf 794713)) (node (lf 1675403390463279188) (lf 891820488761327684) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 123158188507292) (lf 13087801524) (lf 123158188507292) (lf 123158188507292)) (node (lf 98531217821735768159698950) (lf 1144000075715428380) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1843297) (lf 112162266267724) (lf 1843297) (lf 1843297)) (node (lf 3227907) (lf 7969885227341442498568) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483134469) (lf 3391821) (lf 936838892513165334) (lf 2483134469)) (node (lf 97318390292645) (lf 1080949679992307728) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 8265105202209998159902) (lf 130305886822541) (lf 130305886822541)) (node (lf 9076870068535266164902) (lf 1008922871206674510) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918828892453707914) (lf 89620801110032) (lf 9076870037741356564528) (lf 918828892453707914)) (node (lf 132504104607913) (lf 131953610063888) (lf 132504104607913) (lf 132504104607913)) (node (lf 9002984002601856041108) (lf 783720898397323308) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192090799) (lf 891797948303196180) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 963870385950048390) (lf 918841536971112478) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12684992669) (lf 9371720694350722990108) (lf 12684992669) (lf 12684992669)) (node (lf 778323) (lf 1144014372588208174) (lf 778323) (lf 778323)) (node (lf 140204310323415) (lf 1107994370387132486) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10773348923200854310916) (lf 12214452291) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259986953) (lf 92369580572702) (lf 57729259986953) (lf 57729259986953)) (node (lf 1843409) (lf 12886392910) (lf 1843409) (lf 1843409)) (node (lf 3195149) (lf 7969732107153134878732) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10134560903) (lf 3391835) (lf 9076861016248450646038) (lf 10134560903)) (node (lf 8707709974640019669132) (lf 95668786282512) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644899552838074382) (lf 900815594260594734) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1080992019110232232) (lf 85221547401228) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 95668115988614) (lf 112163272884240) (lf 1071971073811923014) (lf 95668115988614)) (node (lf 103915996881045) (lf 112155421147152) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748119) (lf 918834391085056044) (lf 119311441748119) (lf 119311441748119)) (node (lf 1657386792662171696) (lf 891802896575283236) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 221195) (lf 109964250382408) (lf 221195) (lf 221195)) (node (lf 17114325151) (lf 963869286773473308) (lf 17114325151) (lf 17114325151)) (node (lf 6510321749) (lf 8855355985369596788782) (lf 6510321749) (lf 6510321749)) (node (lf 860249) (lf 1108013062084804712) (lf 860249) (lf 860249))) (node (node (lf 127005338443943) (lf 116561118781524) (lf 127005338443943) (lf 127005338443943)) (node (lf 119310502125705) (lf 819750800296624158) (lf 119310502125705) (lf 119310502125705)) (node (lf 1990891) (lf 123157516910670) (lf 1990891) (lf 1990891)) (node (lf 3522845) (lf 1071971069919608844) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11275411590) (lf 3211625) (lf 9076861023945032040484) (lf 11275411590)) (node (lf 97318524477583) (lf 954857684640038928) (lf 97318524477583) (lf 97318524477583)) (node (lf 16309215443) (lf 117659959361622) (lf 16309215443) (lf 16309215443)) (node (lf 13429734148749316948012) (lf 1044920334828765192) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 12013723795) (lf 92369916755996) (lf 1071986467645800556) (lf 12013723795)) (node (lf 1107989974220161174) (lf 1080987063388209168) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076798002144061472918) (lf 7896107278036934131756) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16175177905) (lf 1062940781927301158) (lf 16175177905) (lf 16175177905))) (node (node (lf 10551960965571011592206) (lf 954870334929666092) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 97926681115943860034904130) (lf 963875883843239964) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6510338135) (lf 12886393012) (lf 6510338135) (lf 6510338135)) (node (lf 17114718431) (lf 7969660047360073564168) (lf 17114718431) (lf 17114718431))) (node (node (lf 128104984289447) (lf 1080976073842098252) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262142083443769480) (lf 1080962877219536926) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 6778560549) (lf 1080973874617516104) (lf 6778560549) (lf 6778560549)) (node (lf 3309863) (lf 7969876223440722624526) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597575) (lf 3227973) (lf 936845489448812564) (lf 1597575)) (node (lf 15771984011) (lf 92369445945360) (lf 15771984011) (lf 15771984011)) (node (lf 130306155323595) (lf 7822338308443889827870) (lf 130306155323595) (lf 130306155323595)) (node (lf 7986798631) (lf 1144037463540351072) (lf 7986798631) (lf 7986798631))) (node (node (lf 24740957888517) (lf 3449251) (lf 1062963873080770608) (lf 24740957888517)) (node (lf 62125695672337) (lf 116560312827920) (lf 62125695672337) (lf 62125695672337)) (node (lf 121510599237829) (lf 1080980470076670036) (lf 121510599237829) (lf 121510599237829)) (node (lf 69826572574823) (lf 738675560569667598) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 47830836371475) (lf 107213659291678) (lf 47830836371475) (lf 47830836371475)) (node (lf 1466523) (lf 918826693429919772) (lf 1466523) (lf 1466523)) (node (lf 123709622509769) (lf 98967724081198) (lf 123709622509769) (lf 123709622509769)) (node (lf 16443547861) (lf 972885279906660420) (lf 16443547861) (lf 16443547861))) (node (node (lf 319523) (lf 123157382692931) (lf 319523) (lf 319523)) (node (lf 127008023044231) (lf 8855401011470265925660) (lf 127008023044231) (lf 127008023044231)) (node (lf 193520556818524) (lf 123157382692942) (lf 193520556818524) (lf 193520556818524)) (node (lf 3449251) (lf 1062963870396416008) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1105927) (lf 3408207) (lf 936839992024809494) (lf 1105927)) (node (lf 130303739125901) (lf 783713199668314128) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898132620) (lf 9371954882630858309662) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584161865) (lf 1144031961552699470) (lf 7584161865) (lf 7584161865))) (node (node (lf 25840603766799) (lf 94568939094032) (lf 972891881875374148) (lf 25840603766799)) (node (lf 1080969475564863656) (lf 12885540880) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 65426915254343) (lf 8855220876281263800364) (lf 65426915254343) (lf 65426915254343)) (node (lf 1144046262788374758) (lf 747682760361295894) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 5972877333) (lf 963857187447791646) (lf 5972877333) (lf 5972877333)) (node (lf 4228243487) (lf 7379481341585722294300) (lf 4228243487) (lf 4228243487)) (node (lf 1827037) (lf 954868685796442158) (lf 1827037) (lf 1827037)) (node (lf 1144050111280365782) (lf 127557308735592) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 125906229502117) (lf 131954483052656) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745161) (lf 1144006674933071902) (lf 57730333745161) (lf 57730333745161)) (node (lf 827427) (lf 131954281726064) (lf 827427) (lf 827427)) (node (lf 3293455) (lf 936845488911941644) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 936856485638996004) (lf 11208351879)) (node (lf 61026184060967) (lf 112161460944912) (lf 61026184060967) (lf 61026184060967)) (node (lf 1080987069898653896) (lf 963865989043896366) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16040960235) (lf 698140414741495816) (lf 16040960235) (lf 16040960235))) (node (node (lf 26939175854089) (lf 116561319460880) (lf 8707836089169320017990) (lf 26939175854089)) (node (lf 1098981675319574676) (lf 116553870327824) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 135804250415303) (lf 1008906383632629804) (lf 135804250415303) (lf 135804250415303)) (node (lf 16175194349) (lf 972867689868099620) (lf 16175194349) (lf 16175194349))) (node (node (lf 1269899) (lf 131954482937968) (lf 1269899) (lf 1269899)) (node (lf 1581245) (lf 105565331357724) (lf 1581245) (lf 1581245)) (node (lf 6241820701) (lf 1008901980485697582) (lf 6241820701) (lf 6241820701)) (node (lf 2007261) (lf 1108015261108060268) (lf 2007261) (lf 2007261))) (node (node (lf 100617059360903) (lf 123158188548192) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912455598217) (lf 783713201815928862) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990819) (lf 1080980471016194132) (lf 1990819) (lf 1990819)) (node (lf 3473695) (lf 9076861010750892507148) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1138699) (lf 3309933) (lf 936857585284857894) (lf 1138699)) (node (lf 96218744414351) (lf 98967723819024) (lf 96218744414351) (lf 96218744414351)) (node (lf 1744981) (lf 109964049055816) (lf 1744981) (lf 1744981)) (node (lf 132507057873069) (lf 1107970729612066824) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1946329107) (lf 783715955829489692) (lf 1108016364176457838) (lf 1946329107)) (node (lf 516157) (lf 6420178592157042720796) (lf 516157) (lf 516157)) (node (lf 5973401685) (lf 8855355984270085161004) (lf 5973401685) (lf 5973401685)) (node (lf 16174948529) (lf 882802294390292528) (lf 16174948529) (lf 16174948529))) (node (node (lf 12819095703) (lf 107214598946862) (lf 12819095703) (lf 12819095703)) (node (lf 117111747322053) (lf 8265042150715703230492) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376054863) (lf 117659959459926) (lf 6376054863) (lf 6376054863)) (node (lf 2089153) (lf 936831194992132104) (lf 2089153) (lf 2089153))) (node (node (lf 128104447385737) (lf 123151745400899) (lf 128104447385737) (lf 128104447385737)) (node (lf 7181279307) (lf 918834390145531934) (lf 7181279307) (lf 7181279307)) (node (lf 15638241445) (lf 963882483328925772) (lf 15638241445) (lf 15638241445)) (node (lf 3457325) (lf 1044949472289554446) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335443) (lf 3162439) (lf 972891878654148628) (lf 1335443)) (node (lf 59926672416805) (lf 100066027339792) (lf 59926672416805) (lf 59926672416805)) (node (lf 130305886871693) (lf 954849988058923038) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638257863) (lf 8855392030659290234956) (lf 15638257863) (lf 15638257863))) (node (node (lf 81000834017446539126980612) (lf 3359103) (lf 8560262124484747264048) (lf 81000834017446539126980612)) (node (lf 97318524526761) (lf 139650057355280) (lf 97318524526761) (lf 97318524526761)) (node (lf 119311307415701) (lf 1144031964371599446) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856700463) (lf 891797947900542990) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 118209782145171) (lf 98966650249246) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094009373) (lf 1080956280015552540) (lf 4094009373) (lf 4094009373)) (node (lf 123159866687700) (lf 1080962878293278766) (lf 123159866687700) (lf 123159866687700)) (node (lf 1103514964915290292) (lf 1107993270875504708) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1368227) (lf 139651064430718) (lf 1368227) (lf 1368227)) (node (lf 8486466154191170060422) (lf 9372026939125384740892) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15101321425) (lf 1008923976355545174) (lf 15101321425) (lf 15101321425)) (node (lf 3178761) (lf 8560262102494514708488) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764803079) (lf 3391829) (lf 936856484699471894) (lf 4764803079)) (node (lf 103915728511117) (lf 900806791724777488) (lf 103915728511117) (lf 103915728511117)) (node (lf 43435743043599) (lf 100067102228524) (lf 43435743043599) (lf 43435743043599)) (node (lf 128108608430249) (lf 8265105231896812109908) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 81604190059559036492267526) (lf 107214061027344) (lf 1098992671441977412) (lf 81604190059559036492267526)) (node (lf 16308936883) (lf 131954281152528) (lf 16308936883) (lf 16308936883)) (node (lf 47834326425623) (lf 918833291573428268) (lf 47834326425623) (lf 47834326425623)) (node (lf 1144046262788341934) (lf 114359612391446) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 172041) (lf 1080971123556745246) (lf 172041) (lf 172041)) (node (lf 12953575599) (lf 7895990175650529263644) (lf 12953575599) (lf 12953575599)) (node (lf 1827027) (lf 1144019870146347054) (lf 1827027) (lf 1827027)) (node (lf 1144050110474928310) (lf 135253890130038) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1368103) (lf 109964048269379) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 864785697058684958) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925349) (lf 1144024268729729096) (lf 1925349) (lf 1925349)) (node (lf 3522833) (lf 8781442889593360089100) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13356032135) (lf 3473761) (lf 972891879727890468) (lf 13356032135)) (node (lf 91277957943850287122169894) (lf 123156577386512) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131956429430984) (lf 12886376616) (lf 131956429430984) (lf 131956429430984)) (node (lf 16040943787) (lf 882780298318929928) (lf 16040943787) (lf 16040943787))) (node (node (lf 1225005488064806924) (lf 123158389325840) (lf 1062968273274765400) (lf 1225005488064806924)) (node (lf 100617327796375) (lf 139646433083408) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211661586583) (lf 918839888643194924) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507192074417) (lf 1098968479434702884) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10478164998020038606868) (lf 107214464712748) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 614467) (lf 963870386285101084) (lf 614467) (lf 614467)) (node (lf 1843421) (lf 8855392014166615818286) (lf 1843421) (lf 1843421)) (node (lf 134156258083004) (lf 1108019659154571380) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 8486322024707362447522) (lf 131954281152579) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 128107668971721) (lf 8855220868584682405918) (lf 128107668971721) (lf 128107668971721)) (node (lf 7852597349) (lf 1080987068085960800) (lf 7852597349) (lf 7852597349)) (node (lf 3195173) (lf 7969732108252646506510) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11476770955) (lf 3285391) (lf 1062963872409681958) (lf 11476770955)) (node (lf 131404458746023) (lf 918829986595848208) (lf 131404458746023) (lf 131404458746023)) (node (lf 51132995510293) (lf 117660630450262) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507057823917) (lf 738675560435449868) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117108525670547) (lf 107215269888028) (lf 8781713147352444665944) (lf 117108525670547)) (node (lf 516139) (lf 7379409283991684235292) (lf 516139) (lf 516139)) (node (lf 5973401673) (lf 1080958476085739564) (lf 5973401673) (lf 5973401673)) (node (lf 16577896691) (lf 972874286937866288) (lf 16577896691) (lf 16577896691))) (node (node (lf 8191210140077751713934) (lf 95662746656814) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 954875284611965122) (lf 7822338307344378200092) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 6375989279) (lf 112163072409676) (lf 6375989279) (lf 6375989279)) (node (lf 1974465) (lf 936839991085285384) (lf 1974465) (lf 1974465))) (node (node (lf 8560081976655523119240) (lf 139651063988302) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15772246155) (lf 1008906382693105694) (lf 15772246155) (lf 15772246155)) (node (lf 16443547845) (lf 117660629778510) (lf 16443547845) (lf 16443547845)) (node (lf 3506479) (lf 1107999867072856078) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1409359877) (lf 3293511) (lf 1107999867475509268) (lf 1409359877)) (node (lf 90673421238059478307651620) (lf 85767141687312) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121510062301325) (lf 1144001175227056158) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040911015) (lf 9371909871923351961676) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552966797) (lf 3473791) (lf 9076770958549554233392) (lf 112711552966797)) (node (lf 132503030849705) (lf 12214452240) (lf 132503030849705) (lf 132503030849705)) (node (lf 134704470204565) (lf 810743601981407276) (lf 134704470204565) (lf 134704470204565)) (node (lf 110620845065368920025317422) (lf 1062934733740933134) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 118209782145159) (lf 105563720015902) (lf 118209782145159) (lf 118209782145159)) (node (lf 1581245) (lf 864785696924467228) (lf 1581245) (lf 1581245)) (node (lf 778333) (lf 954863188238303278) (lf 778333) (lf 778333)) (node (lf 8523800663) (lf 1044943975603830854) (lf 8523800663) (lf 8523800663))) (node (node (lf 1315075282931302404) (lf 109963377926216) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 57729259987013) (lf 100066833711134) (lf 57729259987013) (lf 57729259987013)) (node (lf 1843421) (lf 1144037462735044704) (lf 1843421) (lf 1843421)) (node (lf 3326217) (lf 7969633027961332547596) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617434119) (lf 3424599) (lf 1044949472826425366) (lf 2617434119)) (node (lf 6936768500368374268044) (lf 1008893184392282128) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12322920488879339946054) (lf 1008900885806055468) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1080992019110461640) (lf 8855446079352376918102) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 783713206178758790) (lf 12886237200) (lf 9076861041537218084932) (lf 783713206178758790)) (node (lf 8929043885775664726162) (lf 963880277192015888) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038939215151126) (lf 1008905284121002028) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129856946225) (lf 1071941933532561430) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1261056275651919880) (lf 95668786282531) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12819292319) (lf 100067639001116) (lf 12819292319) (lf 12819292319)) (node (lf 1728667) (lf 8855337970971087274030) (lf 1728667) (lf 1728667)) (node (lf 974937) (lf 1108004265991782488) (lf 974937) (lf 974937))) (node (node (lf 1324114368157466630) (lf 112163273834572) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 119311039013063) (lf 8264916051025648255006) (lf 119311039013063) (lf 119311039013063)) (node (lf 1925351) (lf 1080976072969683020) (lf 1925351) (lf 1925351)) (node (lf 3391773) (lf 936857583540027404) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1140924421) (lf 3162467) (lf 1098992669294493732) (lf 1140924421)) (node (lf 97318524510375) (lf 98967589584912) (lf 97318524510375) (lf 97318524510375)) (node (lf 5704933395) (lf 139650057699454) (lf 5704933395) (lf 5704933395)) (node (lf 62129722662989) (lf 114359612276744) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1543675923) (lf 139646432993296) (lf 1062977069367787624) (lf 1543675923)) (node (lf 135802505322663) (lf 1144030862041055248) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571270) (lf 1008911881190768684) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16175177961) (lf 891803996086911014) (lf 16175177961) (lf 16175177961))) (node (node (lf 12684861581) (lf 918828892922937388) (lf 12684861581) (lf 12684861581)) (node (lf 1663171) (lf 900825489059938332) (lf 1663171) (lf 1663171)) (node (lf 1810637) (lf 9371909855430677545006) (lf 1810637) (lf 1810637)) (node (lf 14093884496544902398014) (lf 7969633025762309292040) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 97318121824421) (lf 918844288233209928) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560262142083443769540) (lf 918833290633904158) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315693637) (lf 109964048318536) (lf 7315693637) (lf 7315693637)) (node (lf 3326245) (lf 936845489046159374) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13624500363) (lf 3408241) (lf 8781623047872106397734) (lf 13624500363)) (node (lf 8781442908838841073806) (lf 1008901980485435408) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 102762974726248130400632852) (lf 109962437705800) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 15906676941) (lf 891797947766325260) (lf 15906676941) (lf 15906676941))) (node (node (lf 116558702747794) (lf 107212853329948) (lf 9076861061328427384936) (lf 116558702747794)) (node (lf 94905178124558540946620442) (lf 8264852999531353325596) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510288981) (lf 8265105209906579554348) (lf 6510288981) (lf 6510288981)) (node (lf 16577880243) (lf 1071953478740197424) (lf 16577880243) (lf 16577880243))) (node (node (lf 15101075613) (lf 1008913530592428078) (lf 15101075613) (lf 15101075613)) (node (lf 1630279) (lf 9371864809538799108124) (lf 1630279) (lf 1630279)) (node (lf 17114587351) (lf 123158188687456) (lf 17114587351) (lf 17114587351)) (node (lf 3162371) (lf 936856483759947784) (lf 3162371) (lf 3162371))) (node (node (lf 1400875) (lf 1144031961552699459) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 918839887703670814) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449944167) (lf 963886881375436884) (lf 7449944167) (lf 7449944167)) (node (lf 3244337) (lf 9076861011850404134926) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 1138823) (lf 3547567) (lf 9076473705580984451092) (lf 1138823)) (node (lf 15772000427) (lf 1144037463741677664) (lf 15772000427) (lf 15772000427)) (node (lf 12249124504285601153036) (lf 1144019869072605214) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7449927751) (lf 1080981571198910550) (lf 7449927751) (lf 7449927751))) (node (node (lf 24740957921293) (lf 3277173) (lf 7969885249331675054128) (lf 24740957921293)) (node (lf 26941189365777) (lf 109963242962960) (lf 26941189365777) (lf 26941189365777)) (node (lf 134704470319301) (lf 116559507521614) (lf 134704470319301) (lf 134704470319301)) (node (lf 1957999) (lf 1071941932861472780) (lf 1957999) (lf 1957999))) (node (node (lf 5838659603) (lf 1144000075715338268) (lf 5838659603) (lf 5838659603)) (node (lf 1564843) (lf 98967322066972) (lf 1564843) (lf 1564843)) (node (lf 729161) (lf 9372026947921477763116) (lf 729161) (lf 729161)) (node (lf 16443662549) (lf 114362363895876) (lf 16443662549) (lf 16443662549))) (node (node (lf 15033958558) (lf 12080234531) (lf 15033958558) (lf 15033958558)) (node (lf 127008023060679) (lf 7896161312436369653788) (lf 127008023060679) (lf 127008023060679)) (node (lf 1585320401457348696) (lf 963882482523619404) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3293443) (lf 8560181037701221892104) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3457357) (lf 7969732112650693017622) (lf 4630618117)) (node (lf 97318390292621) (lf 1144000075715018768) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132676) (lf 8855401012569777553438) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1908841) (lf 1080980466318344270) (lf 1908841) (lf 1908841))) (node (node (lf 112161730035853) (lf 107212987154448) (lf 936857587298123844) (lf 112161730035853)) (node (lf 1080961229026328744) (lf 139650191573008) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 9003002017000365523092) (lf 7822203208151649861676) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192058031) (lf 114359612375060) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 963870386419851398) (lf 86866653634590) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1548461) (lf 810743600907665436) (lf 1548461) (lf 1548461)) (node (lf 778315) (lf 900825490267897902) (lf 778315) (lf 778315)) (node (lf 140204310323383) (lf 118761215164443) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 99517413531813) (lf 13087719502) (lf 99517413531813) (lf 99517413531813)) (node (lf 57730333745221) (lf 963862689837924382) (lf 57730333745221) (lf 57730333745221)) (node (lf 843877) (lf 116561118937172) (lf 843877) (lf 843877)) (node (lf 3244301) (lf 936839991353720844) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208302727) (lf 3440987) (lf 936839992964333604) (lf 11208302727)) (node (lf 8707709976289488437388) (lf 12215189520) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085556937) (lf 918829992770109486) (lf 123709085556937) (lf 123709085556937)) (node (lf 1080992018976014504) (lf 129752774959212) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 783713206178758790) (lf 10939383824) (lf 1098992671576195142) (lf 783713206178758790)) (node (lf 134702322458773) (lf 954875276826345488) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610110881991) (lf 100067101491244) (lf 122610110881991) (lf 122610110881991)) (node (lf 1657386792662138928) (lf 114360215437339) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1286299) (lf 116561320149076) (lf 1286299) (lf 1286299)) (node (lf 12953575601) (lf 1008905283047260188) (lf 12953575601) (lf 12953575601)) (node (lf 6510321741) (lf 9371864819434403758126) (lf 6510321741) (lf 6510321741)) (node (lf 1693418338862825560) (lf 1071986464089030764) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 100616656707719) (lf 116561118134339) (lf 100616656707719) (lf 100616656707719)) (node (lf 128106595147913) (lf 864786796570329118) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925315) (lf 131953610063950) (lf 1925315) (lf 1925315)) (node (lf 3359007) (lf 1098992667683880972) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13422895238) (lf 3309929) (lf 936845490656772134) (lf 13422895238)) (node (lf 131403519221927) (lf 1008900880973791248) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430134419) (lf 123157517500512) (lf 14430134419) (lf 14430134419)) (node (lf 13429720636300764741676) (lf 1062934733338279944) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 14161207443) (lf 107213659275292) (lf 1099008065410072684) (lf 14161207443)) (node (lf 1107986125593821334) (lf 1144037459110920208) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076798001593970114710) (lf 918828887218683948) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16175145169) (lf 1071947981182058534) (lf 16175145169) (lf 16175145169))) (node (node (lf 10551960982613777399830) (lf 1080971124496269356) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926090784102505085681668) (lf 1080969474155085852) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510338127) (lf 112162401321036) (lf 6510338127) (lf 6510338127)) (node (lf 1148553160883421374) (lf 8781316786604770230280) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 128104447402121) (lf 1144026463994478659) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443753096) (lf 1144013272002838558) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906709733) (lf 1144024269400817736) (lf 15906709733) (lf 15906709733)) (node (lf 3326247) (lf 936857583674245134) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204363) (lf 3260741) (lf 7969786154746709934100) (lf 1204363)) (node (lf 8633859947400709554314) (lf 774704900767711248) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724082829) (lf 7896125284738862252062) (lf 114912724082829) (lf 114912724082829)) (node (lf 6912794663) (lf 1144046259633373296) (lf 6912794663) (lf 6912794663))) (node (node (lf 42334217805837) (lf 3187075) (lf 1071971072335527984) (lf 42334217805837)) (node (lf 1369121227842879504) (lf 117659824472080) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 134705007239381) (lf 1144030864859971668) (lf 134705007239381) (lf 134705007239381)) (node (lf 62129856897071) (lf 747682759824424974) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10256777031044682629126) (lf 774708756708950046) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1400987) (lf 92369446354972) (lf 1400987) (lf 1400987)) (node (lf 123709622493385) (lf 954862088726675502) (lf 123709622493385) (lf 123709622493385)) (node (lf 16443547829) (lf 1044942876092203076) (lf 16443547829) (lf 16443547829))) (node (node (lf 352291) (lf 123158390014048) (lf 352291) (lf 352291)) (node (lf 1035945575462789314) (lf 9371909845535072895004) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 193520556818520) (lf 131953475846222) (lf 193520556818520) (lf 193520556818520)) (node (lf 3482023) (lf 1071971069651173384) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1006706695) (lf 3457359) (lf 936845489583030294) (lf 1006706695)) (node (lf 103915728511141) (lf 98966649946128) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854107422429315212) (lf 9372026940224896368670) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13282160193960349040712) (lf 1080987063388209230) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 43432789811215) (lf 94562496643088) (lf 1044949475913433156) (lf 43432789811215)) (node (lf 1466419) (lf 116561118134288) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 9371729710346070769708) (lf 48934106488855) (lf 48934106488855)) (node (lf 9372026984762366017710) (lf 792718756635082774) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 188425) (lf 1008893184392585246) (lf 188425) (lf 188425)) (node (lf 8523341871) (lf 7527055294175667142684) (lf 8523341871) (lf 8523341871)) (node (lf 1810643) (lf 963875885051199534) (lf 1810643) (lf 1810643)) (node (lf 1144050111280365750) (lf 129756331991148) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1026915284316102818) (lf 139650191573059) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 12101460469257547055112) (lf 6420241643651337650206) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 876647) (lf 139650863120510) (lf 876647) (lf 876647)) (node (lf 3375377) (lf 7969786150348663422988) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355835527) (lf 3375457) (lf 936857585150640164) (lf 13355835527)) (node (lf 61026184060943) (lf 11274928144) (lf 61026184060943) (lf 61026184060943)) (node (lf 123159329734856) (lf 1008901985317683246) (lf 123159329734856) (lf 123159329734856)) (node (lf 15906726091) (lf 738675560167014408) (lf 15906726091) (lf 15906726091))) (node (node (lf 26939175837705) (lf 117653516083216) (lf 8707908146763358076998) (lf 26939175837705)) (node (lf 1098977826827436180) (lf 117653516173328) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311441649815) (lf 1080963977670688812) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507192107217) (lf 1044925283906158628) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1286173) (lf 139651064332414) (lf 1286173) (lf 1286173)) (node (lf 1581233) (lf 918834390011314204) (lf 1581233) (lf 1581233)) (node (lf 6241755165) (lf 1080959575597367342) (lf 6241755165) (lf 6241755165)) (node (lf 2007229) (lf 1108015258960576620) (lf 2007229) (lf 2007229))) (node (node (lf 127005875364007) (lf 123158187999299) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107668906181) (lf 7822203200455068467230) (lf 128107668906181) (lf 128107668906181)) (node (lf 8929278100447367282850) (lf 1144030865799495764) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490079) (lf 936830095883141134) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1006739467) (lf 3342701) (lf 8560181054193896308774) (lf 1006739467)) (node (lf 131403384971431) (lf 100067235446800) (lf 131403384971431) (lf 131403384971431)) (node (lf 46734814781461) (lf 112163072311372) (lf 46734814781461) (lf 46734814781461)) (node (lf 15906726093) (lf 698136016963354636) (lf 15906726093) (lf 15906726093))) (node (node (lf 1946329093) (lf 878297595318222876) (lf 1108019662711341172) (lf 1946329093)) (node (lf 499755) (lf 810734804814512156) (lf 499755) (lf 499755)) (node (lf 5973401685) (lf 9371864818334892130348) (lf 5973401685) (lf 5973401685)) (node (lf 8892402629997261095088) (lf 891809493645049904) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14966579351) (lf 105564794544174) (lf 14966579351) (lf 14966579351)) (node (lf 125907840344261) (lf 8855337961075482624028) (lf 125907840344261) (lf 125907840344261)) (node (lf 8523604055) (lf 123157517598816) (lf 8523604055) (lf 8523604055)) (node (lf 17114734785) (lf 7969669054559328321544) (lf 17114734785) (lf 17114734785))) (node (node (lf 128104984289417) (lf 131948912164931) (lf 128104984289417) (lf 128104984289417)) (node (lf 5167996939) (lf 100066161967134) (lf 5167996939) (lf 5167996939)) (node (lf 16443613413) (lf 1080976073640771660) (lf 16443613413) (lf 16443613413)) (node (lf 3359023) (lf 1062963870799069198) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597587) (lf 3211591) (lf 1044949472692207636) (lf 1597587)) (node (lf 59926672416781) (lf 105563585478672) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510062301381) (lf 963857187447881758) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638257831) (lf 9371900864724097204300) (lf 15638257831) (lf 15638257831))) (node (node (lf 95118293049483) (lf 3383707) (lf 8707836077074692112432) (lf 95118293049483)) (node (lf 106114751783085) (lf 12886392848) (lf 106114751783085) (lf 106114751783085)) (node (lf 134704738771093) (lf 1080987067146436704) (lf 134704738771093) (lf 134704738771093)) (node (lf 69826438291535) (lf 114359612325902) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 100615985488007) (lf 100066161877022) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953559221) (lf 1144006674798854172) (lf 12953559221) (lf 12953559221)) (node (lf 119311374647496) (lf 1144013273076580398) (lf 119311374647496) (lf 119311374647496)) (node (lf 2023543) (lf 114362498113606) (lf 2023543) (lf 2023543))) (node (node (lf 1400995) (lf 12886392995) (lf 1400995) (lf 1400995)) (node (lf 1035945575395639430) (lf 774711505488019486) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1843423) (lf 1080981570393604182) (lf 1843423) (lf 1843423)) (node (lf 3211529) (lf 8781623031379431981064) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1543626759) (lf 3424597) (lf 7969876227838769135638) (lf 1543626759)) (node (lf 130304007577741) (lf 918821190502694928) (lf 130304007577741) (lf 130304007577741)) (node (lf 61029271330887) (lf 105564660367404) (lf 61029271330887) (lf 61029271330887)) (node (lf 132506789388457) (lf 8855446078252865290324) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 81605370723237347941498886) (lf 13087703056) (lf 1107999870696734788) (lf 81605370723237347941498886)) (node (lf 12282388627) (lf 139650862661648) (lf 12282388627) (lf 12282388627)) (node (lf 65426780905495) (lf 98967589863468) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144045712696983726) (lf 972862741730230294) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5972860937) (lf 1144001175226966046) (lf 5972860937) (lf 5972860937)) (node (lf 12953575583) (lf 8264925057125391384604) (lf 12953575583) (lf 12953575583)) (node (lf 1827019) (lf 900815588220796974) (lf 1827019) (lf 1827019)) (node (lf 7986913385) (lf 1044953871208480856) (lf 7986913385) (lf 7986913385))) (node (node (lf 1324083581831888902) (lf 109964250579016) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 119310502125765) (lf 7527046288075924013086) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990885) (lf 112162400485452) (lf 1990885) (lf 1990885)) (node (lf 3277079) (lf 9002803818478277361676) (lf 3277079) (lf 3277079)))) (node (node (node (lf 7305658333200028598407) (lf 3490145) (lf 1044949473765949476) (lf 7305658333200028598407)) (node (lf 91277957880799342247591950) (lf 131952670539792) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1080987069898653896) (lf 12080971854) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 15772246187) (lf 882790748243132424) (lf 15772246187) (lf 15772246187))) (node (node (lf 1225005488064806920) (lf 131952334995472) (lf 1071975472529522776) (lf 1225005488064806920)) (node (lf 135801968418983) (lf 963886874261880848) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164759) (lf 105564659630124) (lf 135804116164759) (lf 135804116164759)) (node (lf 16175194321) (lf 1107975678689460260) (lf 16175194321) (lf 16175194321))) (node (node (lf 10478164998020038606860) (lf 107214598930476) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 680003) (lf 1008906382558887964) (lf 680003) (lf 680003)) (node (lf 14832804045) (lf 9371900848231422787630) (lf 14832804045) (lf 14832804045)) (node (lf 2089087) (lf 936825697433911304) (lf 2089087) (lf 2089087))) (node (node (lf 8486285992611741450374) (lf 139650862964862) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 119311039013001) (lf 9371729702649489375262) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047258181) (lf 1144037462869262432) (lf 7047258181) (lf 7047258181)) (node (lf 3227941) (lf 8781388847497343172622) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13624254603) (lf 3309935) (lf 1071971071664439334) (lf 13624254603)) (node (lf 131403384938639) (lf 95662746484752) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135043605) (lf 123158188589152) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175177933) (lf 747682759690207244) (lf 16175177933) (lf 16175177933))) (node (node (lf 117110136283283) (lf 900827138327379996) (lf 9076861052532334362712) (lf 117110136283283)) (node (lf 516123) (lf 7526983236581629083676) (lf 516123) (lf 516123)) (node (lf 5973401673) (lf 1144008871808450604) (lf 5973401673) (lf 5973401673)) (node (lf 16443662547) (lf 972874284790382640) (lf 16443662547) (lf 16443662547))) (node (node (lf 12953313437) (lf 107214061289518) (lf 12953313437) (lf 12953313437)) (node (lf 1026932878649893058) (lf 7896125283639350624284) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8523603999) (lf 12886376526) (lf 8523603999) (lf 8523603999)) (node (lf 1843393) (lf 936845488643506184) (lf 1843393) (lf 1843393))) (node (node (lf 1044928033423917192) (lf 1144030862041055299) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1053954476615417994) (lf 1080963976731164702) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16443547813) (lf 123158187999310) (lf 16443547813) (lf 16443547813)) (node (lf 3522863) (lf 8707836058382994440206) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 2483101701) (lf 3342663) (lf 8781623037976501747732) (lf 2483101701)) (node (lf 90673421184014633310388236) (lf 954848888546885648) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130306155323533) (lf 8265096195010743402526) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577781959) (lf 8855446073854818779212) (lf 16577781959) (lf 16577781959))) (node (node (lf 94568470126730) (lf 3506559) (lf 8781695110963702595632) (lf 94568470126730)) (node (lf 132504104607919) (lf 116560447045648) (lf 132504104607919) (lf 132504104607919)) (node (lf 9003002018649834406084) (lf 819750801236148268) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 110621361578709332567638062) (lf 1071941932995690510) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 819742003734659206) (lf 107215269904414) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12685058221) (lf 774704903049543708) (lf 12685058221) (lf 12685058221)) (node (lf 761939) (lf 963870387493060654) (lf 761939) (lf 761939)) (node (lf 140204310421719) (lf 1062958374113345606) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1315106069726666786) (lf 109964250497096) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 40136939708425) (lf 105564391850014) (lf 40136939708425) (lf 40136939708425)) (node (lf 15101272273) (lf 1144046258828066928) (lf 15101272273) (lf 15101272273)) (node (lf 3358987) (lf 6493920523659648335884) (lf 3358987) (lf 3358987)))) (node (node (node (lf 4764917767) (lf 3490135) (lf 1062963871335940118) (lf 4764917767)) (node (lf 8707709976289488486564) (lf 1080950779503951888) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12322848423038629232654) (lf 1144008874627416108) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1080992019110461608) (lf 9371954913417183887446) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 86871016292486) (lf 12885450768) (lf 972891882009591878) (lf 86871016292486)) (node (lf 99517816152213) (lf 1008916274136809488) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215052822) (lf 1080962878159061036) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 62129856913457) (lf 747687708499165220) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1269787) (lf 107214062026798) (lf 1269787) (lf 1269787)) (node (lf 17114325175) (lf 105565197139996) (lf 17114325175) (lf 17114325175)) (node (lf 1663131) (lf 9371846805035894243374) (lf 1663131) (lf 1663131)) (node (lf 7852597337) (lf 1062977065811017832) (lf 7852597337) (lf 7852597337))) (node (node (lf 10847144907794593103878) (lf 12886237262) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128107132035271) (lf 8855211861385427648542) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990887) (lf 1144026467752984652) (lf 1990887) (lf 1990887)) (node (lf 3440925) (lf 972891878117277708) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4899086345) (lf 3195235) (lf 1107999868549251108) (lf 4899086345)) (node (lf 97318524510351) (lf 100067101212688) (lf 97318524510351) (lf 97318524510351)) (node (lf 14430150867) (lf 12886393000) (lf 14430150867) (lf 14430150867)) (node (lf 62129722662957) (lf 972852292208517128) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10134659219) (lf 139651063988240) (lf 1071984268622545000) (lf 10134659219)) (node (lf 135801968320663) (lf 1008923970718318608) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191327264458147414166) (lf 1080969475228827692) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 132507057856721) (lf 114360350629926) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14832345229) (lf 918841537910636588) (lf 14832345229) (lf 14832345229)) (node (lf 1728707) (lf 918839887569453084) (lf 1728707) (lf 1728707)) (node (lf 14832738461) (lf 8855446057362144362542) (lf 14832738461) (lf 14832738461)) (node (lf 14093884496544365527102) (lf 5534689829625983565832) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 92919941079177) (lf 109964249645128) (lf 92919941079177) (lf 92919941079177)) (node (lf 7969930299079227113608) (lf 98966650339358) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315693605) (lf 954873085050912840) (lf 7315693605) (lf 7315693605)) (node (lf 3162407) (lf 7969786151448175050766) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7453250302387237781643) (lf 3457393) (lf 9076861025044543668262) (lf 7453250302387237781643)) (node (lf 8781505959783715651726) (lf 1080959575597105168) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 102762974726248130400518164) (lf 1080973873006903368) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 15906676909) (lf 114359612309516) (lf 15906676909) (lf 15906676909))) (node (node (lf 116560313360530) (lf 1008892084880957468) (lf 9076870070726705397868) (lf 116560313360530)) (node (lf 1548467) (lf 8855148809891132719132) (lf 1548467) (lf 1548467)) (node (lf 729173) (lf 8855401020266358947884) (lf 729173) (lf 729173)) (node (lf 16309182643) (lf 1098975076504469552) (lf 16309182643) (lf 16309182643))) (node (node (lf 12886196380) (lf 1080971124630487086) (lf 12886196380) (lf 12886196380)) (node (lf 47834058006599) (lf 963856087936253980) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967038111) (lf 131954281709680) (lf 14967038111) (lf 14967038111)) (node (lf 3187075) (lf 7969876220142187741192) (lf 3187075) (lf 3187075))) (node (node (lf 3154485291) (lf 1144031966183538774) (lf 3154485291) (lf 3154485291)) (node (lf 59928551661581) (lf 105563720106014) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986815079) (lf 1008922877649223764) (lf 7986815079) (lf 7986815079)) (node (lf 3309873) (lf 6493929535256949604372) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 1204359) (lf 3178821) (lf 7231862348601457147924) (lf 1204359)) (node (lf 11745452171) (lf 1144046255204073507) (lf 11745452171) (lf 11745452171)) (node (lf 12249124504285601103884) (lf 7896107270340352737310) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7449927719) (lf 1144031965982212182) (lf 7449927719) (lf 7449927719))) (node (node (lf 42333143965709) (lf 3252619) (lf 972891880533196848) (lf 42333143965709)) (node (lf 62125695688749) (lf 112162266251280) (lf 62125695688749) (lf 62125695688749)) (node (lf 117112149942421) (lf 117659019165774) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826572574827) (lf 1107970729880502284) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 2080563207) (lf 1144021518205829148) (lf 2080563207) (lf 2080563207)) (node (lf 1564827) (lf 100066833694748) (lf 1564827) (lf 1564827)) (node (lf 123709622509781) (lf 100067639148590) (lf 123709622509781) (lf 123709622509781)) (node (lf 16443662517) (lf 972885277557686299) (lf 16443662517) (lf 16443662517))) (node (node (lf 15033958556) (lf 13087703118) (lf 15033958556) (lf 15033958556)) (node (lf 118210990497927) (lf 9371900838335818137628) (lf 118210990497927) (lf 118210990497927)) (node (lf 1585320401457348696) (lf 1080976072835465292) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3350935) (lf 972891877848842248) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3490125) (lf 9076536757075279380502) (lf 4630683653)) (node (lf 95119232770189) (lf 92369580179472) (lf 95119232770189) (lf 95119232770189)) (node (lf 8117504253868195217548) (lf 9371909846634584522782) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584161895) (lf 1144030862041055310) (lf 7584161895) (lf 7584161895))) (node (node (lf 1171471) (lf 11275624464) (lf 7969885260326791331908) (lf 1171471)) (node (lf 1080969475564880044) (lf 109964048269328) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 9003002018649834291348) (lf 7895990184446622285868) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140203773485231) (lf 1062934734143586324) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1543675913) (lf 107212987547678) (lf 1543675913) (lf 1543675913)) (node (lf 1548445) (lf 819750800162406428) (lf 1548445) (lf 1548445)) (node (lf 680011) (lf 918839888777412654) (lf 680011) (lf 680011)) (node (lf 140204310192311) (lf 118761215713368) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 125905692598437) (lf 116561320263764) (lf 125905692598437) (lf 125905692598437)) (node (lf 48933166948361) (lf 1008898686111711262) (lf 48933166948361) (lf 48933166948361)) (node (lf 876645) (lf 117660630564950) (lf 876645) (lf 876645)) (node (lf 3162383) (lf 8560036924712169029644) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13355786375) (lf 3473755) (lf 936845490522554404) (lf 13355786375)) (node (lf 1433647) (lf 12886278160) (lf 1433647) (lf 1433647)) (node (lf 132505178579145) (lf 95668786544686) (lf 132505178579145) (lf 132505178579145)) (node (lf 1925227) (lf 698134917183275016) (lf 1925227) (lf 1925227))) (node (node (lf 9346855575561) (lf 5235040272) (lf 1107999870830952518) (lf 9346855575561)) (node (lf 846776247694688404) (lf 1080976068271767568) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 135804653084887) (lf 954863188104085548) (lf 135804653084887) (lf 135804653084887)) (node (lf 1657386792527921200) (lf 114360216412196) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 1302683) (lf 117660831776854) (lf 1302683) (lf 1302683)) (node (lf 1581247) (lf 1080962877085319196) (lf 1581247) (lf 1581247)) (node (lf 6510321693) (lf 954858784151945262) (lf 6510321693) (lf 6510321693)) (node (lf 1040507) (lf 1099008061853302892) (lf 1040507) (lf 1040507))) (node (node (lf 127005875314855) (lf 117660629778499) (lf 127005875314855) (lf 127005875314855)) (node (lf 119311039013061) (lf 7379481342685233922078) (lf 119311039013061) (lf 119311039013061)) (node (lf 1925283) (lf 139650191573070) (lf 1925283) (lf 1925283)) (node (lf 3408159) (lf 8707836057283482812428) (lf 3408159) (lf 3408159)))) (node (node (node (lf 109962438189190) (lf 3342697) (lf 7969786164642314584102) (lf 109962438189190)) (node (lf 105015240155279) (lf 1080958476085461008) (lf 105015240155279) (lf 105015240155279)) (node (lf 16309182611) (lf 131953610522736) (lf 16309182611) (lf 16309182611)) (node (lf 13429734148748914294828) (lf 1071941932593037320) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 7748434236364146507923) (lf 774708756574732316) (lf 1108015264664830060) (lf 7748434236364146507923)) (node (lf 1107989974220062870) (lf 1144046255204073488) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1777753) (lf 7896125292435443646508) (lf 1777753) (lf 1777753)) (node (lf 16175145137) (lf 1098969578946330662) (lf 16175145137) (lf 16175145137))) (node (node (lf 10551960982613777399822) (lf 1144021519279570988) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681079912863791333380) (lf 1144019868938387484) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8523620447) (lf 12215287886) (lf 8523620447) (lf 8523620447)) (node (lf 2089201) (lf 6124994647185017716744) (lf 2089201) (lf 2089201))) (node (node (lf 97318121808009) (lf 1144026468625399884) (lf 97318121808009) (lf 97318121808009)) (node (lf 1663051) (lf 105565331374110) (lf 1663051) (lf 1663051)) (node (lf 16443580645) (lf 112163071574092) (lf 16443580645) (lf 16443580645)) (node (lf 3375405) (lf 7969885230639977381902) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335435) (lf 3293509) (lf 8781442893991406600212) (lf 1335435)) (node (lf 1417261) (lf 783712100156669968) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 8855355976573503766558) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040927463) (lf 1080976068271784012) (lf 16040927463) (lf 16040927463))) (node (node (lf 80999653353768227677749252) (lf 3219847) (lf 1098992670099800112) (lf 80999653353768227677749252)) (node (lf 11216124826914795126800) (lf 123157382692880) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 121510599237781) (lf 1008923975550238806) (lf 121510599237781) (lf 121510599237781)) (node (lf 69826572574799) (lf 792718756098211854) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 100615985488019) (lf 878296495940796446) (lf 100615985488019) (lf 100615985488019)) (node (lf 855787295240175770) (lf 954855490448949276) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1008925627905638600) (lf 963869287981432878) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 16443416757) (lf 1062957274601717828) (lf 16443416757) (lf 16443416757))) (node (node (lf 417827) (lf 131954483036272) (lf 417827) (lf 417827)) (node (lf 963880284776317062) (lf 8855446047466539712540) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 193520556802136) (lf 139650057355342) (lf 193520556802136) (lf 193520556802136)) (node (lf 3514795) (lf 1098992667415445512) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1543577607) (lf 3539279) (lf 7969786155846221561878) (lf 1543577607)) (node (lf 97318390243469) (lf 100066161573904) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 783720904437121068) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132506789404873) (lf 1144037459110920270) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 43433863553039) (lf 107213926793232) (lf 1062963874422947908) (lf 43433863553039)) (node (lf 12282405043) (lf 117660629778448) (lf 12282405043) (lf 12282405043)) (node (lf 65426915254295) (lf 100067639132204) (lf 65426915254295) (lf 65426915254295)) (node (lf 1080995317913796782) (lf 882790749182656534) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5972877321) (lf 1008913529518686238) (lf 5972877321) (lf 5972877321)) (node (lf 8523341855) (lf 783712102304301084) (lf 8523341855) (lf 8523341855)) (node (lf 1810635) (lf 1008911881324986414) (lf 1810635) (lf 1810635)) (node (lf 1144050111280234678) (lf 130855843618926) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1026919682362613922) (lf 139651064447102) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 12101532535098123534344) (lf 810742501530239006) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 106994141370981130044981282) (lf 109963377229896) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408145) (lf 8560081960708442816524) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208417415) (lf 3408225) (lf 7969885242734605287460) (lf 11208417415)) (node (lf 61026049777679) (lf 116559507521552) (lf 61026049777679) (lf 61026049777679)) (node (lf 131955422757064) (lf 1080959579355742254) (lf 131955422757064) (lf 131955422757064)) (node (lf 15906726059) (lf 747682759421771784) (lf 15906726059) (lf 15906726059))) (node (node (lf 10035244958226898321416) (lf 123156241842192) (lf 9076861042636729712710) (lf 10035244958226898321416)) (node (lf 9002857884217955877012) (lf 123151745400848) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415255) (lf 1144014372453990444) (lf 135804250415255) (lf 135804250415255)) (node (lf 16175194345) (lf 1062939682415673380) (lf 16175194345) (lf 16175194345))) (node (node (lf 10478020865789331144716) (lf 783720904101576748) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 565315) (lf 100066027749404) (lf 565315) (lf 565315)) (node (lf 15101305045) (lf 1144009971320078382) (lf 15101305045) (lf 15101305045)) (node (lf 1941725) (lf 1099009161364930670) (lf 1941725) (lf 1941725))) (node (node (lf 127005338427527) (lf 123158390112352) (lf 127005338427527) (lf 127005338427527)) (node (lf 119310502109321) (lf 7895990176750040891422) (lf 119310502109321) (lf 119310502109321)) (node (lf 1876069) (lf 1080981570527821910) (lf 1876069) (lf 1876069)) (node (lf 3522847) (lf 936831195394785294) (lf 3522847) (lf 3522847)))) (node (node (node (lf 80396297311661228071944203) (lf 3162479) (lf 972891879862108198) (lf 80396297311661228071944203)) (node (lf 131403384971407) (lf 105564793585680) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327403610181) (lf 12886278222) (lf 64327403610181) (lf 64327403610181)) (node (lf 15906726061) (lf 698139315498287116) (lf 15906726061) (lf 15906726061))) (node (node (lf 5704491029) (lf 105564056289308) (lf 8707908156658962727000) (lf 5704491029)) (node (lf 1007677) (lf 819742004069253148) (lf 1007677) (lf 1007677)) (node (lf 6510288983) (lf 963864884029276204) (lf 6510288983) (lf 6510288983)) (node (lf 1990771) (lf 114361021718576) (lf 1990771) (lf 1990771))) (node (node (lf 12819095695) (lf 900827139535339566) (lf 12819095695) (lf 12819095695)) (node (lf 125908377247941) (lf 9371846795140289593372) (lf 125908377247941) (lf 125908377247941)) (node (lf 6376054815) (lf 139650192015486) (lf 6376054815) (lf 6376054815)) (node (lf 17114603713) (lf 936838891573641224) (lf 17114603713) (lf 17114603713))) (node (node (lf 792726454291169416) (lf 131954482479182) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 15772262603) (lf 954863187164561438) (lf 15772262603) (lf 15772262603)) (node (lf 15906676933) (lf 1144026468424073292) (lf 15906676933) (lf 15906676933)) (node (lf 3408175) (lf 1071971070053826574) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 873787397950750854) (lf 3227975) (lf 1071971070456479764) (lf 873787397950750854)) (node (lf 59926403915789) (lf 900805692213133328) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323589) (lf 1008893184392675358) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577847527) (lf 8265105227498765598796) (lf 16577847527) (lf 16577847527))) (node (node (lf 112710479093899) (lf 3408255) (lf 8781623053369664536624) (lf 112710479093899)) (node (lf 132503030849709) (lf 109963377180688) (lf 132503030849709) (lf 132503030849709)) (node (lf 134705007206597) (lf 1144037461929738336) (lf 134705007206597) (lf 134705007206597)) (node (lf 69826438094895) (lf 972862741193359374) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 118208171532423) (lf 107214598815774) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953559213) (lf 6420241642551826022428) (lf 12953559213) (lf 12953559213)) (node (lf 123159866687688) (lf 105565331505198) (lf 123159866687688) (lf 123159866687688)) (node (lf 8523800691) (lf 972886377069330459) (lf 8523800691) (lf 8523800691))) (node (node (lf 1466531) (lf 12886392899) (lf 1466531) (lf 1466531)) (node (lf 1646665) (lf 783718704742776862) (lf 1646665) (lf 1646665)) (node (lf 15101305049) (lf 1144031965176905814) (lf 15101305049) (lf 15101305049)) (node (lf 3227913) (lf 9076861008551869251592) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2617368583) (lf 3539285) (lf 936857584211116054) (lf 2617368583)) (node (lf 130304812884133) (lf 86866653331472) (lf 130304812884133) (lf 130304812884133)) (node (lf 52232104501263) (lf 94569274916908) (lf 52232104501263) (lf 52232104501263)) (node (lf 128108474212521) (lf 9371954912317672259668) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 96217938911371) (lf 12215148560) (lf 8560262135479863541828) (lf 96217938911371)) (node (lf 16308953267) (lf 918844280247222288) (lf 16308953267) (lf 16308953267)) (node (lf 103367511432038939215151174) (lf 954862088592457772) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1974385) (lf 1044920335768289302) (lf 1974385) (lf 1974385))) (node (node (lf 729109) (lf 1144021518340046878) (lf 729109) (lf 729109)) (node (lf 17114341567) (lf 8855220867485170778140) (lf 17114341567) (lf 17114341567)) (node (lf 1826971) (lf 7896107279136445759534) (lf 1826971) (lf 1826971)) (node (lf 974965) (lf 1062968269717995608) (lf 974965) (lf 974965))) (node (node (lf 1324114368627269666) (lf 112163072270412) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 128106595147973) (lf 774706002561171486) (lf 128106595147973) (lf 128106595147973)) (node (lf 1876163) (lf 963882482657837132) (lf 1876163) (lf 1876163)) (node (lf 3424537) (lf 9076590794773249785868) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1122313) (lf 3514795) (lf 1062963872275464228) (lf 1122313)) (node (lf 91277957943850287122169870) (lf 139649252048912) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1728595) (lf 117659825143894) (lf 1728595) (lf 1728595)) (node (lf 1071986469458493610) (lf 891787497707888648) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1225005488064790536) (lf 131948912074768) (lf 1098997070293794904) (lf 1225005488064790536)) (node (lf 135801968418967) (lf 1008922871206674448) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804653068487) (lf 954868685662224428) (lf 135804653068487) (lf 135804653068487)) (node (lf 16175194289) (lf 792724804284579878) (lf 16175194289) (lf 16175194289))) (node (node (lf 10537312397) (lf 105564660326444) (lf 10537312397) (lf 10537312397)) (node (lf 1614019) (lf 1080963976596946972) (lf 1614019) (lf 1614019)) (node (lf 1810645) (lf 8265105211006091182126) (lf 1810645) (lf 1810645)) (node (lf 14093884496544902529118) (lf 7969624018563054534664) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8486322021408760414342) (lf 139650862661699) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107132035209) (lf 100067639017502) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047258149) (lf 1144046258962284656) (lf 7047258149) (lf 7047258149)) (node (lf 3260709) (lf 936839991487938574) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11476787339) (lf 3342703) (lf 1098992669428711462) (lf 11476787339)) (node (lf 7010555477762724118670) (lf 954858784151683088) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 102762974726248130400632900) (lf 131954281611376) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175177901) (lf 792718755963994124) (lf 16175177901) (lf 16175177901))) (node (node (lf 117110136348821) (lf 918841536836894748) (lf 9076870059731589120088) (lf 117110136348821)) (node (lf 1007679) (lf 7822131141761518780444) (lf 1007679) (lf 1007679)) (node (lf 729175) (lf 8265096202707324796972) (lf 729175) (lf 729175)) (node (lf 16443662515) (lf 1044931880975925296) (lf 16443662515) (lf 16443662515))) (node (node (lf 15100797085) (lf 1008901980485435427) (lf 15100797085) (lf 15100797085)) (node (lf 1026937276696404162) (lf 8265060165114212745244) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15101321431) (lf 116561118920788) (lf 15101321431) (lf 15101321431)) (node (lf 16175079617) (lf 7969786148149640167432) (lf 16175079617) (lf 16175079617))) (node (node (lf 1044931881915957384) (lf 1144030866671910996) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1679437) (lf 1144014371514466334) (lf 1679437) (lf 1679437)) (node (lf 15369543845) (lf 131954281152590) (lf 15369543845) (lf 15369543845)) (node (lf 3178801) (lf 8781623034677966864398) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 4630585349) (lf 3424585) (lf 9076861015148939018260) (lf 4630585349)) (node (lf 90673421238059478307651596) (lf 963856087935844368) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306960629957) (lf 8855392005370522796062) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577781927) (lf 9371954907919625748556) (lf 16577781927) (lf 16577781927))) (node (node (lf 112160656171146) (lf 89620666875920) (lf 9076843016143592292400) (lf 112160656171146)) (node (lf 106114751766697) (lf 117659958689808) (lf 106114751766697) (lf 106114751766697)) (node (lf 8117540287063797563540) (lf 864786797509853228) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 110621361578709332299202606) (lf 1107970730014720014) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 963857191810515078) (lf 900827138461597726) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12685058205) (lf 8264916049926136627228) (lf 12685058205) (lf 12685058205)) (node (lf 761931) (lf 1008906383766847534) (lf 761931) (lf 761931)) (node (lf 140204310421687) (lf 1071965573368102982) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10773348923200854310916) (lf 112163273752652) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57730333745223) (lf 900812295054622750) (lf 57730333745223) (lf 57730333745223)) (node (lf 15101272273) (lf 109964049170504) (lf 15101272273) (lf 15101272273)) (node (lf 3391755) (lf 936830095748923404) (lf 3391755) (lf 3391755)))) (node (node (node (lf 4765048839) (lf 3539287) (lf 1071971070590697494) (lf 4765048839)) (node (lf 8707655931444491223180) (lf 1144001175226662928) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12322920488879339945998) (lf 100067236446254) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8855486620552901755048) (lf 9372026971011221946454) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 95667109314694) (lf 109962102112272) (lf 1044949476047650886) (lf 95667109314694)) (node (lf 134702322573477) (lf 1080973869248479248) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311441748167) (lf 1144013272942362668) (lf 119311441748167) (lf 119311441748167)) (node (lf 62129722695729) (lf 792723704772952100) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 237595) (lf 12215189539) (lf 237595) (lf 237595)) (node (lf 12819226783) (lf 98966516121628) (lf 12819226783) (lf 12819226783)) (node (lf 999920077649821850) (lf 918829986730311726) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 958569) (lf 1071984265065775208) (lf 958569) (lf 958569))) (node (node (lf 100617059377319) (lf 12885540931) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912455614601) (lf 9371720695450234617886) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892547) (lf 116560447045710) (lf 1892547) (lf 1892547)) (node (lf 3473693) (lf 1044949472155336716) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9740205138888510980100) (lf 3309923) (lf 8707836070477622345764) (lf 9740205138888510980100)) (node (lf 131403519221931) (lf 105564659351568) (lf 131403519221931) (lf 131403519221931)) (node (lf 16309199059) (lf 12215189582) (lf 16309199059) (lf 16309199059)) (node (lf 62129722466349) (lf 972862740790706184) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12013707411) (lf 711654507528044572) (lf 1099005866386817128) (lf 12013707411)) (node (lf 855784546461073558) (lf 1080981565829988368) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9076798002144061571222) (lf 1144019870012129324) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 132507057856689) (lf 972868789379727398) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 8117414155484147122316) (lf 94568939372588) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1613893) (lf 105563585888284) (lf 1613893) (lf 1613893)) (node (lf 1810589) (lf 9371954891426951331886) (lf 1810589) (lf 1810589)) (node (lf 17114783983) (lf 6493920521460625080328) (lf 17114783983) (lf 17114783983))) (node (node (lf 128104447402149) (lf 1080973874818842696) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560226109437932765320) (lf 963869286907691038) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7852564549) (lf 963880284305670216) (lf 7852564549) (lf 7852564549)) (node (lf 3211559) (lf 8781442890692871716878) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1155085) (lf 3482023) (lf 936856486444302384) (lf 1155085)) (node (lf 8781505959783715618958) (lf 1144009971319816208) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311307530437) (lf 1144024267790205000) (lf 119311307530437) (lf 119311307530437)) (node (lf 130307497500845) (lf 972862741059141644) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 116560313417877) (lf 1080949679992627228) (lf 9076897092324469669996) (lf 116560313417877)) (node (lf 1548459) (lf 9371657643955939688476) (lf 1548459) (lf 1548459)) (node (lf 6510288969) (lf 9371909854331165917228) (lf 6510288969) (lf 6510288969)) (node (lf 1108019665060905138) (lf 1107982275759226928) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 15033680028) (lf 1144021519413788718) (lf 15033680028) (lf 15033680028)) (node (lf 98531217785703672605851654) (lf 1008892084881047580) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17114587295) (lf 139650863104126) (lf 17114587295) (lf 17114587295)) (node (lf 3195139) (lf 8560172030501967134728) (lf 3195139) (lf 3195139))) (node (node (lf 7181033515) (lf 1080987066810892384) (lf 7181033515) (lf 7181033515)) (node (lf 12249124504285601153092) (lf 954868684722700318) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7047274567) (lf 1080980471687282772) (lf 7047274567) (lf 7047274567)) (node (lf 3359035) (lf 936831195797438484) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 1335431) (lf 3195205) (lf 936838892378947604) (lf 1335431)) (node (lf 15772016811) (lf 1144046259834699888) (lf 15772016811) (lf 15772016811)) (node (lf 114912724082885) (lf 918821190637289502) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986798663) (lf 1080987068757049440) (lf 7986798663) (lf 7986798663))) (node (node (lf 42334217707533) (lf 3424633) (lf 1044949474571255856) (lf 42334217707533)) (node (lf 62125695688721) (lf 12080234512) (lf 62125695688721) (lf 62125695688721)) (node (lf 134704470319253) (lf 139649252048974) (lf 134704470319253) (lf 134704470319253)) (node (lf 62129856929839) (lf 698140415144149006) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5838725143) (lf 92369580482590) (lf 5838725143) (lf 5838725143)) (node (lf 1466539) (lf 105564391833628) (lf 1466539) (lf 1466539)) (node (lf 119311441764553) (lf 105565197287470) (lf 119311441764553) (lf 119311441764553)) (node (lf 134706483601589) (lf 972885282054144068) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 303139) (lf 116561320247380) (lf 303139) (lf 303139)) (node (lf 127007083520135) (lf 8265105201110486532124) (lf 127007083520135) (lf 127007083520135)) (node (lf 1585320401457348696) (lf 1144026467618766924) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3416479) (lf 1044949471886901256) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630814725) (lf 3359055) (lf 7305658333195195957270) (lf 4630814725)) (node (lf 130303739125925) (lf 774706000279355408) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707800064226900869260) (lf 8855446048566051340318) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584161893) (lf 1080981565829988430) (lf 7584161893) (lf 7584161893))) (node (node (lf 17043571204107) (lf 13087604752) (lf 8560181070686570725444) (lf 17043571204107)) (node (lf 1080969475564880040) (lf 112163071557648) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1761367) (lf 8264925065921484406828) (lf 1761367) (lf 1761367)) (node (lf 140203773452463) (lf 738675561106538518) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 188437) (lf 954849988058832926) (lf 188437) (lf 188437)) (node (lf 1564735) (lf 864786796436111388) (lf 1564735) (lf 1564735)) (node (lf 104576584825608356753915930) (lf 105564793847854) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 135805189939383) (lf 118761215451224) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 125906229469349) (lf 117660831891542) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729259970569) (lf 1080956280149770270) (lf 57729259970569) (lf 57729259970569)) (node (lf 827459) (lf 123158188703840) (lf 827459) (lf 827459)) (node (lf 3244303) (lf 9076545758776975998988) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10134610055) (lf 3539291) (lf 7969786163542802956324) (lf 10134610055)) (node (lf 26941189316623) (lf 109962437656592) (lf 26941189316623) (lf 26941189316623)) (node (lf 132506252353737) (lf 954858789789138990) (lf 132506252353737) (lf 132506252353737)) (node (lf 7449976939) (lf 698136016694919176) (lf 7449976939) (lf 7449976939))) (node (node (lf 26939175854093) (lf 13086867472) (lf 8560262136579375169606) (lf 26939175854093)) (node (lf 1098981675319574692) (lf 1144026463994478608) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 122610110881943) (lf 963870387358842924) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507192107241) (lf 114360216150052) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1269907) (lf 123158389915744) (lf 1269907) (lf 1269907)) (node (lf 12953559217) (lf 1144013271868620828) (lf 12953559217) (lf 12953559217)) (node (lf 6241820749) (lf 963865983540903982) (lf 6241820749) (lf 6241820749)) (node (lf 2007277) (lf 1108015258624950299) (lf 2007277) (lf 2007277))) (node (node (lf 127004935774343) (lf 117660831973462) (lf 127004935774343) (lf 127004935774343)) (node (lf 128107132035269) (lf 7527055295275178770462) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990851) (lf 1008922876978135124) (lf 1990851) (lf 1990851)) (node (lf 3440927) (lf 9076770938758344933388) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13423149193) (lf 3244397) (lf 936856485773213734) (lf 13423149193)) (node (lf 131403519221903) (lf 1144008871808172048) (lf 131403519221903) (lf 131403519221903)) (node (lf 8929188018558074372242) (lf 139650191917182) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175177963) (lf 1098963530357309448) (lf 16175177963) (lf 16175177963))) (node (node (lf 1220629) (lf 878296495806578716) (lf 1099009164921700462) (lf 1220629)) (node (lf 9076653868811560468630) (lf 6346391615862070296604) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 8265060173910305767468) (lf 53332287348821) (lf 53332287348821)) (node (lf 132506789224625) (lf 1107976778201088038) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10671546511) (lf 107214464729134) (lf 10671546511) (lf 10671546511)) (node (lf 97926681115941660810297348) (lf 900805692616146972) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510338079) (lf 116560447832148) (lf 6510338079) (lf 6510338079)) (node (lf 2089185) (lf 7305586267904576503816) (lf 2089185) (lf 2089185))) (node (node (lf 128104984289445) (lf 117653516173379) (lf 128104984289445) (lf 128104984289445)) (node (lf 5302231115) (lf 900819991636017182) (lf 5302231115) (lf 5302231115)) (node (lf 15638241477) (lf 954875284074168396) (lf 15638241477) (lf 15638241477)) (node (lf 3391789) (lf 972891878251495438) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597579) (lf 3342661) (lf 9076590799171296296980) (lf 1597579)) (node (lf 26941055082509) (lf 98966515712016) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 9371864810638310735902) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577798375) (lf 1144026463994495052) (lf 16577798375) (lf 16577798375))) (node (node (lf 81000833945388945089052676) (lf 3416479) (lf 1107999869354557488) (lf 81000833945388945089052676)) (node (lf 1369155862660497424) (lf 131953475846160) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 134704738771141) (lf 1080981569588297814) (lf 134704738771141) (lf 134704738771141)) (node (lf 69826572574767) (lf 882790748645785614) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118208171532435) (lf 878297595452440606) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548349) (lf 963862689703706652) (lf 1548349) (lf 1548349)) (node (lf 1008925627905638600) (lf 1008905284255219758) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 134705544077493) (lf 1071964473856475204) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1351843) (lf 139650057355331) (lf 1351843) (lf 1351843)) (node (lf 1035937878814244998) (lf 9371954881531346681884) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15101321433) (lf 1144030865665278036) (lf 15101321433) (lf 15101321433)) (node (lf 3547567) (lf 1107999866670202888) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 3375445) (lf 8781442895090918227990) (lf 2617319431)) (node (lf 130304007577765) (lf 105563719712784) (lf 130304007577765) (lf 130304007577765)) (node (lf 61028197556295) (lf 98967590600748) (lf 61028197556295) (lf 61028197556295)) (node (lf 132506789404841) (lf 1144046255204073550) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 43433863667727) (lf 95668450738192) (lf 1071971073677705284) (lf 43433863667727)) (node (lf 12148170899) (lf 123158187999248) (lf 12148170899) (lf 12148170899)) (node (lf 65426781003847) (lf 105565197271084) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144046262788374702) (lf 891797948437413910) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 729111) (lf 1080950779504255006) (lf 729111) (lf 729111)) (node (lf 12953575607) (lf 7822203199355556839452) (lf 12953575607) (lf 12953575607)) (node (lf 1810587) (lf 1080969475363045422) (lf 1810587) (lf 1810587)) (node (lf 1112522164304265398) (lf 134154378502260) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1026919682631049378) (lf 109964049014856) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12101532535098123517960) (lf 819749700784979998) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1892581) (lf 1008916279908368456) (lf 1892581) (lf 1892581)) (node (lf 3457297) (lf 8707655913298387664908) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355901063) (lf 3440993) (lf 9076689887159191650340) (lf 13355901063)) (node (lf 91276186993368266130636814) (lf 117659019165712) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 131956429430988) (lf 1144009974139043886) (lf 131956429430988) (lf 131956429430988)) (node (lf 16040943819) (lf 792718755695558664) (lf 16040943819) (lf 16040943819))) (node (node (lf 1224988445433233416) (lf 123151745310736) (lf 1044953874765250648) (lf 1224988445433233416)) (node (lf 1098981675319459988) (lf 131948912164880) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 135804116164807) (lf 900825490133680172) (lf 135804116164807) (lf 135804116164807)) (node (lf 132507192074449) (lf 1071946881670430756) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10478164980977407000588) (lf 878297596391964716) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 581699) (lf 954863187030343708) (lf 581699) (lf 581699)) (node (lf 15101305037) (lf 8265096203806836424750) (lf 15101305037) (lf 15101305037)) (node (lf 1941693) (lf 1108016360619688046) (lf 1941693) (lf 1941693))) (node (node (lf 6715398561535624495238) (lf 131954281570416) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128106595131529) (lf 8264925058224903012382) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315726437) (lf 1144031965311123542) (lf 7315726437) (lf 7315726437)) (node (lf 3178789) (lf 936838891976294414) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9597722763) (lf 3244399) (lf 1044949473900167206) (lf 9597722763)) (node (lf 105015105872015) (lf 900815587817930768) (lf 105015105872015) (lf 105015105872015)) (node (lf 48933972254741) (lf 116561118822484) (lf 48933972254741) (lf 48933972254741)) (node (lf 130307900154029) (lf 698140415009931276) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 99516339626131) (lf 105563585798172) (lf 8781695132953935151192) (lf 99516339626131)) (node (lf 516147) (lf 864778000342958108) (lf 516147) (lf 516147)) (node (lf 6510288983) (lf 1008900880974069804) (lf 6510288983) (lf 6510288983)) (node (lf 7986913395) (lf 972874282441244699) (lf 7986913395) (lf 7986913395))) (node (node (lf 14966579343) (lf 918841538044854318) (lf 14966579343) (lf 14966579343)) (node (lf 8412670172896167502018) (lf 918820091125661724) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8523604047) (lf 109964049154120) (lf 8523604047) (lf 8523604047)) (node (lf 1974497) (lf 7305658325498614562824) (lf 1974497) (lf 1974497))) (node (node (lf 1044931881915957412) (lf 139646433083459) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 13758980235) (lf 963870386419318814) (lf 13758980235) (lf 13758980235)) (node (lf 15906676901) (lf 116561118134350) (lf 15906676901) (lf 15906676901)) (node (lf 3457327) (lf 1098992667818098702) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 872488965) (lf 3260743) (lf 1098992668220751892) (lf 872488965)) (node (lf 90671650296583557193433100) (lf 918820090991050768) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912724033677) (lf 1080950779504345118) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911047) (lf 8855401037858544992332) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552835723) (lf 3441023) (lf 9002983982254581809200) (lf 112711552835723)) (node (lf 106114751783081) (lf 112162400469008) (lf 106114751783081) (lf 106114751783081)) (node (lf 121510330671253) (lf 1144046258022760560) (lf 121510330671253) (lf 121510330671253)) (node (lf 110621361578709332567834670) (lf 1044920335231418382) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 118209782210711) (lf 105564056305694) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953559197) (lf 819749700650762268) (lf 12953559197) (lf 12953559197)) (node (lf 123159866671304) (lf 100067235708974) (lf 123159866671304) (lf 123159866671304)) (node (lf 7986896983) (lf 972886381565771846) (lf 7986896983) (lf 7986896983))) (node (node (lf 1351717) (lf 13087801526) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 98967322083358) (lf 48933166964805) (lf 48933166964805)) (node (lf 15101305041) (lf 1080987067951743072) (lf 15101305041) (lf 15101305041)) (node (lf 3293449) (lf 936826797213990924) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764852231) (lf 3359063) (lf 972891878788366358) (lf 4764852231)) (node (lf 130303739076749) (lf 963857187447488528) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028197523471) (lf 963864889532268588) (lf 61028197523471) (lf 61028197523471)) (node (lf 132506789159081) (lf 9372026969911710318676) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 96217938911367) (lf 13087719440) (lf 9076770969544670511172) (lf 96217938911367)) (node (lf 16308920467) (lf 109956397858832) (lf 16308920467) (lf 16308920467)) (node (lf 103366625961301253300994070) (lf 963869287847215148) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 62129856946281) (lf 1062934734277804054) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 729097) (lf 94569275613228) (lf 729097) (lf 729097)) (node (lf 12819292335) (lf 9371729701549977747484) (lf 12819292335) (lf 12819292335)) (node (lf 1728715) (lf 8265042160611307880494) (lf 1728715) (lf 1728715)) (node (lf 974953) (lf 1071975468972752984) (lf 974953) (lf 974953))) (node (node (lf 10847144907794593103878) (lf 112163071557699) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 110514274869385) (lf 7895981169550786134046) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876131) (lf 1008918478931624012) (lf 1876131) (lf 1876131)) (node (lf 3375389) (lf 936856484028383244) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1140924423) (lf 3539297) (lf 1071971071530221604) (lf 1140924423)) (node (lf 91277957943850287122137102) (lf 783720896249823248) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5839167571) (lf 123157383282784) (lf 5839167571) (lf 5839167571)) (node (lf 1941613) (lf 891797947497889800) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 131954482479120) (lf 1108004269548552280) (lf 1204243)) (node (lf 105015642742935) (lf 1080980466318344208) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 963875884916981804) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507191877809) (lf 882796796832153638) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14832345237) (lf 900827139401121836) (lf 14832345237) (lf 14832345237)) (node (lf 1630403) (lf 1144014371380248604) (lf 1630403) (lf 1630403)) (node (lf 14832803997) (lf 8855401021365870575662) (lf 14832803997) (lf 14832803997)) (node (lf 14093884496544902529086) (lf 936826796945555464) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8486322024707295297670) (lf 139651064529022) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107668906121) (lf 105565197156382) (lf 128107668906121) (lf 128107668906121)) (node (lf 7852630117) (lf 918844288031883336) (lf 7852630117) (lf 7852630117)) (node (lf 3309861) (lf 7969741115451901263886) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13624270987) (lf 3375473) (lf 1107999868683468838) (lf 13624270987)) (node (lf 8781505959783715651750) (lf 963865983540641808) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762089264516544363790356) (lf 139650863005822) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057627309) (lf 882790748511567884) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 98966516703378) (lf 85767142006812) (lf 9076897081329353392216) (lf 98966516703378)) (node (lf 417835) (lf 7895918118056491204636) (lf 417835) (lf 417835)) (node (lf 6510288981) (lf 9371900847131911159852) (lf 6510288981) (lf 6510288981)) (node (lf 16577880275) (lf 1062946279485440048) (lf 16577880275) (lf 16577880275))) (node (node (lf 15101075615) (lf 1008901980485607470) (lf 15101075615) (lf 15101075615)) (node (lf 1026937276964839618) (lf 8855355975473992138780) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15101321375) (lf 117660630548566) (lf 15101321375) (lf 15101321375)) (node (lf 139654084690112) (lf 7305793433487435923464) (lf 139654084690112) (lf 139654084690112))) (node (node (lf 1044931881915941000) (lf 1080981571400237142) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 59928551710789) (lf 900825489194156062) (lf 59928551710789) (lf 59928551710789)) (node (lf 1892455) (lf 139650862661710) (lf 1892455) (lf 1892455)) (node (lf 3211569) (lf 9076770939857856561166) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1409392645) (lf 3457353) (lf 7305649325995941199894) (lf 1409392645)) (node (lf 90673421238059478307602444) (lf 1008892084880637968) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121509793800333) (lf 9371900839435329765406) (lf 121509793800333) (lf 121509793800333)) (node (lf 15503777959) (lf 9372026965513663807564) (lf 15503777959) (lf 15503777959))) (node (node (lf 112161729912970) (lf 107212852920336) (lf 9076861030542101807152) (lf 112161729912970)) (node (lf 132503030833321) (lf 123157516910608) (lf 132503030833321) (lf 132503030833321)) (node (lf 9003002018649834406036) (lf 7527055302971760164908) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 110621361574202983892762670) (lf 792718756500865044) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 963870386419851410) (lf 918821190502998046) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1548469) (lf 8855211860285916020764) (lf 1548469) (lf 1548469)) (node (lf 1007709) (lf 1080963977804906542) (lf 1007709) (lf 1007709)) (node (lf 135805995245751) (lf 1098987171132375110) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1315106069256880132) (lf 12215148622) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 48933166964745) (lf 918826693564137502) (lf 48933166964745) (lf 48933166964745)) (node (lf 1843417) (lf 112163072426060) (lf 1843417) (lf 1843417)) (node (lf 3178765) (lf 936838891842076684) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9597689991) (lf 3359067) (lf 1107999867609726998) (lf 9597689991)) (node (lf 8707709976289488486540) (lf 94569274638352) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12322920488879339913230) (lf 105564794585134) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1049465172316979368) (lf 9372026976508780085344) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 95668115988618) (lf 109964249595920) (lf 1062963874557165638) (lf 95668115988618)) (node (lf 134702322573461) (lf 1144024264971190288) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804250415315) (lf 105565331488812) (lf 135804250415315) (lf 135804250415315)) (node (lf 1657386792662171752) (lf 882795697320525860) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 253979) (lf 12886278307) (lf 253979) (lf 253979)) (node (lf 17114325167) (lf 954862087518715932) (lf 17114325167) (lf 17114325167)) (node (lf 1810525) (lf 7896125293534955274286) (lf 1810525) (lf 1810525)) (node (lf 958553) (lf 1099005862830047336) (lf 958553) (lf 958553))) (node (node (lf 96218610196615) (lf 13087801422) (lf 96218610196615) (lf 96218610196615)) (node (lf 128107668906183) (lf 810743601041883166) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892515) (lf 117659958689870) (lf 1892515) (lf 1892515)) (node (lf 3490077) (lf 1062963870664851468) (lf 3490077) (lf 3490077)))) (node (node (node (lf 110512261111943) (lf 3178857) (lf 9076770951952484466724) (lf 110512261111943)) (node (lf 105015240155303) (lf 918828887084204048) (lf 105015240155303) (lf 105015240155303)) (node (lf 14295916691) (lf 116560447733844) (lf 14295916691) (lf 14295916691)) (node (lf 110016382146554406048989228) (lf 972852294557827080) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14161191059) (lf 878288799225069596) (lf 1108013065641574504) (lf 14161191059)) (node (lf 1107989974220161190) (lf 1144031961552699408) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076770979996205891734) (lf 900814488709169196) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16175177937) (lf 1044926383417786406) (lf 16175177937) (lf 16175177937))) (node (node (lf 1302559) (lf 107213927071788) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 954868684588482588) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826911) (lf 9372026949020989390894) (lf 1826911) (lf 1826911)) (node (lf 17114783967) (lf 936830095480487944) (lf 17114783967) (lf 17114783967))) (node (node (lf 97318121824393) (lf 1144024269602144328) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560262138234951729288) (lf 1008905283181477918) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7852564517) (lf 1008916280579457096) (lf 7852564517) (lf 7852564517)) (node (lf 3227943) (lf 936856484162600974) (lf 3227943) (lf 3227943)))) (node (node (node (lf 15944059559947) (lf 3506545) (lf 7969876242132420296752) (lf 15944059559947)) (node (lf 8781505959233624260750) (lf 12215287824) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704738771155) (lf 112161460961356) (lf 134704738771155) (lf 134704738771155)) (node (lf 15906480301) (lf 1044920335097200652) (lf 15906480301) (lf 15906480301))) (node (node (lf 1237015) (lf 1080971123422527516) (lf 1237015) (lf 1237015)) (node (lf 1548443) (lf 774711505353801756) (lf 1548443) (lf 1548443)) (node (lf 6510288969) (lf 8855446056262632734764) (lf 6510288969) (lf 6510288969)) (node (lf 2007157) (lf 891820483057057819) (lf 2007157) (lf 2007157))) (node (node (lf 123158188507292) (lf 12886376515) (lf 123158188507292) (lf 123158188507292)) (node (lf 98531217821732469624815622) (lf 1080949679992717340) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1144037465621446814) (lf 1008916279774150728) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3219847) (lf 936857583271591944) (lf 3219847) (lf 3219847))) (node (node (lf 11745468587) (lf 1080987068958376032) (lf 11745468587) (lf 11745468587)) (node (lf 12249052438445024641036) (lf 963875883977457694) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7047274535) (lf 1144030866470584404) (lf 7047274535) (lf 7047274535)) (node (lf 3506491) (lf 7969669061156398088212) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p38815 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdfa948c2632381492e0c4924aa51f167c0c2528d8b3e1442945c23104460c32944c4cd250f167c28a5285a2c6204a941c04f250304ac810527f9002206a93ec8490fc149ee2998422a4f318543ae921d0b821aaa93bc4c7098214f293ad1ed10bd49ce12481b6a4e31d1c82a446d869a17742368366a4df059c08f526d826e4142935d045019247e47e744e186ae0edc1ba44df89be14c4270526980a245da933c45b09b9499637885f10b95498e2378366a4c317c424791f690b30d5442c525f82aa485a92ec01b002e3e7a92dc60709660dfa92cc8490f2d0b9630d804507210b8e171830105c921c60c48870a4af062412381b7016249563ef87a7910a1e9a929c4cb072121c62ff803903710e2e1ab838a8f6721c43d942cf80960e3a165c2cf05f60b2a928c4c90715048e1e385e70c71047e0918005023d493e06d80f6a49b110c2a7842c8fd321f43f4524b8fb620440db80ad241949260fd8254a48f17d40d74485890a14f2922c06f0135490e0438fbea4830cdc16e523da46248f4867523f81b6047291ec73f21b948ee05686911fd948e68699237a19e1adc868511d84aa1d1488e4b75810e2dd291ac80110c948ce15f80f6833b061c0108215033948c63a0873d21a948be378921ca45b036c07d522b81ea0b22914c06f01711cc6037809e8e5b1cb42dd8730a44f422484586b7210d48960c892238c3a075a202c3310809488684690870e76421290fc0bd040201bc120521d8c2a1d74395521b8476090c90cc2010139485e037809ca42b05240a1809ca427117437e51f980de02ea8e7d1f9210d1ce68e78738a423064c1008014a3ff00c48ff520f800e172a906c60b24170d3c1be50f78e7a1d0487b47d5869e00f41bf41a18bbe068438087d5110721c44415209855a0c32903c2ff061608e2902c1910c32172a835c02f006241aa901c6b10f211f4602e87d1111a1e4a3fcc8850ff1480631581b723eb1ac442f47f591161fd2448d1f5112201728ffc34f06fa47f602e88111123222c3c8482f9122224c41751b9800a46e28fdc1ff04e920ce4448832a3f34234399908ea3ef0d541e68374a3eb06243ed81b8a3e70f2c31c51f18c1a18ea443c18722b606823c3c787109a161a3c4c789110d47be1a68364a3db222c40851eb8a5e14ec21251e9830e06728f3c04100c5479613a86aca3c7183431c51e18de614f28efc1ff00ea02e28eec0db01f1476e1f3854307fd47662a983690849475e09f8329015e05928eac7090e06172a3bfc7450e321d52202c1ff052609ea200c4010a3a10123bec0010efe1df28e9c64f07e50e4e0278392a3a316243ad91b7a216212a3dac8890f6942762ce84cb236d0e4e1ab84d70c360e4a39cd0910e7242728e7c7410e6e42628e6c5e706dd472e2f481dd0c7947262ea819ca3270d5c8c951c7892614428e2c6d70d5d125626483908907120c24a853ca387184c0ea51c18322184c0f081d2a37f01d413480b8a37b059c8ddc11d2373002c05d51b7877214528dac2b5061946ce15682dea35f059c8d780b8a36346c4867873921bd46c63a0873721ad46be005811ca35b036c09051ab869616840c151a9868e0c328d3c355234b063c00a51a388b614f2436c88b10d9468674d853ca33f17d41b9480d909220328cec1670236002c05c519b911a1f428ccc167017d465e1dd91958c22463a8c9c4cb07720e4288dc0dd06191f6616180fa8f0b059c88d425f8f0a1f6203dc14900f5096612f82590619464603b80ba871b0d5c1c6518f86ae0e3a8c1c61f04ed45de1ab91828f8745dc3e1518d8d0609ea8c5c78b0f9146262f78680a23702ec005811a9057446c41551878c921aa28c2c1d70c3218743b151838c3e0e3a8c0c61d03a945fe0c881d6a2fb038408d517b81b6046a8bcc14b0309209e41391779126212a8bac0f1002945ce2a9849ca2e3186c8b7c357072545b61ab861f072545ae0c8861f03ad45a62a784430849459e22d84a28f4722143d151659126209a433c88510cd458e4468806a2c3212c41bc893106d457e3dc884c8f171e2c41547e7911e1f9a41dc855107545763c48838a2b7203442487d6a2b315642155157862a44da8aac6570d89454e0a28149017545461958d22a2834504360514f8c2a1aa28a6c1ff04ed452e30786388c8707fc33e81a50475190632085af0c8545262dd85c10d51451e2d785b10d514516346913d22871b0c8a0c891112621da89fc32d17cd21ee3c5887aa27b1d142b7868d0ea944ee173830704fd44e60c98195061944de0ff823ea26b1f6c4458804a2670fbc29e5131864619fc3a8512f808e02ea3dcc88f0f7144b60d1831b047144ae1ac835b0a7922f645f88bd002944a6205853ca24f13a422b8478a24b115c25c5123855a44860ff831b0619447e55b80af146121662f883748fe71f3c358c88b0fb51abe35785b90d610306055910e817f02fc00180c08f1f1e3c3f9477b8ef621642d6511da22e1d6a88dc87d1131446612a911791321fbe43e87ee8fd7224c3f5511581b60052889c03f0175443e3a2910ea223224c3e1510f8ae204fc346832d0eb60594886c89b0f9721543e5510b91262242884c31b04751e363c687bea20f04f40418153220b0344881c7b9111e1eb2880cfbf1f521ae47e050ff8ac616222c6c3ed0845162e2c685190b15) (ReplayFast.packedGroup 6 0x4b3a23ec1d508fa414a936c3f50f2d175e2eb91f72091492e18d82cc9f3f415c32390549d8b06249514a838de21ca223ed04b24da010481092a10086410c305803f1f9e0104810834f005200140018ec507ae049c803806703d62a0c93e924b208a416c44580c7100a3e7c23e8155209203e404e84690bae0fd41b04a838086410c020803f1f9e07ac8228a95048e29bc54182ad24814a062559290a4db3db4825926d00524a04026804720863f3c30592b1069e04c480392ab018a492c7cf888b252a201495a52b98bc619243638680a56b175c95a52b38c0610dc90552ad8b821ab2948c34f0c164a4294dc127200d07560ea8f6d20a64a6c953c3570c220f0c1c751c38926145a252c19123851286250852b0949470601e91c0a54304bc828529b83aa3db494d905286eb0d541ba529ba09601840f1904300c60f5c828860b007a0d3c27a9291a53e49ac1bf527f81661e9c40a526f8b621ab23fac60f0c751f6e29b853309b10b660db828f0fea1f6a0ead05305b24af40ea45a98b52168c0dc451386aa49ba0ead04b03aa49b224ac4370d3107560ea812b0262408480380db0bae4a547cf80c5092a3f3c82181670a260474266905a8baf124424985d72091494e2498710a3834a4c93592c08a2700bc93e929f20421f8c93f85128cbf191c32f51bb831206e234fc61106ae46ea2cac595091a145a0eac1d5209618441ab869f026e41448ddc3bf24a521ce0b380ba892b032c0629045092a3f3a34fd02103aa412c3088357025a4aec828449584c247020eac69f03aa007400c925d25be412480390450842055411980a2883f16f42df801483ab075482d8031083e1252289c1670c0e00c48dd441f8d3e178c0ea905b0c26144c20f469f80b241540ea905b00621a7c24ad04324fa408430384951f3e03147e7816710e646ee1a7837f094e46ea93ec34f10e6496a935d27d103112560ea905b0c0e00c49358fcf2496222c4028494a4d74ab4439d2a710311a7e0ea905b0c0e00c41bc80550c26107c8e081e12522091495c92a120ae2064323884910e61a7c34c87530d6a18ec320834b0bce1ddc2cf83da883f06440188ec5208a03240658fcf1f3e01bc9568813111a201c24a801d0032412480383552536005420f840f01be14f40b7926a892b0d3c24a926ca55b0d3c92d90210b1f059c8fc41d5a596163c30781d50bc6144c82192b3026e04ac09890512042401c96292ac8b1f163c82252e186ae178c1da926f88420dca2c7d2cb24de163a96fc0cb1f3e007400c9049200e108494d458fa086163c936526f81923f3c936812b20420b6c266926ea5af107c207853ca59f179c96b44cf899e14f20eac1d52597412c0eb926ca55b3e7c26680c5255a48fa2c7d2b1069e00bc065858f1f3d075693681d5208604ac0989021200e1334965923f1f3e059c0628fcea5974ac4962c34f005e163e94f87dd111a201c24ac12b0262408480380db02aa4ad407c447d86aa179c1e5837306ea107c207847d0a7a13142c7851483ab075495e904a83af0d5c30783bf092907560c8860f03ae4b2c0ea52a1a5224ae482b860324154a6e064925f1f9d075e0f090450192032c7e78f9f03ae49b23cbc155013909be0b780ba83af078482290550c1e4a6c37c81911d8a167c3cb81d704d209bc186834902b2061294dc03103221e5c0eb92a10e56487412288190ea6415c42486470d72180c43986968f2f01bc0de80bc85b3414c16c87968baf177482c45a780624a4a289c1e10dba18ea16cd2bd0a250b4e16982d90619144e2d1904b0062169c93685130b9a175c28985dd259d47ce0b3923e91231b1c96a45d7a0921b648f94513a0aa176482483550a26184496245138a26412a2d3c6130c1e410c94d92b11121144e82a85d92092175c82c85a70b4649b401892b10796123c02e87991002206c1bf84a70a254b760c881d4a5b71b94320422382aa01c4111809a8f2f414c95e8796a57f062401792bea5b3192434052d7876a18e296ac6490d594b4e363860d0d594ace958926c8f2f414c959879720954b4636386aca59b1b6431d4797806204dc82892b100ba1e5c42487e1259a4a7c82152cd826e4144966905b0e6a4b3e3a39058a59b4b2c09581312042401c26691aca5970b6c94052b3a0a64af495952c98eba1aba963c20706194b161da838ea587007423652bda57a49b2960c189257f18240dc52bd8c220d5c95dc3bf071d4ace82a905320964acc93652b9a522098482b84371f9d4ade30981e10dca18ea3cec79d00d94ace01892b100ba1e64400881b069e4acc82d860706fe129c01892b100ba1e4c4468807069e04c4803928d256b11a4248836720914ace01892b100ba1e6440088752566410c940861303220b6c26681d503ae1cb40f082450ea641143ae90570c8e1ae43018696a563007400c92b0a533062494c8796a56700c4955d2ab20424aa402e8125003a4ac68039049255f12441aa85e707960dd2956c1671f9d4aae3058189006206e43ed888b0f220174098801d24ba401c824815509224772954c797254f21243f0929ea54b1b3482b52a3848e06da950c34f0e5e487425390570c060dfa94fc1890c1606e294ec24501854a6e825860b03124144018905b2526206494cc8490fc206e294bc81924fa06da94ac15523b94a4e1a786070952)) (q (ReplayFast.packedGroup 6 0x1d5e3a287568eb31d143ac47558e8a1d52321c2910c850e061a783808eb71d143ad4025874600923e6c8030f991f0640187c08f63200c3d8482590aa214a400c85510491e6640087988f0721243c14819909220623d4c8490f51208e43e8822903f21f440f47af90fa1eba40ec88910391e0644787808f3b223c3ce4821911e20823cdc8930f3501b6449806c8f4322343d0477991161de22d6c85d0b59149e42385269083210c293483f908a149a3cdc83f0a4d1e06420852680db1e6c03640018f0200023bcc77900011e0e3c18000a2d700dc9595131807a4a7a2d3c39f0b4d0b3e1ab82cea247063c923419d8bb6067282cc03d2419415e1ac91d2a0ab15c48eb505186aa4732825c04f2325412630991caa08b01248df40e5828e0392105c1930415074e0c881d283a306440e843f386b20fca0aec14302b906be0c781ae835b063c0d641ab831e06aa0e7c191039d0dc61aa837086ef0d541bb439186ae0e4215cc1950571119e1ad846682e305140b8437386aa0dca1b7c35506dd410e0269180a04301448b5500786aa467a7e7c5592261204620b837286cb0c1c18182de84c300542de81d2837711f40dd804100c209848258365007a410c01b8fcf08fa06ec02088110f0a3b1e08b81bd017d204623e826120960d9401b8fcf237a06ea24ac45b09b1098623e81bb102241441e09286837711f424a804300c64084097905108fa0f040dd803b2095090e021819103be09840e9423d847a0bf41214ec3876e463a43ac3a324c512568109043007206ec24a90508baf01148c74025804a498a26ac15501ee002c04d42e58c2e463a0ddc1bb08fa0d9495183c106ae1324172436588fa06ec82584d506ca0e541ce839920a2412493090590e6621d21b2c4d501fe06ec82585fd08fa3b1c76187410e7a1cdc828905920ae498482490452086175c94f8365200d41160dd874123ea414226ad0212536412c23e81bb1022414426a83992092498439e905890231d040dd44d5a09613542eb904289ab1354822847d0086204226ad04b037613541ca839d0732415482844d58376412c2fe874120a2448c93a905703761cf426a927120b1448e8e8904a8a2717b4289505b854e448415447ff808201823dfc33722450be63df82f910aa1ffa82bc47d037617442e9905924c2412282ad04909224a823f1c8010fc5175e2eb81bb0bfa0d3c39e873720b2416c378874720aa06e43f18801103621941bf862b094e1adc2389056a3a306ec2fe834f06fe129c8e851f58e6e416c30e84cd256920e61f784289023077c03045d788fa06ec2e685d30bad201e01f806288e31854967446b8312092435d920086fb47d43154365804a0d3c3ee87e3111a2004403881b06c90d9e012834f10c2217c446888b100e20441b2c36506ce0dfc1be847108d615a41f38527107212e28c0c19105b646028dec04123794b9603a80bca50f132c94352518c364942971c051231d4aae4268831911e20c2931c34d0ba6498a952c34f254911f623e92ab20a1038e8f0853d01c6119a96fc1550696061224bc0df0a79121624b8484a5b7062412681b6a5970d341b341b9831217fc0dc5297863e0c327b6c1892566093494b447d837611f481092cb1eda04c48e89006a59f1d7439452cb899a4a8a960c0c500b94ad616d92b4a44701340c882db24454ad60dd873d0e5e1bc482c52ab826e3db2952c4ab06fd49ce0c49272a5471cdc82d528d896a149c41cc8391112210a944c3b3231d4a0e2ff8ec4a46b01cc29e51d183761cf482c8493251945b6025916ea0a7174c2fc86bb0c551e1e3c38830910b19243ae86a890eb4a2482d46dd80a245b234fc799246a18aa322d2350f31135635e862a899f13542674481809e1a7a1c7c4810a7907561ab86dc837706ec829861103aa0e541ab8645008a0e3a36ec395071d19167b681bb250606ec0ea8395232a414a31fc56523a106ee82592b5110a3db402190430c1600fc7e78041204200a41a79053253e1f8c400881b0c7e41440dd860d0c1e415c82d843709660e0231fd2b500821256097902083774ad44428f6d008240840dd904520a618fc82492af253506ee82592b5110a3db402190430c16062401f8fcf005207541ca905303d6190435a86d10dba415c82a824d0c8e06ec96084948c7f4ad44428f6d0086410c02090212096182c01f8fcf00520d3c8298247253e1f8c400881b10ea18fc322905b09660e0421b9057254607541ca905310b71b3431c463f83aa0e5482986410c7e178c82a885b2549191695a8029209622147b6804320864a7c3f1880110ea00fc7e782470c16414c32285e30c66415442d90571f3f1d748a3485b886e191c35c86988c8b4ad44428f6d0052412c0219043253e1f8c40088750fba223442d803f1f9e091c3058189000e00241a781d5072a414c31c86450dda1bc482c85dd0b5a1b3436c8f9e8c8b1ad42e58645092a4a92442c1d520960e7c95590508f4b222c3d2486f910a21ba95dc2130bb20fec32f52b5a0964aec0ea9051073e4ad216cc18905b14aee95d904aa58b07ac96d52c18fc6200443a52bd82ce047295dd2ab256b3db40ea92b1872a018a955c1d5072a0e6c82492a1092204c480352a38bca1cd482c52a18b3e145a3fec8930ffa0be223ec12b1ed907560ea847d008a4a0c7b652918c22) (q (ReplayFast.packedGroup 6 0x4d7484f843321ca032c7e48489217200740599351219a4cac87d8603006201bc939907b049206dc3ee87e122c620641bf84a726a60fd41b1846909d643cc2ce850ea6a749847ca8797089640742ce9352a64f17848f791e907ea08343985273a4c23e5424490b9003a4d44866932b00de3d24024869d20c2178493987d7101a47bc1fa80bb242e05d422552738bc249847ca801d033d12262f383c7102110ce05992611f2a49cc8668433072a4cac1cf839b21e642e487292af203a49847ca81252082059c2ce851702fa060c244831702b910ce87d9273219a180c9308f9500624d7484f84332172179c993907b049206dc87287e1078e4964408805d002e3f22993c433217249cc86692611f2a00c4059935d1e92012434e90e50bce0f1c4088fc9213e49847ca9061003601743c9919b041e0662219d0fb24e6433430192611f2a00c4059935d213e3d1c7a5801d23fe017421784330f261e448b1919b0d6247b42d5837f20f64c9c83085e1267e4d2696591ef0a8e115c2018823107d4c9e0248f490d3949ce9b780b28d3b077499345ab8c0a49ca059cff924c23e54059801d003242e480e828fa55e4d32059c0b31f9249847ca935d213e032487d824b00564ddc3c9879123361ac48f6886d0d3a41ec3099349219a4dcc9af828f0b561ad482490610d364dac87e5349a65645aa34ec60510a51a6e2f28638851f4d7484f90fb049649847ca80c900564ddc3c887950ff20a3c9af86b10d123b149a4907a8b571a6c2d5869ca6e74dcc9afc3bb21c902ce9308f9526ba427c06490fb049600ac00b806b26ee1e443d280b3086e4dcc9af90e4a6ef49847ca805d026e04ac09890f32082407424092af219a0e6c85c5373a4c23e549b990faa6eb04ac8205373886e04ac866904126e3013c8ca536fa6a243929b6c5e123dd4d463089350a6af181400b80c526ad4dae2ef819ea6d3466482053678dce0f1c31e536587da19529b1c2ad05c14d8693081311f294d769ae90e4a6bf0eec866535d8dce49847ca813721e616741e88450a6b704c480e53598bce42e29abc24d00ba4d5690181b6a6874d0c8205353826643ca9a8c3bb059d4d3e9308f9509024d3609b90f2a6970494820534980a246529a3c04d264d4d16930812b1f294cae9308f95072a0e6c9955343824a4072930d26121c94c4e98587dca4c349843719343262649841eb8450a687167498953418b3a1452930d26120f6010c9a15261a1f24c4c872859b07a61cf487e926121724d0c0148045007e43347fc8399111e4d029a1d31321ca0f4c0315341a1f61b4c228533f8042083c8f4533d807246ea99dc59b08a14ce64198840a66717cc0d65331863644da98fd19b10c218aa237c0270bc211ba989d0f3263e4c4c86693310e8243e4830804126721784999446fa61e11ba99cc74121f24ce4830446f88de4b2a99cc04100c2018c0f183cf20f642e4013819f266f4c043e75335a26241ea999d0b9079e018a998d0f3262a4c7c0f487fea65f05540be532d882e4392995d0e52172179c408485b8c1a216a994c5e123d2456c96553278c2617a4992d2dd03a606b43df81aaa64704043bc53219572041c518531fa1e604bc820531d8086018298dc5f503554a9e02292a6a6331cec87e41b9837243e298bc3c100c54c563a090f8a627011403183c3260a43e2988c03f00c14c3e407825f033d4c362cd8452a617466c0cf53098b421142983c41708a54c163a090f2885b009c0cf4427884e14b421653038eba4672980c6b122614bfe33b86eaa5fb09cc8c0c61922fd40961399180a047408c2559024891b0ce4170438f891a0e3a0c0c34b03014a9601d92a4a5f708a4326904ea5f3161c3c0884ca4ff00dc8b5824b24fd4bde15682c4a5eb18740e952f3856a484a978c2070b954bbe24c8376a09f01c4105501fa09e407a438c6b110e14bb6080877ca5d716040c152e9a28e47c2973c60d0bc61b1c31d52cf86760c3295dc34b054d4ad62c0817ca5670d2c15452a3808248fa950c61722dd4a7e3248848a53703cc0725287a37649ac1bf4f6d80d63db2931d26301654a0e2f38372a327091c8c952819032041c1c0505f808a018a812c4b320bd408e81184a9204949f6039809ca4eb0abc07252718c1e2a0a932c5a323dd498e3d38000a09f12ac256904e803f036400f806b0ef9496e24c8858a4af01141c652558e5e1ca419c92478afa05c2919c3ef00f54836760853ca2770cdc89d52018f061f828fac0352505475e2ff81b6a3a7174c31551d18c2e0e428e6d26b2261472e2f18638a3931bc423851bf8bda0dca8dec33705bd46be3668640a33f451c8f1519da29211c28c9c0b324aa06da8c2c7e3036d460630c81d2a20f187c1c840e3a256038a7b6c03524ad06860c381a091270c44883446b8bfe11aa447c6031ed9223601e92809117011c8ce4889808e46ba3c2c0470f0921f60c8918490230d54408485d80564a0a42ac6b92575214e0178ec48b5300e42d4484986aa4992423c03d24f921161a7925a908703749194803830e47223bfc56b0efd054609e815082cb04fc0b2419b830e066a0ccc1870331067e0c3819e82a704f40a9414d827a05320a7c13d029d0d861a6836086c70d341b14163827e058a0b0c13f02c106ce0c481b286ff0d3c1bf41b7831206da0dac1890369) (ReplayFast.packedGroup 6 0x496c87e85d103a241ec2ff92611f2a3fe4015802509220dd42d785b10bea418498587dd036e214c122909f21ca1b5c356530ba4c23e5400b930aa62b4c549ac90f2a62b4d7498a52ad8b764ab29aed34d255e43cc9308f9526ba43341cf81d120f63fe47a393010f214d769a683b5255e43cc9308f95232a013c0969040a69b49849ad8f94a683122485c52c183a241ec7fc802523ea4b02983c2a7054a079c10691e920c14a16879926102663e5282cd28520b14b8e1e2930684e31b3c87241d1a4c23e549ba92611f2a074484f92e320c2006c13890f91ff200ac06493770f26466c9b590fd026e04c4879901d255e124c85c92950bc24cfc7e4442d8bc210b2971c27121f23d240ee934722514b7e0ee81ac90eb0c34408c6f5057111b62f982c3035909c69308f9503a2427c96f8ff90192009430c802b1e924b8c866805103aa204485c801d00ba1e4c8b1919b268245bc8c783b921e621d4236901d21fa4d3406d80df01ba13743b086af04e209ac3a5830ca69b174c9308f95003a4b2c23487d9085a41829a0d2611022009430c92e3219a0144311916f231e0f8c982c4cb22512046012861925c643340288810a5c749847ca927321e64b8c85c93050036005c8308fc9265a4d72982d2611f2a0e842fe8ff90056074484f80c900ba1e448f6837f094e43941e29340a5c749cc87985fd24c23e541d081d1213e3fe4064802b003a174c02e87930f22458c8f690e525960dfc23484a70b37166c28852dfa4c23e547fc81d1213e032401586b525be4b8c9a690cd260a49847ca802b0d3e41842fa936f26b20dd29b7d2611f2a12449ad535da00e4d661e290e4a69b009430c805125c620463a08810a687175499f53198bea0dda971c6b524c23e5485c83a7003a017492c886323a617f486680250c3201443a090f324c23e548b784cb26e9415e0399056a5bf0094960c6cd21f1471620c805c8d3f17f41d0801b0baa1a7a8d4c20b061943ee328820a83a30094131861903a243e40f086d121f647c2894d345208143ee01286d124dd08ae9308f95072a0e6c9ac863c83a3009430c8ff924c23e540e8822b072a0e8497190cc84570094131861924c23e547a48f471f92439436b9345208201348bf82d705a204c4945901d054a088c8d441d1804a098c30c8f4921f641840ec81d121ca1b5c8e286ad067616c432881ab035a08ac90450fba4c23e5484ec5d50036106225ec4930e9214f41b391e10827037c23340b38b8216c43884025a1f602cc87c80251f9212f420990612356427c894907b258242747fc52c1816643e487d84bd082641840128fc92356448c84f51ab8baa17e435d931f267d44a69308f9521f600bc25e80251f924d5c7fc9123a1ca4d148949040a13b02cc87c9345208212f40128fc921f649847ca8f470f2243948f6916b219a1d0430f904b21e53d1e00b802b2581104e9308f95004a3f2400b84bd22461e4c8b180b321f2104c85c85d323de0fd47a390e5213a43cc2cd86b5089d104e872909d21e6166c9a290411e920f148038413080e49dc28a4f47a13a43cc891925910c63d1c8725123a68a41049308f95235600bc018907b219a448c8725289a1e649ce93081371f29448e30f9122a3574d1482084bd24c23e540128fc9002e017406280cb21ca3fe484f912982ce46aa84ec0b326293d1e25e90fb016643e42fc862b23a617342e890b921fa0f1424783748d3f1a7c02e44bd9e8e12f48204f47816643e49308f9521ca0e8486683a9213912f61ca80b321f249847ca90e5074243341d490f3074e42e47a48125203a12442ce83710a1e101c2098367898612f429e4025816643e49308f95004a0e541d083a9074e439486690f32172105c1b383710b5e1244825934288334c2c3c94025a1ca02cc87c841920c217547a38025219a49847ca9345208244a41b390b924da4074099909da13a43ca936d29508d24c3c96551298b5e448e9308f9520964d3220cd2611f2a4d6c01290cd22463fe41ab818f009601bc00a80df1e9243948fc806f0f2e05bc20c9128a2473d1c891926d213d448e9308f95005643ec05990f90bf21aec12580c900ba1e5492c87f910c60a348e9862b041a42e42e89123058643f2936cf49045a055411184d505820aec9a2830d20820d0c0b4817a9e8f009486692611f2a006c00e9061217217d41b390e490234a24879436787622042012d2611f2a00c487d80b321f217e40128ff9111e45ac21b907b1026466c1b391ff0192427c7a390611e9717540cf4f47816643e411681d9035617cc39e90fc86cf0d9c87244338ba64d221b3c0b321f249847ca801b003a006483090b9203a17d420b881106ee0f1424c931921e5009603792611f2a009400e8019217240749968796804b01bc9308f95004a42e4872841706ce1e5c879813320390d9e1e2859d082e112a012c06f21f602cc87c85f90ba60094879843322c6218431583670d76439480e909f0b3a4b7a219c06f004a02cc87c85d323de0fd43cb901d06cf02cc87c85d324c23e5401890fb0bf23d1c7a5812520820d9c0b3862b0d76427c8d590e4804b02cc87c85d321f617e49308f95086600948f7926d203910ce018880523da13d41bf40b3a4c23e549ae909f016610cc06590e51f9201bc93983d121e604b48209353808e21ca939d2611f2a)))) (q (q (ReplayFast.packedGroup 6 0x172a879c56b21e543e62b790f8a03b40943608523203a21e294cc1a3055e0b1294bc45709d21c6423c882f0eb14a262b8832d21f14a1e0d182c4a50b184c31c52738d1e1d6a930c1a303d9494e15682c8a3e714cc21451c58bda0dd28a0c71301fe0b8a894c1c305b9448e29b8428a22b0f9c1fe50fda2161d6a41ac7c1106943e6346875aa1e71c643ac50e5847217bc0d650cd8346427c85cc7470475427e0d182c6a0f7116c26d506187ce10f2820c0490029409e3479025a2821d6a80ec82108053fe68c5843c9f9313b42c54f95865a1d647b7d10d02c93d9e34a875a9ecb1d6c415843c911b0c1c11d482d866209ea23fc47f0a791e3e3c7882c9077208c3de458f9076226a25ec61b0bad10b61f9853c883303fc38982e0868f06f413a428f81a208ae3d787c8807308ac01c803d00763d9201cc22b1ede00e47b3422b805a00bc018902683a3178499f41b98bd206aa012d12903a206e44468419004907469b0901d037210b42f085df2172496c87e4025804a06e444684bd045649847ca805d03a2427c14780cb0bc23f249a090e483a3448c0e8428f83a2011c0dc888d097a49847ca84c30b1e3f22012c02503a210b413890cd045649847ca839f21e64394367933a837341849308f9526b600940e8842d04e2433411581b903ba41ec305888d097a49847ca828f21720e6c94c8346851f08ac930828f1f29223601281d1085a09c4866822b037249847ca801b003a006400b9061217240747e4818f03ba0d54957806f265641ec879888d20823b1e0239114885b08ac21683cb25111b4630581b68b531c441569296885b00940e8842d213e099c0e892611f2a04ac9b4442d83a210b402385a8885b10b42d4d041045649847ca812d21e60f44872442da4c23e5425e83952172007421690610bc2130c3688fc889874cfc06587d0885b42e421690cd24c23e5400e822b03720e5425e81dd068e4aa483d44bd845649847ca802d006241049a790cc845749847ca822b006210b4866422b8b524334115901d004a185c0e8804b24c23e548b78ff904564a1480e422b845641840e885a9219a012c012861722de09c487c8f490e821cf487990fd07660ee426185070be60b0c3ec9253097a002c2e083f31d8e109a2fac0dd057116a69308f950b52007485c8019203a005c7e4822b20c217d487c873d26b93b1e98a81ae8b5349847ca90f9074217f41159061068e1e4435891ed0b520dfa444c04925f921ce02392bc8b53129c0e892611f2a16a49a29041026247cc80e45a983a2012499a434783a249847ca805d0b52427c0658fc9068e07440378873225116a60dc81d124c23e540ec907b025604c4820901d008e16a2115c1b903a249840cb822b009207ca115c42d219a222483d9337045522269308f950372074401292fd04e604ac8208ec711113d2e00d80cb0fa24d0a368c58f03a110b60e8804b004a185c8b792611f2a04dc09590f309964102115d0f924c23e5400d8f4a8373074401292611f2a088c83d802f085a418400d822b0da201743c886b1037200940e8902526be09c2368c02503a24094138822b24c23e5421690610036088c83d802f21ca4d441d890f921721b44122826723ae427c3ee80cb22c6466c9938fc88da300940e8822320f64094872935121f217fc368804b24c23e5405e806f1f92032c95d909ea04b49847ca842d20c2006c81291c50f9e067a8e2d0cd004a0744111930120f5427600d802f2389409621690610baa43e401285cd0daf1834366863a8da310b483085d5045649847ca801b004a0744111907b005e1ad436b862b213e218442f919b0d6247a414191d68457074401292611f2a0e5413890cd074208ac87c427180960b92115c0250c1a09c4115442d804a49847ca842d0da20e5417290cd074243e4872860d0bd21b3c31e46d1885a009436890cd0c2e45bc9829025203a11b487e80250da2433421682e526be4d6487c5025885a1b4486680250c2e45bc9308f95026643cc7fcc4cb26951b469308f9526b6009421681d1044641ec89485a981b6182c9308f95005e074495e84a7250d10b60e88347808e44a2111c0492049074693992611f2a3fe4015909d21720074111805d0f221ac43c9919b03a241ec0128347237606cc2d185ff048a091c87c909f0da24c1a1a3c34724e649847ca8ff90056427485c801d044601743c886b10f261e849a68025029605540bc8fc900d6023c1fa90e5089e1b5c960909e868f49cc9308f951ff200ac84e90b9003a088c02e87932336458c9a68347025641048ee842d08d2418496582c30bba43f21a3d27324c23e547fc802b213a42e400e822300ba1e44358879322c64d340e8907b01fa493c23490410b524b2a111d2891ff249847ca80c51f924d34064909f044605548729273213a42e400e8f490b3a05f40c28333068e0c3406e884301f203dc87e846905761774965930f20c149ce9308f95213a42e41d390f9074a43cc87280250d9e0e5499d509da69a49847ca8ff900564c2c7e4927321e64abc24890f926de418400d909d25c601741ca932d06e14b8e01292611f2a032484f90e50b3a1b5c971536fa69a49cc879849126163f249969318a6bb43f41618499035e0ddc98ac09901f94c2e9a6935d21f24c5492d90fd26164d6639d90f2a6174d7487c934d262a) (q (ReplayFast.packedGroup 6 0x67418293c704ee4eca05cc19d05fe0c2c11f8147060a05242db88e512ba256405c8277032200541aa93c927aa4f2c74186b912c64efc3718e7ea797050c9e553c992ba050c47393c1a7923a0205cc95d029205149e193b31e86092c05c8e98a7674f0c0a481450186051c0a4890b032200541aa93d292bb25749e08e8091cb16dc0ce82ff061608fc29d8147060a14bc0a4842b06aa00540c882770dae242c9e1895d11ca3a024aec20f04263b32485c90b0496091c771490b8a7614d429785391d1609248d046d78292051406145b7833a0bfc185823f0a76051c182852f0292051477b8e751df23af42db821508560d5400a819104ee3b549e1824d01863a320cec2ff061608fc29d81470a5e05240a286d71dee39d498f8ebd042a16dc2158355002a06442df890b1daa24dc9e6819d1dd61f3c305803d0d6206dc12280c312ba02bc74645b79d7a08540a3814912b20fec7768ee906aa00540c885b7279e0dca98fce751dee0bfc185823f0a76051c0a1852f0292063c8d3801508563ba41fd895b11ea020c46048e59ce639ac738824704224f0a414c14702924eca36bc82905fe0c2c11f86d7028e05244728211042639c40c780151cf6454c2e185bd06160c1413a931ea7af480c02e53b38356063c2da801491cb0bfc185823f0dae20a4472852f0a7610ac8a993b292b3051c0a4895912b600529eace7b07f63c0a9d9c30b028e0c140a4814504ea4f0c9e9801512ba242c9d98958a7a705144af895b121a4ece0578e8f07f639aa472c2ff061608fc36b853b028e050c297814906aa469c00a88e527664f3c21489591152021473d53cf878e0f240f88936a76705240a38355002a16dc29d852f06e610a40a4814706aa00542e285bf060a454c9d9931f8da61ab294ec6ad1c87454c13a482985fe0c2c11f86d70a76051c29781491d023b844148015031e16dc2df8ecd041e24dc98f8f0d279a3c6c94e83730852390c3ee919b26863cec3678638a53b063c74082ff061608fc29d852f253a256421483c7079207c294ec143253a23929e6d18f076e0ed40f8531f85fe0c2c11f818f1d9a3a04107814311ca14ec297835d0856256494ec0851151390e0a481450c1600f4721482985fe0c2c11f86d71dc23a043418149028a0d541ab8f0d1e36008c305803d10523b3410785e123d24a743e748299dc20d5c78d803d0c160d5478680230b6a05240a281ab10523cec0f48e6301960e6c02e8791253b1ac4721cec5253920a677083571e3600f430583551e1a008c721830b0276050c18283990ba64c7c4068819259647bc905837f0a8e0fe422b85690f0220a421e80a5048e09d4475808b129d4c7e01e860b029205143f091f5253b06dc94e8e988daf14ec0a3852f0292064430c801506aa0d5c2da85c308561b5c7408f0d1e36008c98f8ecd0356076c0ee8e631e76032c1d380310bfa174c02e925910c618ac35a87370d521d747a4531f8286083c9e646d78a5e14ec1aa842b06ae4f1c10885db12b64f3c73b8e79004e1b5c73f86bd0bfa0e6498f88028daf14bc29d8355085608444ad93cf1cf616d430c82ff0d9e1d4436b869b03c60f4472293d1826e39f29e7c5db0b6a0d5c1aa861905fe14bc01083fb1e063c049e78f0b0d9e1d4436b869b03c60e54729803109854f3e10886bd0da6258a9e3c5b506ae0d540a193c704264f364ad93cb91ce4f2604288aca78f051c0a18e771cf239c42ec81ab03b607747228e7f003a0e9c35e85fd0c5621848b192cb08d204c407c8e6ca77f3a0474193bf278b3a0c74085cf05fe0c2c11f8e75028e0c140a48e7304ee09249e182111ce2063c8d380151cee0d5c73c803d073211aa9e1c1470292253c4a68014a77f17e42e786b5028e05240c8801506aa0d5c73b8e79073218ac42f91ed277d4f061088e70a77f0d5c73c839922d6454c73553bd820e05829ddc08b02a54ee61ad835709b54ede2a1808b02a620ec9d145eb8bda17ac24d53b58c9e14f29d9c193032209d29d8c10f022a00529d7c5650e8a04f42a28780a75b137c271845b0a2d4eae22d850709394ea6161827ca74f081413d53a586aa0d6421153a38a864bf29d0c7050e16172a9ccc1fb015a4e629cfc5610aca38129cec5bb0b5e1c429cdc3e307b618448b7539985060cac34a911ca72f15149be53958a8a4df49c9d15f0b0d4e462b1938f8a8a4df48af8588a71b02ac0b2938b8f86162a9c4c58b01a2215e3d88856a70f057492d8426a70b0e0c1ec53838a6e14cc26e538182ca087e3e185868437087c175821aa6ff0a649ba537d8622020c0a9537b86660d043bb537988a2109a9bbd0ab1f0e0e6c85e52d98d964b629bac1bd04f14dce32583f2a6df415c29e427d8be606ba13cc27d060609e29b4c67308454d8622b879aa6bf06f4171535d8e260b7a9adc1bd26b30d9413b53518a8e1e029a7c71925c54d3644b8758a697118c07241cf8092073a9a2c32d0ae61d6a9a0c19700fa085a99bc5ef03551e3e12a878f08794cd606e80faa65b1bdc233532b850a409a993c6f90be94636052918ca62b09543f8c7cb0fe1148e20185230b054c3e2a084f70b054c2e2f985ef0ea14c1e27b8478a60b07ec142821ca5fb0f9c20152e388ae13a425c52c18ade409295ec52108f14aee32b87508f07072492045ad8f0616b2954c6710cd2) (ReplayFast.packedGroup 6 0x187c75088650f32454c016461f86ae201418581430a6a0c140a48145077249448c787630c3e09dc061890b0b3a34cc69d8d371a722f1459487450d1a0cb42a2863e9d433cdc8298f06805b005c7a3805d1d2a00b49f18e868bf7005c0a48147234e3c7478090530ba621848b192cb08d24fb475044498e8214340ce844927f6201421980cb002e02e426485fb27923ab430c8ed9005e454c02e8e910f221ac442e4ead910a3c8439987471e3d3a7600b8f4700ba3a4401782731db117ee3a084c9033a11240a48147234e188c78b93e905c9123e78393c91e0111269fd88050e8214340ce84330196005c0a48147234e13242fe803100ba1e448f693ef094e11240a3814526063c44422811d1d5911269fd88050e8214340ce84330196005c2fe803100ba1e448f693ef094e1e4c8b183790292051c8d384c90c46174c96591ef08d20fd42cd83df089110ce0a48147234e201405c86571cfa39dc00e848f1d064f242fd84331cf217f401891fd27dd123e40286bb0bf6501a219c01d279217ec2198e78833b143440293fb0e8202e432b830b05fe08e424786bb033a39f47388e8300364f2473c85fd006217ec02e879123da4fbc21986459cee17462f68ed2886700c42fe8e41027647fc02e85690f26454c8b18e6b086210ca0cec805091e1aec28684c927f61d0405c801701960674a0485fd00623d2c02e8ecf0f2247b49f784a70e8e4c0c76887331d390676402819d2095123e28684c9100a4fec3a086230172191400b80cb091e50242e8904ba8063b222e8c3b918f645dc0f8448f8bfa00c434f805d1d924964431862b23a617342e88ebf1da20f1420a848f06dd19164028e7d033a4ffc2fdd15327f906769e4819c8a1b39ec40293fb220e1d0431181470292005c2fd91a70c8a0f747928f131e0617f401885d30b3e01743c9879122c647b496593ef08d2129c2864645a80a17ee40293fb220e1d042fd940903764d0c8d594030fae4964a008f2c8bf700c47a581ba899320149fd874101721ad48259107099217ec32294090d3e06eaa04c6230a7614d42978539241a3d2c8d5802f00563c7476c8e9103ee088a322d107028e05248d38f03002e3c4c2fe80310c8917ee3a0904b0bf63c92a01cf4b235600bc0158f371dba21a474a45fb817220143a093fb2096132488386b50bf650149f1812b1d4d500600b8f4700ba00bc01693e31d5221a474345fb841e4d0c7a587d3005600b43fc828d048a4f8c36b8e868993441c35a8e7d2802501c73885d50036500c92c8863281218ac73b85f90bf60ecc7418e9d09924742a04d0530d923a0aa01c05d005a500aa03d401280b0d5c8d2c14702924692a01d3e31cdd50060a381491cf24ffc2fe8031234e39dc00e86458c8a474a883c0cb1cf5412e35a93fb0e82201405c86cb20964f0488353ff9ce239e434fc0310d3d441e0a381491cfa3cdc78b8017019617e48d580311d9201748d392591e0e218c8e9504b81721b2c40293fb0e82051c0a48357209639f479b91ab234a3b22825c0b90d9606768a983b9100a0c2c182830904f64ff4537890b0c3e45fc883904b03394ff606480cb1cd54fee3a093f99cba4fde9e08e5888d700f4235527f80d6031c21b927ea7eb1b249f9c61511094fa605c85ef031e1924184853927d20f7c30b85cb110a3d3e3a386fc9da7105496c4e9d9d0a3b4c7a591ab005e00ac7a78ee710d23a729f8d3f10c32185477353f19e9e187477153ef80620dfa9f6c147028603e27a8c8851cd13d363a38f4d110a3d429f0c649240920164028ef50e824f829f5c5a102f94fa61aa835707bd4f9e7748eed27cb17b447953e3828e0514265811ca7c33bb49e08ef0926f17b41e288f3882a0dca402ceed1cea05240a38805002a0d5477483571dd6107c05c85e306160bfc36d93db1de20e5c49b823927c2051c0a1814907aa23cc4ab8083117924de778893707aa4f8249bc63d03d24f82470c6d90d01201673a818f1d7a008417f830b0472171420f80b90bc6238496186370d020fd47768395031e3af41e383bb1dd23bac2f08937100a47ba9ecc6db0c714b0e2f193d8926f06449808ed491c339d40c782ff061608e40a1893711c2020c452441f828e052420f4efb80620e943c9879122c647b496192931df61bc477e53e1826e393a9efd3c11dd94f7677693db8bc61b6c1e88638a7b31b6431c53d5a2623b52443c88723dd4f4e9e08f34a79f454c74c53cd9e6a4f2e9e08f2aa7930ee417253c782623a929e2c1331e69024603580c701214f060a18145277f16740be53b39e260e7c79248698292051413980c288931684224480d90d220348f75381817609ea3fbd19b0fed4c7e8a9827a9d4304c475049598ace4e02322c64500b9239612580c7051916de1248c2c833b132417040b985fe0c2c11f853b028e0c142978149033a02e40c78197234e20a498f801508560d5c2db88e504264f1c7418e771cf239cc9e282770d72092473f897b03d218dc722839b12d923961ab852f0a7610ac1858143060a3a047a18f0d1e36239413b8ee1049225bc04588ea91cb180c01181db03ba398c79d80cb073600c402e86bb0c8a474a2dbc2ff061608fc05c8149028e063c00a852f0a76469c215814312b2239c9e082ff061608fc297853b0292051c05c91a70856063c00a931f032e))) (q (ReplayFast.packedGroup 6 0x39641b18f13006231344028e7b028e05240c8802d037600541aa8f0307362192016c19d005a3ca430980b90bc60774966450d81721924016819d1e521b1c30686ad06160c1472180b9100a00b40ce8f291cb2441c18582ff0b6e08e40ee88a70a1916de95c85b723d531360a381490f42469c2fd48298bc61b1c8f146d78c2618ea2dbc3550a190d8e016819d06c63ca2247c143028a05fa1b1c363232a0efc0ce81371e490d8e8ca83bf0172397439f87471ccd075602e92030b550676016880506c6123c73f8f3d1cc2005c06585b70dae3b7c01785ab0fc2496402e8395033a3a5c20f81d48daf0d5c286c147029214320eac1d51e8d16de016848f06c60c2c1828f19263e00b42478e6106c63cf473f8805029205142db81910fee3c2c1cd86d68fef051c0a4835500291b5e93f80c31d2d16de1b1802d091e3cf43018e610062201473f80cb002e0c2c0a382ff02923b7c12481b70fc2496402e839b1e16469c11c8ecb03e2083c2db448f86c6201405c830b05fe0c142f186db091e08e43fb8e451cca107ca028e570c76077413b882924fe1b5c72347f78fee0f4475047f79d5a20148a993fd06160d8c182827b0292051c17f848f0472469c2fd80b90db614ec29a852f0a723b442fb86130c22183c4858ed31d921d8c3fb8c4f189a311434691a09da320148a9830b06c60c1413d8149028e0bfc2478239031e3b240e98ed100293b4e7398ee31db249fc7454ed1921624ea764c36322a620149fe830b060a09ec0a4814705fe123c11c818f03ba005448588b09d5b0e54750c0b90db63a762f18d33883e18e22fdc017003a39da247c0b9100a05240a285fb091e34cc05d93fc9a670d8c1858305263e0d8c05c85fb091e34cc74e86db0bc6201436b9285121629bc8ca933b0fad3a7605c85fb0a7645a469b4d3994da29741428ab09a6f050c0a2817c9a6702e436d8149028e178c34088e58b86171400a48ab8bc61a042dc863890d339c47678ec10196180c8ff48658bc2130a3fbc02b10a61f8492c91970fae01722fdc6db0bc6105434085b90245123e4028363017239147298e650db6178c1858305091e17ec13b85e30db617ec7268249031e1b6c0a38149002a4f0c4bd8289116117ee30985fa891f399424787471cce4f6c39f8e5c891f392c2fb86130c22393472b8249007a0744224c7f3036d0d8e40280b90c921b2c24785d10892178c96c83f510ca1fdc1b18e451c96394c10781d100421f4c3d1809110d2391a1b1c0b90c921b2c2f188650fee18343d0836310530e5431c47d78fae0e7c1cd8f068faf3c041d28f168f43006c00b8e7086c705240a280b90bc64b6432486cb10ca02ec3fb83f50ba220143eb803106c63afc73b80cb041e017474787930f4202421b1c7d7006202e432486cb0bc64b6443287f707ea20140a4814510520f4405d93fd00ba1e4c3c8916323da47bc1b185a30bc24fbc2748ec8905302e436585e323c51fde0ee88288faf02e42f192d907ea192436591970c1a17444028f011cf21f5c40791ef0bc23b0447288288faf032c3cc8e9d1e8e1b5c74844498172123c2e8802d100a39fc7308f0b002e032c2248ecb03a217843eb92590fee130c7a3802f1d2e21a476f47f7872a0e6c1728f188893398436585ef08921fdc2fb86170c3241ac76f805d0f22454c45547f78c921b2c3fb8d33005621a474b4d338bde4b641fa85d11e1601743c9916323de17743a38f3e91571ac44298e96891f02e4016880506160bfc11c848f115639fc10686cb0bde112469980cb002e4fcc7998149028e063c7a085a708663c622d3c03123fa169a699c41f27923c6401880cb002e01745e28795048a1fe41454bc58d964b52594c60d0d5123960ee87f69157183405c86cb05fe0c2c11c85ef0c760774365864910cb18343fbc30b060a4a72247c02d01721b2c17f830b047217bc2248e61232e18342f786cb091e39342fdc1dd0c75123e72b848f1cba47049fa8e68891f18349ed44498292051c8d3839505ca11248f18e6088930e54224839b23c63c62224c39523c63c2a016c0b90616051c17f8149005a11242fd848f234e08e42e8448f872a0b943fb83a9074e0e8424747f79cae0e6472945fb9cb20bfc1858149028e00b430f91a7047211241ca8805028a0ea41d091071e4a39ec92e81bb1e26061c107934304e247443e78e93099622ac513806b00564c8c7584449805a051c0a484490bf6469c30fce59074e3c0a2fdc449005a201472c814702920e9c8838f031cf63cb40dd83550d76083c9a187d30ff20a341248edb0a1b064400a4449805a0e5440280b9089214341d483a7074217ec9f28e768bf7166c2fd93e51e1d17ee0ce86bb0c3e24dc76485fb1d29187e35d8ebf1d1e17ee10793430fee23922cdcf01126e3c5a286c449005a0e5440280b91c8a399472586bb041e4d0c3e987f911ca391c0ce8e57073a0e6472e89371ca5112601681470292469c2248e530732501472b44498292051c8d3818f074e0e84780843386ae00520cec30b060a05240a280c323060b3a016c805028e05243a093fb0a1a06748d38433002e032c224802d0bf617f4018805d0f261e4492c916323da218c9f78ea1094e454c2648f0f0ba64b2c234859a8993414c8b58e8e805b11249fd88050e8214340ce8433019605240a391a70992) (q (ReplayFast.packedGroup 6 0x22f263ccf2b09123c340f38ecd26da456c75940b99d923cac7568e63232e3c6c01881451d0202e40f08ee10c16454c74c8c79018a447c7244ec99e560a8c8cb8f1b22a63a6421b91af1e853b161cd920a9d6717840a1814923d2337e106809a98f331e47568e6298f30e7c1cd8f351e1a1b9e95793c685473cac18582ff02860c248cb8f1b1d5a398c1518c790dce07840f38ee11d9a182c00d8ec51d0209047598cdf073e3cd495782c519662cf40418a8699bf2d9c8ff808319bd3ace795853b0a5e3aca762c01b1e561b9c244844d1e1a0fd41cd905926d931e67958ead1cc6465c78d802d1dee1224786839b22a62adc0648e9885473cac7568e63232e3c6c1518c7900590a8e79586e71d5a398c8cb8f1b22a611341518c7989123c341cd8c7885471b9c29d830b028e0bfc182852f029210ac8d385e726ce0904306861304fe0a8a756cead00c93ace215844c9d5b0c2c17f8143029207a40f5802d0476026a750c1470292064402880148fa3178401387d123d1112622491e89cef099c05f4e698476399e0a18149013539860968eb69c934d547a34e478d6206ca722c57302c933b67768f2d0b563b6a670cef507423baa279c4f3020e3aca609c143028a05ea5e2c145144a0c2c182827b149623ce52080af1d251f7e9ff8e7e824704ac75b4091805a02447238049008e391472781231cc6084c17f830b047e0c2418282dd11c6296a091c123005a0244723804b1cae0124726860b008e3924727802906160c142f188f30d6a2f14732827704921f7c72c860f0c724f6c1ca8e5d0b5649ac9524bc58246183447986b50bc600b40488e47008e39240248e4d0096395c31c8395108e3d42479c123005a0244723804b1cae01240238e490a6a0c14184853905ba2f1436388f31cba136c2558dcc978b3934727830b060a399413b82490db2347a479c12310520b661e88e58824700b40488e4711c63914091824505b1048e72380491c9e39840fa81228fbf392472b8535060a0c2429c8e6905ce138c2598d1a8247012472680290096395c30581b70fbe1fe44798e6302460a2a16cc145017d0246727802d0122395c0288e4d048e0c14052830b04ea391447182ff05b208fc731821314ad0b6616c8bc50db639625e2c0911cae0b645e283bb1cb12f1616c85e30122395c308863885b300b40488e571c9e01447268247060a029418582751c8a238c0148e610bfe47d43ef87f911e6398c16c86b50d76399430b92d491e7084c35e828c90132e4c0578c34824708346094091a7f2396401681231c9a013472484ab09ca14d429c837909b63914727830b05fe0514048824504963994404823f1cc6084c5db80af19d9202630c8bc4812300b40918e4d009a392427285350a720de426d88f303920244404463d8bc618f2404c4ab1c8a393c18582ff047e398c1098cc681230c2c052830504f600b40df804d1c8a393c01488090122304e10793371c9502462e88e53072e392425584e50a6a14e41bc84db19c2024495c83de90130c2c052830504f61b2c324802d039a06fc003800905fe0c2429c82390bde48140d693a1110a1bf2048c3f5082a394c011839701221e7c3d191ed101249941bf48f3805a013472484ab09ca14d429c837909b6238c53b4123814a00b40d88305061609d4727860b1c8a01ac47180291d8a464c3f0843710323964732812306fe4a4c2538e6911e6398439d91c91ccd23ce36792c882470e741cb8e611ca61b3c306812291c7238c4798c13018e03247224c1391e6238c0168c131c8a39ac88380471c8739bc0a18145025a4efc73e4c1391e6238c0a1814501964fac72c4945848a02fa479c8e3005a0104022803f128a304c9e088f31cf2031c7484c139d26031c73d49459cde031c74348f391c600b401f88f3008214d429c804509b6050c0a2817d02f60c14185804304ea0c2425582dd0eea1db4357890b1a3523ce73e80c71d29238e01680290616050c29a83050a72051473a88e31d1a03147278eed0082010c02293c11d563b5413a8eeb1de2136c0c4860b095623cc4a1cbcd015a304a479c34f00d602ac05483811662204c08080810ef9238e01f80471c9e3aac9ef812d1de1201688f8a6e805b00b40a1814527d5030e40280c307320e8c78b48059e023c2c1ce8f068187030c78c47f7886e25ca0e9c5ed079223ca061c3971e6500b601680b90186074c3fb8f2903c64b9a3fbc0c303221fdc78181470292188c402801506ae3c4c1cc8357028e050c0a288e3121225041ec8e431286141c08e8945020e3ac2721c46901da4fb47514805805a030c0c887f71e06174c73d80b903a6192429d852f084a2014185814705fe05240ed823903764cfc8cd8861002a0d5c2da8f130d020e642fe86b523a510ce8ad91ee83a7030c0c88147029210cc0e98f291e5a030c0c887f71e0639ec4028149028a3c4c1cc927f01763a4a626ce7f041e3b2a0e9c02d01860c2c1828149028a078c309938103a5219673d820f037506760ce8e768b6f14ec29a852f0a7239e4107920c8a1b192496943638d921ab20cec20f1d7d030e73d88050186031c8a98e928187454c76d88050616051c182814904ea3a4c12388b1115e0052016c80506160c140a48145033a0d8c72c8f13220e1434796802d04ee3b6c06182491d2610dc539402d833a) (ReplayFast.packedGroup 6 0x71c47180290f4202e40ce859b00ba1e448f685df0fbe22f434f87d11e961aec74147df80aa02e432486ad0d6a1b2c34f847c8bbf00b402a81f1038e013447180290f4202e40ce859b00ba1e448f687932336001c77a8ecb1cfe3a5c75a81d1098649fc4228f0b0bbe3cf47a0929f1e7d166e2cd83a10ba321a4794459b9e320e9c1d4859b1e250d8e3d09207033a238c05c814506c617443e887df10d216dc7488809185921a61d0839f07363ccc49b8f0a8fbf238c0ce87a10ba21f4429d8535240e00b4014852f0a7201743c891ed10d229043ef88bd24191f7e471802d00521e8402e879323361f443ef8691050a200c79e47dfa40e00b401488e3028a1f7c7a5820f10123a5a45ece8922d63b3a434c7a1186a3114434820f050a1f7a3e8cce11dd63a3477a8ef90bf210dc8ff45d1833a0d8c3d09207005a00a447180b90c921b2c2e887d119c23bd4774805d0ba61e4c8b191ef0d5a0fd42d792d88fa30d8c05c86cb11c6290490388e30f450d8e4718145149623cc512419d91c600b402a80b906160c14028804b04ea0d8c90381f1033a3bb45e28a410d921e8e51f828514a5067602a802d00a20d8c0f8830500960c2c13a802901721f441d8819d1dbe3aec76a8e730f463b5a1d8c3b127c906760168029033a3be479e8ecf1d063c3c3d1c3a71e9506763d09207005a00a447188710fc2496402e87a3049a30b445e819d074e313245ecef5074e3ba2438c6050b5606dc1268e8c86c700b4028805503ea0d8a3f9cedf1dc6414c76b47d18c92185c36586ac8f473a5c1d38e8e8f3321c43c84363805a012c47187991dea1e8c1b18bc48f4739d4016804b1d1a014476a802901721e8c9ab83631df11e8e1ca83a7082a3ba23ccc02d060a012c185805104ea238c1b1890b1481105620a900686c70c14016804b0616014413a80b90c92185c1b1473b9db6091c74946e79da63b52224c5ef046e06aa117c41b242908b60a3814911c9060630a86ac824708bc99b40b981723cac0918e6307aa3cec1e987411e69048e0a1814502463cd40be859d1e55048e73080b900aa08b409184e507be3c6c0188f0d03023b342f08027072a112484e85a70fa23b847a4820d009a410c0f08e67005911262248e99008e454a224c0c51d02048c78681811d9a178401380b9072a49b4224422d81723cac1dc822c830302e479581811e760f541e8822d1cc51b3e04e88e283033cac05c86cf1cc60f4c79a818101723cac3678e6307a63cd437381351d491b9e0a38143058603da367c18f01723cac0a381490d9e3c6c1ab83b9002a3cd40278e608d9f02e402a862302460de49e583de8913091436744358062007402e91ff0f261e4421a843122c647b49a493ee889304cc75241239e5602e41e38f3b078a3cd409181818e763d12091c1231d4a051c0a1849901f1048e79580b90792398c1e293c4817306040918f0d0172112475b8041009e398c78d83a1073e3cec3738f3488933cac9e0812f1e69060605c818100923a642248e6302463c3479587991d02031452381c3152906062248e6302463c3405c8f2b09123a6402580470f323adc7408017025a1fcc0c08f348d9f1ac40db44899dc2112473181231e1a02e40148f2b028a1e6474080c51e8e1e4488f8e468893051405c80291e5614d429c8488824702e43d180431cc600742248ef700923a6406480511e36048c0148f2b06160bfc0a1814900ba1e4c3c89163233647b48b58f43117a168c2fe91ef1e760fd436790491d9a08ec8f480a112b922f605c87a300a23c6c0248e990246112477b80431cc6032400e802900ba1e448f6916b1e864964431804d1d6e3cac9528f350b3a114479586b50d9e474c79d47a38892048c05c87a31cc6007445e87f39e563bdc7708e631e361fcc9e948bd88923bdc77087a31cc6048c05c830b060a012c74c8275048e032453747f38052182c0968eb7008e3a6406493d710a51e8e77084491dee048c05c8f2b061614d41828539007e011402093c11d3209d478d8eb71e6a136c12384ab1a6911260a28123017200a479585350a7211247318489807e010c022804127823a647708f1b1d6e3cd426d860b09564a9455c8c05103602a48c24449830208b609b8f3483033cac0a281430b3a0602091c0b9045a398c1cd8f1b009e048a116c0b9008a3c6c1cb93cc8173454c2248f0d045a3a0405c8f3b0616051c17f81491d3212241cc8f1b06ae0b9400a91a504821e8a244c22d1d02051c0a488bd018a12223d1ce9903223b841858143060a3d0c13f824d115e23a4041894c889312249e78149028e0d5400a81911dc208b474080b91e760c2c18280a5018a22f41d08f1b05ca3d0c13f824d115d023e04787a30f2908b605c8f3b1e5608b478d82e51e8617e41ab87991e1a174c0a381430292107c04d8ea1002a0b3c1068ee1031e3a647668035049a009c22442a38fe647a2116c0b91e763cac3cc8f0d0ba6050c0a482a318f248541fa809b041a08b47668887804e221a63ccf2b07323c343ccc41724290a8e05c8f3b1e56485420b8f0d07323cac90a84171e1a0fd477b80b91e760a8c244c0631cc50a8e2e9801d23de0074018880f0f32017406493ce81733cac0a381490546465c7568f1b1cc63b2405c84891e1a0e6c00e91531d3210dc7a186cf089a0fd463c8ef70192))))) (q (q (q (ReplayFast.packedGroup 6 0xb405c810903ae0a3402380490c1a1924363803111c601743c891ed0d621ab435482450da23aa4422875d1dcd0a3630686490d8e0c2c18291e525ce18343638649051a00b20ebc1d70062238c02e87910d6200b40ea8109098611bc02684c90c061052264c03100ba1e448f691ff06fe132475c84ab1e5a0f4479b44c9886e3a4c74383d109563a52261c03111c601743c891ed0d6200b4024804709020dfc26185ab1db63aa41e884ab1db9130e01888e300ba1e44016804909851206301860b1dc5075e01888e300ba1e44358802d03aa042405c882903ae12040248cec89871ac48988ee28903238c016814508de132474941d781720424414803111c601743c886b103aa178c36d81d7250a11be1bc86e712161b420ebc02d06160c140a280490901075677680b903aa3bac0eb81090bc61b6c1d88ee908de0f441178ef1003a3bac01885350a7200b4471805d0b4e1e4477d8efd0d62183c898863b1daa070c02684db0e5d11be05c810907623ba400e86db03aa3bac0eb803106160c140a2846f07ea106c471805d0f261e448b191ed10524db477c8ebd22d64124746848184ee02fa237c0b903aa3bac0eb810907623ba436d85e3028605242378ef10d9e00742d3914b1df911be36d930c87630f1c9f241d7872a0e6c9f341d5817207540eb8ef1074a3bb41d88ee883af042430893dd017107560ea804b1d1a0d5c7508ed5005e042405c81d71de20efc4148ef926ae130c73a41d783aa013c24041d586ae3a8408486110172051c0a4802d002a0754970861f03ae3bc42378481825a3aaa237cef11dd2063c75e85e1005a11bc9368e9e83af0c1418481d709020efc17389988c3f178c1ca93d91dd910d6324860d0b96221421a45fd8d6233b22efcf0307363c4a2e8c0ed141d06061dd86388213015405c810903020e5428985d10b36187a0c0c1810ba3042405c822f1e51168e21092148b3708bc05c44898192017223ec0c91d25097e0a291f8830304240c0801d091202e20c0c0550172050c0a4809d045e026c0c0820d046e203c12f847c83030fd40c04363846e026a0c0c363030107560a1814903a9097e12f8802898708bc7764489830248520eac01d00363ba475e8421033b08dc0504181883610847814109817200b44718029033a042402480470302166c0ea84891daa39cc76c8ea9002e17f402e8edb0f2249648f68863254a1fcc49b8edc891300b40848049030202e40ce859b03aa011c2448017098512262ff802d008e00a447180b900ba1e4492c86b110c6475c24482491dd63aac8ff812d1dda1a44778893723a63ba2244c02d008e10560958eb883ab00b401488e31dea39fc76f8f3d002e07520c0c19d0172166c08484150172192401680470092067401488e30302122473c8ed91d5e005c3cc805c8913238c0168029033a042402480470172192420a85a30302390c0a2801700ba1e4435891ed09123aa44a291d689132114898868301724fc44428ee683033c6473f8edf1d6a005c305884700ba3d043c884890301168e0168109008e04ea20ac6c9017104ee0958eb082130674084813b082a3c6221ac3090a723d3a20ace911dd639e405c84151e8e1e4435891f51db217bc016800700120c2429c84350c9218649028f130d961742264d11f148e06fc5374415882a3c4a21ace791d2202e478e8f13086a10561ca83a7082a3c0221ac0b91e8e496443190531e0224dc3a08f16827702e4084819d005a00a4471813b074217f421a804d0986005c02e91ff0f2249648f688630bbe3a3474392a51d2a168c7498e9b126e13222d1c04d1d0e1a0c2d145df805a013405c85ef000e00241848539086e168c7588eb90c92186436592050ba31ab435481bf035a4e843ae86fc8b4717f401481b10172001c42292a527e2168c32285df1e6e174479c464583624fc405c8f031e5a3cc432488490e7a3cba2efc1b127e202e449b8f0f1e22174636588848b4706c42fe91d30d6a4fc405c873d1e99130e0958e6e886b17f41d0802d005202e4185830504ea10d42fd80171cea39ac739885d111e1f847418e7b10321924365893706fe060473e84a91d0910d601683a10052238c02e87910d6210d48988e8a886b0e84016802911c601743c891ed0d620c14185827522d64f541d080b923ea3b4c76d86490d961ab49f887330e8e3b921b1c5d323dd04ee016802911c602e477a8e7f1d2e005c2e8805d0f221ac409d8eb5009a3b7c3058852827702e477a8e971cfe00b42e8927f1e7a238c014801700ba1e448f68109033a015407f884500a63d0430c813b048a19243ae86c90d5504ee05c85d124fe3cf430c8649005217bc09d820d1e5206ac365828d837e1ab209dc0b9002e01743c8879523da1fe4422828d1e821ad44424109833a00b401488e301720c2c1828145240e1e842cd805d0f261e448cd91ed0bbe0d3c1b1824504ea072413d804d037e04ec77a8ecb1cfe3a5c75a81870986083c035877d0b462e4c084837e82770d3c471802d00521e8402e87910f4a47b490385fd06fe04ec7448e711d4e01ac0588109127a1de209dc8e3005a00a402e879123da17f41bf834f0f4a1e4c0c3813b1d1a39d4755806b0efa0424058413b8baa17f405c813b1e96390473584350c8a39ea2efcf191dd616dc4018ec086c700b41b1805503e2) (ReplayFast.packedGroup 6 0x200e0aa82c4891b0ab424647f3834607da3f0c31b052a06a43efc1ff04751f4635086a30b951e8e2ad93868f430cac995463f8e8a18fa3cec56327191e6618893b68f271504983474183ba4d1a39dc32b24e5121614a8484883f158420f403180623b12373c56f27311b6e2b693bc8da315cc7ca46cf8636427a0a0c027265101b60a0806c8d9705043ce46c7862216da2d1c5730b451a7e01e86d08d3317a496f469786ae4942323c4370d72180c12586470d31191639b90f683a717bc0e94181857e060230fc5f125dd06e60f481b88bfb0f3c94145fba51246dc87f45df8a8616222dbc54b2775169e80385130471168e19687588b3706f4920453b8a924df2117c54b045d13ce81e812d21a51326842812d2055130e01f8278890b0704351914c890315842a2858688fb15b40838162886b161c8db8758883f139c8924347866e0d1a20ec30705f60ec60d1823a86fb09dc13d806f20810d8e18d888d058d0c165ac80851bad0b66024922484bf12148e2422f810a054a116c4af0f0107561a0924683a708dc0d741d1881a107429e419d8c8e1a5a0c0c0dd102104ee02091ac82471924061c6170d51028605c8123003d02461b483e280bb0df40db401f80ba007c04880b9045e017472c801f803e00b405c84c301420e5490a84210292050c04d820d07ea08bc78181090375007e0508395003e02e429a8539008a010c02f803f0082136c06188e3033a48542618421027606ea061c305061609d40a28a41144a293c08381d11d55028600f80b9061614d41828539014200b44718045008600fc020827509b606040ea81d31dd63aac77880c309562ae20e9c01f014200b4471830500860c2c01f827503aa060402285350a72010426d80b9028a030c99081d19d52091c74340c38186074c0e841d5808a14d429c804109b605145378a7709e628a20c0c0a1005a011429a8539003e010426d830500860c2c01f827511c602e44148181121607540f48a4083030c14021830b007e09d40228eeb1daa12040c041d5805a011401f830500860c2c13a88e3121610d45378a7714e60dec2db40a1803e02e40a18149045e026c2618513041a028420f8029008a010c0dd813b01861834116413b8292050c04d820d242a0fd40848f02814302e428980a100c504262f088868143485405c81490286026c337820d021208bc0148043007e097c116401f8142007c0229316814301749fb401fa782007c02e8e58803f04ec03193c11e264f0401f8e93027602849e08eed060a010c185803f04ea010401480b9028605240a2801f100a238c289809b013a130c781820d07ea0b6200fc34f01720e647818edb1d6217b48fb8513031247d42488e7b0fba007c75140a1a7820284794413b814204ec0ea83cd07a63ca405c830b060a0ec4261802d008600fc13a80b9028605241b1802d11c6017c01f81d114810ec61858305076200b44718eed240e010c02f803f0f4609d452043b1872a050c0a4809d07ea026c1068f0305b3174c44381ba851b00f444741d58142017405c809103aa168c1ee41d580ba166c048413b80ba04ec1e981d5017200b4471805f007e1b245e241d5821202e20e8c73b1dd904ee05c81090121028602e80a107ae0b62050c0b90bc604ec94280b9105204ec05c85e300ba0c2c182827703a2075401480a1007e242c14683b1086b238c18582ff14ae29040f48238876319040f493c110c90a360a1814919be02e40ea8029045e144c116c0b90286052404d823703763c0c0eb85fd0f9d028602e80b9028605240488e651c9a144c2d58e531cb21f7420d919b0142083411b8e4b03af009c2f091e883ab02e409d8e9c83a30c2c18282771c9e3bac76a84811a660606775803d1df2051401f80411d1a21c47558437049a1f849408bc882771b6405c41098286052404d86770139017605c81090db202e402e81090276184c1ca91ca827702e4084805d072a20a405c805d027604240eb822d03aa060412481d0845b3b641cd8ed7126e3b6a0ebc7d707624eca0e8c0b900ba04ec0c0830b060a09dc1ca93c10bbe144c4718145017e29cc74984371e25067611788e283033c741cd839f1e1e3cb449b8f368277075408480b906160c141ab8ea1027600b4027804b04ea169c4858305061609d4471830905ba29aa09dc05d072a04249b8859b0275017605c81090bc608b436d805d0c22060202ec0b9021208b40ce86db03ae07542f1859b005a238c0048007005201743c886b103a2012476c85ab086a3c720e8c53503ae14bc29d85390172042411683b11e02166c73c81d5033a238c016802900ba1e4c8cd81d1241a1e443d286b1069a0c2c1828e91051a01ac78e827b10e2092c76c80b103ba013449c92ed1d5d08b60eb822d1e25097e185830523c908b626485fb04be0d5c750822d005e00ac745422d860a0d5c750830b04ea07542fd822d0992042405c92e10c224b4423e45fb8992042405c92e106ae3a840ea830b060a00a4025827508fa169e308889088fb11f47818ced003a4f5a264c1d7005a3c4c027813a83af04240eb8017003213242fd8e6d255e4f42264c0b903ae006c00e84c90b463afa264c0b90987050c0a48362833b006c00e814302920ec42fd8ebf08360672237c04923f1075e05c81d70286052404e867f01351056004920e83af)) (q (ReplayFast.packedGroup 6 0x3cce79980a905063ce471a854911253ce652587c50f723b947194bf190062fc47998f390f6e14ec7198ee51c693ce68888a4b1ba5257679b870d1a9e1da4599853b0f6e44445e78d5d065a257279bc3631772329c3b88cff1dca1da46804f358362093a799cb8f1dca2e32798cd0117723b9467f4f2f850e0a0c67f47f19e22292c0d887f092f33a0410b480386520cac61447f18fe2093a1b1c80306c625e436782ad1b4d27362be912a9007200c797814312f20d8c4e689c91e621ddc156831b1d8a0cec7474f3186c6369a77bc60d1ded3a2605680d0900725e40d1867506360a7c11d8eb31d12200c797c36303093b1619d82ad0e164e844428ec49e5b07fc148823a9e570a1c195868f20393c6e2a48f1a9e433b4c0304f1f8d5e18824a2c16b022604344a24f1d8ade3d9278dc0ed02a13c4e0e6827e9db313ec7104ba5807e010c13a49fd860e0af411d497998e60d8e18d8ba5053a068c1b1833103fe4334896823b056219ec33f87470596497c3cb827b04ea003c9f0436386362e9414e81a30ee23b643b48363055a1b3c16290cd0e1a1c1438587490e8e0c2c0c98203047a4a5477e82e1038a172c4fe872912f2280c895832b0af63b2c496436386362e9414e8ed90ed2068c3b88d3722720d8c33d866d0cfe1d1c3678e4d05960ac489687970006003c789436386362e9476c829d1a6e44e43b481a30ee2107411d8363047a0b14747870d0e0a1c2c40180f900260014789c5cb1df63c4c91286131a3a374c6e882870d1e428439b909a9df707bc0f6863100c53b660d1829d06360c0418183331db13bb66a78b331aaa3a2e0769126974b2e9469b87bf18c532562de85c30d512e963b48ba49897004c07c4ba598963254195877119263b2c5d2833306963254625832b19263b2c5d281450d1e3bec4a3831b18c60ab41868e8f03f23a2c0d88f131dda094484d87ef11321cdc3ab4e8b828a0ab477e810d02263a2a78cc0611e2f001407c4f138c321aaa776c6131dd93c462b9832d055a0b7c77e8e9d8e2603fc74e4f0f971a1a3c5994f0d810a053a785c7190da13c1e82188909d370cb42b98e9b26893c0e05580d2980b2fc46e88dc1180a443a780c3991efd3b261968ec89dfb0ab416e490b8082242a5bec0ad16f93bb631d831b1dd93bee1438c929df3010408d4ef78c1e1d8a77ad1df245208fa3c6c78d10fd3bc618382389053155c4144eed835217941634eeb8c521b0a773cee71a393ba6233853c9dcf37445f88dd31dcb0ca47654ee3906a449a770c32b21e53b7e15d830c9103034c3d8c6c30f622202764c1ff04ea453405286831d92391276ec27b04ea186476dc04325b93b66162932f22593b5e7d58f75018a3f6a76ad09521221adc8494ed380060272768c1f703de3b3e02192249d9b010c8c04ecb8d1e292c764d10d26893b160e282de9d83044c8944eb1867e3ac275fc56b0e753af619e91208fc319c43f04ebb822e0b82447c557111d1a1e2be83410d0d3ae615780db05893ade39287629d6b2ee429d8c1a8ccb1b9c5be452f83964902050c52f25760282330c7370d85169633285a50cc13a2633a8e889d67068c14f823c9d631a9c3528d349d5f02a40684ead8cee08f2166c5ef05993aae45e80ab051d3aa641092fc9d4f195c3a38219032e0b1a752c33f0afa44ac2e58e4b0d4e09fa733c7470481398e664853b1b8d38ce67f853b1c651a1e7338e63112107f60fe868704a93a8e3a382ca9d4315bc7b34e9f870a137a74ec5a31d3744340b144198b4610640b14e998a5614dc2154e97832e0b2a74ac1951c813a4e9a2918d1c893a4629491f29d1f080c186495d92ba3912525c57314953a3601f806499db02646764e8b863648441864e89853e10720b2c32902c93a1e0a382af2241392e05b8e4a9d0b1c94170486381520ca44314e83809202f2740c7e90f7939fe22292fe9cfb0da49d54803863608944014e7b863619c40d482409cf3056c04c936e9ceb03bc00a4e73860e09da474c55311d139c618e922a9cdf192411d4e6d86360c1c15d82389cd703d40c24e67a44621f402481d49ccb16bc9374e63911221f402681709cc307e418641b58d6206d2727c30705fa0c2c6164e4d860e0bf41634e4b816a0052724c0b7037e09fa723c2b10df927fe0d582c693fb27f44ff85ca9c8710ac1e284289c830abc00a4d358636448489c82b10b9534ce82a83292629130e02184c299db156c0ae444988920b32442c72311093386102801499bf06fc05b8278978b09dc5e2827a986b0c740a182ad186931e61f683ef04153136102827e986b0cfc391871d185b44e4978830c980b37040558bf0978b012496e4ab9809207c254ac2b10619292e0548164948f16cc2d7872e947f0ac41664a25861a44e410185ca9333013443e495d92ba35240558bce92bb02a40568c14929b080405e4945a256484249ec06107b924e600581208def1bdc2e549378836113a485c03f03a923ce1f183d9008a45ba474c3690845239603a820a917b02ac2b88164912315f41a08762911f03d40ae48878d4e172a442c71d0b9521c604392fc88bb117424d4869810e0342432c20326c9218e2b6816490bb0c8404c823e90a70ce418648458a6e108a414c31b01ea02640ae481983fe4422407c1a70b95202615d8240900b08f412081ff054d) (q (ReplayFast.packedGroup 6 0xd8c156855d165201b4198894696530c7c3f68750928f0c7c2ae815d01de0ab40368947002a4e840e48d5d0c2a0b7a297c34b0a5d1d5e7f38fbb018a3e122e4d1dd16f914be156817d02260c7c1988d370a5e166c0de85c88a5f0c7c156830d040a026c61c8b7d0a5e1fb43a885590eae3322297c2ad063e1c34382870b189647742978c2c8fcb2ca40fa451f8a3e05cc3b88c048a3f318c1a58d370ee201b4198836302fa147c3f2830705620abc5a9874d18f233d43ab8c93199133d618f91390cf219ac67a827504f632549024cf582de44ac7254cc9889e3ea263cc31f014619e467a4b53863e1d442ac80a30eae374466482891f5e19746db47e58a3e01b4198831f06c637446648b530512020c3f2451f80da0cc418f91390a3e0c1c15f870d06c637446648b530512020c63c8e311f3531e61b18cc916a60a243a3870d00da028c7228c790d0648bc6e38e6301da1ef4807887b0cc131e613b936503824e8228fc7470e161c14386831f00da0d8c1868c79258e3744664828916a6020c7d7851f245e1aa47da860d0e6e3eb228fcdd11f62147c35b8c4b1f523eb4616863108a1147e7cd8fb10a3e1a346e04dd382aa2df2602cc051ba533d614b8657003e0cc467a8c791c8a491454a93e104e93916007809a9c7f15cc19681629c6b0c7c38685550ea138ce1968e449c6303b46e34ce18dd2109a2e4c2df02ce045c0868ce10b9216fc3944ce19c621ca42e38ce1152938c62de8615189a0052716c38307c138ae10280952465388613b8279040a444a70ec683014a09e2397c5c10b721cba704c50708b61e0e1b491728227044c3c14e078c3a1cba68ec75d1a3937ce0c9819104ed35760e48783008e09e26adc5790ec5353e18e80f516f935269a2832d0ae63dba237c27b08de09da699c1c104f134b634187549a3b09ac16f4d0184d2490267fc68d258133e622d85070aa60da424d4cf58662491463c827a99cf044c086801499b32fc40268274994f076c7264c9399920a246e84c79840a026a61ccc390512324a5f8c27b04ea186496e44338866067a5c7c55323451d5e3ab8b1d010a339a5bac07521f5200e7b98fd9018a3ea23f8c4fb1c611d5e0418b748e83242c03146518f724df228fcb8f01da38d2036c7f106c6200c3b282a50eae147c0368bf1055a3054614851106820c740a1830d227215742be912b18e619443a882c70c9a069c44282e105be1d0439c4651855a31cc4bc8c15185214441a0831d02860c3489c855d0afa44ac3b287471d8a1944329820901c6005477e80ef058a07747038dfb09f63b52614c341022e3a125f8c7f11b4d2ee622d84a3093e141c2894b8d8b1e12d257cc4630a79200e40187f115f22fc2401cd2d0fe32ee43abc1830eae0d8c3b887691e62200c79783450fe23b9c63c8b8d185131e60fd83631e5e02a4765895d1c59309e0d882dc8fe31d5c1b187710ed23cc40fd88031e5e38fc61387f11dcd1d5e3b48756982b1c347384bf186c633625e7c6ff01ce449a5dcc17300d92df65be81ab05892be657c8e08971b07ec37387f1182911ee1ae847a8fe302a43f844198ae60cb4888910b08312df616285f305912cce02781208f1f0cac05686950ade0f9c3c74af98dce37ca4bcc3391d81214e15688528a3f147c696497783f625724bad1110db50866163830d032e07e410c480f81ea39c416582b1101d1fb616385ef13fd14860f781f7008645fa128cc79061901b60c2806d16660d8c58e876904a1085e2ac82168a3f0a0c66c406d80da061210bc6730ea101b609e831f00da0d8c3b887ed1e5e1da44ba8311010607ec10b852105560ab457c87fd0e8a147c71f937d0f7a1fa498286570cba1d442ac8e1c92eb1da41b187710fda3cbc18f806d19fe34047728bb912ee1d4432b897519ce19ac32b8333028a1a3c1958cc9055a0c34105807519de33e42b5902492eb152c4ba49778ab2028c673808506963ecc7d4873d0e7e114c7d683d11f5525d60428f2a8fdb1da41b18ca70ee2356c144806d063e020c3ab814506661f941568d1c8fcb398429047579aba1dc46ad8bcf01823522332c89b0f9611f229dc1171df909463328b8e842f0c443db87e5029a094410b452186220b1c164819701ce25e40a6425181ce3a5a066c57b02e101b60c2876906c60944199806d163a2ccc5c7828303f60cac06687711e1e2e3412a87ef11323afc3ab8b53170e1c4c22cc2ad1d7503365be8b3280db1c3437f836300da1164066828303f61dc4290853b26fa38cc71a85190cb71a3c19591190e7514860418283220911e62a480ed09f611ea066cd0119ea0cac2a480ed09f61dc47978cff0d1e033478d82eb04aa1fb43f78831113211e4290873a88b30d8c0568bf10ee238ac7168e210d1e0cac76c854901da14ec066c7b70f76442c41992bd0eb501b61288333028a1c2c382870d0dfe0d8c4ba8977194e353c2a4853b0f6e1eec4198eed0af603340b880a50ee2356c144806d03f216a468e40cd822e3472036c08306221524076853b09f61ef43dd87af0fd220cc066821d042e11e400d80570cb6067c29284590f9e01b43bc4cef8af6045c0b84bf1815a33ba57cc32b1ba525763488d3284a33cdc4ae81fb05061c341b188030ee22fc4156832f1e662be46148eb5184e1edc347910b0fd609443ab81b126b9) (ReplayFast.packedGroup 6 0x150c29f8a130ed2288c901839506d21774376860d0d5e185c30a8619048a0f642838a1d0e32437c86290b320ee189c1b091350d3d1bb62a2920d14421da4511868d0dda140486946ed8a8a4834510876914461a342a08a1b09ca141c50e92230efd177650d8369072a288450c876914461a3418c9201113a227c907866b0e8e1aa42e590e7215e1bb42ee83611016220c38052038a8a28649068a2114261da4511868d0a82286c29f8a170632480444f8a150c5248ac79490db0d5e45241989229240630b2914c545241a28843b48a230d1a18a486d86150c3248a4508522b8c72184c3078a11065e48a68d98a0ea41b15142a08a1b142e19cc9065223a36e162a907d107084e16341f791d51f9e026a906ce35141d481e3359364a40728441568a0ea40319e43848750a3ff02bc7fc51fd8ac213b42c3495d815e25728fbc32b08693c362a58f0c9c930cf47244ea186563a82232c2b708c947d6185801f0cae0bfc11f50fd803606ea1becdf306f943362b59296a0cb0c6c8664ed9828e3b6280ec56521fa161a807d01d201e41928f9c00b01f147ae1888152a3d315942b38ba884c3064413044f789ee2bd28f2c6c7197d478e2b285670ac230928ebd07d1ee60e6c84051d38be20dda7cdc0a91f3547462b285671479472e0268620a35b013491f4165815205928d5c8030192031c7a94f998006026a7acd02521093d56196863e9daf3b5c7aa8f5901963e6284ec421213940968128fe6a34f42d47c0cf7b1f023e421c8c5af07213d5606380c91ea9468e1888150a3430c7c3a85041a082226a87ed0fd109546561418cdca3270ac490940df81be03e28b5c18f22d546362ae8750a3174c641ee41cf8092073a8c2c307055a2f128c1d02103e9223e18e888e8e1f117c3874a178a8a150c50b448b8562122a8c0c3a72151214e0a28852a2ef19d471a48938a8a224a8b9c0f90595454e1ad85c70b7a1cac26c50c78e56138a85ad153216a0e6c863516b832608ea8add1531ef63e061cc8f80a2a70e841d390a4a253150c2a08de69edf0c7473a8e951edd449632b801e839f073c97a93629587150c2a08ac2a23f174c235511996ca37b40428ab296e315142a1854116e12c362a28541161927f618d89fca22f0c7c9d08750886b159421a51078ab2108a157c2af05623ba2882c31d1d2a0b24163818f1ce943de0c790f692eb25d4425470f855e4a6a383c70f058d122e383921288ff122c23f4a258636289287dc7b902a543de0c881eca1431ee4363509fa176433c1d08f8486df17b41b7509d8bda0dda84dc33b0e3a3bb210fc567043e058a848c8850ec541e615692cea0d716040c25059808e012477e5053810a2c62825c12b1f09410e18e81431c8344e4720830ca08320942c4502581923e1280ec24b048e41e2807c24d21292ae601f8ab89f63424c7d7cfab042a411a7d6c31d028617044728a949f370ca44ac4f95810e4e227b7c15d002a14ac0724f679eea3d96098900a899313247b943ab89fe016c1d54f518ac212d249cc00312713d3e2e385b50e2116de045865d0b6d3d160a28f4502e13d363488fdc9e9741141694f498bde06ba7a2c30d1e870b547a146f7a2561bdc29e4f4381c23d0637c82b89e6315bc0568f30925b445c1294879925a21e2676c32119d93cfe026917c9e7b0574236823894970cac5254f3ba316418279cc57b24cd3cde19b82569e6719dc42e4f318d2a4182788c5af0bde1482332c32d0cca43ca74ec337037a0cb42b9859b1d3a0b7a613c32306191a2e2a9842b1e2210a2312c68b0c4a1b0a17bc53d055701dc1f9424f85ee0aac613824e9e5f002c00280bc90d71f8c4354f1186d2114237dc6fb08c60ae2787c3230cfe0d8c7e74eed856a0b7a773c291037a0cdc8a6446588ca1bf270ace15010a2e1a76cc2b706193b162df85c50d513b06005809c940744448858a029d7f06943884ebb831e06440f74eb785660b82718c34f1c6109f613e81ee9d6b1a343aa4e978de21caa749c54b25f93a1614b82789d030cec75b4e7188ae11da731d10b0e7533be19c8cee8b6f4c1474085b69cc31bc49ce872a9a3b06f41a38279060e3472718c03d24021a7a6e3c337037a0a5c6e387cb1136168c9a287130d064d626e3c297065a15cc7198163014a03fc6e0c347060e166a5bac26d16e936de14b8da7837a0d949af8167068d35760e4827499eb0b4413a4c938d061dfa12bd111221610641838a0284a7095c178825298f317a411e4a03865a3a4a4a3c0e1057114be002806086c74ccc11d406d863e01b41b1852f028615740c1833d2272251c50182ad12f2166c186816b021a0814895801498c7435c39990ce98970c7c1644c39921607ca443c6a5110d30160a1855d0afa44ac18f833d055a4b1c89c870b274230d4353889094070d8c6d3494786c631ca219c5e1086524b63f3821c8a5f06141b1c76906c5147e8fc804b007e0f721b1c06d06620c7c69b91390ee20d8c28f82ad061a0814297855d02e6251c14b859b037a0b7c4968a0302ba03bc00a8d5d02324c0a501c06d037a24b415682df1a6e0c7c1868205258e44e40aa82c92742280c30a800523f209e25a9c2e90eb1280e1568015274218546ae49478a3e0ab41b1806d0ee214bc1988d37063e0c3410292c72272374c1a58946925b24b47888a02928f)))) (q (q (ReplayFast.packedGroup 6 0x24323d0c8c111b622b446b88b10aca19743d049bf845a0d5485490d1210a434c7dd880d8bb220324dcc3e712370cac34a80ad1e3918f64f28905010a236a116c22d0b232344223c59f088d08b62c8863d045a150c4dc422d8c7a164434189d70aca162448d89b9132e212c1168cef22ca029483089be8b231dc42c846158c2a226a3ebd08d0fae402248dcf551235275e2c892b90ee2275a982d27f2595271e2b189f0845b1d14341884b109a442c8b2875b0eaa0bcc4dc89c7137e0f9c1168438a603021497ac4f910154bc60d6823a8c7b1644369863ca5df084408452ed8b8616d42ac8680a5cf158c2c2528f91fe197447a4c958e6e1afa4d9c2890dd9164664a89b30b2124f62de85b506ae00241aa893c8b2332542c88769251d1bb6376858aa5c30bc4174821ca5bf0a2436050fba1f62132969c32d20394706073807d029d24f631d893c88ff0d641aa835b071e11fc8e049cd91b6279448289f50ec303b478645918b221d842ac8c95139a111c0be49fb888e23442b285670ac227ea2dbc3110b6d1646223844f0b211d862e185bd0ec21aa268ec5650ace24d23b0c591088e113c3b0929c93671d848ad45918b8616f42da835706aa1ab464a89b307b60f6431d81e303d64b7c2c892d30afa456a2c8c44711a20cfc2c88357002600240078173017634743ae811b0a024b6296fc44711a216441ab801300120d6c0be81850afa1d7426c8db70a02048496c49b3992a16443b489b2a5b3435c85d906d108e40da969c44703051e6632e8798a5a30a4c7bd52cf86b20d5472292cd8ab210927ffc1311ffd4b2e1ab835525964ddc1cc83a187423de2965c35706aa428c1d390bca583161495ec82310a14aee2778107043d4286850884c939b05144e6515f89f216148af8f1aa5731dac2c0818503064abe69b855d13994a960569060a53f05cc451529d8286156c895529b86aa0d6c2a984a2929715142a188f49293124c0ae493b90961772484c7c30bb9229e4a5893b1212229c77289488c7b156431e47df8cea1f7a94ac4c505c14a06192815ca4d70c4c92951fb86aa0d6c38691c18aaa128a8adc1430aba44aa85ac41d0d9d420e156832f05b93fde3638fc5a2be162a4fbc0a502c1277e195901c93b741848b287b6918f228c46390551161202e076880a8b2f46dc2c144479f8a111c2cb463d86b20d549b4459983d206b22cbc5a10aa216441ab835906aa003c3b385990b2e109433f807d013605d44fb863d07b6276c4ef88bf123a255c19682891d5518f61aa855106b21664212800f0b2e19fc04d81790c7a420c0f1835b028614f42ba85c70ece16f439485c30d5227dc4df87670b220d5c85a915a8c7b420c2de835700120d5431e806107b527de1ac855106b60d542cc8425001e165c33f809b028614f42ba800902ea02ec3b389ed11ae24c405589f7140e16f42e3872909ea1c647fb45998b7a420c2da835706aa18e431d83db03d6166400492150059456e86090d321d247048395157a0e610dc7ea50b58d1a275a853c29322ad420e1aa83571f8a16841ec4fc58b221dcc4d94f838aea13627c0d26b21053df62ba84da9ef70cc48fd426f8012003c1374e53886e27b2371c605267916469408590841f083c7e2459186aa0d5c2c889871ca61b8c1aa83570b224a544c34f01a55611da4c3d0b5073e0ea41d290a68b23394c2c886e3130e0d5c1aa929d1cbb0e5c1ce8f7c9ca73c0494d498786ae0d547c0459186aa0d5c1ca85bd0b6a16448ad86391f211f5e23989868b2316d42de839506ae16441cb83a30c723e0a2c8c39506aa3dec780845106aa397478087d7072e0e7c7298590a53b3ddc72bc3a31f051f5e72e8f0106ae1f5c72b85908faf3974780835506ae1f5c2c84e5d9cba4a6c2c8c35906b6164294dcf8506ae0d548549297873642ea72ec35706aa1f5c72e47338e661afa2cbc54f274916462cb85910a791d7e262875ea52b0e54936c5bd0b6a18e2780d26d06ae0d5494a43a7874e3c0294acf7925270e5c7bf526d874a49b2943c2ad06364a1a940c39524ff00240315273909a162a8a9c0ab1c65111e1ab800906aa111c1ed83d90c6e01824fdd15313f549be3dc884d0bb91d7e2de85c70ebe1ca24c5c7bb106611da468c8d100da262a2ccc5930b3244aa8a9d3b906ae454c08b8934a4db0d5c1aa839f214549ae84c84b3205949967dd81bb041e421292ec6490c9a09ea92cc5d50c5547be2ec91eea4a318a45d352478c362122915c3b90895285e0218a16a3df008c8f7522988ae4ce48934e31885e1e6a0c4c1891c61483e30e8728a41b012c05e5203a37221ca8e6d1cd0fa9217e980885ea3df0fec8f751359a361c6469049a7935a1c644d350e78b5e1ca286fc03d00b93e861088fa0a1230aec2fa405d8bfe017267ac30719e92876347863e92ef02bc4bb4a1b866e424250bc1db00c11f5630587d4901b0fec011880d10a9283e2b38589236e168a44ec5370a5a126a441c57520f520962a9849a90174e4c0a747878a8215843c391268e031a3487f86ed8d8221ec42843618a8a0d845094615904a1776280858a86c315141b0876914450d862a285411436177422d8a170ee214fc1b0858108a20da4283849b0e1a283a2eec5450ee2288428c8a1d09da1c6450c92231d690d862a28a19241a28842a08a1b142e) (q (ReplayFast.packedGroup 6 0x15148fb897b0f7e26a205cc44711a201944f888f90a0215148fb898512e61efc4d14013888e234405c80130a8a24142ee91b71d69004e22388d1017201941ac83550b12212c426910b0f72208489e89050a022644009867f0ab210ac71a807d101627d2009c9cd13ca18f471a8657274500263b485b50012111c46887711a3a1d7c2af400f865e4d8a004c44711a216d40048771045a1c4c4488333028a0d5c1ad8501114646cc4d3857b09b244ac23f855912d2162c425884d22161ee44d4880d13990026116871311220ccc0a28065062a16f40098009001e45fc13088a3055a214c9b186cf0e922512451c44711a21c042ee884b2216259c4c8880d8aca1cea380c771131916d63898065045a0cc4149840503fe170c45181450b6a01940ff822d080a0a4c19883151dce203418645b580ca0c542de85b500124b740b39363035a08ec38082389147111c0be489f86562872406c0130b8e0ae4896841d0e0319fc90b45c386620a4c8a6455f8b1202ee4259111221601941168009001e02ec20288c70abe27c44be90551269157e2af8925149625ca2afd1531d42243a137c5650b1101963b8826f0abe227c458855f04de228c22388d100ca09bc2af889f11ce23fc1448e4506b20d5422788f90ab210ac32b87008abf111c46885450abe21343dc85c3116622b418881511e36039c8fd88c88b87111c468826f0a8a157c42687b91096442c406937d117e170c2be817c8b8725944a885450b86257c4b090f923f60ba40738150917f111c468854500ca157c42687b926fa212c888876912ca113c4af855922a644ac0a2890c8abf111c46885890b16157c272876913f5229e17490f88b873c6c174831112c6257c87c896484df111c3b888db062e1574137875111823d3c1ac83550856050c2e1800f117e0ab446f820b114e374a45fc769088e1dc44608173117d237e2da85c7065e16a2453c55d04de23043b4835906aa10ac2238771045a002414b817323f24dd445f426f80ca456c2ae84470ee2230418b8143045a170c009800f083605740b9826f01f61d1c3b4834b068a229c45f82ad061a4dd410548bf917e26a2453c22d0b7a1fb48c288a691b7113c03248d7865a11f2460c8c100ca111c3b8844e91830194223877108a205cc0a185572256111c1ac835506b61da42bf85072756126c0aa874722b122fe46889a50a8226b44d185fb122922de1a581f69163111c468854506b20d54722894b11ce23fc8ac82890a02195c37688f90d1a228e3b489048ca31944426480d92c64df447f47d7a36e4c3a3d0c4ed27291d7e2a2836111d623fc46f8ee51209095e14486c480cb1e84032844711a2095c3b892cf12c64a742af893d0bba212c885875f0ed225923afc73b129e275c4a9425780ca0d641aa92cd04ae1dc4032800f01364a7422388d111ae27b4280875f0af215ec5038931065a1e723afc065253a111c3b481730afd095e0328257253a4b3a12bc0650d6a1d7c03e835506b214a421192cf02e605544068ea304ae1d1c94d4257888e23447a785dd10960d2c3b483450fae0a24142825711611f5e1aa87d720f9095e45188db04ae22da406c5b50632195c22388d1032e06bc2ee884d0fce086c144874724a622da3d0c0650ee21d7c03e87a112ae277496788bf02e62474144880d088e1774468480d90a220343d78eaf12d9203611688510f5e266c0688941014a1fde0de8e848f4349fc3b885bd0b6a18e4965475f86b20d5421292ed084d11ae1888f1a817315944e3406581720d5c004835508d6203485f90ad0f4201943af47a186aa11ac40690ad06ae42fc3d080b90fee078c3af47f788d620341aa90ad118206ec2f0822d21c20d5c85f87a120e200f447081eb211209242d587dd23364cfc7df87311fd609e43fb48e186aa11ac40690ad06ae42fc05c875e918311ac4068357217e0d5485687a1017206e43afcf8907361d7a406c7a10b8616d447047a18b8616d43d087710d011e8623580b906ae0d5485f90ad21b20e643afc9d912ae003c04f9243117d11ae05c875f0ee24c14235475f8ee202e4936446b92ae276432e89dc8173170c2da835706aa003c1ca87710d021e841ee80b9037606ac0ed81e5013e1d7c460846b21563ef44069086918308b47e0908b042623d2235c5cf001e027c1ab86b713c2258c46b80871f723ea42358fa28ebf08b41ab8355217e438485690d920e2447c84440b98f421dc4116876901721d7c86d88c112c62594346895e9183003c10a809f1f791d7e05c8771045a1d7c460834b211523d61168355215e003c4ad83fb013e3f02460c2110d7a258a3afc0b906ae1dc435b8963042a08441a58fa921021cc47298fd881730d542e185b50ee21a043d090d906ae02e41ec873d21c61d2489587370ebe00923d0c771088e23443d0835506ae0f6c2e185b50d020e542de800f0c7607ac04f8501137d1e861eb84e50b6a1dc42de863b001e027c3b8844711a21da41a5858b10962134888910b0f7223d446088db115a1e8436388b7113e371c94f48f58b8616d43b88681088e23447aa93971ea6021c4f289e111ea15940b9873b133a24846e3896e9ea708b47df91011f523d4c9478a07019205cc71989309eab170c2da87710d02111c468822d12c625944ad91010aca021439d895311ce253c4ebcdc702e6) (ReplayFast.packedGroup 6 0x36003800d12aa026c0ac8937069223b42df818291db00344aa809b126e0d2449f832700fa23b448b8eab13750d261a18348927f0a040c8893e91270a0c056889292ab25544cd800726f6265c003898492ab266c4cb876511db001c4e4895513a626ec47686e7126e0cf44b548ed91da25549c889ba933726444cbc00712de265c1a18993926e05f24c8c0070305258606a87af10a21772003c7730ece1dbc003893702ea0c9c4c883371325004618f8852800f16843b387730ede064c0ca800d02f60514762800701360c8c186833d02da26ec4e7923b12d5001e3b787671d8a167c2d0877311da266c4e789bb13a626d4346800721a626bc27d89c123b200444b0836901ee1c3444e499b810a3b144dd89d3139e1a347e049978326063c18c8239069125be0a2896e932325ac45c89cf122e3b2c4e9428f924202a4147453b867214ea133c89104ce0752003c007072a140c02d80631f0916fe0a285be931b38cc70e9344930b24dc0c245c5849a092c83145bf868244e20c8cebb069206440c98011032a26144d786371326171438985bf068e4904052887302ce1c9448b86d113a516fe1a485bf1171171645c85c50b7d261687b8007256126062ae928086930d141a48193032a0c34003800d0286026c016497d8326065418a916b224a0c324b7c333063244e22e2c191032a46f22dfc9cf12d60a1c2e285bf000e003405e86ad137602b47a6496982be05ea4b1d023203e41323efc2950fbd24de0a183252271226e19b81ff04f6050c190830d05660ad448e80930029200e308916c8f9742a496c92971f090d6e0de91b28197200c8d58f5701963e5a050c087010a2c82028c05123ea0cc474381ff06260c241be80a1058a068c0c7835b0ed21f2c63345358a6a14e426c859f1a6d1f2e0a28b990d064d1444d87cb1486454c62e48b185d243ea36bc6d71ed204c47fe46d7824e04ac7af435784f61f4413a405180a202841ab82371d450d5e198831300a21efc89081ff083a27f43a88fcf0aba485c7698bf080a30cc418981ff225a08e402887bf17e244e499886d706ae3a1c45f896e8daf17bc198869d0b86192430688b086af0cc4189913903fe08e4743912d0f7e01445f888bf22420af499880a106ad147e0368aba86af48f436f896280a30c4c0ff823906624cc42f7912d0f7e2a5489c80a11d0e2e940288937123a19243648357116622fc458860d12c625bc28f83e112d21b5c4bd8b9c92df0c4c05093310b3e1d340ae817c92c716842278ced02f924de20280490b851b5e19881ff00a22e949988313047217bc896900707c21b6436b91f10b85147e19881ff00a22e941898239266217bc89687bf22723a1c33788b1039a3dec2e188bf116618341f0896e814307fc1898331014239b48fa830c80a3012c0288274814307fc28f910906260cc415d830d03460b0c050451f86623a1c0ff837d0626195c324801f152a147c21085ed24be258a28fc33103fe3a1c1be86c90a3e168449b497b930e427c94989739cba3dda28fc67b0662195c00f87bf03fe0c4c54a91391d0e0df411b864902aa22c445985d511fe18347bd81ef117e147c746896f0b3e05f24b7c33112d22e744b6c503213d25a67648c6692cf171c47f860d07b1259613d8df3117d258e2ea827492c315341b491690a1614dc24e495f8cfe21724adc9db045d255e103920692a70f9c3d788230f16033c1ff843b00aa0d741bc83de92a336a40b98bf302f2374455087691baa370c4a7c90922a51f0e8a987c321fd252e42b80d2928b159c4a0c90902c924f62b088f8926b118c08784dc9263002c00288ea924b1c8438d85c6890313bc24049218ace059248ec1ff04ea44dc1ab8238922b195c71a490fa57a0ff2486d1ff20a90a8e00d802f054646ea11ac227046a0c32482c60f0df2171a062c3ef0179023e03580c5011e3d1a244c02b09110e36025838c91ff192430b85c691f315042c344958aea125247ad09d06ee17c43a8464b8c9601cc1f9400980123b1a478c009143523ae004910491cf002451248e18012445a46fc0091d29236e0048f6e91a3002472048c98012410a463c0091ce923060048ce6910f0024443480f8012203a45fc0091c9522ce0048eb09163002469a48ad801230b2451c0091c9d221600488849017002461a437d80120df23e8c00927c11d7e00492a88e9300243e8470180124ec231ec009274117fe00491748bc3002490845d5801248122e5c00923a9171e00485ca802b002400a45bd8bfe00bc8dd85d500364c4a2dad18f0b720fca2d6c0451d85164630981e31db5157e2af85911aae1a346ac45918d2a1a4471e455f9c52351c3478e2688ff03b40a74447801208fc037801486b7002419b81ff0f7e3a1c0a4801520b235721acc3351ab50bf618382fd05890d5e00485ef27c10d5600491a4830f43447dd83fb215105ae750910d20a902ee0c385e1004e16b205cc56b0e8a115c2a085831096442c41b87590eaa12d41798e308013164405c8009132e0ab405d88f10b02456c0c185810b7a171c95783390af61ca40b582e084c316043bb422d8e26107a05dc581001245e205cc00913010196143832b204d004e2a2889e80131da40048173088e234428080bb0b150026223817d028a111c46887710ed2002403280b9002623fc2808a070e02))) (q (ReplayFast.packedGroup 6 0xe4428785730f9b1f1c0c1461f8dfe3f3a2b9c10701fe05cc49389130ae6223c48845738ac201f41ff891f012a0cbc1a9834f0b16212c48388371ea21c4c17082e30566070c00a43ff869a0d442a183fe8a1f143c1c8456d932a11244bf450f869e0d4c2b084b709c3457442785dc87231f1c47d87c709c21f1c2b689e5107a1f3446786db015627a20b1c7c702c60e4447d84e192561f1c0b989ca87670c942ae88f51302187c1bb85ed13250e462b9856b08d2129c3e3834d069e150446e83911e0a3bfc28783c109c239421c8c57311ba15042b58469094e1f1c1a783b30a1e3c541c884e11cb50ece2b988dd0a8215ac1a783b309c3161c1a68353069e212c4268837106212dc092847687670ecc78a83cd1ca90ece1d983b71cb50e46022839109c123762a0856b0e8a0d4c1a892f887ff4b041ff457382c61f1c1a9834f06a215cc47d890311ba15844c4893d0e26212c4489165106e1a0c25b80ff03aa029422088f693130d4c1a78f5122c224f2420c9890f8e01b446745738ae615842538541064a157423487c7069a0d4c1a888f90a22212c426883108ee11d407386ff02ba264c84e8f091e0a1e6a2b9c7c713e1058e3e3835306a204fc2b6810713ca20f48ae87cd0ae6058c17a88410a8227c65008769139527464f882f313a127c63a28353069e0d442b5871925191f1e2cf87730f8e26c445d805b0a0627c2503c11905c527c62d089f0915315d445449fb8e1a3f3a4f8c34f1f0a417c85d49ed871616bc1b9487f8b620fca400c80110fd27461a9834f0ad61c645c690f2937b1e0444a90f28f8f1d9c3e34919906a3c6a41fc56f069e0d4434684388f8f1dcc4de87c70ee624642bb89d50e8a0d4c1a783510ade1dbc4e8868d08721e2c44c913d21f21c4c4ca82f30e3205d441f89c511de1524284811713e11f1e4f687730f8e22ea4fac14b02f51f1e3b78773065a0d443e380ab13a21a3478e47c78ee626f22b9c573065a11f427587c722ba27924f8d267138526ae93589aa93db1d9c3b989d493cb0d4c1a78107096d27862bd907a93bb0c4c90449db93b602b40548c1693b7352c0558bd08b5b186c2d649d9853e069431981f693af33bc92a49d38e9205c24e7c06d155d112618e82ad01ea223c224888f063a214c03889cd10921c3a224ce350e1a11224e6c2ad12f200520c7d1112216063a4e4c2ad1895125e203849701f5271e492851d1235270691e91c92361146e28d8519137f1c6425a49bb8cd606424dac5510ea126be76080f8935b0a441a349a984e601bc741496f866e0a5c9ad4967865e0a5c2cd935f037a0c1c3898d2d04ed24de1d984e2924b0cac47fc6950c7d09be2a1826e86fb0acc1be451f8a3e35fa478c1351eb923860ff827e91b745544c948d3a28643e2466c1e500c1231e0f48e8c800f001c47f48c1800e249245fc00712cd226e003889a888f001c22348b9800e491a004c0070011229600388f09143001c4704887800e236a37bc0070ded221600388c69093001c460480f800e221a3afc007101d1d2600388be8e03001c44242ef800e0bba31ec0070ebd17fe00387488b97001c38045c7800e18f2150c0070bfd065600388488327001c2e54191800e171a00ac015000f0a84452819103260654003831522d6195c00f8345184d001e00388b90309001e45c8007126e23341a288a09173001c3b988b89187119c4a748b586564472457c5a124750d0e88591110ae6058c8a085a28543001c1508343117122a622d850509b922862c08183067222d2150c0070542234c45288b9052e25bc14e88af114222a44bb88c28543229415089371351229600388a493531dbc0c249a7867a309a4d2c1a51e59268e2ac875085af0b5c168830c933f00cc0359262933b186413992d493370acc9a54997852a44da4c9c325231911fe2a4847e9323051475e4985873e39724bec30119e925de1428976920b065448244958a0a125249ac57b126925d619791b292d7156490048a38606228a4aac95116a9192e208864a8b3317a42cc48658cde2192177c1451d49093e177824e929f050c73c491786423cf2476c31d1ba50abe18482ae900b178c78845bf82be16040c185410ee216fc6448c8301821da464545bf8a8a16fc3b88b110ed22c4c0608b0a8b7f1dc42df89170ed220144a78c96900b02ac22d8805000e146429f851d0b02030428085dd0f3a212c194911122ca313c6338161087a10ec07f868306f2255c47683690a0e126c26f87270b9523b6033864108a231f402d88ed1f0d245e40283190a7e480400385dd10964444885892118ba31143b48c871c6638fc9a285a3014a03fc34187131c56255c89d81c9039600542e584650b8d16fe3b88769122e25542df8665190d255664880c1190924fe15a86fc922f323c3328c9691db18a464b48058a86057c2c08c7f0306150c280879d065a1da464047df864a3f3c33f809919da11b440245bf815625d47e4448f8a021e721a4c45f09390cd60ff8f3284970cfc186418f9c66092c9a2400d86461f7a003c007001a0c8c0c79139091e0d2c4be418f868a264419e8339031e0cd40038776831f0cd400683230326063c33a824122d60a0403e89d312d60d2444c87af1d1226ea1a4cea1133d0cd600683230b7e001c1a4833513250d2600683230b7e26420acc287051d) (q (ReplayFast.packedGroup 6 0x28dc0c281831aee369454ec32510a630141568205022623aa51bc21f1c0628dc4e582a5030a34ac0c18a9d1aed2ab6512843e843b021c32e821c953b087c28083251b4a112442985111be202b43488fdb16ea425253bc691249128de0c2821f146e29dc4e24a8b8a8a150c5b94a37946e0612009cd0d1b2a004c5a04a37946e29de6bb81430f7e3692527c67b0cda064251bce01043e34ac70185dd10961fac8b28df10ac602b4348843f110228968e682528cb3068c156865910a5286e0a281a3055a41e432cc2fd12f2080444246278c4e19643624a018ac602b44fcc69120c127ce61189f185122eda4e5c9cb19ad27be8a482b893d703046f849e99c7a0a2467e49e793ce355c1448ca493cf0a1c1418cfa93cb31241438c8e93c72f341438c2293ab0b4c37c8e0693a3271c6f849cb8512380a4e2cd2b050e380a4e1c2af061925c60ff86d30dbe2f1411d85af035923a64748df8928725c44a149b797122e2c4d8cb87113e2cc24cfc14306420264676830d212209020b1c163133d02ee0b180ba8003058c000477982c61de23bdc1630ef51df60b1877c93573e6403149a180b6034a4cacdcf22a636fa0b2c1651a35263e19e81708fc30cf40a2831b03fe0a543f049898f7e35da4bfc05b01a9220602d8629110125c605480ab1a8d08ae719822b019d24ce4678df088eb0d7423a4335852a0cd2491c2b30e911a4e87f89228c0f1a4c3aa8607087124be14a81ff06420cf40a287e18fc22a542ff8e8712c924ae04c8eac92530f9403e868a924f364c44f8d0c924716242b28e28923f33f4652889f19f5244e88585a30e26444471f80ff05c6072420c82b311752446054890f8652241e280895892072f3444f8c2291fb01b46c848fb801e46b44ba48cf8ae21a440578f3b20a90d462b283e720aa02bc34a8ff8843f2ab410f8a37119e0d4247cc67b101d23de0ff8ee7068e1a0c052906081c3038447c48cf955a233c10f8173146d233e47b8361043e28dc56f88cf15ba2b2c87f868d109618fc556910b06562a7489e8a770e2636dc52748f9809a048210fc21f11ef1da4556421f95be087c53b816b1595233e3b88aac90830ab474e421f843e2a2a415c1ff0fbe0a444af435381e21e0a10fc353043e2b6c0bc8aac843f0d4c56f815f0b02060c29f8501043e2a742a08dc7055a353c569435390562b6c3b98aac843f0cb410f843506a62a722efd0a10bbd20f60af817c9057057c95a453f8526014228dc30308310d4e38980ff001d0d460bb8ada869b186c47b42f587da0fbc46088d882c7058c17a814b0a350bd63b488fd11f6058c42082f513e603b4415853e85eb23ec17a8933108220f42bd845b119e155447d82f5126605140b188410a8a04f41a983510b0e4be442682ed131e1ee40a88e350e1a039c1a684a303a2278a41ec8fb02c621042a2813d06a60d4447c858725f22134176898f0f72054438680e713550bd6420856702c6151447e883d0b0e0bd4176884d043e1ee40938150869b210432b834c91fb140442048fb908215940b1854506a60d443a2813d0a024be247cc8410ac215944fc48f7a2de0e4c02581d48ec70814424471d86761c743b145a9828a045c27082e7060e16a2477c4611c8d1386448845b0afa075427084dc82c7058c42048d58af6172c0b848cb8406080421648c5907e18ea208d17b13010ffe1ff88590822260245dc095002920fe2f285e313250d361a683510a86243c2ef456d893617ac1b943ab913a10920b1c50102c50d3e374823c82c70eac4208163069e15b44658929065a1e744f347c78ee2060a2b6c163069e15b40b989c4869f0eac420856d069e1f1c2c5884b22ca05cc3b8892f107e248a3e3c771065a1d1441e87c70f3a27ac772897113421f366e385be8f8f23544628573a4464a2229fc34d06a6150423b43ffa4b647144c9434f869e0eac42085650ada039c29f89c30a1e25fa1a7c34f07561d4c3e38776869f15b41d58841130201f4192855d0aca0d341a783ff136e085c45d86ff0f9a15044e18e7d0ae626c23e6c34d06a6161c4bf884d0a1e20c423a89c28a7f0d341a985411e0223e2287c45b0aae23743868e3501ea223c28984a2882342744c943ab8f8e0eac4f843fd930215745dc8992875715b41d5854107fa270c2b683ab0a860ff44db850f08b615b41d5853f07fa0c940a1896b082215e429e83ef07da23043e688d98af2116c1a085cb112205c479c84e189c6141c13844118ada27541fec76902e624cc46c84e113dd0eae2b683ab0ed205cc49988d9107a0bd43ce89ee8757143c2b6897f117615740a1834d06a60d3c2c5884d10a220c440f83ab136223744e183fd08ea11dc4db86ff01ce264c4c08421083610448548367214523762ae845b0e1a03d4283849e8a1f058c4fc876913891386055850f09c111661a0872508b121063e38840919f158c4f7483d86a60d4409f856725f12076231810f01de49d21fec543069a0d4c1a8881d07fa195c4c986ff08ea20ae955858a903b2084939456d8ada23da2b9c3ab0b162074427456d8f8e23ec2b688ef0ee223f4287883e888320ac220456d92061da4477451b8f8e0612287c8270b1513861a783510723158c21d41638722058c47784e10ed2240a270c34f13a2138428d416382c60e442878573107a15b44e1483d82c6) (ReplayFast.packedGroup 6 0x30945f7890312ce0acc43941658ed20c64489816513ce250c4f441658632244c3b4817911fa0d1404c823b1e5a24242ee830702ca0a1c42584191c79244e4f18f2d13e50a3e0bc876911fa074c4c98345130201f448985f3035e026411285dd10a21ebc06880a512060a3c68689ad16c1240e48189ad17dd244e0bc876911fa260403e8bdd051e34342ee884b10a244443d780d500aa07b40de899492131da40bc88fd068a0c6404c823b1e5a177418381651ab210644254343843e1e343f884990c8a05e43b488fd03a60d144c0807d028638d428887b10b16212c42891110f5e0d0c03882fd044a027c48489e713d227cc4898ada91e704c406a434393ba2e1a0e9c6570ed2260403e83431236074c2ee88f313ce27a44f989439b8e2b6a479c8510f5e23cc06a805503da06f442887af10f603546e680550d8a188c45b48f391e60a3c686491b82f226043b487470686246c1a28c1524d627144f38942938b0c1c5aa49438e5a195c03e88f302ca0a3c20d9135211d246e03e85110f62162c42588510f5e2b7c48489e713d206f46e389f113d50d0e3b487470cae0d144c0817902860c6404c867b0cda08dc11485dd0596212c888891b11e6059449091b51ab2064419681c50685246e6138b8305662d82484cf6501a919161a5878c89332b2c3c6891b02aa05e43f8855d043e0d2c24c86450e8e24248e3846d12862e34630494380da223c5d187b1138a2eda322c4990f1a0d2c565891b02f21fc410f864512862e366c88ba3168314044e2c58b10963cdc648494382f2364428081791b222e8c2c5884b22222652322c78d12360d2c24c89930c8a2b2c0aa8179111e03bc28887b1266e250a322c155063207fc02890e489331e341a58acb123605543f886450e8e429c9d48499037a07b40f792a324e24d7a24cc645043e1fc43c6817902aa246c198834b0e8e471c85393a906322e345a084990e061c240a181811b220c34456820503820a840f6805f007e4de44e24b418f622d045db4b8d82860afc18692c7040a2e325dbccc715b63ec25c6c55d114222140e081ed03de00fc30682788c8b1e341a58acb12360cc40aa81790fe2050c18c821f1326191444780f117063d245c681bd03da4a8c16e935f060e0ad42388276971b223c6c885010b16212c8888b87932a2fba56dcadb198d2e0e0ff8b611dce26b48da887308e24d7a5b0cd9116ab17744258bef1406373a322c78d06962b2c48d833102f21fc410f864501ba2b7c5a0c1bd168207d40f6883f035d2d06951933505b92b7e3d885110e5a331c56d90970e6a426256dc2891b9903760a181ff01f6037461346458f1a05e43d885111326195c1a58acb12360cc40aa87f102860c6410f806d01de01444a182bb061a081447581bf15b6162c425885113d621ec3224adb8b3641640208ed68c8b1cb466382890c8a1b124f5d10b2222308c4c68e3c92871e3402889930fe215740a18319058e0ac415684670afe14f448b9265198d245e204844e92130a4c0ff891682cb478c481890902c9246e3c681790fe2087c4a180bf13d62b2c2af86af12360d2c7ee89e71f9e471c2808ff495971da43c649eb8fe202fc10f89430f1a05e422787690abe1abc7f649cb801603748d449039816150c48149c588a6140428a895b9f7642140638fe6923738ec71c8d551dca3082479d1e318462f340328c2491d3323c5d18c911dca3122440c143110a39b41008c268fe305cc3c647b18a021fc2239cfc31f6e11cc7ce478d91e61dbc3c6478f88860da428583da8f1b1e3c479821f1c062b6c5b08acb1c0a27ac7018df10f1a271463889cb064619fc79681a31aed1e36702868d028a2204695895b19ae020c18888e91bf21ec46ee83690a1635dc3868e350942195c07386c10f1a05323d8c6290f6225fa474c0830d1a11fc3db87bd221621ec330c66122792206346856f015a246c7508065110222d41f288950cae377417587b908863c6c4744adb9c0623cc10f8acb1c0a05d44f54acb8ece23ca51bc087159527460e4913a8f1f23cc10f8e031bd21e3c5ff8df113121d9c7024989815615c48a9868d1e751e3e10f8e031bd223cc0ba8b610ece38146f8868d0f1e272c66b865d0d8e1e34360478f8f1e05144adc9891b4924ce07082748f1f34ac3c78e031bd224cc5ff478f9a56087c4e28de91c0623cc3b38e050d1e37c42b780ad0f1e0bac4ad817516c123ce4798e00890b3f3c00685f303fe05143f0833d2666309c24286f50bfe21940c849539662271c5bd48f3843e2b6c9cf89d119ae23cc9c78b6091e72b6c7028a37043e0c9447982170a0237c44e3858b1a56212c888915317fe36946bb833d064a050c382870b055a214c45682050396212477e48f393a2335c56d939f1c0a28dc10f8de90a86021c137884d10a220846388df1138e4e8c8ed8d2b0cae36944798e351aed23ce1ae8df11bf214441af8ddd0c6e254c052937f0d461b4c47949d195b64e7c51b867513a22d842a285010b0e35dc42691770f7237e423f807d1d6631c24e8ca370cea264c0a183231b4a274400681ff066e1efc2f99333236a2b762ff8ee693a3087c56d8e0513a234aa56dc765146d2b4e2a08b828d271ee4426869293d727ac5ff490392063092565c65d080528de51b8e0086a7117c1a94aaf83aa38ac4244a378eee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfc26f84db08c20ecc48f870b12961cac30783df08962b4e0aa86d692970ab439388e6923716040c180c5103a0d3c2bd89eb0b6a05541be8321129605c418082c50346139447ec58b1096459463b912911fa246a4f9cdf7015a34c24a5c34f018a16040c1814302da247c4a58225057a309a4a5c0c5069e0294272815500fa0c849c4828111d118b639386208b7b252c2c5434f93020df42c085bd0a2e060c062881d13e6060c0b681430766247c49382bf0fb21c1438588e70c5a113c33a834e8c5b00fc02583dd0c5a1dda2dec581030627ac062881d06fa27cc0b685bc9407178402584de8b7b050c2c083b3123e249c15f87d90e0a1c2c025803f0092239c26f860f07be14042258f85219e06ec2de906c93e716040c1857b13d605c418180c5103a0df4190891f0fb2399a4f8c3830c620f624f5c5810306031440e811502d21a74493c143124e26021d3c5e1184d0e869bb83a70742428a4e9c32b1a29265e08a85cb0bc201ea493c91f0bc20afc613469d8126172a1bec50f018b1604062837c8b6b0cf44e9437d8d3a0df42c089970305124e2c5885701a90df62c0818306fa27ac2ae857b0642050c22d85070a7a247c22584930e06057404983f30b72249c00a85b501ca0acc86349278b02060c2bd89f109c63a5c677803f0dad0df62ae869d0b02060c190892702ba247c3bb837d132f265c63b437d8126172c2ae857b0642050c22d8f3913c21c243818ab9129e186c0c8872b067a07fc14a837d1d1d249e2ae858103060c840a1815513e6247c3bb892714062ae62bd845b1e722784381853d0c361cac0c98cef07e24832501c99718a127ce2c089eb0305252679780fa8d3b1a742c080c4926f4ed44324485822a059c2e581958bc248ca062cced0132156c0c1857b0cfe3f3c1c481d312921ddc24280c513e6145c72184450a6e24dc21340c5a73a02cc730819519de03148ac49f3926a03ea4a4cced03060e2408780fa87133f3c676855b0af6050c22d84930a7a0fbc1f685cb0542064c1c489e08d3b16040c189eb0d391ec63478e0c8d3b16040c1857b0d3a05c467781430f62155c22d853d0642247c4f98e970b72186c1f989e1012625224f9c3010aae116c2bd83210b023ce427185070926112c0ae80e5012600544f8c0450dad27ae0878117028604542f0816906420c34408891e8d3b16040c1816d0f62155c22d857b0642050c29e807707e616e433682031d1e4ed44c987770d3a02f4025803f13c2141c249844b0dad1a7622d857b016e1d2414a800d056609dc34e8e970dd63ce491584e293d3043c19085cb01f6024c0ae852d00f5279e9348271229927961c481c70c41278e07d887f802a024c4c047b18b02060c43f87b0938b0acc16e46fd88c21bf24cbc91f016615742bd8143132e26de00584630859265e48f89970eed26c607d8980932f15742bd81430cea0a7c4cb8303040608041f991e10e22005441f85f3157223524cbc321028608ec11f81a501261c442e083f323c121fe0ff833d0af6050c2ae891f125a309c40882b70016118c388887f0a79265619a882a92a72f2c4e38c109287024c00a492d8642050c0ff8337236a1ddc33a800d132617cc38849278cea265a489c541122524861598c26923f264c33a8776923737944928d249227150c70949099476410440649038bc20c323ebc7d71d4123f66368f31187d1fc602580148f6335c468389b91ae51a4e34a892d1d4111c62c0816502f9004e10f878d0ee623f410f81650f1a1da43b880130d261dcc23885450c8a33f448f85dd0aca212c8858c37037a0d2c0be89670f6236da238c693171611c42b285dd1096442c58781bd052e371c4b38af71b4e1ec60b387131a5a09e2349cb51198e19162a2855fa4de4df2238cb8b17120d0c59840138f1a0d2c0098051068a1dcc0b2831902fa34dc0ff8d69236a31546d384711dcd004e3c6834b068a1dc43b4877302ca0c6410f8d370026157c6c886930a8a1912349c9531715004e3c6877302ca1dc43b480131b222a2c322c9271b29004e10f81650f1a1dcc3b487710fe2004c69b834b068a2774100809d0932279466440138f1a1dcc69b834b068a1dc43b481650632087c322855f1b22087c0b2878d0ed21dc41a583190ee60d1469b86450abe004c6e6455f9f9e19fc0368e3513fa14443d8830d0abe01f411288e901ce1a4c2a28fc5029d1a4e5c58b8915a626c22afc49913ca157c35790948c8b35a40b2821f0f1a191476987730ed21dc43f8834b063201b454589b70d2623a411b81a300c238d44f285110f623d9a349c1650f1a1dcc10f806d15161da40738693029d23a617e90b9059519163b887690ee619146c887f1151623a468682871b2523a6396834b1f6a373489a889f1b9d1fc670a8a8b136e02143f846458ee61dc43b4872d069601b454589b709322794322870d0fe202147da87351f651fc670b8e19113e34fa322c5110f623eac0428db48933068c896823d0e8e39321a1c5dd051f46dc406416582ca1dc43c641d3800a03ea0b2c78d02ca05e464687f10f1a1da40b28645043e23a45d18b4118c205963f8878d0ed2087c0bc88fd23c60d1432284991302050c18c81d313260d0c14781650be606bc04c82250bba0c3442591112216459448189211a1a2d845018e1911ee38a2481d1e313c6) (ReplayFast.packedGroup 6 0xc543c2840525a245248a3804d0baa252e8be8e8e8df71bec186492b802a250c03d492781563532485cd210f86345a47ecc17138e30aa47cc4610df63a3c0c848d98222178416b486187520e8c7bc484596e2361c6c68d8f108a2d1a42fc54522bd21162b193009057074c8bd47d99a5237fc4928dee8f4b03e436b479f8b8e1bf2390c52b10891c6e08c811103291a760d191728ce32a540c846698d5e21922ecc75d0bb118ae0768e128c17156445045d990ca23022d4c56307ce10ea296c5790e4a3a0426f868306f210fa286cbdb17c6271c5df44cb9b42271c68a44158bd218e21c4c1ff134d0b9656c8ad7113e29d214fc14715f10086010906a832b065404b801484e31744544424b8ace158c51a422387c20f6c2f383768353080c11f40dd83fe092a062c099005719fc21340218b02060c010802b018a143c33840c5804200ac46c84e10126045c4478d60805700843b285810056060a046c2bf132500ae1c4802100561c94549402b8b02008401581d5018a023406e83b302b6145c2278389068215e40a1889120ae253c4d4836715f211844a185b512160f74286883f132616a454940dd804200ac0ea898101ba008411183891525031667680c510562522046c0210b0200ac04687210e3614042bc8143089e06a4049815b07661d74527899304e2005440e899f136d09c60ea890b009601241ed869b215242ec83690cf21a2427c91c85d90c16217c31541a9804200ac04681d506820c840a1898102ae23f406ec0dd129102360ea8579064209c426f84dd126a0e0c1c284611286293c4c08993049a1f64133921e80570e240108581005614040c18321021e1a7408a8669011a093414f87ff05ca135c26686e90dca10540d480fa882b0f841b8818712f62ad2172c6d5112109362f0823e811b045c34e810f10c214b43c28996805716040c183890a0203fc0108579028616041a0810f1256039c0158517099a130426588910aba4ed407d80c511f22b0c22783b30d5a3bdc1ee805502721ed4427892680d71bb4558402b9256045408b869d021e00841a083890a020c840a18581094e00ac035808d0e361c8407d85e11dbe293c120408d8d3a043c3ed8415132d01ae08785790286134426b8383112215749da86ad11f203ea015c15f02961604106845123ce3eec20a8f85002e3f9c01583ff00d642a4046879f23da1e9405882450d0e41b412690d305ca42ec1cd87d492571a744c049278b0e158c5544861864221840ae427189be224413881d491673e1c7c586b71f110ade15b934a9103293c89b487f8d4a22cc353867b11410e262c08183004221fc2bc845b0a1e0e244a78e811ac10e261c481430af2157422d853d0a1e0c844c0892b068215e40b38077123613841f98e81264e3a3a43fc58103060084440899f0aba15e40a1894b136e249c0ff887f13d2075243fc0b701ba21fa4cfc66d0166264a06ec34101b9249e440892b0b0200843b288811296113c4a48f2f124e26024a5c76519da20ac4a4892b99de3582440c5810306008447c8501110123e640e857911f21a742da48f98642050c1a081ff152a26442ae898111fa202447c8890910316040108765018a113c40e8881124f1a740aa894312161b5a440c0210b0203143b2844f0b16213c3da82230d0e20741a0855d0642050c4c080e711fa224449380ff022a04e444085e100aa0a9c76f82410a1a07ca493c1d5014a249c495892da09640da495c3b30b02145c0a183210aba0d044c088fd112215e4052891b06ce14f4230892707ba20fc286860d1012239a493c9810682015448585bd0502220248dc64f055523f638d8721149e22844048e8e818b20741a0855d0af20c8404c8ced0cfe3f3c242816d0e16075410180c511821f5a35ac4e31e823a3c1f946718e4a35820d4c183068219dc19a8ced013215e411180ef090a075406284df0e361c840d4437d8232044400a41a99d66050c1be88e703521ad411e85f119c1088e1a0857906423a043928cef1436045c111867c8cd319a433888c10d9222423ebc4e309be4eb429b8e428043008455980210fae143c54047d7804223f42c08a93125a1f5a47ec581030600840a18581123e1c143858a930672045c4a5936290c31a740c147d78aca2aac55487d714d9202618388088d6b06a47268e7a8cfb0ab4173466f8cfa19bc0c84195832a00522d2c335017d10560b38182869f07fc148823884bf03ec28389e0818b33b407783210286097a010c3210b02060c2bd80c5103a0d3c04c8ced105212140108171060605b633f8fcf0fb20902010c0c5069e16040c1881d0af60c840a1816d0042097e025825f0bc22a52010c5810306031440e834f02da026449385810306031440e834f02da029404c882919da0fd41908143041a129c01f867f1f9e1ddc15f87d90e0a1c2c35a892b0dca3a3c20a82810dd217dc3d1839507c2139401041998a8247da010c1bb0b7a4e2401081990f9e1f4c8cd91ed10ce21849f785a524b2432a12fcced0132156c1908143009622142f083ef1dbe090433b867d0cde06441c18451084a097c214437d99da02641838e6d133e19dc153434f8b02060c1be857b13d6031440e834f0b6a246c0b8830102aa0c8416281a30a0223f248dc91b0b02060c062881d069e024c00a857b13d60df40a1816d0096)) (q (ReplayFast.packedGroup 6 0x36e0318d37068a0a7418a849901b60edc625882b0821036e2aa845b2756126c06d874704991c6e0d486ac8cd30104022907a846f00ac0108345053a160411b878319de017433b89d90e3621643938c0b10ba05f202ec05d1f9e1c6c42c87270cd2064a3c1c2370b020084015877108b60d1414e8315185a032c47184510a0e33e41b4878303023a3c5dcc193070618c41ef4237805600842c082370ee20a7418a8bb9089e0a7406587db045231225f7c555149e1d4432a81929773114c06587db242a251c17181c31891251e2aa871f0e4e293c20a875105a6080c0c947db8232312211bc02b004216044a38771068a0a7418a844f019648543b485550d5e12740aa87971da6056c0058201034608dc18688110ea112762aa850708b6127c24e874717720f8431881931d2e080c3ed86549773408494881f4928f00843b8802b00420d1414e83150b02114c61a8d3708a6032c22d8555170e05f40aa80930a1e0ff4384870306e6127493b83f3128e3a3a5c3c57b170e14f2015c0210b022ee4015897b853a19fc7e78cef068a30b40be8ced0932267c11e939d12f606945ff405d8e4a1c6c42c402b977200ac010858100ba2fbc1e983bd00be30b4625819502e633b423180ef22f630925f7c05d177200ac0108581185a145c22886771d662fbc0318c4b03a633b202ecbb90056308c010829d0b0230b461083c507720f443f98c711f9e156433f91591cc214cc1f787d700ba2bda638cc2d18e22b6a610c58100422ee4616829d184131c6630817d021e1212630c29d02e633b48bd922d009a4982611cbb900420a740108581185a145c610c5011dad302e183820305c22ffe38f8190927f118449f482b8af620aa5f7c3bd20bd2ee601087710b02113c01546f98df208d44c9482b821e178462a415b916e07b4318917e80bb05cc4158980805700842c0805d0056056a42cc2e317720b82211c29d1f9e156433f88590846163429b85331216138c38f872703221a6c0d288b697730acc0e1819491d3068c4744adb8af20d1414e8315116e07d43f981a510fa17640e38535124d2b4e8108bee80570a7428b8c2d01960f340154473877e11ca446c2e305c20774446495385c60b843099049060e0ad4527823a921749a45f7415b82b621163b8802088e70f048c1415b80ba160428b847302b631240e1811900be14861c2805282b711cc03e805d0b02145c2728021062a056c587817302aa162c42887af15a6015402f8493019e250c4ed92990a41056e239805d00420a742c08d37068a0c5426384c102b605f4769810f013a17840398769061a14f43a6841d0c9721146b18d65137234121d8d18b116d056e0ad927701260a7418a864b07e6080c1d8899e88e70174010829d0b02145c69b83450196017c2398cef02fa242c24c89e30aba267c1599295136d242e18a84cd022223644ba89e288e701742c08021053a13942398b0f02e6162c425910b0ed2126428685430a82244c4a98e108a1b1434488890a8a430a1c682447380ba160428b8021053a032c1e683d7062a133456d8af723ba080411f912d0e8e473c5dc852108e52b6e14e80cb00be05cc2084521818e3fbc39a8ff080bb00843b880210b02308402e4229870a070c029405d97fe0e5425385811816017c6118c4900ba140485d822915b6473483642298a023f9c010829d210a16045ff8c0b00be308c6248d37068a148418a81731286056c8be89db1d1e0c344db82290af24344357869d8d72434a290c05d0b022ffc605805f1846312469b8021068a0a7418a8af702fa002c100857b0a4207a411d87470d3a31567a286fb09b114865c6923c80bb16045ff8c0b00be308c624839500420a741c183b7078640842908501046e3f9c842906d2152433c8688035048e174c35e805c98970d1414e831515ee05f4100807b0af644b47a287da989333bc0be894302aa30de088899a986b27a45874bff804216045ff8c21984230b604b809915ed309626f84db0af239847e74bff80420a746058bff1822018c76985010232055481b812720212ffe6058bff00420a7461280410086137c28092791fce434c85d900f086e345a612c0631815308e0108c21853a3046280895a9817008414e85011eb12ffe010829d24d2417c5f7c4150c2207d249fc71f127d10560fa841503d92f760fa81ed0bd2216a5e6c5e1088d2f2e4068d09251214324a9cdbd2512254a5dccdc9050e342a5dbd217214d249e47c84e281532edc0548926976f30640568bd29747002c79788d4971b474c1ec4b89809200fc0fa4b878af605c408a806311aa01cc0654b83852607fc18a90e5214d259632181ff03ea09cc0e0896510ca3b640c84b719c662f425b0c8fd17a123c67b3813711e114e629c86fa96ab059c0be4b419682489a5a8c1ff123a48cc76c801496832d0486c86bb21c12d0635c86bd21b52c3e0be834501992be60a3911a95ef05f41a288d495bf05f40b38f3895b7408491284de95af3b4c0314a1ba3d2161442591651f362e845cf8f31175127be8058127205927ae1988315080a4b444f59149228e24ae96385d487e3080c00a83f1125527ae19881ff17e2101400289ee93d32b4c06549e1a0223e1409290368d574ed435549a997522e5444f8ba6934f0d2c0104997847e17bc11c497b81f61c6c75b494f8662) (q (ReplayFast.packedGroup 6 0x9cc171438f826a3d7a0e7d21511c505660e492d0805700843b8862d0042121405f8173028a4664797834506960e3c0ac802b062a1604227867f1f9e15640e785071571073e05285810a02162c425884d22161ee40e7807d0cee4e241438c451602311c2b186ab8a8a4bd20e7c57b047a08fc99985e1039e14ec02587d70e26319462e913d18cd16fe43288c106b11216010877100420d141a5838f005616042278c2d0b7e15ec5d184848cef2c4423f8c88871f0e3c05f802102e6466401593111e5e056428086d701f2141c496464b8bc631e231ec3830c1e137a297c52924f50e3e0108771071d130696a871a871f00ac1c78021068a0d2c2c084c1185a104429785bf82fa33b4236c67f1f9e11b411e452f8a5e12162428170898300ac31e85bf0a0218b450d84c08b7f150c2df8b9e8c7b0e3c0108345005615ec3ff81708b2b15e4740438f80420d2c01580cb0b020e3c0be876923d214044f4858b0fb6212c4a88c671cc630f21c7ccef0ed2317463389c7187905660ac8581108a11420acc5810056056405f857b004246640a28067062a140449686d70a2e16548e1838f0ea23f3c31bc07726e517ae095903682b300ac03380210b0205643b884508983311462787c3172905660108771134e032c03e8021068a00ac2c086410bd618b40ac81450af605c42808f590a2e13042aa8b868c5b1da4010415982b218b42df925082b331ec6208159173918b64d489110e6e283c62745eba10e3e1c0648fe885af141c5dc402b80560b5c05f444b8b16215c06742d78056059c01085811a6e0b5c01f8345053a0c542258f2f017a17845e6806f047246d40ed8a4f0b4b1c9c17144918cf6302a225c02b02ce15ec2c08d3705ae00fc0108345053a0c544038f2f017a17845e6806f047244b437d82351e82137423984e285af00842c0802b05ae1dc422580bf046f34dc22d829d062a15ec0b98167046e141c67c8adf09b61bc430d8f2f009619bc5e64237846e251c48593ac889702fc1a9cd3708b60d1414e83150af605cc0b3844b0a0e136c56f804b1e5e2f342f09217047244b411a80f70e8e3d0425083b506a5112e0b3857b1a6e0d1414e8315046e0d4c4a3895286a7059c0b98345053a0c5445b81f5034a071490b85ea846f2b4c11b93ac85af00ac010858106a60a7418a8d37049a19dc22582d70b4a05cc248863717121fcc5e680fd133516962d2817c89230c5414e824d0cee34dc22582d713b23cbc5e68049171225e45ee82e310ca2412225c24d053a112c28b86371cfe22240fa444b91160a7412686770ed60c5405f857b1e5e2f340258b8909be136c31782d988c21caa126c0bf05b2093414e8315022e3cbc21186af0cfe21945e68049171225e417186351209108e08b857b1d021c9461482e3060e01244ce844685b3093421182d902f9108e08b84510845093605f829d049a222c69b8345062a15ec0b98f2f01f2112c23984911f9e23a4408939d1d2e309c27185e111f218d45c444918af60d1414e83150d0e2b6c0f686310c6a068c2ec89268897112c7e788e91cc2280c43a444b8af61a1c0fa81ed0c6218d40d188f90bb21372126c51704990d4e1a9802b00420d1414e83150b0234dc22589d90c6e2e240fa849105ae071460591b5061a18f41598446892300841a9844b0c6e0a743f9802b0ed602fc0b9864a889716041a9802b0042112c05f8d37068a0a7418a8173022e113c90b84910c6218d42f5cc0b236a155e527823e89233cbc1a2829d062a2e241d883830bc2111c8da8a4e889700ac05f80210056222c2c08173089e12421a9c02b0042160469b8353089602fc4ec8315053a0b5c1a28173242e3cbc2ab8b8903ea17840e28447236a18f22abc6d90c5e302c11f42d7808e059c8ef8ef505ae1b640fa444b80421604015888b017e05cc22584919e5e1e921a9c5810a2e00ac010829d062a09348cc82d902fa485c2bd84991216137c26d871f0e4e14ac52787511d7e486a16cc173017d0936569888b09be08de16c81f50c1e1052015c0210b0200ac11b824d0922141c02f819500160d4c57b449180421dc41268237005600842c0855308b634dc6168451082214f41f78af7082214346768491018914363348062882319fc748424d80421dc412643fd870618b2126c3fd19de08dc015845b00420d1414e83150b021044283805f1a6e05f46248557111e057415080f1049a08041f885eb236a08e40c881db0b321da41c187271e3d10461fe8cef046e0154015845b00420d1414e83150b02114c8f3850d09ca162c69b817d10a2155c3d7806303860b8c16e87250e3e1c9c26283070d56293c3a8823f082201f44ed80ce8a1b018c0e1866905c60b7429985790e3e1c9c18386af17dd0ff60108771046e00ac01085810ed20ff4272856d0af605f40a5850f12aa14342a18dbb0b16212c8858bca8adb141c69b855508b60d1418a853d23ce018c5878003000a011428786b487fb00843b48581005608dc357844f0aaa0a7406d85330af605f40a5856d00be25543c1815507fa4eac3a385fd16811e0e4c082a1040201ea2b6c14b08b615540318041008a137c4aa84110ada264a208c7470e12452c5a040db88b615543b4866900c6036c26e907b0c360edc74b849a81b734dc2aa845b0a7a19a41a2831501b601cc46a894b07e5) (ReplayFast.packedGroup 6 0xd4e10186ac8353070c0e28315065e06941aa88d91816190c186819105660fc40be418f8086024c0e2802101b600ac2c0845305ee49a408d869b0ed218e40abc021053a0c54021832f01b600ac2c085e30c96264c3ed84fd06c22234138871323ee092a08dc11b116d024e010829d062a010c19780db0b0207b40fa81a5012618c40ab87db0a4231220abc1570e3e064452781a882af3bb41b2855681270084015858108a60dcc8a582e305ee4dc43b491d70a02162c425910b0126150c5628ac1158e4a245194093831e09c2021c0db017e036c010802b0b02024c0ab8ecd03c63b3c1ac8043089e46c42838ac304e2092c44f8aa084e329ec5148a730bf629f20c7d1d10496063c484424b95ca2b4451e88cf158d010e021806282af024c06d8021053a00ac2c0815700be113c69b817d0c5a1abc125855d04e2141c1eb81ef034a068c4cf89e3136e1314310819108ca1d1c5a08aa084e318b43578021053a1604227802b0a0209c2125c62d01b61604049815700420a74227817d1a6e0d141e183c1070607bc1a991b082af024c0158021053a036c2c0845305ee015410684a702fa18b435785010b1609c403188510a2e00a440f845b0a1e15b429984c502ae17dc4f2862303d20eb41d781bb03ae1f3c35891ed070246ec8ab41578a2e114c12581ef200e0ddc8e18a6902ae473c7f4824720dd0dde2ae84a313021d1c0c982250ca9092e41f86388127024c20a80210b02113c81083b10c2645fc026863501b60a740be862d0496141c36b81d302aa1262125c02b07b6137c1ae83771d2e23744c98657150a092c2a18589109a208488a8a8687630ec428383e0882b008414e81ed034600ac53f427184e229aa1a9ce970df21caa049c02b0b02113c06d809305ee4084010829d062a0d4c40281a503ee20fc90d435386e64a141d042f7957a2ad45378ab7119e28c208dd0070741024e010829d03ea07b40d2914b01b62b4c20a8bdd0a6a16e42c0844f02fa14042ae811b09be014c9d685170a661e0c04987970dad046e0158a6b04e2131c93b89b707e6000c08d4271a01e3f9a06dc021053a0c540a2833301b60bdc0b9921704e200fc0318ba3084617845e686af0c8608e44cb912d0cda06440ed859907f90bde06d8021066615ec0a2829d062a05cc90b827106a608fc89686fb0cda1d3417b4353807e2532138c5810042036c199816702e60d4c2278ba30f49036e01083330af6051414e802b062a16040b88cef02e6043c08a836110ae113c3b48c270d5e09c403180db01f20b9447485d11e8a204442c40db8a0e036a138c145184e09c40d1841d152a1fcc0f68613149d09c60a28c270af605c408a810f19de493c7a28811057216ec8bf8415093a09c442cd0190e6a405a42bc021066615ec0b88115021e1782422c1db0dad0b6616c84de90571cac74b8a3e8fab158c830471ba0c61f548404203840639ba321c32f2369055e39b873d21d500ae010802b052607fc2c081570cfe429c42e86430da70cc40ff83151a6e30b40be89230619190e0ab80210056160433f90a7052607fc42e831504760cc469b8c2d02fa014405b81670af61d2437d8af91db207243218273142e1a6497f896512e1190e0ab802100560a4c0ff85810cfe217419883150476429c69b8c2d00a205f405b81670af61bec3a48af91db207242e186d30bfe190c03086d6839307fc7e785591e1e17cc38889371c1206444f38063275a452c0e081f482af00840158293039e07fc18a833102ae46d42c080510b4e072438d8273037a11bc5c1471b8b02008401581570526073c0ff8315066246d40e4871b0b4e05f42e186c90da6429c0aa91f9174a046436b41c986620a4c18a840525a224740e48c488e371604010802b02ae0a4c0e781ff062a0cc48da85a702fa113c2ae86cd0cee1d1c52781cb035a170c48d86df8c1a49dc91e4677804216040ff8315066246d42d3817d0d9a309c159844f0526429c237867702aa47e416a8ba50dad1b3614992d10392226a2d3c17319de045c5db85a5949e06b60e585a482af00840158293039e18b419881ff062a1604028884502fa06b420285c308de02948dc87850092429c11c8b83232208d40ee81c103b620447a086cd0dbe169c0ab84df0a0e0ec20abd23d06ce055c36b45a78b4e463c1d084df09ca162c425911117ce38cc6d846cd805600841498051108a06b420291b90662073c0ff846f214e0c5411c82351022170c5c181db03820774024862d0b0205f437d844f0aba278c41585a7231e0e8424d84e50b16212c88589511b5a36c430cd13f21f106b6422802b00420a4c02881cf0c5a07fc18a871b0c3246e415c85b322921b2436690a7047647e45c481ac8c331604010802b0c5a0a4c0e7871b108a05f40ff831525a23cfc30c86c90da6429c11d815510ad186696886190526073c38d8f3f00a207fc18a844f229217d4527823b10af285c36b484580420c540158293039e07fc19880510df615ec0b98845085b101405a8bb70e9a19b42164845804205cc2bd831500560a4c0e781ff0662014437d8845123614f43a68bb6908b00842bd802b0526073c19880510c5a05c4087871b05721dc48a4482b8a0e48f238dc33103fe0c5418646b586620a4c18a8405185a05c408a8b508cef12140be89430392281a242ccef022e)))) (q (q (ReplayFast.packedGroup 6 0x3fb21c0c7690041077605481dc8453017c114421d86421962047c2890439005e00b808e85830b0476f4377863620221b3c4e712790d6e19789dc85a30b4479f4359800a004a1a9c3b720bd0d460ff89ac85ef0cdc1ad42db8c9222fa05cc4e70171097e27787868473001452f40fb8d8e337205ec5450a862caa010c02125d501ae2c5884d0f72367c8f28b488057021c1418e88804341ac015806b1a4a37940108cd11bda1b9c553406b8b0241ac2a18239004215742bd814501f6116c287853d00d60ce408b8cef174601dc39880bd07e62604025866704be41ec8e1899281f741ac010806b067233bc398898105b62e8c07d42db86720c9442982d780ea416405e4239a0d6008401585810d5e113c11c82db1a4d08e615282391a6234bc536868d047e422a11cc2a505ae422c11c8d3880570c942bd8145000a01ac740802b19de2dd439890791292260216dcdf5113e37da16bc6910d2a382a15cc0ed1ae909c605287d4849b13fc4bf824b8a861eb43d7882110a2148a035c06b152507265678a730d1e2b42035c06b000a07241128765047f08e46978289193908e6143828319b508de69382871be908960e487650e6202942c082a5089e3ea4445902b044a08e411b87ab1096034c096858a847332740438d24846f45946cf8a01010e336a112cde5010e334a101c68f1be907de6f5828919a101ae549800500d61d940e4c1c90996076e8ca8d308393132c08dc50113e633747ca8dec80d700142538581054a113c835814325d61ddc9bd868703aa157408d8d391fb2418c0ed839503ee1c6c840881322c62354112828d0766140483e908500d607248f78fa883b7001469c82a50b0214046b090850a1e145a08dc00525d6160483587770aba0754343937b0286113c152811b03b601543ff88d503ee0894101807d03922584280906d1fce091c68a42258aba0c942bd814308b6143c283853d00f23152101c9810aba0c940a1922d18220f5c93b80791dbe07ba0fbc57b0706134426b853d1122193c35641db8aba07542bd81430196076c0e483db0766116c91a85ca839313340e4927683b715ec26884d70a7a072682b88908237001415285811ac2143c28b85010e823d62028c8851301010e03181f4800b00843b8802100860a4c02882030b0218b42aa80210086001408d8331052607fc18a8d3702fa46d44af844f0cee1d1c52781cb035a170c11286de82370cc40ff8315028a05cc8da85a70cfe07da015c1170e4a1382002c02100860a4c0ff8581000a00ac4af817c805700840158043000a160410187690aaa113c198829303fe0c5469b894f061a07248dc82b9102216ec8a485c308de2f14024823923221a640ed8501247a162c28383671096046c8858abd157e18646d641c985260c5420292d113d6451c8a487d10bea211479640058406116c010804306620a4c0ff83150b0205142bd82370cfe3c3c6138fcf214e3cb4381881103021ad404b85cb000a072211bc0210af6080c0b9814508b6010c1988293062a18b42aa853d085a08968a4891b20ae2472101c02100860a4c028802100860a4c0ff802b0ed229fc1018fcf1e1e02cc9ce86a91dcd080e101858102fa00ac0108043040629fc19881ff062a050c36691b52372278c33b80470b49080e015802100860cc40ff8145184e29fc4918cee83ef1b4c85341dd94fa28f40578ad083a7080c35941c782d62a1a0d4c61109b1056e34a8a86808700843b8804282af19a4030404380420d2c021802b0c5a056c0ab836101b5056e5298a41149229542a1889e82af33b404c846c81b7294c520889f14a9031634789de81273d04481405d80ba09c4125889f159e0d44562405d947628a444f8a3c8087017402180210b02024c01f829d062a3cbc33f8bcc812702fc11b824c80bb010c0498021065e160402e897a8127024c06d80430042160402f819508c6002c1a28c2d15ee2e8c67680ef22f603c43b4867f1326398406284e309be0f4c20840c5877a0edc06240db8086024c010858101b60a740ab86af10ca19fc7e781dd0352068c30581c702b506a67e781a9273a074a0eec36905ad074e8bf800315ed06a67e7829d19da257c10081a9038e0a849ce41a9a2fe064c0e94157868a408414e83150af2266443e8adb038e18d40ee83530b7d036e02180930042160414e8315068a07b40fa81a50c62036c357867f10ca3f3c0c981911d2e1bd40ab81a90a6a0c341008af683530e141dd83b5032a109c1128ed882af156404c8c6102ae137c3eb85331c85055e1dd83b50189036e14e83150bb20d6461684c08127008414e858108a2010c18a8c2d0cfe08fc7e782010f462bda021c0db017e008414e831500860cbc06d85810126055c02f8d3702fa31240fb81a9038a076c11c823d11b212420d4c29d065e017c624818f035206940d185990ed21abc1fe819083ef3a3c15983f0835307bc11e8631149d055e049804302ae070c03141578056036c17b858108a6024c0108043065e0a740c781a90e261c9c39286af149e13f42c5884b2216055c5a08a3b0b462b920abc0430e4a1c9c01580db05ee18e434d81568353479c171418f8e3e3bb2049c021053a0c54021832f01b6160404981c5031e06a40fb863505b61f6c605823b0cae293c00f91b485b708e411e830718161d1c52782db0df9) (q (ReplayFast.packedGroup 6 0x1ac05e800100420e0424287690496150c4a88da1152619742ee80871d522132125c769049512162c080bd0ed206121c0c725090a1652125c005197d02f603580bd000205cc13040bd80d616041c084e1030a00040108087000a057c27180a1017a140432e82890bba092c068884d014a1ee467783f089c7021c2b2826f271e212c4268851221620843d784e30cba0a249d180d1014a33bc5a644e38aca2c44273895489c30e040358581030a0014000802109c232f426c8ccc89c30014010800104de212c426910b1042138427f808509c64e8c66184d9196513fe2b28b1715fe139e08b896689c709bc42887af109a1ee4425910b000a150c042822f05d218fc87c86b901a202946778cc289c332ec26c8cca8703000401084e10702284c13885de8703000401080050a860e042b285891096213488587b90d8e284408b8967141113860028a5d14b2296c26cc14519de045c251c35b04d2420a035c4a3000201ac01081731ac2207462d87490532157408884d90d421b2445044d9867a4e9c46a406b800a128c3b8806a89470674010800107fa157467780b5022e15ec19e84a3053206f4262829f0b69131648d84c507e5128e000817318a10ff608b857b103a16d2138c5630aca37da0cec5810ee20612035c50100d5044614c86a31a650416150898080030004080c581014f1da40c140018bba135c0028543109a208400080a725d604045de8c2b010e197426c4101814e0004428887b0f5e213441087e70a8600840808105010e197414492fd04361b1406a81970c4601545f58ba1037a07ca082c1010042001426b8001109645945d78b93052e2ed405d868d04e10406010800509ae000405392b502861594425910b0b0214045dd855d010e2fcc5d3829712ce046422780bb23f2464493b8fba817706f41a38279040e0d9439386a8814f0004428887b1096442c26b80051476289c51e8a350cba44f43468c94800316040c1811109ae001401080a70ace21344108543048a000405d8dc509460f9c51b40bb90a221ec3d7884d104202ec043865d05124bf406886c1190e029434187f681770cc44259165222233cc055906102c21a0c07f8c3b052e06f4739859a8003159c42887af109a208442591652222150c7178a051a060f9c45e80ab20c216a404382f102c2033c30184030d9604140808059033a21bc00040a79096442c0028021268a168c27086011096444471980a71c7e0404082884d07fa1a1441087e70a8602ec25141118b02060c26b92b5062e050c0108331109644442b384e31546295414b82df09ce044408c82d5061a13f6102801489cf06f414b8331109645942cd8dc1060e029413b86830faa2b4216fc1bd26be0b7c07f89f712f9138e885802109c22a849448a9889c30d2c79b44d9a5fa306226bc5810f8d133619b9208899728440438b16898b081c13b40fb81f62d92251c4a319990ff642687b907f9128e2fd8cc2883b1b1c65e42f98aca165c3aa423982e62de205ecb9102e630aa019c13d05f24df2010c021006608e4538841d017a05cc3b48bc71a860cb4280879d1a7910760198239004210743b48d42883b00cc11c84a314e2107401044a38066001411c8c9f14e22cac9c88d3c883b05cc5e387c31a7908e620e80330042131411c8491098e05cc28c87691282303a11cc4cb0472271c0028581089e38340b98ee5094508e62658239158a05cc0fd82851466257456044cb8a8a0d0c5bb44c78a8a131a262c7710041119608b817c8847045c007441d804200cc0028465083a160422784a302e6108c00284c10922131444984c78ed22de2262c005093913065608ce30abe2dba251c0bf181a301c5198bb3051202b41a58fd888470cac211863e893b1da467544918ed22b1a20ec02100661194248849d02e6008401984910946001420e84c111261dac5bc44c18ed633aa251c76b158d12763b58c0e8923119401980210922301c4e38a32892314041958565000a407434a8ac119c64e540b98b6e88cb00cc1948907122202bc56044538ed2387a216c7691c1d108e34a87b0883b1dac707441582e628f2124c5630aca3062123c2470b8a3f641248fd4876b0ed41f943fd92aa1b1c66543f196ae1b1c66643c181e600521ddca210d8e29921d7c2890cba021c97043ad8b8e391a1c0ca2314ce02862808ff680bb0284511808b14cd00ce00283810a8600842c087710d5e113c1dd805d0a02162c425884d2222442c3f38821075a0ebc1f8803306960f021f8c9db16e100ce1d8868d0d0a1a2471f8e330b46029c6508033020202ee38a80870512197410d80bb08010f069a2908b17a20a245d543af913e292c47e43ad817e1abc1d681dd1fda0ebc1a58cab05123f621ddc58100421dc422783810d5e00140b980a3077614042b280050b16212c42691650f720f0420a83f10d1a0d2c1fe441594f62cd49ca8ca887fb422c7e083fd0faa2cb40428a7287fb02940638cef14d50f0642687b91096442c2a18ea1113e2dfc3638cf087771abc1dd83c11abd0eee1fe834b0822422c7d483bb010e340a208c283050e340a1feca2314ce16dc57243ad875a357a1f8cb2d0d8e32821e0cd4d166e1e6465543bb8d221a3c5c085b719e50ed6329830c87632f243468bd2875f227c348890f18310eb661590551c5d091e8459073048e) (ReplayFast.packedGroup 6 0xc400080090f1a13bc2a192eb001a24bc02e821d1dc230fa02ec71913a610d2006c0090062160448f8d610cea00040a1832125d61e3419c805903fe0a5400691b506c6069456e405984de212c8858ee11a0d015e3468aa8806341ac004c009006205cc3b880a1000200c40b2805900ae017406d8dd517ea150c27785610b0a21343f392bb05e20ba40478ccc81b7150c27785610b0a213441887e7062e050c156835b182a07e406d8bbd1856307c043865d0512086c0cb8e4d179e0b1206dc32f0a8613bc2b08585109a1f9c42588372222218c95d810705d203a40478cf701b632aa074c107065e15842708e3701b70a5c11682de80bb150c27785610b0a21343f38c971752017461d40a1800200c40b2805900ae1dc40b9854309de15842c2884d0fce32f46cd8be300bb0ebc95d40598062150c52a8a91000205942b084ef0b06212c41b8aa3055a305456c8415020e02f420f8a7d0e260bda02bc0310a86015c00081650a7e016418b829d024a157a02cc17300b9015e000803102ca015c2a1805880bb313c05e8ba880b335b427785610b0e3164425911102e62f8c43186db014a0d4468940578a8600040188165152205cc07440318002036c075805d0a861dc411780a117222e2c4808b210512158427791fd0cba124c376884b109a214402c8057106e1f9c410887b04364bf420184010c4e1b140cf83e907d617e43e791ed0ef61de40188717020612ea050c0a119fa158424086ab109a33dc3dc870d1e1a039c93583f0845f2d1c937841c81d7150c06d835909de15842c2884d0f7203ac6b68b57062a3c340738c67053a23a2075c7710a86036c1ac84ef0ac2161442687b9000203ac156822f053a157c90c9064845f2c4c78680ed01ce092c64540eb8a860d6427785610b0a21443d7884d0f72160462c829d02fa03ac5a380851e1a366c689828711e503ae6d3919d1dcd036e2a180011446087c240884d0f721b1c5338aa30002087c54880e90ee20c54429853f2432157c06d40e9947a02f429f8a7c801303a40b9877101d608bc000816504de212c885884d0fce150c2478009175e0b945f94009800205942a1848f04de212c885884d0fce3b841dd8565065e1dfc879868307f2259c0de829704ee09e41028731001226021fcc2e905e209bc42687e7174e023c5c943bb885a2f44172c3af21e508be3b8800102ca09bc425910b22ca21342a1848f0aca08bc5f9849d17d508be0b2831702860cbc11781ff05261b34613864305661dfc34185c30092072c4a18880845f123c770831713520a745df8499024b055447440eb82e600042a1816509de123c2b285870ee2212c8859165109a28ec24e8a3481d313fc2a180e901464ad400081250a0e03ac2658b17160a1dc42ab8955052e0a2439687191f6903ae09285430aca13bc2c385810ee203ac42687e71096442c3bf8ee121e61a0c17882e9011e2c4459a829712ce06f45aa827881d7150c2b284ef0b0e212c8b2910b01d62132092c5430aca13bc2c3884b221621343dc9165024a1dc429a83ba824b1ee418c86c714b2296c1568853024a29843b8870d1c6a0b1c3269188824b20c43dc84ef0a86115c076847f275e0fe423b40eb963e127458d40e989fe159427785430b06212c8859165109a1dc495a8333028a0b9429181ff184e03a407584af12a903ae0ff83150c86324c20285c3176e072c52740e98aca13bc2a1858310a21ebc42688210f72212c41b910b010a08bc78682e901d203ac3ad87590d06180420280a5016a02dc5db80cf0cae016c02b81252746100c29283eb096e482c46f881313061df2291c4ff0ee20b942b284ef0a86160c4259165221621342838523113e1274596455f853a1262291c56509de160c425910b1dc22cd2283c56509de150c283858285cb150c172856509de150c2c1884b22ca442c426853f0a4514d624e8a188a472a3c24e8a8685cb159427785831096442c42687b90a6a148c2af889f14d2139c78d815105ca15b6073870d1391157e7708a7a8aaf255444f8b248a6b2a8444f8a6a8a47288444f8a0c8a0f212c885884d0f72139c11744ff8002004a273c2e921e5138e38c80b889c330ac05e8d5e895f2d3424ec74507ce1a3489e90f9087212bc179878089233b845e0448f865a4aea229cc031a6202f4702442d9dc22eaa1fec4f50e3247da05ec329257500863468e9a800302f4000842d0042114c6cf83fd1ae1114e2c080bd030510b683580bd885a05cc22987690179114e010842d0ee2000424781730aca114c2a285dd1096442c24e445388a6001426085650b12212c8858005227a1c4c248938f093b2d2c08b89671611124666084231961123e0008021085a2a5c26c8a8488a715940028173098d10b62478001085a1da4607442d80021dc42478491000a114c2b385dd1096214488887af093a0a242168f03015604ac0b044c796ee2b149c78ce8891f00143b88021000216043a98565256a050c2478c0d176628cc28082890b1615744258b9f22160a5c5f489670232113c05d9085232249da247c32d00021dc4010848f098e1774425910b21f22b043e68db2898f00043b8832d091e00842fd8db31b8e31fa247cac5091e3832242cbb308d60c440a88c090703039c125c70d24d502f6002800119d62b1c28084c716f201ae328858a8003))) (q (ReplayFast.packedGroup 6 0xab4429821b1c2618ac235912719d61bfc3678c80817b38642778561020e040c5bc8d87032e244c70991fd017a115c4258d43106e12e438982f71901040e2a284812576213417487b91e36054470983811b0d03ae075814104c103ae0758173000200240a081031b6a36e408d85451695046e00491fd1096442c38c913d1b65040e08180eb028205cc004811b09de06942a287190b16212c885913d16dd0696004811b063247f4425910b101a069442982210e3244f42604221801214fc90c855f1885086e71a870d0c9a0b1c11a9188834b47f4425910b0e3244f46c0419f8aaa1c34594411b9b0a2ddc240884b22161594263853f1dc23502081c0010282002470b80eb02e62dcc54585650a02161c6c1884b2216203469f853f043e4e5467240eb801200040758db5001219945f440eb828203ac004810309de19942c580091096442c38c913d180d040e3328c0c81d7067c0a0800901d6069408185450235040e081848f23fa212c426910b0f7220345ec8bc70a7e12120d2cc0d16ee151424741418012086c0a081a5122636ec0cb8d86843705040d2821b02e644a40a0821b02e600246cf8141043611241104225801235c210dc141000200240b287710cca2fe20d2c009034a1dc46f641a5828215943a280090002086c0b284ef23fa212c8858837034a05cc6cf81970e3243cc3bf8de705e6115c97c8f51085e379210dc0090002086c110c00902e635c210dc165034b123c3b88bf8833f00040b24141801205042a2877116b503ee07d87b68283002495a8141033e47f4425884d22161ee43b88ded16b6367c77082ad1a4a2644668937d154d067e3b88d708283002400087711bd1046e3328af282072de42478af281f720dc97140dd847e34e2050c323055a3a3c081402b8636214a004c0dd033e028400485430002160407d85010b162134428882110f6046c2ae8765089e00ac0d288910d061a9c35281410a22435c11285c71142195c10d8220844b35ec657865d136505062c0844f0b16214443d884d1042150c23481931326195c34085ef0376088437686bf0512334c31481412229088666d88711be9069601580a10b02046c0cf800901ba03ec00085010eca113c1a68221044a25440d28cbe844b0c941568c051016264c2f782c6844335ec65781a58b16214443d884d1042150c043865d0512100436292fd092609341ae862300aa0f746ec402b8142160400480dd01f600043c685010eca113c2c588510f5e212c8b28561054a08fc84285110056069434186ed0cae197471a822d19390696050800101f6140406e811b033e00243b28581089e0a9411f90850a2a0e54288889121160d3484081a50d0e0894831828d1fb106962c5884b22ca21443d78765005611240d2402b99b637d40158d2e8437264c86a86570e6503762c080010012028407d8765033e0514227906b0aba086c11080dd11221a0c43f854306b213bc2b085851096459468a92a51b41037600480a1033e03ec2c080010eca113c8358221043615741918341028a291c397822f03fe03747438a9513aa0bba117c54301420d642b084ef0b0a212c07d8581000200243b2819f22ca113c835821b12a234545008da08443358410dc58106b213bc3b285430ac2051410d81970f7e08742888c6f054e3c8c7938457210a4be41f3823684371d94191857d0682051410d8683044207fc06e86a70d4a46d41598a4f0322264c2f9870911860902110c54306b213bc2b08585109645940d28220845b4a946b942219bea4a94697421b86b213bc3b283230a8615842c2884b22ca15f41a08145112235ec0d281ff01ba248c7a241a59a0e28046b941259c9a214a075c00108e1028609280090a8600042c080eb01f6067c10f856109de161c428887b01421d9452e8ab10cba2a4c2248511153a0a9469c86c521261cf43a390968143150c2b084ef0b0e21343dc80a0833f03ec9754197855a3052092c12501f62a4a0bfc22105f904962c080eb055a049429f87bf1322050c0bf412581d6150c00080fb0236087c53680bd145e0874522411b81f641aa081c2ad06761b3c2e38723038a46ca07dc769001103ae0048769150103a610284cc81b70ab40d182c5179e1b3a02ec76310a500360d1834e80130024006826080b30a4447b400d8a860004004878d09de4e7c0068585109a1ee4425883700b203ec63b805d01b636ac15682f70b36305438980ff25c637fa06dc009001a2acc02c81db02350176004800d1af901662a1800100121e34277939f001a161442687b91afa45dc6ff8059028636ac3df8453043a31da02ccb65223211fa018c1bd04fd0036006800904c10036006800100121e3401880db04de2134410805925d601740748719197e021c6d0854325fa02e432b8e351b4503a618e844910a60814075871901d103ae15688490b3503a663780b918d90176004803100b24bac000878d09de150c02e844904de212c88585430fb23b842718d2680b30004004878d04de212c885803102861d14277939f0a8615749758059067a35843bf90f318a21a0c1798299037a4dfc05a84c502de35cc29e83e708aa4be206dc031000200243c6939f0a86123c517874509de161c425910b15262a042248aab21e6115c17992f907ce2aa2050ca5d0d8e284a006c0090b021ddc137884b2216) (q (ReplayFast.packedGroup 6 0x3be046815b05ce0d640778a9106c20ff2077c2e706b215842c0834d0362366c5a38501050e02f42ee8545109621348b288311f9e19fc37f8e8b1b1e03bc6c641b186560d0c0d88b44869b0b9c1ac834d0ee235f21a6c32b0ee22cec0d8c54503610bae0b98a8082b70234175834d15220d84195815b0c7d0d361a68cbd168e4e446c6434d8aca271c59e938f19650a0e143828319750bae04682e782e62a046b989c71af90a8e1a692a111210a3e3488563261e212c42887eb22ca21ec21f82530d8618a48e641a78d220a1437640fb81f63c6a0ccc1a70e0d02360cc876901190876086882725cd0436056843c81df02b412a8691125210f2046c1990b0206143b2821d0b0206143b282a501ba0434046850115621a44376858b0cae214471a887b0d86188c0778511212a1d7439c40ef88b22a4a046c581030a04343b282a501ba157418e857d06820514056828f0f1a13bc9c4807d1302223c0778511210a3f6c2278fad08ce14f4128891701190a3e2c08185021a1d9428080dd015a162c42591650fd616f422c84a70ac6016c4a88691155909c68e6843e821b1d942c082a501ba157418e857d06820514280809f04e2368415683af032e0944288853d08ce03bc08689ee84e311646d0423f854641b2101c695040508de38c8da483b71bfc11f41b189da0dda0ccc23703321dc40ed8173172209c45c58561013e1564511877117221774428887b0f5e212c8b287eb050e140418f8b810d5e02b43488255134210f42de82530dda1b0c03e8b6d16260f9402a81b10cae188c721855f085a07cc9d489a284e3288c2ee88510f5e212c8b287eb094e0a1c5c08499015a1a4421f89a11449076e0cc87710656076c1388361143a2882138c7710a02271c5bf828f0b15076e0b981998b02027c0cc8b650a0211dc6ff877715660c7c10b86730dfe09c46fb89f3261e21344288c7710621ebc173828103b627f423a835885cf19cc2a08255134201f46f18981088a039c23d8426853b1a446fb41998b02027c23b8501053a1e341738aab0e320662173c32b138e37bc38c854108690a762c0809f08ee0a745558541065623fc554429d800a14044e3832b0aca334c6f781fb0506150498791f710961c4c6d087eb06720ab46778117014a3cd41734255815a4e2211bc49d017a151412a89250a8a2acc3b88ae50d2243fc42687b90ee22b9418f85450a0229541758a67053a08da175c28508d61bb448a8ad884ab224c4e3854521fe2134418831f0b0209543b8821708ee337437f8dff1d160d6212ac5010d5e151487f884d1062212c8b287eb138e02b444985590ac605142c0849f04aa00141ac8fcf0a221bfc38282eb087a3fd41f28f2f02de3ba2175c6911d1638da12ac0ad1126158c681841119ee1a4442f82eb05d2095224fc9c70e1a38d47e786571a06104434886ec893b02f42a2849d093e15943b88aa90a024e548fb8cd30e320d6224fc7711bed127624e8501065615942a2901d0b0e127c2b28545203a4e540e4449f8d1e212c678910b1dc20d6224ecad1093a1914679449d86b23f3c37f870d1c4a03b412f4477863e11da247c559091d12662b285631701123e3868e3508b607448b34485821a1c3a23bc70d042e1dda17ac57b064a05145c7896b05e90dde38c8434843b027c0b6c31f028a19fc7e7809919da20a43ef87770e0a1c2c9bd80ef06ee0b0c10e857d11ce05b43438ef71872178223ac1a306360b1436780e70dfe097a229c42f1f09098e1318f06885f21840fb442d885a04d409b8f62885b406c0988f92883b49c40f74415814a21240ea440581da1524771423f8ad613a422b90f3047e22541f2883108ea441a201c64f0ba9100618f8ea687f34fd48c9880e86c7041c74d433b8ab20bdc19d836323410fc631181ee83270fb40c943eb8e1a33e21f4c207229d0d8e19f870b06c50eee2be866b0cf20cec452880f0e8e4bca1d7d2ad0e390e3638288ee871719e445043638e0a0d8c40791b312ae072c2e343638eba255c380433b8cd619e438042f3861a09ac17342ef8cf2182a0d7c3250aba4c2c0d742e5860e0ac41ab426f87ce09ba166c7470fd90636183851a8317062c0c687fc852b0a1c45a426f8ad24d82126d0f3105e08d2125c54d093d03ae075838a847f1d1422b89bc8473152c32e808b0d8e20ec97e423789324704474423589d239c2117c0650a323caa116c1c50b8d086e191867b0bca1d420fbd0ab219e0e947c341a5864619ec4d240eb871a03aa0a0c1ff066e248208dd1a7130e25ca075c61724d209e2050c3e30c220f6a006c31b0019027e075809f0012367a04fc0bd0282046c00480010b02069410d84490a221e3422487651f922134418884b0aba13bc2b0831d10a60ab42be81431bce44a455380a108ae07dc6358979153a0a947778ef30f360f9429e822100e2027a110c98100a2039c07780750f26119c76b86ff194e426a10dc225034b05040b9811a828303ac975411b817a002400092b502061da45ad8acb090221343dc85450eca1da418f8853055a0284668831108d605446f380e71c6a1c3432682cd0d0102863b48145067602846354103801235c4075c769017b00240758ded001203ac6dd8001001203ac05e8c0f047203ac0048001028202f4607814506320cbc70c8545090221343dc88311b0e) (ReplayFast.packedGroup 6 0x76405a833d028a08241de81c3043b09a446842098af6136c231874883b318f48cb81c985b2136a0d3c173011a13642c0845107d613942c5884d0f720f4c1e885590696070c1398957034e22840e08160838b21343dc8dbd169a11ac66141c383ea058658681611609069e4ab84e50b0211441e883b90ab215ec0a28679081214f423084bf032218840e0818d961a2c142c5884d0f72058608e80ed18bd04765828151062230c2086c2752292451c30b88a2809f013c15140c5840a48ca000c08d0b021e340008185067a20743a48e2b11a902a67ff8f6a811b001404680b9001213bc0548329271611f2054c7710152027c2c0810d018a1da4054809f094e16041568553062638d4386896b1652195c335926b058e03cc47d811d210648fc001820b06b60d2c00f411d8386071400a835507de15fc37b40c58ed22fcc05484a7023e1c3c04f858113f604742778bf5018a1514576411d911e22ec07a888f062638d4386896b069619ac20d8421059606ac3af84a10a2a11cc08e410d905205f2054c7710ed2027c05481a723fa0634425884d22161ee44188ee1183e11ac745861f177902a63b481c9094e1604288809f041204340a1831306b60d9c4258837221615042778561094e3b846158bbd147a0a144d480a901fe4b8c389897511f6058497b8a1711e102a60a1835b0626420c0078f4b02c202a47ed41c997da0d9c425910b09222fd20b0c2ad063e07640e181c5058e0b140b08884800b00240028470831b2bf457d84f7018902be5c8816b16fd0016002808d017200243b8858102fa143c3b48567015e14742a0818d03921a4448641c995923b9471240af8a020ca47cd8959015e07740e492d2836306c434a8691185506c60d88c18800b023405c80090ee2001495a41b18d1e305a002c7690a1e08242a08501000a06c45dd80c51779082660e8343183d06c628785010ed209242c3884b221606c460b80c5183106c67508c2b183e0774142828e834f15142a08af4831b388c0b58e3682db4e2c82a41618412171a0add20f1df9054e3dc83fb07ee054c17687808173056c3b880b900122efc0ad87691a26344453480c11a11056e68380b9801202343b8809f0b0205f405c810d99da0264086834b08d902e60a183130b0202e43868e3512d6143c44780f50cd60d1420d92fb0842025416588c9152a12840d581910a2a0e1c08ec63100be0f7205cc5010b1602e43b48143109604742a08d531a3206341ad411d909602e42808769023a313c196815a823b21343f3884b106e444405c85010ed20c4c0b08165020e235c23e8d2114fa32ac6af8d5305e20c9c1748289083e1c4c4ba93630386047491f8eb9268226020b0c84b109a1f9c0a1831302b60c9c174832d14fa32ac6af8d2105120ab41ad816d034e182c104884b2222348453e88510f5e159c05f81dd02c24e244d080ff00fa34ec1148050834f195c33585c7043105b639381c512e9056e4ac816d02b6347a0b6c32f055a10640ee415b94d634840608d16817328a4280858b109a1ee405c8ae9272e2eac3b4815a81732e5405c810d8132157a05cc5010b16214443d884b22161da45e88a2917560a245e98bc907621982046d2eb0013023405c8a69021a34442ee884b221614040b68d130aca0024591939519320d643bf868d1a1100260b9800882db1da400440b9801204340468769017a1da428080b902e614042c5815b86b227ec42688310f72212c885831302b615140b6871921e60ba478d8d51227a35120b6cd530c3e3a2a0adcb2f0a822c9406d8b00817302e40ad8a57043e05cc506836109020c44535884d0f7211ac0a8838114e902e60ad81730b16212c426910b0f721f9c05c816d0a8a4e5c6558c9b194a43cc174856d02a105b659b8b35162a2cc414490f3164a38d417882e9055a100205cc84b109a442c3dc80b9272e32ac6518ca509ce3c6a05ccb37165e2cc438c80b91659056e1898173000a15ec19981450a0205b453e8a57141a0d842b2831114d6161c156884d04a21ee45c7815a82db051418980050af60ccc0b6848f171e03cc1f78251002a23541a582ad057600fc02481ed187905b6280800502da069c2b286451955069e2a293950b0e32ac64d8ca31096108c42f910b0e262d4a0b6c14502e60ccc592835b05ae33ba004c10d011a16046838185034e1e3453680090bba213441885010b0209842be8341028a0c742ad8d1502da065c1569079054a03746948511187e094422b853d12f208840aa8095109227ba0d3c26108b23452004c0091a4904363b287710219056e78d8a74821b02345368d071a6204343c68719034e32748bb815a834f345438c85010aca4e54593844902b734a405c8d26821b34c4280856514da001464e9395164e0c7440e8d1519de214c03a89cd187d040e1428a7681df15843d08cba811b03bc3b4815b011a03bc83582eb000a05942b0857d028a040c277817319da02642ad87650bba212c8b28d7b1ae6069c348851d0219069e6bd82870b0235cc348821d0dda0f9432b842908561a2c24b415b82b603bc3b4906a82b702341758173011a03bc3b282830206156c65782a51af614042ee884b10a206bc8b287af02b615846b980ad0d22069c12a89a1021a195c03e82151ade0f94721904682b70234077816505ea35d46b980ad051d))))) (q (q (q (ReplayFast.packedGroup 6 0x9a43a492450192468416480df0a7a0f94204843b20da40dc86b837b108d03262ac87470e16171c06480e505863bea064c5371d3210a41ba83c9006d02c618382b1101e09da03fc00f011a051401d84a300fe0206387874880ff1404046853f02e6063201dc167001f0c4c00084a7011a0cf40af8581001e0a5c29f8173007607540b88dc10e5a14c403f870f0e1a38d44b58e470a0219ac0c883570bee07041028279002a026c306812303ea017c28a84511f02256c8368fe71eda3eea03fc08d067a00ec0b885290002129c00782971b820754396858102e614fc18983f50a2214042c5884d0f7201fc18382b104ea09ec36e81c1037e1a0c8a38f8106ae468415e82bf12c602c42c880c9010201f4031854523d60e5408491b10792033414740b192c63e0445b8639072a02c41e3828f019a009c21940cda16e12cc819407f811a0cf40b885290a6200042538dc103aa1cb40a292c7061a081403f81c111420eb433c88a280ff129c280808d1b82162c42687b90b021444396824504f21a0c354860d0c2e07d47c0809b01921d1c16480e701f2035c040854502a201fc17483110c7e299a040c5010b16212c885877f16ad01fe2a2814f018e01fc0408fe503123f5a064c5331d2245641e484508077003c046829706260004253833d0192006401d876903320cf40a2872d0e1a0c34164921301e604ec4518121006e07045ee8cde81930a5c3b1834680770004253808d001e03fc14b81730a7e0c4c19e91dd00321da416486ff000214040468039038209e42c58683038a032401d85450b16213441887b903863a2c6e540c98a02162c42588370ac22d3c9a78b56807714049c885450b1621344188e8b198900e619e8145258e171c1644037838218c40fa400f801e0c4c046833d0a7e0d2c0cf8e3512d60b92007c001094e023419e853f006e07540b88529001e023419e803702e214a41a581d50076000425385010b02144439690d7206e00e425980eb217500ee00084a7011a0cf42c0853f006e07540b884510a5200e4007c2ad2482003c59481cb150500e61a58173011a14fc189833d0072018478c8ba5060e2df201cc34b02e61604046853f0002129c280858b109a20c43dc851106260cf401c86dd00760c1c158827b17e2451c97487d11f320f7c8d08ed706ba1bfc5048479149900ee1a581730a7e0c4c19e8145061a2ca45be82050dfe039c04d825f1dae293201cc08d04ea0c1c1028b7d0136039c76b8361023900de000808d069614fc2538313067a05cc01b82ad0b9100de2e48019860e24ca000c0010ee213fc00c8012803b0f047044019828a15ec046800106b2006400e80b5016e00e426c81730a02162c42581c522ca00dc2ac8167011a02dc05a80a50af608241bc8391002a0f9414f4037828a15ec046800106b2006400e80b5016e00e42c080370a2d00e61e0848e806f1394046800106b2006400e84d90ab20c4c0b9833d028a09141ca83eb0b16212c42681c522ca1ee42b180370696058401d83bf07960f5c31a8631007209cc13489570ce100e60528039248a10941f2843b087a180c1bf881b0fc606dc034d02902563dc201dc395016e02d4052857b067a057c0a2824500d20f3400a88d101ae0a7c13483e5087610f4301803b019240aa01dc03b06fe205c3d9810a819340e481490310ba61aec86f4069816e02d419e8145043a07d201bc359000200640b3801d828a15ec046833d019a045426c8769062605cc1a5801d03b20324280808d00d23f9c2c581c5006e4dc485d8437233e434a01bc04324d200da064c45b171e1c3471a840d104900de2808fe70b1642ec0e2843721a6452401b406997e20c1c0cf85c8803b0d2c046833d019a045426c831302e60fac00e822900d203242c881e904ea477417e40c98a020cf406691dd01633e14098901080d3023419e814511aa08149d38a95006f48748d8401d867a076200cc5810032114200dc60b0cf2064200cc1a700020d2c110808d067a033408a84d90ed20c4c0b983f506b20e541f585010b16071401b9197078e0f5403482550c620aec00d80190161006e3a3866b1c9a1aa413d40198ac6162c42687b9109645948858221011a0cf400084d90ab21da418981730af60fd41ac8145048a4684450828f12ae0fb49da92c7086210ac22a82bf00fa03241b0828b0506006400d801d20090a2e72f8e5b25f10a0e21884890f221e548f687f927de0a8c14540c981920a0a15dcf7520fe411c00e843280d34ba42528278806f0d64000831302e61da404684d9034e0fac280858b038a0e542bd834b04420cf406681150ab20fd40af8145048a08a412a88b703de01541e483bd038223548ee8069040a0fbc919882b0a7a01f420d84550e7200dc058cff31fc24bbc7e84037851e158c2c5884d0f72212c8b2910b06b20a0c1b08037086202c43d487a70ff62054145837f054747ac3038a228507162c4268493051e10c4141428fa14a4324977904c85070a0c9c8828912a90a0e58b93af199909562ac833d028a23541029233061a106c128c2bd234108a61f58bf1060e1722110c08d067a069c0ecc0cd0ab2051493b83ef11a9070e1b0863f05d2284478d8a9a834f160422883eb00021da41ac81a7062605cc046850109b20d2c04680b526a6162c42687b90af6023405b858108a2) (q (ReplayFast.packedGroup 6 0x13401f804b006e11441ff87ca809b46e400a9191040a270a01bc0a50b02023469b800102fa15640fa81ed006e188c07589571142195c2c5810910962144888887b0db61c6408640198002005c0098581011a003c0be872d023e140428883311c56006413c8f812292451c02880c911d60134228923c80a3023413c800100fe041c0288a2c801f160400b80130e5a000408f85010a220234198831302fa038400780191f0202ec98e81cd118a290c0408451204902ee046827904ea451c1838b7d13fe039c37f825f18bd005e1a58501011a000400b80bb02860384085801b86620c4c822827303822a544ab801a8217005c05d808d0ab2038400091b902860cc4189810b007e00548fc8063040a057454a830d05820afc0f789a30cd600e2085c08d002e160405d8143000215648dc80e501c21e14052833103ea07b431180eb04ee255c1838205002a012c08587130c1e182c32b81098b16212c428910b10f604243688aa3199a095c6ea4109821a04245f5410d947a30ac12b8bbc8217137c28b80370f3e00e2084d13d12a103ae198831304da1834186918704a103860468143000246e4072850101c10396198831320b213f426640e1814a00042c5884b22222e647198c66819f0b345be88a1039a221205dc0012569005e0468017017602342c08001002e05f471583310626033c4d188eb126249740df82790fca3be4022805f0a2e4fd426f40cf811a1c2c38280cf105a09e40e088a2819f1604382870b000202340be8331245e0394067850101c1039613581bf1191033e13a80c9060e228c0f786170586137c9a58517019e0052070c7050e1616040468d37000205f4198831301fe01fc168892a80ff0004341870b011a1c1406481ef03ea0b0c02a898100fa162c070807f145a3a6c55140cf837e017c06481f480ff21443d780cf00fe0352070c58b1096442c8888beb131a371203fc0ab00a325441448bae802f02341988313002e268c33c82e50fd9005e2c0808d06620c4c000870b0e0a005c156817d1a6e38ac47688ad00a204640d640178b021c143858747011a0cc4000817d002e003c070921d00fe039403380451dba137c18383cd11da109a072c6d702aa032c52140e1905a09e40e688a280ff160404683311a6e1c1438587470626000490e91f108a20e1426f84e507a60f14290826b0baa0c341f68c5d14860afc8ac807d00fe112c0558b9880ff04c409590010e6e400a00bc5810e160004046833102fa06ac0a58d370e0a156418983f5048a03fc66c87ff1d720c1c45182fd00fe23b42fb81cd01ce00a413c80c90d0648748f485010b16212c42791650f6a04e462e8a431dae145c1ca84a724ee0f9421e8439002e0dfc40d87e3036e3e9439b8fa681af469c08d8987130a395a066c52b2245032613c82750c1a228a058cdef0d1a37fa040c3df07c2290c20b8ed680ff13f45f840018002027a029d037096642ea007cbf1060e081447688868003003c046833d0b02000405a80b700a60a6c12d88c90309014e0468001067a02dc05a8053119209a40078145063a237c963807f110a1f845be88eb0e8e171c31786eb088a010a000c0530002023400780810dc21b5437482991c560c7425387e1067a02c40b88e910a5e085c4ab931b0b8e055447682fd1e26237a058c6d50dca0a643f088490eca1cb410b89570e16171c0d58eb902422ccc8e54081811a003c715831d0fc20cf410b870b0e0a17fc13d8279060e228c08881cd110a2df203fc6a30d92182a029c19d001d013e188854502a101360df805f00a500ee17b81bd233a09e201cc6310c6a064200cc6dd021a09e2007c09f0002129c046833d028a003c18f8019007202d405b825b11a100e62c0803b0eee061419d81d512720c7c01c870d1c6a25ac1fc8c1511d60c1c724403983aa0cec2be833d0b021444280804d01c200e2026c1d5009e0cec2be8559063e0cf40a292c704b20c3412e889100fe468416482c7126204ec0f3932d0a7a0744204804c80ff156407185c71dee01fc09d82c303e501fe18f8981058a103c20581e5009b469c8368fe721760a34869403b8eee01fc2ac831f067a0754131803b0e1a38d44b589fb07f209fc1838b2880770754131857d067a051482d80398ab20c1c15882af04fe0fb4353838b101d00660468581001e1ddc01d833b0afa0c7c00084a7067a051400c81d5016a02dc0c2888511d6237c468870d0e8e00e413685110a023bdc4a88ed5009a1ae435d90ec809b43c435e90ee8033059c00084a7011a1604007877700760cec18f833d028a00649638081059239ac00084a7011a1604007877700760cec19e8019063e05149638081059204ec49c85110a0206144c988eb0cae05540268cdf1dae07d434186230b16214443d86bf1561020638587050b8e203c699403b8b02003c046803b00ff02dc05a81850fbe014446f88ec807702340078001094e16043bb81d50ab20c7c19e803b0e1a38d44b589fb16520eec07080b0807716043bb85110a02075419e81850fbe2abc3ff801911da3b5c522400f8696003c01d808d01021da400084a70a021604288800f011a01fc0b781730a7e051401d84a3014a0c4c2b0833d0e5a15642c5884b038a45940648a95061a0abc1f283ed087a1a0c13b81c107160642064c559016e02940a28307040e) (ReplayFast.packedGroup 6 0x173c331803d10d646ea002c2030011000600080b70ee2140403f806b016e00dc01d80810aca151402880050b024e542c381011096442c6568465011102062b2854501de4e3c2808719010232ca01dc0b7063201ac2b2807f0a8a00141ac8293013e19fc2778719226e161c21a807d116100de05b80370aaa01ac2b2807f0a8a014400280950b022a3c05e850114fe161c05c884b00764594515814501a2040422d8cef0af614f40698a8681a31c640408a8680d702dc03f854500a2001404a85811522140405e806b197a02e46b6407f8a02014401b807f168a155404a8b470aca00142c0858b1096442c59c8b03052e371c4b381bd15d62d5413c8c9301a100de01b856501e2041427c8a89271e32d42778358820b03c42a280370aca014400280950b02161c4268831017a02dc0a8810506b105462a280370aca161c42687b91096442c0288159272a054465a81211965056652c846b151104864538f1a820b3f3c05c86ff0222359a080c21f272a32da01dc005048a2a3c01d8a5881e3014459f84f9006e014459f8541168a001459d8b3d0ae602045758713167236dc5814037812a2a440288037168e363c05e84f90b1601ac4268cbd10620d647e786ff022103462c5884b22ca442c0a2856500a20014009845b0af633bc08b853d014a259c1f280d11615034e05283e501a31a3421e40b98cfe05f40a2833703fe0c54853830d012e0acc3a48159002902de83580518172014404a80bd000a000405b81650af605cc08085cb0b6a35840788c36816f129c0288095017a001405b8335020200041928771042e06bc6b0884918a20a640de841d26bd02e602880010172034c2b28051012a02f400280b7066a00041928771042e35d46b9930f109e35843c484e302ca045c0688c5081a702540008d7d02e6014205cc4f902e635d205bc05102e601fa044ccad12ce30ba028c4d700a2034c0288001012a02f40028be31afa366c04c81af197a02dc2ee40518112000404a80bd000a2a045488a2b062e19940b28a7f00a224ea044c0b90112034e0028095017a0264280858b25d6214443d8001035e00140828bad17c22f6c5ea82890d1a034c5cb4105909644448a98d651b8e314a044c0b9000228ac5478a890a82022205cc001012a02f40028a9117c635f46cd8d8f0ace02640d7930f197a02de6b6828918b2212c8888567012a02f400280b9016d040605a8e2a80a3442c888855b1c6638fc9a285a3014a03fc34187131c5627441508c3700a1034e3618297037a0fc2068c6ff053206f49af87130e86188c13e40b98ee20cc42ad8297037a07b40f782df031e20fc393914b114600e41e783d504ee19242c640b790a221ec4259111000a0cc42b38095052e06f40f782df0c4649c446d40998132265433f90a6811317ec54340099a5e1a3469340058012001203fc09504c100de04a85450a822e12002c4d7012a02dc0688b6101720d0c0698359016e02545de8005012a00dc03f4005816e02545e980d306b203442088bbd000a06bc05f81dd0d5e022428093891fa6085437640d3816e034c04a84ef0b16212c88581210efd034e05b809500022f8a068c09523a202dc51d8a29147a185439d40b7800202e44a28095016e29f453d8a730c2a4a2205bc1c7012a2b9405b835914ce25dc56840b7812a13bc0b68ad0812b1d94000876902022f5c6bd81050b02058c0c287691ae6158c5408581064a26540d78caf0bba0a24425885122ca1ebc62880951aee0bd46b08cef022e0584052851701a601540ae40958ed21774428887b0f5e213441880b71aea150404a40b7816e358204ac3250afa358406889a30dfe449c0738095130104060af810082c71da411241058012040205bcaaf012a02d405b810481a3195c33c866b0d821a0c452409580fa025420a80d082bb05143928595037a057413386a503e20ad401c4161822e33bc052852c82bb0cfc39282f30b2905460008d8b168a4e4465d414f8c260b8a0a0d05319a100ce0fd803282471c646d54121836202245e8411f84060a7208ec9d31b55046e19b935882231524745410d8ad64d3a085c4e5085d04260a3814081d705141c440e98172343a072c32317dd038618d88e881b3051c4e540cf8d1a234a044c1b10761013e0278faf04263e82027d05d041e424a01dc84b222238fc42687b90a8a0c4402791eb01120364888813f0e8a0cb40c5803a819347642138747113902ee30d916c816340fc86b84ab2189029e3478294811b1a3436040818d1a0be203fca3d271e2bf2028c8bb02b90136156859a807717ec71f81631c6500de2b3824880370524074400f816237f2000c0010b02060c007853f011900660e5867c801f00643b8800e803316040008182801f003c04f40178b5e16c4177400f801e1604000817d011a060c19883130696223c04a80f51c6a1c344b5850f182a19ac21082cb094223ac15882e50356145401c8b88801f003c2c08001014d003e000858103060d2c2c0800f002e00040468d37003200ec8dc80e48033023400785811a6e0d6c10282ad06620c4c963800102fa156400b8b7d019e038447d930304f1003e1a58581011a0cc4000800f02fa34dc00c81bf0382006c71588c911d6081c2e340198002005c0098581011a003c0be8d370ab21cb408f857f0a02144419883130032))) (q (ReplayFast.packedGroup 6 0x6762818000833313c4000418f873e00020c2c39d000105f61cd800082df0e64000416d872e00020b1c3a900010586314800082bb454c6d54159867207c2071c0e3016d054e2ba81cc820715540814035806a075201dc03b114105362f381ac825f1d9c05b412780764682074c3b50a79016e02d8000805b03a401641138d5e001409190f4815f2cd40578afa821718f49c241038e061172078c1b100fd02b605681370bd503be4f080ef025204cc7b440efa0223ff40968f5e80ff01fc1f1800081d3049c097812b1ec103660f48640815b3e140978f68811346fc0db83728077154405b401f86f60002004c0f1003e00248bc803b01120cac3b481588113052c01d80e903fe0d2c08581e7068d007e00f877122f1007e01d808902c6020c00482e922f2052c0f782890ed20564196832b0d1a044c0c480e9003e05743bf889511321ee43d788f3029900268bc8771007645e40f7876902b202242b790f90d1a22643f7878b10f6036414380ad0d260024775827081b300ec8bc87690296044c06c8189066603a41a5810b1b6e06f40f381d881b3052c41e40d782ea05cc01b40d387c225b400040bd87ba0e8400040b981ae000205bc03b00a102a61af800080a300dc06c817302de05840d58769017a01440d3884101dd014606c876900a202f203ac0770fe101460b980d302dd0006000816d00a21d9c6f14051800237640008d6f00ea2a943a980a9199e02e44fd8050815300040a98de1154a1a346b78075016e040c1888083051238d432b80a88173000455281531bc203045fb81450171054e000876f02d901d60be80011bb6063c6ee84570ad606145fb8145016e040c2a48aa502da04f40768d6f00ea333c3b787bf1bc2348c8a881990e7609346eb8305112a054c11741999f9e19fc2d081da80eb00040c28bf7016e040c6ed816d031e37746b7831f10a60ab419c85770a922a94106937d0f6e20dc08680ff18d205c42cd807501c6082a0c7c00102da167c000818517ee05b43b78de1031e0c7c6ed875302fa33bc42985a109f6376434690d304da1aba0c7c0011add061600080b712d100063b9800082f3021474940b99b3a1efc6b740b78172000405b876f1bc102e60bc8000816f061405c8185016d041e27a8107206d06163b987671bc605d45528bf70182376205cc03b017105de32e92de820705dc0c28b6d020628545788b6b01822d9a081c1030eea2d620c2c1030eda2d620bbc10302ee2d620becd9d0ee606620a8c4fb1555044e06c80f180760672069c16b01a503660be81850ee21da406c401f803e33ba06cc0f1035603640c78161017a07d40f7814502261cec44a87e706260ab471a870d06b60b1c0fc822702a20c4414284008227121418982ad034e044c00d801481b306ac05e81f503de03c42a480ed03ba225439d81a702c214fc0a891a3106a03620eec0f101da20c40b080d981e215242348333028a0d6c06c86ff224e087c677853b20b209a497240d9855a0c64199814524d60b1c78b91dd01f2420c246861d03ca077439493250b8206f436780d883cb051467781e5174507d62b780d283e701e41864101831205cc08041f19092271400a41ef813e00ec0a3401f8632007c5aa81ef03ce133408541ef860e34020f3c1e705661d240be41e796aa166a0f2c26905a501ee10293a700f609d48a39149080507762d990e683b309d41f4827883ab181496d41c793de04d40978ffa8283071c0a0808316b5074615c8b3a839b141424a8f4320f5072e0f782d31da1071e042808701a907160d185e10475070e33c89ba815302a467f41b18c760284320411f83620342002c11f000a382a0dfc551043506de2f889b4836306c46a186911c1d06c6347868d1a79047e002811f1a61067e18588ca81a303443b98dea81b70c6c06d414795621dcc0cf4123846e048c70241058e3204342c7913c81ab041406a8ae702ee2c6206ac105163203543b68b2081ab035458f8a0b01822c6a06ac15f02f61dd408240a98d820bc443c406d82b20304044404981aa440c0a6402d815204dc09a8f5a803f02940a2834b003e238c3b887690ee602f40b7819f221e034a00fc30b069605240a3802d002a00fc023801f0cae0bfc0a181451f3208ec0d180f702fa168436b402d8696007c32b830b05fe050c1848145066205f43ba876d005a011c024924104ee01b48a3853f25e101b61a581431f32238c521402d805a0d5418582ff003e195c7344037806e01b20d7c2fb1de106b61e7837481c70c7c42983390aee05143b38551055a17042dc864d0ca61ca48d08e3501c60b8200cc3370e4e006204fc09f1af50006000851e8357000454f41a7800229e20cfc00115c106760008d6a833300046d7418f80022b520c6c0011835062e0008dfa831300045ef416f800228e20b6c0011bbd058e0008cb882c30004546415d800236420acc0011b3105460008a628217000462b410580022c72081c00116d104060008b4281e3000450f40ef80022942069c001159903460008e1a817b000457140b980022aea05bc0011afd027e00087731b2d025628584a0811300046c440818cba2fe203fc453021646040fb406d800235e2035c00118e501466f18dd91a4626e46eb403b800201b201bc001139d00262b48691015a040c4fc86c104a61b0c0fe843f0c4a) (q (ReplayFast.packedGroup 6 0x1a60ce8c62804705d40c5804f0bc61b644558163041a435c7dd874721aa1bbc011817d1f0a401c1b790fd037611a40d040238bfa036485481bb004602a40d0404f82ea062c8df8076804b05d40c58025030e01a41b985f12479009610a8213258a00d40ba818b21a2060c4ad802501a20774463804e842705d40c5807706e617c40ba818b2479013e0278212842b060c0ba818b00b63e12034c5e70bfa401c01a817503163e1485d8fbb0376434c86882150bb6180c034823d256e08fa034c05b00d1084e11e8cd082c71b648a54003a5060dc44f6845b03fa07cc0b1853d00060dca0c2c1fd0a1905b60cc801f217501de0b68076818707f429b93830c9e030c26d416d830a05b485541a799b6020c5b1416d82da42f20c2c077030a069c85141498116052489941a983fa01b40cd81a882df08442d6820680ef42a485d816f219d002603b8008836f06dc00440cd819a0022013c027001106fe0df80088423220c004420f9efa00220ecc1d90011022604480088417092c0044095812a0022104c9b50011081e4548008840b12540044203a49a00220fec575001107ee282800883ef142c00441f58a1200220f9c54d001107be3b7800883db1d9c00441e18aee00220eec7750011075e3b9800883571db40044189888600220a9c593001104262a880088117153c00440519f060022025c08b1425001e0288007037a012a03ac1890011001e003804b81663582023c59d0011001e0048109066e050c0ff8c2701320c848da80511dce0d4414881a5000e011c4cf83b313c6167c0c8803f0096183405c4047801204241a88ee70ece1dbc0a18075233a0b8a003c0090642011c439844713c6001c0a9418b8b3e002205cc3df017105d62d0800882e706ac00440b78f1e002203ac0090aea141403a405181663142004c00900a101b632080010c7100de07e8c36801302dc0368009006d01b60af806c81671dcc0b9806c80ef01dc0379168801f062c3b78dfd155637bc3b38dff03ba003c0eb8de6801f062c3b78767001e0c8c0ba8fcf0cfe02cc0f086af01d60af47968c6e83c3062c3b78767001e07b40f085a10b3e04d486941ed83161dbc6fe8aab1bde1d9c00781751f9e02cc33f83231e2e0afc16180eb1a52487c45740b381fa0744059939d0d5207862d0901483af35d46f78aab03161d9c6ff89b91a5207fc19188531b4506de2318f7c836b437485881a721a906ce3a381b6829f066c0a7863883371904000914a82c73c9479481631cb106262ce80bc8307040455340e99e2e018a066c429019a109c9c183ed11723df2034c10114b900f605a8c4c806b46bc000885a805f121c209402983e603a2013c54f1071009634e90848003179c2f186330c6a080c00081e103c649a40fe817d030600948cf8026804b080c2f38635000249a40f185e3030607840fe817d0c6600940fa875d004f009c35c859f03dd009e0fd8f8a804b080c2f285e70c6a000493481e30e6a07da000c5e9040606ec2f385e30bca18cc31a85af000242b48719071004e4dac3e786b10052175c1678f891fd64afc01a8f9f004900a610185e30002179487185e90376179c856802726d61f3c35890710c6618d40c190bf03d600f434f81ed0b56082a000c2030bd2179c2f286330c6a066c00091471cca1d741228029041200bc03481eb040e07d43e78609036901a639a908e805f42340f581f6805318cc0008e65048a17a410181bb0bce18d42d785cd0bae463c9b88189005201a498981b28003066c2f482030376179c2f286350b5e173401785d7059e4dc40c4931303ae000401a8fed0dc63f32000d0751ee200048368697042d00d601a8f8b257e0004874869721a5075e83390af006a3f7a017c5e90376179c2f185e50c6a00bc3ee919b040e07ac0eb907c805f179c31a81ed03d600bc1028f70805f44c47bf90c1005e18148dd41eda0c644c4840419b8bd2080c0dd85e70bc6179431986350b5e1734140821103da175c0cd87cf0d62083c10982810422066c3e988670f9e21b4358821d0d3e428c86080350d72215432f8fe3013e3ee41fa90b50e61087683490730c8e201c7ea420f8b5e175c8a38e650eba09141079075042f1cd483b4213900e091a107c69f218a1cd4861420b848a399487041fd83fa41f2104d063040a07ac7b841d7804e075c9b5908d0422438a103c1bb03124dac0fb417d82fa42a47bc818f214505f6103800102fa42ea103cf7f02da3e120c1c18321590816833817d20d107ee0fd90ae840718d4319930883fb3dcc0be9080830742fc0be8f88800716bc0c18003231d07ee0be90c083ef430c7c6817d216102065d88081180107ce0f9853c831306ec87e80271ef1060e2d8836d07e501b63e3818303de02dc028876900da06220eec0c1031902c62a983aa80d702c462d814500d607743df8c5083bb1dbc0ee41ab8b4201fa058c06b0ede06aa029c0b100a612b4254903483eb42cc862817d1f1d07c620b921683cf08140ff809a80eb153422d907b00ea14f20f2cb63050e2c9a0eecc75051230ca0edc6112585030e3ae80c283b315d45c741d58ad248a2080c77300a10026004810080670c4401941cd89160b2406f8e46831b2ff43b9818c836f24fc0e141b18ece01420d6caef010a2fe20d5cc75148a0a1c61f4001874a00020d3c3a30001) (ReplayFast.packedGroup 6 0x1b2040c1ef010101ae035802083cb07bc0f280208053054c01440af83de02ba089c1ef0225016e02d802080f707bc03d4033806600820bcc17900410abe434802080930124010400583de00120aec15d00410aa67ac80208393054c0e440a7814e008206ec1ef01b90a9e4ad8020853f054c14f41cf839e0082152c1530b690a8e3ab8020854327cc010408f811e008214ec9b9004108ae115802080cb0194010429ba2a6008214cc15325ad0a5e0a98482852b3aac01040c181820082065c0cb00410a4e7868020851f3b94010428d8dce0082145c1ef23390a260f79290850f48ec010428582a64782141c15309b9020e0418020815702ac010427d83de452213dc1ef228d021e0438020810b0214010424b83de382a11fc1ef12a908e60f78da8843f07bc6fe421783de3002103c1ef1a5d027e0f7809e83b3054c29e41b183de336a0cfc1ef16c5066e0f78b90832b07bc1524193851200820c1c287004105b60f786ae81a307bc068415582ea3ea20a3c1ef00422f0c05f86af17f605d491d413f82860552090c1ef004203441438d248057068c3868124804707bc13d402183de051c0b681d715521a34010821f02ea062c27a82132606434a010c1ef02a6075c01181090306051c5548021145e035c509823914ba04840cf8a8100562a4a090c1ef0046060c0eb8021145e035c509854b027a05b42b783e70e8a051c22a845b0f02149c55588950f820482010c1ef02a605b42b781470d1a008c0c183e70316075c3a2813f2512008444a889901fe1e2c10b83790496136c555845526a105b60eb81ed156505563df800682a307bc32786a8820313cc7c5401d9c12055400e407783de066a037c015032a01bc013405786d2062467c826703260762011c18b02022aa40f7810100ae035c50981b11566054410f8719028e44f444a87b91062008c555846b0222187c52e402383de054410f81b104fa04040a38ab30e3244f444b915d00ae13d42b5868d02da03fc06680a5040e12d41bc8339004606241b48009148a02dc03b814903c62712103c525096209da0b6c1ef036204040a38ab302a2087c38c913d112e457427a80230ad6041425c8aab150211541b4870d047d05ae0ba816c80af07bc08081b11566051c517805702a2087c08081b106c62aca0a8c27d0202054451781b115662aa40b58a6d148a2104540415183de054c13e810103622acc0a38145022e33bc0528aa90d1a05441038b8f04961c4c1f2837904ed05460f7827d0202008c0d881f501ae051c5598aa90d1a284c08b8339028a2aac0a880ed150200643578ba301f2406a00cc31f055a006496381b30075008e0ba81ef031604040d88ab3028e2aa434681ef028e05840ce90cf0046434a13fc1750316433a08cc1f502323a7a13ec1d7152509ee8a4921c84f3062c0ba8fba84ef15bc220875484eb00340034273a25a3582138c153131d033619c811e808300fc020811e8117022c06641cd856207320bbc33702ed09b60f792e882df07ec0b740d989d60362078c1ef01e1042e0fa810a84d707d4716426783ea27c2131c10911e909860f792b280ef0f6403b403d867a00f212fc1f50c7909760f787f484b3022c2c6425783de18ea12ac16516f5094e0f78b1084a307bc63a402f8de600ba126c1ef0551092e0fd8210849307bc320424783de0a9a122c1ef20b508fe0f9849a82271cb408941c5863607120bbc1bd063a3bf400d837c80b32d942b7868d131226e48308aef164e029411f817705e22d24677878d0efe22543f3808f01aa0164583417796ca1a342b789b902ee2c9a11fcb6513722c9c346856f05d205de87c8899160e21ec0bb80d500b22d2211bcb5d03da2d9434681ed22ca21dc0bb80d50f1622645b2928913722d245778b27028a1efc59d42138e32084a117d2571f0908a60ba80ac824b0c7c092422782ea433a07bc49b012a117c07b4225822e316a110c18b1f0906460c893b5207a40ec35b9038825342548068129205d087680990cf025240e2001c44d000507f60fa81c68293017c00a401d81463e640fe81e109aa116c0a4801c8437116c0fd805b033a05840c281a91f21085e1f38438812307dc04842158086083a109c4f521ad08360f78df483c347cc04d41dd923204420adc33902b61232012c0130049076e004911283a7054c0a441bb831601fa0bec3db02f9031e7ce8fcb018e40220dac17521090686308806c831f37dc3328bfa830b07ec0c2400380fe000c069408988b606a404441878212075c10d82a8828337dc66e8b651c1608e46f6404b8282060c0258a5c82e7022c21441718296057c0b1c1d702f5047e0f0817081b3115c076847f0a92262a054c38f1f0902260fd817280d307cc079834880a718340e9404f85522384153404582ea435a021c45b01bd008e306806c8027062c021804f0bc6058c00984df02ea081482891e702f9004e021804f02ea062c0228035002643047c5818f21a5004e0ba8043009e062c022817d0db2144c32088ab200e1d3c1a781ed0026047c0cc8022808b010c02785e302c605d40c5801323ce014a021c74703b605d40c580430b5e17b42eb807e808749a40c5817503b601a43708089008a010c033406983b605d40c580690113000c03f4069897a076c0ba818b01521a04191808900d206d2054c5b90bad)))) (q (q (ReplayFast.packedGroup 6 0x6fc95b816903da00cc136804e806700340fa801d02ea052c0b18117005a188c0f6828100060a440b6811d1b42001406791191f8100b61408027197e0c4402440278296012a00ec175001a052c051823303da08c41048ec103ea04240b18145022e05a4945881103021c343858263003a03c4148816d000a10b200ec1f5013a3c8403981eb03b213445c6400d8296003401381f50312058c00e802d04c206540f580330b96074c26991b080670cf4130805f03be07d40f68271054a491412d80b5036e24d40ac8383076e1cac101874f1db100b60138c13003a00cc0fa800d000600e401d806d014a01bc0a5818902c607d40f68109054a0a7c0db893507ca0de41db92a70e26080c3a39221056600b4346827680df07b40a580dd02da3cbc07c8005025101b601c802718260074019814b0312058c0fa81ed001a09c408f80dd02da0c0c0fe920701fa05ac10a85c7254e488201dc039004e304c00e80330296058c0fa800d03c2491413880dd038d00e60138c13003a00cc0a5818902c607d408b810f18b605241f781d308c2134c01c803b220e0f3c8d8403b8312070c84e826680730074013814b0312058c0878167182600cc07c81f5054e04d4063403383ea015c0a9402d8326334a00ec00d004e00740a5818902c607d4001802d09f600dc01c803303c204dc05440399ee61324099816720120784065403783263352019c00d004e052c0c4816303ea06540568167018a172a00ec01d00b100b6013818f029606240b181f5001a02b40988167202207841514027833a016c0c78007001a000c10d802d0372019c0a68001029603a44d5819d004e0b2c6b08bd7022e053a016c19d02c2000a013c74702c23a64213804703510036001814b1f9e00340ce805b02c2086c0c7824900da07ac07480e1273900360f6867f1f9e0c8c001814b03ea06240b18c13001a00b401382030e42096488380970b964e0c107810b0de20e1401d872b006e01ba013cc13031207d41a983cf004e025c14c85cb08c6137c15281490562091c5a0402d864600340c4816303ea19fc7e78033004e0a6406f802c804f022c01385ca805b07d404b85cb005900ce0c4816303ea19fc7e7820304b205f4050807f012e0e140cc803b037e005407e82b70e2100360c481f50071000e01981ed0496000c10f82510112225c3dd847f00fa027c006820d1d42081a044c0070006087c1288033042e1524419809f01121e3411c81a3028a0c8c19c82ad022e3bf40928e8f0459022606d8238806707b41258003043e052c0d3847f04a21edc41b87eb2216152411c809f055a00cc3c6810d1dc203fc2cd82068067001c10b83390e8a06c429d8cef022e06f4052820701ba0cac127803280b30da40c481f7019100c638681270c9a07dc1b489fb0162079c8274003831600c40ce805b000601641064003800e085c0a281f3030a07ec22d81d9000602242038f84800707ec22d80028063001c0fb8217029600c40c48369020607b4125820d04a2027c4fd8e350e1a005c0d882db038602c4146809b040e070401e4031813e034471a870d063e195c01880e705261ef44118179041900c69298238800f057c003814b02c500260ce805b031d001e00481ab000e25a2004c0070012067c003817102be002405780ab033608fc36887131a921a0c4b782528013001c0b880c103ae2d92003c1ed02e2001c060823f016600240b880ab1e16059436887131a921a0c060800503620cdc1288841037a023c05f8365006102fe05f819d00b6201c0c740bf82be46e40a1811900ae47e44d8408f82e20a6c3e4878b0f5e02ac2b8815f01a20f9c157808708760a0411583791c42016c10281750316088a004c1710156352409f8004800f02cc125800719ba0acc04780091bd9023e0b880ab055e021c3d682950fce0bc4174808e801302cc1258171000e33744bb8d31056602ac07a8175031600240ce805b04423e12004c1750316041c159814302be002473b908518ee13ec05f410782be059490181068013062c0ba83250286002401cc36900ae25ac0a980f08013255c0c5817502be0acc1258325028637fc27d9085049a096c132830d0072076c004912f015900e60c5817506d600e491c82270e8e48c201cc03905122414230805081eb0acc0a1817503163f647f3824d033a13d427d8165017f015c6ff40078166092c0b8815f000e37b404c8175017e05b41438d30800f02cc1258171015615c40af88cf1a6204fc0ff800702ba1f143e488210f16418463b868304ea0a440d1846f00fa206418086570e8e492c97e80f50a8e37fa110c161258a42120c7c175044105860b0827e830f061c12b417183ae0a3c0b8815f04aa07b40c7428f841a07b46fb828f1a4e05c45ae8da118da05dc6b942b5833a09e2159c24b0326337211bc189007219bc12c422f808e062402c416b83ea0e0c0b540038352000a0ccc4d103a6172a0b5d1dd042901663c6817500b101267dd8137026a012202cc19900b6129c117816a8043016401041ef846e00820abc7610041054e0a981568323054c0c8400383de000a10dc02103de086a0c3c1ef030d02260f78088828307bc0a040c7818e00820d0c1ef0341069e0f781a7004106a60f781a8809f07bc02740c383de030a158c1ef259106b60d68020829f07bc0a7406d83de) (q (ReplayFast.packedGroup 6 0x7b400b8dec802700043c6800d001e000c0f689f5028a004c6f68d71002f15ac01280ff1b3e033400887bf014a07e469281210cb5004e002800907ae0034000878d09ea02140198278801b0c8c002800900021e3427a814b03ee004c0f6800d07aa0f3c0818279005a3b4c7609217013a3c841a885e100e618c40f481eb00a60392006c00903ee27d400980010f1a13d40a58175001a09e40a2809d00e60a5c91e400d82ea052c00180010f1a13d4004800503ee27d400692371382434a006c1f703da04243a380f700d200340164013800e02140a581ad1ae2001400980f31b3e00360a2800c80271c340a2800903ee0014105845f1b3e003619c82ad00820e9a002c013000a0024000878d002e00347e7801f0dfe0774007400d802e004c0f689f5028a0024000878d029600340429119005600043c6814b03da003488c800502ea01f406984f5054602ec109400d93ea051400480010f1a13d40a5827902ea485c006403380021e3427a814b001e26bc076802f82ea4042015c1f7001e3c6c6b887b71b3e1efc8858ee11a49005e000878d09ea052c00b80278146009c13c4017802607b44fa8145000a0024000878d09ea062400b854901da115c78d81dd0f6e1ef43dd86ff106e1fa4419823506ba02f41bc802b19ba0acc6be8dab063e049c19c82ad0cae0862015c56b137d005e0048005003e005c6ba401f8312024200bc31f001206244fa8001003e004400b8c6e803f07b4004818900021e3427a802c802707b400280090026062400f802900fa06ec00480010f1a0d741b480d9001d00a67e786ff0cfe00240c482ed05d200043c6813d00b205cc00783e50a9203b486681d51bed007e004801303120c4418789f5000232bc6198cbf0022005e01180e3209e065447280ca80270c4418789f5028a0004084801319a235c463581a31b3e0ce41569287024a00bc014401380021e3427a81ed13ea051400280090296021413c80a31da63b0400981f7002e01143969171067202e406981f1074e0b5408f40178f1a1c640918d7d005631da009c14b00021e3427a808504f2028c2a5830f05da07b4002813d003e003c00b81570e32004a00fced304c645c403a80b8802f00043c684f50296005c05189af001e03b40ba9018802f062c7e340138f6e09bc6fb400583da05d400480010f1a13d40a58013000a07dc05b805906d21844401916f02060aa47cc8237030d00160a5817b0026188c000878d0006007c00b8d7d063e052c0bd80010f1a13d40c78c7702560014011802d8e5a048c0c590d6800b05b400282a11fda059c81e402380ba013200bc0010f1a000c2b580231ae6368400b8339002207e401280ff019a02940538d2704d2013412e867c804b1c642b592e301f64574174934c804713d4082812b031d007e0078dff1bde00dc38c91448027052c0bd800900021e3427a8145002600360a5818b05520a8c0068ed304660c8c9cd820904c649f414b401382ce062c056400d8296028c0138fba801300043c684f500b6063c00180010f1a13d40b08009000207b43c684f5258a00d400680050986018a006d08b008e4252004c14b000207b4001878d09ea00240bd806703c64b1403b80350342060c0c9800d1a4e001400f822f2181003619e811b229a32fa004c06702962b5c0b092c503d2004c15a823d004d00060018001033a0584000814b0012003456b819d03420092004c00100110076003806b173500060a5817b001a00740e781f50006000401c80330046017c01681c70076084426f81b7054a037419185e1039607d498c817507b100ee0fa810907060ef40f691b1043a48f426786bb0d7a1d1c0a890e0805b07d401683bd0429008e01180338072052c0bd801d03ea00340b38115022e043c019814b02f6043c08b811502ce05a401c8001001a00740e781f50212052401d803d014601cc038832303b2116c06f80e10a7100f601e85e104e500f606e81ed00f500ee0e781090e72134c0ec807300f200ec013815480770c8c89680928073052c0bd8225029605ec035801d03ea00e2000c14b02f600740fa800100d6089401cc023038e054c78c4001829605ec006801d03ea00e40b48167022a045c0878001006705d40a580cb0552358405181c50e7e04dc3a38f8c800318c4000800d003a073c0fa83c303c607a40a4803306460e9c2f0823b0cda00ec5278905071900ee2f0853901260142019c1ed003a00340a580a300f600cc0a08d15053a368201cc631029605ec00e81f5001a008c1e181e303d207b40db81c9042a0a94066833905ba071c90b81af01b9008e0fa8228803b07d400e802304be061c0f58228806735c429d8d9e8047008c00e800d029605d40bd8c13005a07d40f691b1247a1d2c3a380330706042c0b78b8c80671bc474b89d7186e0ce490b803f0486233416e830704820a940ca402d821207d40f68043042a0a0c1c1923d0e96210c74b83390051008e00e81f5001a0424001814b0046304c0ba80ef04d6010c0ec80c3055618dc2e085b1116648e40968190804700740ba81f5029607b40b1827102da0014080401d83ea052c00e8175005a008c06983932361008e0b181f5021e045c08a81ed119a1ffc0ef81490066008c8d8403383ea00f40ca923d06460804733402d83ea05d4006801d0296058c08b8167005a) (ReplayFast.packedGroup 4 0x63427d800302ca2f940f68005000e051c10b4005800e00140f68c03042e2fec34680991762064c0c58175036a434c126827b04fa05dc3884005800e07b4601821717f615bc4c9865700ca2f0c5f281b30e4e2e6c17b8bd68007001c601821717f604145f28007042e03fc5cd8bd7009a051a000c013029604240008005001a0c7c004812f13ea05143c684f5003e003c005800304f1003e0a580010f1a13d40048005001a04bc4fa801f00063f3c00786ff080a11fa005c09b00160fbc0e9932d08ce0a140e6401f831207dc1b4803113f61c3402c8011248a025409d82710225000e004800d025e01f402c808300fa0c7c00280010f1a000c4fa801f19aa33742b5802501fe32fc19c80cd0022010405281f9014e32740118060803f0034000878d1f9e009c0074013801a0024000878d09ea000c00f8d75002601f40418caf03da3f3c013c6ff0052077200fc1890f1a07dc0f68d7d1ae61c6434690d7002f0a2c8694013800e00140098bd7001a0154000878d09ea052c6ba81d108fe1eec3da8833027204446b080ff0dfe03347e79244802700043c684f504f10036000878d09ea052c013800d00021e3427a814b001e03b40098017010a055c3dd883302221cf413c8227135e011c8094017800e00043c6800d001e000c5fc8d71028a))) (q (ReplayFast.packedGroup 3 0x85c0018bf9031a151c0f68c0300162ec4040808703262fec046880125f9002e0038003000a07b40058bc3027e2f92005c00717f2300c14e8bfa801300245ad40058002000c5ad8005025e00260cf8b5d03de0082002c00717ae035c07e800116be074427d818b005d000e001800102f6062c0cf8b5f09f600240da800302f6002c609800d06720ab40028244801b00045a44005863e05ec002870500463f3c0ca400582f60ab44bc8011063e304c0f680050046056c0ca91dd02fd002e00080031675002614081e50326007406a867f1f9e03ac0d286f513fa1c42002c3390022045c677801925c9000e06b800703da) (q (ReplayFast.packedGroup 2 0x35c0c481450002067c5b28b5d160e1a3402b878d09ea005c1094007800a000c00080d7033e2d9410d878d0ad62c1c59d8b49063e38d4156848512f2195c00a806500362c9a002c00700022bbc00180050a1e2f5a002c1ed000e1e3427a800115de000c002819702ea00b2002c00717ad000e00280d7000e) (ReplayFast.packedGroup 0 0x75c0f6800501ae000c00080088007000c00381f7000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38815 : (runProg 6 (evenMask 217) (s38815,get4 s38815 0) p38815).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h28 h40 h60 h64 h66 h72 h76 h80 h103 h124 h126 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u60 (R u28 (R u12 Z1423 12) 28) 60)
  have u26 := (R u60 (R u28 (R u12 Z1429 12) 28) 60)
  have u32 := (R u60 (R u28 (R u12 Z1432 12) 28) 60)
  have u20 := (R u60 (R u28 (R u12 Z1433 12) 28) 60)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s38815 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3613,Z7182,(R u1 Z18 1)⟩,⟨(R u93 Z1076 93),Z4707,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1947 u40 40),(R Z5264 u32 32),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u49 Z2586 49),(R Z5738 u32 32),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z258,Z3832,(R Z7652 u40 40),Z258⟩,⟨Z1201,(R (R (R Z4827 u26 26) u32 32) u72 72),Z1201,Z1201⟩,⟨Z2166,(R Z5389 u20 20),Z2166,Z2166⟩,⟨Z2783,Z6082,Z2783,Z2783⟩⟩,⟨⟨(R u12 Z513 12),Z4185,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1489 93),(R Z5074 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z5502,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R (R Z2971 u26 26) u62 62),Z6534,(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z4428 u26 26) u32 32),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1791,(R Z5171 u103 103),Z1791,Z1791⟩,⟨Z2435,(R (R Z5617 u26 26) u103 103),Z2435,Z2435⟩,⟨Z3321,Z6849,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3672,(R Z7312 u40 40),(R u1 Z41 1)⟩,⟨Z1122,(R Z4764 u72 72),Z1122,Z1122⟩,⟨Z1969,Z5298,Z1969,Z1969⟩,⟨Z2626,(R Z5818 u103 103),Z2626,Z2626⟩⟩,⟨⟨(R Z298 u66 66),(R Z3982 u72 72),Z7683,(R Z298 u66 66)⟩,⟨Z1245,(R (R Z4845 u27 27) u72 72),Z1245,Z1245⟩,⟨Z2186,(R Z5423 u103 103),Z2186,Z2186⟩,⟨Z2817,Z6198,Z2817,Z2817⟩⟩,⟨⟨(R Z562 u76 76),Z4220,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1534 93),Z5101,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2302 45),(R Z5531 u27 27),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3042,Z6594,Z3042,Z3042⟩⟩,⟨⟨(R Z908 u26 26),(R (R Z4483 u27 27) u103 103),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1828,(R (R Z5200 u20 20) u103 103),Z1828,Z1828⟩,⟨(R u128 (R u80 Z2481 80) 128),(R (R (R Z5655 u27 27) u32 32) u103 103),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨Z3373,Z6952,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3735,Z7390,(R u65 Z116 65)⟩,⟨Z1146,(R (R Z4785 u20 20) u72 72),Z1146,Z1146⟩,⟨Z2003,(R Z5330 u20 20),Z2003,Z2003⟩,⟨(R Z2679 u124 124),Z5879,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4016 u72 72),(R Z7772 u40 40),(R (R Z351 u72 72) u103 103)⟩,⟨Z1350,(R (R Z4868 u72 72) u103 103),Z1350,Z1350⟩,⟨Z2219,(R Z5445 u27 27),Z2219,Z2219⟩,⟨(R (R Z2864 u40 40) u64 64),Z6366,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4276 u20 20),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1595 93),(R Z5121 u26 26),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2330 45),Z5555,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u60 (R u28 Z3072 28) 60),Z6666,(R u60 (R u28 Z3072 28) 60),(R u60 (R u28 Z3072 28) 60)⟩⟩,⟨⟨Z969,(R Z4526 u32 32),Z969,Z969⟩,⟨Z1853,(R Z5223 u27 27),Z1853,Z1853⟩,⟨(R u113 Z2515 113),(R (R Z5682 u27 27) u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3458,(R Z7012 u40 40),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),Z3794,Z7559,(R (R (R Z188 u66 66) u72 72) u76 76)⟩,⟨Z1180,(R Z4806 u72 72),Z1180,Z1180⟩,⟨(R u109 Z2121 109),(R (R Z5357 u20 20) u27 27),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2758 u62 62),Z6006,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4126 u20 20),(R Z7808 u40 40),(R u65 Z446 65)⟩,⟨(R Z1409 u92 92),(R Z4894 u72 72),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2240,Z5467,Z2240,Z2240⟩,⟨(R u128 Z2881 128),Z6430,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R Z746 u16 16),Z4344,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1733,(R Z5142 u32 32),Z1733,Z1733⟩,⟨(R u45 Z2383 45),(R (R (R Z5587 u26 26) u27 27) u32 32),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u128 Z3245 128),Z6757,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z1022,Z4608,Z1022,Z1022⟩,⟨Z1869,(R Z5243 u26 26),Z1869,Z1869⟩,⟨(R u49 Z2532 49),(R Z5713 u32 32),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3505,Z7130,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3635,(R Z7230 u40 40),(R u65 Z27 65)⟩,⟨(R u93 Z1088 93),(R (R Z4752 u20 20) u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1953,Z5278,Z1953,Z1953⟩,⟨(R u49 Z2590 49),(R Z5746 u32 32),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z264,Z3861,(R Z7662 u40 40),Z264⟩,⟨Z1217,(R (R Z4831 u26 26) u72 72),Z1217,Z1217⟩,⟨Z2173,(R Z5399 u20 20),Z2173,Z2173⟩,⟨Z2792,Z6114,Z2792,Z2792⟩⟩,⟨⟨Z525,(R Z4192 u20 20),Z525,Z525⟩,⟨(R u93 Z1494 93),(R Z5079 u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2273,(R (R Z5513 u26 26) u103 103),Z2273,Z2273⟩,⟨(R u126 Z2989 126),Z6543,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4451 u26 26),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1811,Z5179,Z1811,Z1811⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z5627 u26 26) u103 103),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3333,(R Z6858 u40 40),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z88,Z3682,(R Z7324 u40 40),Z88⟩,⟨Z1131,(R Z4770 u72 72),Z1131,Z1131⟩,⟨Z1974,Z5306,Z1974,Z1974⟩,⟨(R u60 Z2645 60),(R Z5827 u103 103),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z308,(R Z3990 u72 72),(R Z7741 u40 40),Z308⟩,⟨(R Z1253 u72 72),(R (R (R Z4851 u32 32) u72 72) u103 103),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2197,Z5427,Z2197,Z2197⟩,⟨(R Z2834 u103 103),Z6242,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u12 Z569 12),Z4231,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1567 29),Z5105,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2313 109),(R Z5535 u32 32),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3046 u124 124),(R Z6606 u40 40),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z927,(R Z4500 u27 27),Z927,Z927⟩,⟨Z1838,(R Z5207 u20 20),Z1838,Z1838⟩,⟨(R u49 Z2494 49),(R (R Z5659 u27 27) u32 32),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3388,(R Z6974 u40 40),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R Z7523 u40 40),(R u65 Z126 65)⟩,⟨Z1155,(R (R Z4790 u20 20) u72 72),Z1155,Z1155⟩,⟨(R Z2077 u103 103),(R Z5334 u20 20),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u113 Z2708 113),Z5966,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z359,(R Z4024 u72 72),Z7777,Z359⟩,⟨(R Z1356 u92 92),(R (R Z4876 u72 72) u103 103),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2223,(R Z5449 u27 27),Z2223,Z2223⟩,⟨(R u128 Z2868 128),Z6374,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4300 u20 20),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R (R Z5127 u27 27) u32 32),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u45 Z2336 45),(R Z5561 u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u128 (R u126 Z3196 126) 128),Z6682,(R u128 (R u126 Z3196 126) 128),(R u128 (R u126 Z3196 126) 128)⟩⟩,⟨⟨Z979,(R Z4534 u32 32),Z979,Z979⟩,⟨Z1857,(R Z5227 u103 103),Z1857,Z1857⟩,⟨(R u113 Z2519 113),(R Z5689 u27 27),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3464,Z7029,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z194,Z3816,(R Z7597 u40 40),Z194⟩,⟨Z1186,(R (R Z4813 u26 26) u72 72),Z1186,Z1186⟩,⟨Z2136,(R (R Z5363 u20 20) u32 32),Z2136,Z2136⟩,⟨Z2764,Z6022,Z2764,Z2764⟩⟩,⟨⟨(R u12 Z460 12),Z4134,(R Z7813 u40 40),(R u12 Z460 12)⟩,⟨(R u29 Z1468 29),Z5059,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2245 60),Z5477,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u128 Z2886 128),Z6454,(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4376 u27 27),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1749,Z5152,Z1749,Z1749⟩,⟨(R u45 Z2393 45),(R (R Z5592 u26 26) u27 27),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u128 (R u126 Z3294 126) 128),(R Z6771 u40 40),(R u128 (R u126 Z3294 126) 128),(R u128 (R u126 Z3294 126) 128)⟩⟩,⟨⟨Z1031,(R Z4631 u103 103),Z1031,Z1031⟩,⟨(R u45 Z1879 45),(R Z5249 u27 27),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2552 113),(R Z5719 u32 32),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3531,(R Z7146 u40 40),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3642,(R Z7265 u40 40),(R u65 Z31 65)⟩,⟨Z1108,(R (R Z4756 u27 27) u72 72),Z1108,Z1108⟩,⟨Z1960,(R Z5285 u103 103),Z1960,Z1960⟩,⟨(R u113 Z2604 113),Z5798,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z270,Z3880,Z7667,Z270⟩,⟨Z1228,(R (R Z4837 u26 26) u72 72),Z1228,Z1228⟩,⟨Z2177,(R Z5407 u20 20),Z2177,Z2177⟩,⟨Z2797,Z6134,Z2797,Z2797⟩⟩,⟨⟨Z554,(R Z4203 u26 26),Z554,Z554⟩,⟨(R u29 Z1508 29),(R Z5084 u20 20),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z5517 u26 26),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z2996 u124 124),Z6562,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4468 u26 26),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1815,Z5189,Z1815,Z1815⟩,⟨(R u80 Z2470 80),(R Z5638 u26 26),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3351,Z6863,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3708,(R Z7354 u40 40),(R u1 Z92 1)⟩,⟨Z1135,(R Z4774 u72 72),Z1135,Z1135⟩,⟨Z1990,(R (R Z5315 u20 20) u27 27),Z1990,Z1990⟩,⟨Z2664,Z5838,Z2664,Z2664⟩⟩,⟨⟨Z321,(R Z3996 u72 72),(R Z7745 u40 40),Z321⟩,⟨(R u93 Z1287 93),(R (R Z4855 u32 32) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2204,(R Z5434 u26 26),Z2204,Z2204⟩,⟨(R Z2838 u103 103),(R Z6262 u40 40),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4240,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u93 Z1581 93),Z5109,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2318 109),(R Z5541 u32 32),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3050 u124 124),(R Z6622 u40 40),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z936,(R Z4515 u32 32),Z936,Z936⟩,⟨Z1845,(R Z5211 u32 32),Z1845,Z1845⟩,⟨(R u113 Z2507 113),(R Z5671 u27 27),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3399,Z6978,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3761,(R Z7539 u40 40),(R u65 Z130 65)⟩,⟨Z1170,(R (R Z4794 u20 20) u72 72),Z1170,Z1170⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R (R Z5341 u20 20) u26 26) u32 32),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u113 Z2720 113),Z5989,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z4032 u72 72),(R Z7798 u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1400,(R (R Z4882 u72 72) u103 103),Z1400,Z1400⟩,⟨Z2230,(R Z5455 u32 32),Z2230,Z2230⟩,⟨Z2873,Z6390,Z2873,Z2873⟩⟩,⟨⟨(R Z694 u16 16),(R Z4320 u26 26),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5132 u27 27),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z5568,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨(R u126 (R Z3209 u125 125) 126),Z6702,(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨Z984,(R Z4539 u32 32),Z984,Z984⟩,⟨Z1861,Z5231,Z1861,Z1861⟩,⟨(R u49 Z2524 49),(R Z5698 u27 27),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3489,Z7088,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3823,(R Z7607 u40 40),(R u65 Z226 65)⟩,⟨Z1192,(R Z4817 u72 72),Z1192,Z1192⟩,⟨Z2154,(R (R Z5367 u20 20) u32 32),Z2154,Z2154⟩,⟨Z2773,Z6046,Z2773,Z2773⟩⟩,⟨⟨Z492,(R Z4148 u32 32),Z7823,Z492⟩,⟨(R u29 Z1474 29),Z5063,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 Z2250 60),(R Z5484 u103 103),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u113 Z2921 113),Z6466,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z776,(R Z4391 u103 103),Z776,Z776⟩,⟨(R Z1760 u66 66),Z5158,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u45 Z2397 45),(R (R Z5599 u26 26) u32 32),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u128 (R u126 Z3305 126) 128),(R Z6810 u40 40),(R u128 (R u126 Z3305 126) 128),(R u128 (R u126 Z3305 126) 128)⟩⟩,⟨⟨Z1038,(R Z4648 u103 103),Z1038,Z1038⟩,⟨(R u109 Z1917 109),(R Z5253 u27 27),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2556 113),(R (R Z5726 u32 32) u103 103),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3542,(R Z7150 u40 40),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3649,(R Z7270 u40 40),(R u1 Z37 1)⟩,⟨Z1117,(R (R Z4760 u72 72) u103 103),Z1117,Z1117⟩,⟨Z1965,(R Z5291 u103 103),Z1965,Z1965⟩,⟨(R u113 Z2614 113),Z5806,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z293,Z3884,Z7671,Z293⟩,⟨Z1234,(R (R (R Z4841 u27 27) u72 72) u103 103),Z1234,Z1234⟩,⟨Z2182,(R Z5418 u26 26),Z2182,Z2182⟩,⟨Z2810,Z6150,Z2810,Z2810⟩⟩,⟨⟨Z558,(R Z4211 u32 32),Z558,Z558⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5091 u32 32),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u45 Z2297 45),(R Z5525 u27 27),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3005 60),Z6578,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R (R Z904 u20 20) u26 26),(R Z4474 u27 27),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨Z1821,(R (R Z5196 u20 20) u27 27),Z1821,Z1821⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z5646 u26 26),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3359,Z6894,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3719,(R Z7371 u40 40),(R u1 Z102 1)⟩,⟨Z1142,(R Z4779 u72 72),Z1142,Z1142⟩,⟨(R Z1998 u40 40),(R Z5322 u20 20),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2675 u124 124),Z5853,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4006 u32 32) u72 72),Z7761,(R Z347 u72 72)⟩,⟨Z1304,(R Z4862 u72 72),Z1304,Z1304⟩,⟨Z2212,(R Z5438 u26 26),Z2212,Z2212⟩,⟨Z2844,Z6278,Z2844,Z2844⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4257 u20 20),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1591 93),(R (R Z5115 u26 26) u27 27),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2324 109),Z5547,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u60 (R u28 Z3062 28) 60),Z6646,(R u60 (R u28 Z3062 28) 60),(R u60 (R u28 Z3062 28) 60)⟩⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R Z4520 u32 32),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1849,Z5217,Z1849,Z1849⟩,⟨(R u113 Z2511 113),(R Z5676 u27 27),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3452,(R Z7001 u40 40),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3765,(R Z7543 u40 40),(R u12 Z152 12)⟩,⟨Z1175,(R (R Z4800 u26 26) u72 72),Z1175,Z1175⟩,⟨(R u45 Z2090 45),(R (R Z5351 u20 20) u26 26),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2746,(R Z5998 u40 40),Z2746,Z2746⟩⟩,⟨⟨(R u1 Z408 1),(R Z4047 u72 72),(R Z7803 u40 40),(R u1 Z408 1)⟩,⟨Z1404,(R Z4888 u72 72),Z1404,Z1404⟩,⟨Z2236,(R Z5459 u32 32),Z2236,Z2236⟩,⟨(R u128 Z2877 128),Z6414,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u80 Z711 80),Z4334,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5138 u32 32),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z5576,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨(R Z3234 u64 64),Z6741,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1016,Z4556,Z1016,Z1016⟩,⟨Z1865,(R Z5238 u26 26),Z1865,Z1865⟩,⟨(R u49 Z2528 49),(R (R Z5709 u32 32) u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3496,(R Z7110 u40 40),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3827,Z7614,(R u65 Z239 65)⟩,⟨Z1197,(R Z4821 u72 72),Z1197,Z1197⟩,⟨Z2159,(R (R Z5374 u20 20) u103 103),Z2159,Z2159⟩,⟨(R u126 Z2777 126),Z6066,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R (R Z507 u66 66) u76 76),(R Z4160 u103 103),Z7835,(R (R Z507 u66 66) u76 76)⟩,⟨(R u29 Z1483 29),Z5068,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u12 Z2255 12),Z5494,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u113 Z2934 113),Z6478,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z819 80),Z4404,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1765,Z5164,Z1765,Z1765⟩,⟨(R u109 Z2420 109),(R (R Z5603 u26 26) u32 32),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3317,(R Z6840 u40 40),Z3317,Z3317⟩⟩,⟨⟨Z1042,Z4691,Z1042,Z1042⟩,⟨Z1931,(R Z5259 u32 32),Z1931,Z1931⟩,⟨(R u49 Z2576 49),(R Z5732 u32 32),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3547,Z7165,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3620,Z7186,(R u65 Z24 65)⟩,⟨(R u93 Z1077 93),Z4708,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1948 u40 40),(R Z5267 u32 32),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u49 Z2587 49),(R Z5739 u32 32),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z261,Z3847,Z7653,Z261⟩,⟨Z1204,(R (R Z4828 u26 26) u72 72),Z1204,Z1204⟩,⟨Z2170,(R (R Z5390 u20 20) u103 103),Z2170,Z2170⟩,⟨Z2787,Z6086,Z2787,Z2787⟩⟩,⟨⟨(R u12 Z516 12),Z4187,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1490 93),(R (R Z5075 u20 20) u26 26),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z5505,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R u126 Z2978 126),(R Z6538 u40 40),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4437 u26 26) u103 103),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1799,Z5172,Z1799,Z1799⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z5619 u26 26),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3325,Z6850,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3675,Z7313,(R u1 Z42 1)⟩,⟨Z1124,(R Z4767 u72 72),Z1124,Z1124⟩,⟨Z1971,Z5299,Z1971,Z1971⟩,⟨Z2628,(R Z5819 u103 103),Z2628,Z2628⟩⟩,⟨⟨(R (R Z299 u66 66) u72 72),(R Z3984 u72 72),(R Z7733 u40 40),(R (R Z299 u66 66) u72 72)⟩,⟨(R Z1250 u72 72),(R (R Z4848 u27 27) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2187,Z5424,Z2187,Z2187⟩,⟨Z2820,(R Z6202 u40 40),Z2820,Z2820⟩⟩,⟨⟨(R Z563 u76 76),(R Z4223 u103 103),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5102 u26 26),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 Z2303 45),(R Z5532 u32 32),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3043,(R Z6601 u40 40),Z3043,Z3043⟩⟩,⟨⟨Z920,(R (R Z4484 u27 27) u103 103),Z920,Z920⟩,⟨Z1832,(R Z5202 u20 20),Z1832,Z1832⟩,⟨(R u49 Z2490 49),(R (R Z5656 u27 27) u32 32),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3375,(R Z6963 u40 40),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3737,(R Z7493 u40 40),(R u65 Z117 65)⟩,⟨Z1147,(R (R (R Z4787 u20 20) u27 27) u72 72),Z1147,Z1147⟩,⟨Z2067,(R Z5331 u20 20),Z2067,Z2067⟩,⟨(R Z2680 u124 124),Z5935,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4018 u72 72) u103 103),(R Z7773 u40 40),(R Z352 u103 103)⟩,⟨Z1353,(R Z4869 u72 72),Z1353,Z1353⟩,⟨Z2220,(R (R Z5446 u27 27) u103 103),Z2220,Z2220⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z6369 u40 40),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4288 u20 20),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u80 Z1640 80),(R Z5122 u26 26),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u45 Z2331 45),Z5558,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u60 Z3073 60) u64 64),Z6674,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z970,(R Z4527 u32 32),Z970,Z970⟩,⟨Z1854,(R Z5224 u32 32),Z1854,Z1854⟩,⟨(R u113 Z2516 113),(R (R Z5683 u27 27) u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3460,(R Z7013 u40 40),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),Z3799,(R Z7570 u40 40),(R (R (R Z189 u66 66) u72 72) u76 76)⟩,⟨Z1181,(R Z4808 u72 72),Z1181,Z1181⟩,⟨(R u109 Z2122 109),(R (R Z5358 u20 20) u27 27),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2759 u62 62),Z6010,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4128 u20 20),(R Z7809 u40 40),(R u65 Z447 65)⟩,⟨(R Z1410 u92 92),(R Z4897 u72 72),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2241,(R Z5473 u103 103),Z2241,Z2241⟩,⟨(R u128 Z2883 128),Z6434,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4356,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1734,(R Z5144 u32 32),Z1734,Z1734⟩,⟨(R u45 Z2384 45),(R (R Z5589 u26 26) u27 27),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3263 u125 125),Z6760,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z1025,Z4619,Z1025,Z1025⟩,⟨Z1870,(R Z5246 u26 26),Z1870,Z1870⟩,⟨(R u113 Z2549 113),(R Z5716 u32 32),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3506,(R Z7137 u40 40),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3637,Z7231,(R u65 Z28 65)⟩,⟨Z1091,(R Z4753 u72 72),Z1091,Z1091⟩,⟨Z1954,Z5279,Z1954,Z1954⟩,⟨(R u49 Z2591 49),(R Z5749 u32 32),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z267,Z3866,(R Z7663 u40 40),Z267⟩,⟨(R (R Z1222 u20 20) u32 32),(R (R Z4832 u26 26) u72 72),(R (R Z1222 u20 20) u32 32),(R (R Z1222 u20 20) u32 32)⟩,⟨Z2174,(R Z5402 u20 20),Z2174,Z2174⟩,⟨Z2794,Z6118,Z2794,Z2794⟩⟩,⟨⟨(R Z538 u27 27),Z4194,(R Z538 u27 27),(R Z538 u27 27)⟩,⟨(R u93 Z1496 93),(R (R Z5080 u20 20) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2279,(R Z5514 u26 26),Z2279,Z2279⟩,⟨(R u126 Z2990 126),Z6546,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4452 u26 26),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1812 u103 103),Z5182,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z5628 u26 26) u103 103),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3335,(R Z6859 u40 40),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3684,(R Z7335 u40 40),(R u1 Z89 1)⟩,⟨Z1132,(R (R Z4771 u26 26) u72 72),Z1132,Z1132⟩,⟨Z1975,Z5309,Z1975,Z1975⟩,⟨(R Z2651 u20 20),(R Z5828 u103 103),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z309,(R Z3991 u72 72),(R Z7742 u40 40),Z309⟩,⟨Z1254,(R (R Z4852 u32 32) u72 72),Z1254,Z1254⟩,⟨Z2198,Z5430,Z2198,Z2198⟩,⟨Z2835,Z6246,Z2835,Z2835⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z4235,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u29 Z1568 29),Z5106,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2314 109),(R Z5536 u32 32),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3047 u124 124),(R Z6610 u40 40),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z932 u66 66),(R Z4511 u27 27),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R Z1840 u40 40),Z5208,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2495 49),(R (R Z5662 u27 27) u32 32),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3392,Z6975,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,(R Z7531 u40 40),(R u65 Z127 65)⟩,⟨Z1158,(R (R (R Z4791 u20 20) u72 72) u103 103),Z1158,Z1158⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5335 u20 20),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u113 Z2713 113),Z5974,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z365,(R Z4027 u72 72),Z7782,Z365⟩,⟨(R Z1357 u92 92),(R (R Z4877 u72 72) u103 103),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2224,(R Z5450 u27 27),Z2224,Z2224⟩,⟨Z2869,Z6378,Z2869,Z2869⟩⟩,⟨⟨Z671,(R Z4312 u20 20),Z671,Z671⟩,⟨(R u128 (R u80 Z1652 80) 128),(R Z5129 u27 27),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u45 Z2338 45),(R Z5562 u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u128 (R u126 Z3197 126) 128),Z6683,(R u128 (R u126 Z3197 126) 128),(R u128 (R u126 Z3197 126) 128)⟩⟩,⟨⟨Z980,(R Z4535 u32 32),Z980,Z980⟩,⟨Z1858,Z5228,Z1858,Z1858⟩,⟨(R u113 Z2521 113),(R Z5692 u27 27),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3465,(R Z7045 u40 40),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3817,Z7599,(R u1 Z195 1)⟩,⟨Z1187,(R (R Z4814 u27 27) u72 72),Z1187,Z1187⟩,⟨Z2145,(R (R Z5364 u20 20) u32 32),Z2145,Z2145⟩,⟨(R u126 Z2768 126),Z6030,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u12 Z470 12),Z4136,(R Z7815 u40 40),(R u12 Z470 12)⟩,⟨(R u29 Z1470 29),(R Z5060 u26 26),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u12 Z2246 12),Z5480,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2889,Z6458,Z2889,Z2889⟩⟩,⟨⟨(R u80 Z757 80),(R Z4378 u32 32),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1750,Z5153,Z1750,Z1750⟩,⟨(R u45 Z2394 45),(R (R Z5593 u26 26) u27 27),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u128 Z3299 128),Z6772,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩,⟨⟨Z1034,(R Z4635 u103 103),Z1034,Z1034⟩,⟨(R u45 Z1880 45),(R (R Z5250 u27 27) u103 103),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2553 113),(R Z5721 u32 32),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3536,(R Z7147 u40 40),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3644,(R Z7266 u40 40),(R u65 Z32 65)⟩,⟨Z1111,(R (R Z4757 u32 32) u72 72),Z1111,Z1111⟩,⟨Z1961,(R Z5286 u103 103),Z1961,Z1961⟩,⟨(R u113 Z2605 113),Z5801,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z281,Z3881,Z7668,Z281⟩,⟨Z1229,(R (R (R Z4838 u27 27) u32 32) u72 72),Z1229,Z1229⟩,⟨Z2178,(R Z5408 u20 20),Z2178,Z2178⟩,⟨Z2804,(R Z6138 u40 40),Z2804,Z2804⟩⟩,⟨⟨Z555,(R Z4207 u27 27),Z555,Z555⟩,⟨(R u93 Z1527 93),(R Z5087 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2292 u76 76) u124 124),(R Z5520 u26 26),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z2999,(R Z6570 u40 40),Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4470 u27 27) u32 32),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1817 u103 103),(R Z5193 u20 20),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z5639 u26 26),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3352,Z6865,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3710,Z7355,(R u1 Z99 1)⟩,⟨Z1137,(R Z4775 u72 72),Z1137,Z1137⟩,⟨Z1994,(R (R Z5316 u20 20) u32 32),Z1994,Z1994⟩,⟨Z2667,Z5843,Z2667,Z2667⟩⟩,⟨⟨Z323,(R (R Z4000 u26 26) u72 72),(R Z7746 u40 40),Z323⟩,⟨(R u93 Z1292 93),(R (R Z4858 u32 32) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2209,(R (R Z5435 u26 26) u103 103),Z2209,Z2209⟩,⟨(R Z2839 u103 103),Z6266,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u12 Z580 12),Z4251,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1582 93),Z5110,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2319 109),(R Z5543 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 Z3054 60),Z6630,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R (R Z957 u20 20) u27 27),(R Z4516 u32 32),(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨Z1846,Z5213,Z1846,Z1846⟩,⟨(R u113 Z2508 113),(R (R Z5672 u27 27) u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3427,Z6979,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z139,Z3762,(R Z7540 u40 40),Z139⟩,⟨Z1171,(R (R Z4795 u20 20) u72 72),Z1171,Z1171⟩,⟨(R Z2082 u72 72),(R (R (R Z5344 u20 20) u26 26) u103 103),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u113 Z2726 113),Z5990,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R Z4034 u72 72),(R Z7799 u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1401,(R Z4883 u72 72),Z1401,Z1401⟩,⟨Z2231,(R (R Z5456 u32 32) u103 103),Z2231,Z2231⟩,⟨(R u128 Z2874 128),Z6394,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4324 u27 27),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5133 u27 27),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2360 109),Z5571,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3211,(R Z6723 u40 40),Z3211,Z3211⟩⟩,⟨⟨Z985,(R Z4550 u32 32),Z985,Z985⟩,⟨Z1862,Z5234,Z1862,Z1862⟩,⟨(R u49 Z2525 49),(R Z5701 u27 27),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3491,Z7091,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3824,(R Z7608 u40 40),(R u65 Z227 65)⟩,⟨Z1193,(R (R Z4818 u72 72) u103 103),Z1193,Z1193⟩,⟨Z2156,(R (R Z5368 u20 20) u32 32),Z2156,Z2156⟩,⟨(R u126 Z2774 126),Z6050,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z495,Z4152,Z7825,Z495⟩,⟨(R u29 Z1475 29),Z5064,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u12 Z2251 12),(R Z5487 u103 103),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u113 Z2927 113),Z6467,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z806 80),(R Z4392 u103 103),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1761 u66 66),Z5159,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u45 Z2398 45),(R (R (R Z5600 u26 26) u32 32) u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u128 (R u126 Z3306 126) 128),(R Z6821 u40 40),(R u128 (R u126 Z3306 126) 128),(R u128 (R u126 Z3306 126) 128)⟩⟩,⟨⟨(R Z1039 u92 92),Z4671,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z1920 u103 103),(R Z5254 u27 27),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2557 113),(R (R Z5727 u32 32) u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3543,Z7153,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3651,Z7274,(R u1 Z38 1)⟩,⟨Z1118,(R Z4761 u72 72),Z1118,Z1118⟩,⟨Z1966,Z5293,Z1966,Z1966⟩,⟨(R u113 Z2615 113),Z5807,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z294 u66 66) u72 72),Z3885,Z7674,(R (R Z294 u66 66) u72 72)⟩,⟨Z1236,(R (R Z4842 u27 27) u72 72),Z1236,Z1236⟩,⟨Z2183,(R Z5419 u27 27),Z2183,Z2183⟩,⟨Z2811,Z6154,Z2811,Z2811⟩⟩,⟨⟨(R Z559 u76 76),(R Z4212 u32 32),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1531 93),(R Z5094 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2298 45),(R Z5526 u27 27),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3037,Z6582,Z3037,Z3037⟩⟩,⟨⟨(R (R Z905 u20 20) u26 26),(R Z4476 u27 27),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨Z1822,(R (R Z5197 u20 20) u32 32),Z1822,Z1822⟩,⟨(R u128 Z2478 128),(R Z5649 u26 26),(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨Z3361,Z6905,Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3722,(R Z7372 u40 40),(R u1 Z103 1)⟩,⟨Z1143,(R Z4780 u72 72),Z1143,Z1143⟩,⟨(R Z1999 u40 40),(R Z5326 u20 20),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z2676 u124 124),Z5856,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4007 u32 32) u72 72),(R Z7769 u40 40),(R (R Z348 u72 72) u103 103)⟩,⟨Z1341,(R Z4863 u72 72),Z1341,Z1341⟩,⟨Z2214,(R Z5439 u26 26),Z2214,Z2214⟩,⟨Z2847,Z6350,Z2847,Z2847⟩⟩,⟨⟨Z618,(R Z4260 u20 20),Z618,Z618⟩,⟨(R u93 Z1592 93),(R (R Z5116 u26 26) u32 32),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2326 109),Z5550,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u60 Z3066 60),Z6654,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z962 u27 27),(R (R Z4522 u32 32) u103 103),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1850,Z5218,Z1850,Z1850⟩,⟨(R u113 Z2512 113),(R Z5679 u27 27),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3454,(R Z7009 u40 40),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3767,(R Z7544 u40 40),(R u12 Z159 12)⟩,⟨Z1177,(R (R Z4801 u27 27) u72 72),Z1177,Z1177⟩,⟨(R u109 Z2110 109),(R (R (R Z5352 u20 20) u27 27) u32 32),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2747,Z6001,Z2747,Z2747⟩⟩,⟨⟨(R u65 Z434 65),(R Z4048 u72 72),(R Z7804 u40 40),(R u65 Z434 65)⟩,⟨Z1406,(R Z4889 u72 72),Z1406,Z1406⟩,⟨Z2237,(R Z5460 u32 32),Z2237,Z2237⟩,⟨Z2878,(R Z6418 u40 40),Z2878,Z2878⟩⟩,⟨⟨(R u80 Z712 80),Z4336,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5139 u32 32),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2364 109),Z5577,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3235 u64 64),Z6748,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1018,(R Z4560 u103 103),Z1018,Z1018⟩,⟨Z1866,(R (R Z5239 u26 26) u103 103),Z1866,Z1866⟩,⟨(R u49 Z2529 49),(R Z5710 u32 32),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3498,Z7111,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z244,Z3829,Z7625,Z244⟩,⟨Z1198,(R Z4822 u72 72),Z1198,Z1198⟩,⟨Z2162,(R Z5378 u20 20),Z2162,Z2162⟩,⟨(R u126 Z2778 126),(R Z6070 u40 40),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4171,Z7844,(R (R Z509 u66 66) u76 76)⟩,⟨(R u93 Z1485 93),Z5069,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 (R u12 Z2258 12) 60),Z5495,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R u113 Z2939 113),Z6482,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4408,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨Z1770,(R Z5166 u103 103),Z1770,Z1770⟩,⟨(R u109 Z2421 109),(R (R Z5604 u26 26) u32 32),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3318,Z6841,Z3318,Z3318⟩⟩,⟨⟨(R u29 Z1044 29),Z4692,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1943,(R (R Z5260 u32 32) u103 103),Z1943,Z1943⟩,⟨(R u49 Z2577 49),(R Z5733 u32 32),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3550,Z7176,Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3632,Z7205,(R u65 Z25 65)⟩,⟨(R u93 Z1082 93),Z4717,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1950 u40 40),Z5271,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u49 Z2588 49),(R Z5742 u32 32),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z262,Z3854,(R Z7660 u40 40),Z262⟩,⟨Z1205,(R (R Z4829 u26 26) u72 72),Z1205,Z1205⟩,⟨Z2171,(R (R Z5391 u20 20) u103 103),Z2171,Z2171⟩,⟨Z2789,Z6094,Z2789,Z2789⟩⟩,⟨⟨(R u12 Z517 12),Z4188,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u93 Z1491 93),(R (R Z5076 u20 20) u27 27),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2269,(R (R Z5509 u26 26) u27 27),Z2269,Z2269⟩,⟨(R u126 Z2979 126),Z6541,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4440 u26 26) u103 103),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1800,Z5177,Z1800,Z1800⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z5621 u26 26),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3328,(R Z6856 u40 40),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3677,Z7318,(R u1 Z44 1)⟩,⟨Z1127,(R (R Z4768 u20 20) u72 72),Z1127,Z1127⟩,⟨Z1972,Z5302,Z1972,Z1972⟩,⟨(R u60 Z2633 60),(R Z5822 u103 103),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z300,(R (R Z3986 u20 20) u72 72),Z7734,Z300⟩,⟨(R Z1251 u72 72),(R (R Z4849 u32 32) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2188,Z5425,Z2188,Z2188⟩,⟨Z2828,Z6214,Z2828,Z2828⟩⟩,⟨⟨(R u12 Z567 12),(R Z4224 u103 103),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5103 u27 27),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u45 Z2306 45),(R Z5533 u32 32),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3044,(R Z6602 u40 40),Z3044,Z3044⟩⟩,⟨⟨Z922,(R Z4488 u27 27),Z922,Z922⟩,⟨Z1833,(R Z5203 u20 20),Z1833,Z1833⟩,⟨(R u49 Z2491 49),(R (R Z5657 u27 27) u32 32),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3382,Z6965,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3738,(R Z7504 u40 40),(R u65 Z118 65)⟩,⟨Z1148,(R (R (R Z4788 u20 20) u32 32) u72 72),Z1148,Z1148⟩,⟨Z2068,(R (R Z5332 u20 20) u103 103),Z2068,Z2068⟩,⟨Z2681,Z5954,Z2681,Z2681⟩⟩,⟨⟨Z354,(R (R Z4019 u72 72) u103 103),(R Z7774 u40 40),Z354⟩,⟨(R Z1354 u92 92),(R Z4872 u72 72),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2221,(R Z5447 u27 27),Z2221,Z2221⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z6370 u40 40),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4292 u20 20),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5123 u26 26),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u45 Z2333 45),(R Z5559 u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6678,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z971,(R Z4531 u32 32),Z971,Z971⟩,⟨Z1855,Z5225,Z1855,Z1855⟩,⟨(R u113 Z2517 113),(R (R Z5686 u27 27) u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3462,Z7017,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z3800,Z7571,(R (R Z190 u66 66) u72 72)⟩,⟨Z1182,(R Z4809 u72 72),Z1182,Z1182⟩,⟨(R u109 Z2128 109),(R (R Z5359 u20 20) u27 27),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2760 u62 62),Z6014,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z455,Z4130,(R Z7810 u40 40),Z455⟩,⟨(R Z1411 u92 92),(R Z4900 u72 72),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2242,Z5475,Z2242,Z2242⟩,⟨(R u128 Z2884 128),Z6438,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4368,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1735,(R Z5147 u32 32),Z1735,Z1735⟩,⟨(R u45 Z2385 45),(R (R (R Z5590 u26 26) u27 27) u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u128 (R u126 Z3292 126) 128),Z6766,(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨Z1027,Z4620,Z1027,Z1027⟩,⟨Z1871,(R (R Z5247 u27 27) u32 32),Z1871,Z1871⟩,⟨(R u113 Z2550 113),(R (R Z5717 u32 32) u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3527,Z7138,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3639,Z7234,(R u65 Z29 65)⟩,⟨Z1095,(R Z4754 u72 72),Z1095,Z1095⟩,⟨Z1956,Z5281,Z1956,Z1956⟩,⟨(R u113 Z2602 113),(R Z5792 u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z268,Z3868,(R Z7664 u40 40),Z268⟩,⟨(R Z1224 u20 20),(R (R Z4833 u26 26) u72 72),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2175,(R Z5403 u20 20),Z2175,Z2175⟩,⟨Z2795,Z6122,Z2795,Z2795⟩⟩,⟨⟨Z550,Z4196,Z550,Z550⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5081 u20 20),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2289 u124 124),(R Z5515 u26 26),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R u126 Z2991 126),Z6550,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4456 u26 26),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1813 u103 103),Z5183,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R Z5631 u26 26) u103 103),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3337,(R Z6860 u40 40),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3688,Z7336,(R u1 Z90 1)⟩,⟨Z1133,(R (R Z4772 u27 27) u72 72),Z1133,Z1133⟩,⟨Z1976,(R Z5313 u20 20),Z1976,Z1976⟩,⟨Z2660,(R Z5831 u103 103),Z2660,Z2660⟩⟩,⟨⟨Z310,(R Z3992 u72 72),(R Z7743 u40 40),Z310⟩,⟨(R u93 Z1281 93),(R (R Z4853 u32 32) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2199,(R (R Z5431 u26 26) u27 27),Z2199,Z2199⟩,⟨(R Z2836 u103 103),Z6254,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u12 Z574 12),Z4236,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1569 29),(R Z5107 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2315 109),(R Z5537 u32 32),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3048 u124 124),(R Z6614 u40 40),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z933 u66 66),(R Z4512 u27 27),(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R Z1843 u40 40),(R Z5209 u26 26),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2505 49),(R (R Z5664 u27 27) u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3393,Z6976,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,Z7532,(R u65 Z128 65)⟩,⟨Z1167,(R (R Z4792 u20 20) u72 72),Z1167,Z1167⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z5336 u20 20),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u113 Z2714 113),Z5978,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4030 u72 72),Z7789,(R Z374 u16 16)⟩,⟨Z1358,(R (R Z4878 u72 72) u103 103),Z1358,Z1358⟩,⟨Z2225,(R Z5453 u27 27),Z2225,Z2225⟩,⟨(R u128 Z2871 128),Z6382,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R Z692 u16 16),Z4314,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5130 u27 27) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2356 109),(R Z5565 u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u128 (R u126 Z3198 126) 128),Z6690,(R u128 (R u126 Z3198 126) 128),(R u128 (R u126 Z3198 126) 128)⟩⟩,⟨⟨Z981,(R Z4536 u32 32),Z981,Z981⟩,⟨Z1859,Z5229,Z1859,Z1859⟩,⟨Z2522,(R Z5694 u27 27),Z2522,Z2522⟩,⟨Z3467,(R Z7060 u40 40),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z218,Z3818,(R Z7605 u40 40),Z218⟩,⟨Z1190,(R (R Z4815 u32 32) u72 72),Z1190,Z1190⟩,⟨Z2150,(R (R (R Z5365 u20 20) u32 32) u103 103),Z2150,Z2150⟩,⟨(R u126 Z2769 126),Z6034,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4146 u32 32),Z7818,(R u12 Z472 12)⟩,⟨(R u29 Z1472 29),(R Z5061 u27 27),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u60 Z2248 60),(R Z5482 u103 103),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z2893,(R Z6462 u40 40),Z2893,Z2893⟩⟩,⟨⟨(R u80 Z758 80),Z4384,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1755,Z5156,Z1755,Z1755⟩,⟨(R u45 Z2395 45),(R (R Z5597 u26 26) u27 27),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u128 Z3300 128),(R Z6798 u40 40),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨(R Z1036 u92 92),(R Z4636 u103 103),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u109 Z1905 109),(R Z5251 u27 27),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2554 113),(R Z5724 u32 32),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3538,(R Z7148 u40 40),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3645,(R Z7268 u40 40),(R (R u65 Z34 65) u66 66)⟩,⟨Z1114,(R Z4758 u72 72),Z1114,Z1114⟩,⟨Z1962,(R Z5287 u103 103),Z1962,Z1962⟩,⟨(R u113 Z2612 113),Z5802,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z282,Z3882,Z7669,Z282⟩,⟨Z1231,(R (R Z4839 u27 27) u72 72),Z1231,Z1231⟩,⟨Z2179,(R Z5411 u20 20),Z2179,Z2179⟩,⟨Z2807,Z6142,Z2807,Z2807⟩⟩,⟨⟨Z556,(R Z4208 u27 27),Z556,Z556⟩,⟨(R u93 Z1528 93),Z5088,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z5521 u27 27) u32 32),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u60 Z3000 60),Z6573,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4471 u27 27) u32 32),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1818,(R Z5194 u20 20),Z1818,Z1818⟩,⟨(R u80 Z2474 80),(R Z5642 u26 26),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3353,Z6876,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3715,(R Z7362 u40 40),(R u1 Z100 1)⟩,⟨Z1139,(R (R Z4776 u72 72) u103 103),Z1139,Z1139⟩,⟨Z1995,(R (R Z5319 u20 20) u103 103),Z1995,Z1995⟩,⟨Z2670,Z5846,Z2670,Z2670⟩⟩,⟨⟨Z340,(R (R Z4002 u27 27) u72 72),Z7748,Z340⟩,⟨(R u93 Z1293 93),(R Z4859 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2210,(R Z5436 u26 26),Z2210,Z2210⟩,⟨Z2840,Z6270,Z2840,Z2840⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z4252,(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨(R u93 Z1583 93),Z5111,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2321 109),Z5545,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u60 (R u28 Z3056 28) 60),Z6634,(R u60 (R u28 Z3056 28) 60),(R u60 (R u28 Z3056 28) 60)⟩⟩,⟨⟨(R (R Z958 u20 20) u27 27),(R Z4518 u32 32),(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,⟨Z1847,(R Z5214 u103 103),Z1847,Z1847⟩,⟨(R u113 Z2509 113),(R Z5674 u27 27),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3434,Z6980,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z141,Z3763,(R Z7541 u40 40),Z141⟩,⟨Z1172,(R (R Z4798 u20 20) u72 72),Z1172,Z1172⟩,⟨Z2083,(R (R Z5346 u20 20) u26 26),Z2083,Z2083⟩,⟨(R Z2731 u125 125),Z5993,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R Z4035 u72 72),(R Z7800 u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1402,(R Z4884 u72 72),Z1402,Z1402⟩,⟨Z2232,(R Z5457 u32 32),Z2232,Z2232⟩,⟨(R u128 Z2875 128),Z6402,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4326 u32 32),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5134 u27 27),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z5572,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨(R Z3232 u64 64),Z6724,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z986,(R Z4551 u32 32),Z986,Z986⟩,⟨Z1863,(R (R Z5235 u26 26) u27 27),Z1863,Z1863⟩,⟨(R u49 Z2526 49),(R Z5704 u27 27),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3493,(R Z7099 u40 40),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3825,(R Z7609 u40 40),(R u65 Z232 65)⟩,⟨Z1195,(R Z4819 u72 72),Z1195,Z1195⟩,⟨Z2157,(R (R Z5369 u20 20) u32 32),Z2157,Z2157⟩,⟨(R u126 Z2775 126),Z6054,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z504,Z4156,Z7828,Z504⟩,⟨(R u29 Z1476 29),Z5066,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u60 (R u12 Z2252 12) 60),Z5489,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R u113 Z2928 113),Z6470,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z807 80),Z4401,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1762 u66 66),Z5160,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u109 Z2409 109),(R (R Z5601 u26 26) u32 32),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u128 Z3310 128),Z6822,(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩,⟨⟨(R Z1040 u92 92),Z4672,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1924,(R Z5257 u27 27),Z1924,Z1924⟩,⟨(R u113 Z2558 113),(R (R Z5728 u32 32) u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3545,Z7154,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3654,Z7285,(R u1 Z39 1)⟩,⟨Z1119,(R Z4762 u72 72),Z1119,Z1119⟩,⟨Z1967,Z5294,Z1967,Z1967⟩,⟨(R u113 Z2616 113),Z5810,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),(R Z3978 u72 72),Z7676,(R (R Z295 u66 66) u72 72)⟩,⟨Z1238,(R (R Z4843 u27 27) u72 72),Z1238,Z1238⟩,⟨Z2184,(R Z5420 u32 32),Z2184,Z2184⟩,⟨Z2812,Z6162,Z2812,Z2812⟩⟩,⟨⟨(R Z560 u76 76),Z4216,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1532 93),Z5097,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2299 45),(R Z5527 u27 27),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3038,Z6586,Z3038,Z3038⟩⟩,⟨⟨(R Z906 u20 20),(R Z4480 u27 27),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1826,(R Z5198 u20 20),Z1826,Z1826⟩,⟨(R u80 Z2479 80),(R (R Z5653 u27 27) u32 32),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3363,(R Z6909 u40 40),Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3724,(R Z7373 u40 40),(R u1 Z104 1)⟩,⟨Z1144,(R Z4783 u72 72),Z1144,Z1144⟩,⟨(R Z2001 u40 40),(R (R Z5328 u20 20) u27 27),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2677,Z5859,Z2677,Z2677⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4010 u72 72),(R Z7770 u40 40),(R (R Z349 u72 72) u103 103)⟩,⟨Z1342,(R Z4864 u72 72),Z1342,Z1342⟩,⟨Z2217,(R Z5442 u26 26),Z2217,Z2217⟩,⟨Z2853,Z6354,Z2853,Z2853⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4265 u20 20) u27 27),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1593 93),(R (R Z5119 u26 26) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z5551 u103 103),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨(R u60 (R u28 Z3067 28) 60),Z6658,(R u60 (R u28 Z3067 28) 60),(R u60 (R u28 Z3067 28) 60)⟩⟩,⟨⟨Z967,(R (R Z4523 u32 32) u103 103),Z967,Z967⟩,⟨Z1851,Z5221,Z1851,Z1851⟩,⟨(R u113 Z2513 113),(R (R Z5680 u27 27) u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3455,(R Z7010 u40 40),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3773,Z7547,(R Z164 u20 20)⟩,⟨Z1178,(R (R Z4802 u32 32) u72 72),Z1178,Z1178⟩,⟨(R u109 Z2115 109),(R (R (R Z5355 u20 20) u27 27) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2750,Z6002,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z440 65),Z4123,(R Z7805 u40 40),(R u65 Z440 65)⟩,⟨(R Z1407 u92 92),(R Z4890 u72 72),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2238,(R Z5463 u32 32),Z2238,Z2238⟩,⟨Z2879,Z6422,Z2879,Z2879⟩⟩,⟨⟨Z722,(R Z4338 u103 103),Z722,Z722⟩,⟨Z1712,(R (R Z5140 u32 32) u103 103),Z1712,Z1712⟩,⟨(R u126 (R u109 Z2365 109) 126),Z5580,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,⟨(R u128 Z3242 128),Z6752,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z1019,Z4576,Z1019,Z1019⟩,⟨Z1867,(R Z5241 u26 26),Z1867,Z1867⟩,⟨(R u49 Z2530 49),(R Z5711 u32 32),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3500,Z7114,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z247,Z3830,(R Z7644 u40 40),Z247⟩,⟨Z1199,(R Z4825 u72 72),Z1199,Z1199⟩,⟨Z2164,(R Z5381 u20 20),Z2164,Z2164⟩,⟨Z2779,Z6074,Z2779,Z2779⟩⟩,⟨⟨(R (R Z511 u66 66) u76 76),Z4175,Z7846,(R (R Z511 u66 66) u76 76)⟩,⟨(R u93 Z1486 93),Z5072,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 Z2259 60),Z5498,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z2942 u125 125),Z6486,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4420,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨Z1788,(R Z5167 u103 103),Z1788,Z1788⟩,⟨(R u109 Z2424 109),(R (R Z5607 u26 26) u32 32),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3319,Z6842,Z3319,Z3319⟩⟩,⟨⟨(R u29 Z1057 29),Z4694,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1945 u40 40),(R Z5261 u32 32),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u49 Z2578 49),(R Z5734 u32 32),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3589,(R Z7180 u40 40),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3633,(R Z7207 u40 40),(R u65 Z26 65)⟩,⟨(R u93 Z1083 93),Z4720,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1951,(R Z5277 u103 103),Z1951,Z1951⟩,⟨(R u49 Z2589 49),(R Z5743 u32 32),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z263,Z3860,(R Z7661 u40 40),Z263⟩,⟨Z1211,(R (R (R Z4830 u26 26) u72 72) u103 103),Z1211,Z1211⟩,⟨Z2172,(R (R Z5396 u20 20) u103 103),Z2172,Z2172⟩,⟨Z2791,Z6106,Z2791,Z2791⟩⟩,⟨⟨(R u12 Z519 12),(R Z4191 u20 20),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1493 93),(R (R Z5077 u20 20) u32 32),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2270,(R (R Z5510 u26 26) u32 32),Z2270,Z2270⟩,⟨Z2982,Z6542,Z2982,Z2982⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4444 u26 26),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1801,Z5178,Z1801,Z1801⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5624 u26 26),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3331,(R Z6857 u40 40),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3680,Z7323,(R u1 Z45 1)⟩,⟨Z1128,(R Z4769 u72 72),Z1128,Z1128⟩,⟨Z1973,Z5303,Z1973,Z1973⟩,⟨(R u60 Z2639 60),(R Z5824 u103 103),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z302,(R (R Z3988 u20 20) u72 72),Z7735,Z302⟩,⟨(R Z1252 u72 72),(R (R Z4850 u32 32) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2189,Z5426,Z2189,Z2189⟩,⟨Z2831,Z6238,Z2831,Z2831⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z4227,(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨Z1553,(R Z5104 u32 32),Z1553,Z1553⟩,⟨(R u45 Z2312 45),(R (R Z5534 u32 32) u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3045,(R Z6603 u40 40),Z3045,Z3045⟩⟩,⟨⟨Z924,(R Z4492 u27 27),Z924,Z924⟩,⟨Z1834,(R Z5204 u20 20),Z1834,Z1834⟩,⟨(R u49 Z2493 49),(R (R Z5658 u27 27) u32 32),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3385,Z6969,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3741,Z7505,(R u65 Z125 65)⟩,⟨Z1154,(R (R Z4789 u20 20) u72 72),Z1154,Z1154⟩,⟨Z2073,(R Z5333 u20 20),Z2073,Z2073⟩,⟨(R u49 Z2682 49),Z5958,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z356,(R (R Z4020 u72 72) u103 103),Z7776,Z356⟩,⟨(R Z1355 u92 92),(R Z4875 u72 72),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2222,(R Z5448 u27 27),Z2222,Z2222⟩,⟨Z2867,(R Z6371 u40 40),Z2867,Z2867⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4296 u20 20),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u80 Z1646 80),(R Z5126 u26 26),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u45 Z2334 45),(R Z5560 u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 (R u126 Z3195 126) 128),Z6681,(R u128 (R u126 Z3195 126) 128),(R u128 (R u126 Z3195 126) 128)⟩⟩,⟨⟨Z972,(R Z4532 u32 32),Z972,Z972⟩,⟨Z1856,Z5226,Z1856,Z1856⟩,⟨(R u113 Z2518 113),(R Z5688 u27 27),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3463,Z7020,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),Z3813,(R Z7589 u40 40),(R (R (R Z193 u66 66) u72 72) u76 76)⟩,⟨Z1184,(R Z4812 u72 72),Z1184,Z1184⟩,⟨Z2133,(R (R Z5362 u20 20) u27 27),Z2133,Z2133⟩,⟨(R u126 Z2762 126),Z6018,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z459,Z4132,(R Z7812 u40 40),Z459⟩,⟨Z1412,Z5058,Z1412,Z1412⟩,⟨Z2243,Z5476,Z2243,Z2243⟩,⟨Z2885,Z6442,Z2885,Z2885⟩⟩,⟨⟨(R u80 Z755 80),(R Z4372 u26 26),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1736,(R Z5149 u103 103),Z1736,Z1736⟩,⟨(R u45 Z2386 45),(R (R Z5591 u26 26) u27 27),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u128 (R u126 Z3293 126) 128),Z6770,(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩,⟨⟨Z1028,(R Z4627 u103 103),Z1028,Z1028⟩,⟨(R u45 Z1873 45),(R Z5248 u27 27),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2551 113),(R Z5718 u32 32),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3528,(R Z7145 u40 40),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3641,Z7236,(R u65 Z30 65)⟩,⟨Z1107,(R (R Z4755 u26 26) u72 72),Z1107,Z1107⟩,⟨Z1957,Z5284,Z1957,Z1957⟩,⟨(R u113 Z2603 113),(R Z5795 u103 103),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z269,Z3875,(R Z7665 u40 40),Z269⟩,⟨(R (R Z1226 u20 20) u32 32),(R (R Z4834 u26 26) u72 72),(R (R Z1226 u20 20) u32 32),(R (R Z1226 u20 20) u32 32)⟩,⟨Z2176,(R Z5404 u20 20),Z2176,Z2176⟩,⟨Z2796,Z6130,Z2796,Z2796⟩⟩,⟨⟨Z551,Z4200,Z551,Z551⟩,⟨Z1500,(R Z5082 u20 20),Z1500,Z1500⟩,⟨(R Z2290 u76 76),(R Z5516 u26 26),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2992,Z6554,Z2992,Z2992⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4467 u26 26),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1814 u103 103),Z5186,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u80 Z2468 80),(R Z5637 u26 26),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3339,(R Z6861 u40 40),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3707,Z7339,(R u1 Z91 1)⟩,⟨Z1134,(R (R Z4773 u32 32) u72 72),Z1134,Z1134⟩,⟨Z1989,(R (R Z5314 u20 20) u26 26),Z1989,Z1989⟩,⟨Z2661,(R Z5834 u103 103),Z2661,Z2661⟩⟩,⟨⟨Z320,(R Z3994 u72 72),(R Z7744 u40 40),Z320⟩,⟨(R u93 Z1286 93),(R (R Z4854 u32 32) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2203,(R (R Z5432 u26 26) u32 32),Z2203,Z2203⟩,⟨(R Z2837 u103 103),Z6258,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z4239,(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨(R u93 Z1580 93),Z5108,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2317 109),(R Z5538 u32 32),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3049 u124 124),(R Z6618 u40 40),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z934 u66 66),(R Z4514 u32 32),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R Z1844 u40 40),(R Z5210 u27 27),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2506 113),(R Z5667 u27 27),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3395,Z6977,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3760,Z7537,(R u65 Z129 65)⟩,⟨Z1169,(R (R Z4793 u20 20) u72 72),Z1169,Z1169⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5339 u20 20),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u113 Z2719 113),Z5982,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z4031 u72 72),(R Z7797 u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R Z1359 u92 92),(R (R Z4879 u72 72) u103 103),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2229,(R Z5454 u32 32),Z2229,Z2229⟩,⟨Z2872,Z6386,Z2872,Z2872⟩⟩,⟨⟨(R Z693 u16 16),Z4316,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5131 u27 27),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2357 109),Z5567,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u128 (R u126 Z3199 126) 128),Z6694,(R u128 (R u126 Z3199 126) 128),(R u128 (R u126 Z3199 126) 128)⟩⟩,⟨⟨Z983,(R Z4538 u32 32),Z983,Z983⟩,⟨Z1860,Z5230,Z1860,Z1860⟩,⟨(R u49 Z2523 49),(R Z5697 u27 27),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3488,(R Z7087 u40 40),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3821,(R Z7606 u40 40),(R u65 Z221 65)⟩,⟨Z1191,(R Z4816 u72 72),Z1191,Z1191⟩,⟨Z2151,(R (R Z5366 u20 20) u32 32),Z2151,Z2151⟩,⟨Z2770,Z6038,Z2770,Z2770⟩⟩,⟨⟨Z491,(R Z4147 u32 32),Z7819,Z491⟩,⟨(R u29 Z1473 29),(R Z5062 u32 32),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u12 Z2249 12),(R Z5483 u103 103),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u49 Z2895 49),Z6465,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z759 80),Z4388,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1759,(R Z5157 u103 103),Z1759,Z1759⟩,⟨(R u45 Z2396 45),(R (R Z5598 u26 26) u32 32),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u128 (R u126 Z3304 126) 128),Z6809,(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨(R Z1037 u92 92),(R Z4647 u103 103),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u109 Z1906 109),(R Z5252 u27 27),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2555 113),(R (R Z5725 u32 32) u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3540,(R Z7149 u40 40),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3647,(R Z7269 u40 40),(R u1 Z36 1)⟩,⟨Z1116,(R Z4759 u72 72),Z1116,Z1116⟩,⟨Z1963,(R Z5288 u103 103),Z1963,Z1963⟩,⟨(R u113 Z2613 113),Z5803,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z283,Z3883,Z7670,Z283⟩,⟨Z1232,(R (R Z4840 u27 27) u72 72),Z1232,Z1232⟩,⟨Z2180,(R Z5414 u20 20),Z2180,Z2180⟩,⟨Z2809,Z6146,Z2809,Z2809⟩⟩,⟨⟨Z557,(R Z4210 u32 32),Z557,Z557⟩,⟨(R u93 Z1529 93),(R Z5090 u27 27),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2294 u76 76) u124 124),(R (R Z5524 u27 27) u103 103),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u60 Z3002 60),Z6574,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z883,(R (R Z4472 u27 27) u32 32),Z883,Z883⟩,⟨Z1820,(R (R Z5195 u20 20) u26 26),Z1820,Z1820⟩,⟨(R u80 Z2476 80),(R Z5643 u26 26),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3357,(R Z6893 u40 40),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3716,(R Z7370 u40 40),(R u1 Z101 1)⟩,⟨Z1140,(R Z4778 u72 72),Z1140,Z1140⟩,⟨Z1996,(R Z5321 u20 20),Z1996,Z1996⟩,⟨Z2673,Z5849,Z2673,Z2673⟩⟩,⟨⟨Z343,(R (R Z4004 u27 27) u72 72),Z7752,Z343⟩,⟨(R u93 Z1299 93),(R (R Z4860 u72 72) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2211,(R Z5437 u26 26),Z2211,Z2211⟩,⟨Z2841,Z6274,Z2841,Z2841⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R Z4254 u20 20),(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨(R u93 Z1590 93),Z5114,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2322 109),Z5546,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u60 (R u28 Z3061 28) 60),Z6638,(R u60 (R u28 Z3061 28) 60),(R u60 (R u28 Z3061 28) 60)⟩⟩,⟨⟨(R Z959 u20 20),(R Z4519 u32 32),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1848,Z5216,Z1848,Z1848⟩,⟨(R u113 Z2510 113),(R Z5675 u27 27),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3451,(R Z6993 u40 40),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3764,(R Z7542 u40 40),(R u12 Z146 12)⟩,⟨Z1173,(R Z4799 u72 72),Z1173,Z1173⟩,⟨(R u45 Z2084 45),(R (R Z5347 u20 20) u26 26),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2734,Z5994,Z2734,Z2734⟩⟩,⟨⟨Z406,(R Z4036 u72 72),(R Z7801 u40 40),Z406⟩,⟨Z1403,(R Z4885 u72 72),Z1403,Z1403⟩,⟨Z2235,(R Z5458 u32 32),Z2235,Z2235⟩,⟨Z2876,Z6410,Z2876,Z2876⟩⟩,⟨⟨(R u80 Z710 80),Z4332,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5137 u27 27),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2362 109),Z5573,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3233 u64 64),(R Z6740 u40 40),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z988,(R Z4552 u32 32),Z988,Z988⟩,⟨Z1864,(R (R Z5236 u26 26) u32 32),Z1864,Z1864⟩,⟨(R u49 Z2527 49),(R Z5708 u32 32),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3495,Z7100,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3826,(R Z7610 u40 40),(R u65 Z233 65)⟩,⟨Z1196,(R Z4820 u72 72),Z1196,Z1196⟩,⟨Z2158,(R (R Z5372 u20 20) u32 32),Z2158,Z2158⟩,⟨Z2776,Z6062,Z2776,Z2776⟩⟩,⟨⟨(R (R Z506 u66 66) u76 76),(R Z4159 u103 103),Z7830,(R (R Z506 u66 66) u76 76)⟩,⟨(R u29 Z1477 29),Z5067,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 Z2254 60),Z5493,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u113 Z2933 113),Z6474,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z813 80),Z4403,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R Z1763 u66 66),Z5161,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u109 Z2412 109),(R (R Z5602 u26 26) u32 32),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u128 (R Z3315 u124 124) 128),Z6839,(R u128 (R Z3315 u124 124) 128),(R u128 (R Z3315 u124 124) 128)⟩⟩,⟨⟨(R Z1041 u92 92),Z4680,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1930,(R Z5258 u32 32),Z1930,Z1930⟩,⟨Z2575,(R (R Z5731 u32 32) u103 103),Z2575,Z2575⟩,⟨Z3546,Z7156,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3656,Z7311,(R u1 Z40 1)⟩,⟨Z1121,(R Z4763 u72 72),Z1121,Z1121⟩,⟨Z1968,Z5297,Z1968,Z1968⟩,⟨(R u113 Z2617 113),Z5813,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R Z3980 u72 72),Z7680,(R (R Z296 u66 66) u72 72)⟩,⟨Z1240,(R (R Z4844 u27 27) u72 72),Z1240,Z1240⟩,⟨Z2185,Z5422,Z2185,Z2185⟩,⟨Z2813,Z6186,Z2813,Z2813⟩⟩,⟨⟨(R Z561 u76 76),Z4219,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5098,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 Z2300 45),(R Z5528 u27 27),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3041,Z6590,Z3041,Z3041⟩⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R (R Z4482 u27 27) u103 103),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1827,(R Z5199 u20 20),Z1827,Z1827⟩,⟨(R u128 (R u80 Z2480 80) 128),(R (R Z5654 u27 27) u32 32),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨Z3372,(R Z6951 u40 40),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3733,(R Z7375 u40 40),(R u65 Z115 65)⟩,⟨Z1145,(R (R Z4784 u20 20) u72 72),Z1145,Z1145⟩,⟨(R Z2002 u40 40),(R (R Z5329 u20 20) u32 32),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2678 u124 124),Z5865,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4012 u72 72),(R Z7771 u40 40),(R (R Z350 u72 72) u103 103)⟩,⟨Z1343,(R Z4867 u72 72),Z1343,Z1343⟩,⟨Z2218,(R (R Z5443 u27 27) u32 32),Z2218,Z2218⟩,⟨(R (R Z2861 u40 40) u64 64),Z6362,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4270 u20 20) u32 32),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1594 93),(R Z5120 u26 26),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2329,Z5553,Z2329,Z2329⟩,⟨(R u60 (R u28 Z3068 28) 60),Z6662,(R u60 (R u28 Z3068 28) 60),(R u60 (R u28 Z3068 28) 60)⟩⟩,⟨⟨Z968,(R (R Z4524 u32 32) u103 103),Z968,Z968⟩,⟨Z1852,(R Z5222 u26 26),Z1852,Z1852⟩,⟨(R u113 Z2514 113),(R (R Z5681 u27 27) u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3456,(R Z7011 u40 40),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z177,Z3793,Z7550,Z177⟩,⟨Z1179,(R Z4804 u72 72),Z1179,Z1179⟩,⟨(R u109 Z2116 109),(R (R Z5356 u20 20) u27 27),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2757,Z6003,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z441 65),Z4124,(R Z7806 u40 40),(R u65 Z441 65)⟩,⟨(R Z1408 u92 92),(R Z4893 u72 72),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2239,(R Z5465 u103 103),Z2239,Z2239⟩,⟨(R u128 Z2880 128),Z6426,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z724,(R Z4340 u103 103),Z724,Z724⟩,⟨Z1723,(R Z5141 u32 32),Z1723,Z1723⟩,⟨Z2382,Z5583,Z2382,Z2382⟩,⟨(R u128 Z3243 128),(R Z6756 u40 40),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z1021,Z4588,Z1021,Z1021⟩,⟨Z1868,(R Z5242 u26 26),Z1868,Z1868⟩,⟨(R u49 Z2531 49),(R Z5712 u32 32),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3501,(R Z7129 u40 40),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z249,Z3831,Z7645,Z249⟩,⟨Z1200,(R (R (R Z4826 u26 26) u27 27) u72 72),Z1200,Z1200⟩,⟨Z2165,(R (R Z5382 u20 20) u103 103),Z2165,Z2165⟩,⟨(R u126 Z2780 126),Z6078,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z512,Z4176,Z512,Z512⟩,⟨(R u93 Z1487 93),(R Z5073 u20 20),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u12 Z2260 12),Z5499,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2946,Z6533,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4427 u26 26) u32 32),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1789,(R Z5168 u103 103),Z1789,Z1789⟩,⟨(R Z2433 u103 103),(R Z5612 u26 26),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3320,(R Z6848 u40 40),Z3320,Z3320⟩⟩,⟨⟨(R u93 Z1070 93),Z4696,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1946 u40 40),(R Z5262 u32 32),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u49 Z2579 49),(R Z5737 u32 32),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3595,Z7181,Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38815 ok38815)
