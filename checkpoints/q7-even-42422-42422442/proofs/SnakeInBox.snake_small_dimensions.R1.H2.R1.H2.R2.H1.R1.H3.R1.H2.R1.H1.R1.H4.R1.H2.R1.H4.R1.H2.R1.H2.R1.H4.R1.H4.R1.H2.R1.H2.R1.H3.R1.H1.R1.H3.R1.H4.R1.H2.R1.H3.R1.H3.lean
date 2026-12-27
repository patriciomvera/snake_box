import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s26717 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900818886352863267) (lf 57349) (lf 57349)) (node (lf 130303739076749) (lf 98964502741044) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 138001058168888) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 64329148440629)) (node (node (lf 1138699) (lf 13087260736) (lf 1138699) (lf 1138699)) (node (lf 99517816152213) (lf 112156629106752) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426781003847) (lf 747672310840082440) (lf 65426781003847) (lf 65426781003847)) (lf 3490059)) (node (node (lf 5838659603) (lf 10939777120) (lf 5838659603) (lf 5838659603)) (node (lf 2056383) (lf 116556689277012) (lf 2056383) (lf 2056383)) (node (lf 12986944728738600517712) (lf 7305739396888977145876) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440975)) (node (node (lf 30239724199943) (lf 7527082325669036064814) (lf 30239724199943) (lf 30239724199943)) (node (lf 127008023060679) (lf 1130504671472320532) (lf 127008023060679) (lf 127008023060679)) (node (lf 15503777959) (lf 936849883469054008) (lf 15503777959) (lf 15503777959)) (lf 3416479))) (node (node (node (lf 1335443) (lf 98966986276916) (lf 1335443) (lf 1335443)) (node (lf 91276186993368266130636814) (lf 954862083492184116) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5436465229) (lf 1130517868967493702) (lf 5436465229) (lf 5436465229)) (lf 69826975260727)) (node (node (lf 13758472325) (lf 963882481382768716) (lf 13758472325) (lf 13758472325)) (node (lf 1499191) (lf 8456732736) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 891787498916200456) (lf 53332287348821) (lf 53332287348821)) (lf 3309861)) (node (node (lf 5972860937) (lf 783720901618548780) (lf 5972860937) (lf 5972860937)) (node (lf 1564735) (lf 1130485978969063432) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 7305793441184017317910) (lf 1925349) (lf 1925349)) (lf 3391835)) (node (node (lf 8486322024707295297670) (lf 900815587818078254) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453641) (lf 137998776336406) (lf 44535120453641) (lf 44535120453641)) (node (lf 68726792478797) (lf 108858631192646) (lf 68726792478797) (lf 68726792478797)) (lf 878300894926897196))) (node (node (node (lf 10000375941) (lf 107214598537270) (lf 10000375941) (lf 10000375941)) (node (lf 3288719405) (lf 100064014368822) (lf 3288719405) (lf 3288719405)) (node (lf 5839151123) (lf 138004547862616) (lf 5839151123) (lf 5839151123)) (lf 16510779576)) (node (node (lf 5436219407) (lf 10939531342) (lf 5436219407) (lf 5436219407)) (node (lf 135801968418967) (lf 963880279876485192) (lf 135801968418967) (lf 135801968418967)) (node (lf 680011) (lf 828739304229896204) (lf 680011) (lf 680011)) (lf 3408183)) (node (node (lf 120958896734348) (lf 918828887084367916) (lf 120958896734348) (lf 120958896734348)) (node (lf 1597507) (lf 1130485979237498892) (lf 1597507) (lf 1597507)) (node (lf 7852597349) (lf 7674638259462424887334) (lf 7852597349) (lf 7852597349)) (lf 3342691)) (node (node (lf 101166882259080) (lf 918829987938271278) (lf 101166882259080) (lf 101166882259080)) (node (lf 114912455614661) (lf 1130537657895387172) (lf 114912455614661) (lf 114912455614661)) (lf 69826438324303) (lf 107213927448620))) (node (node (node (lf 9597689991) (lf 116561319460928) (lf 9597689991) (lf 9597689991)) (node (lf 16308936883) (lf 954863184882860086) (lf 16308936883) (lf 16308936883)) (node (lf 102762974708232082422267924) (lf 7674485120582419595272) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 14093884496544365527102)) (node (node (lf 1220629) (lf 116559172321364) (lf 1220629) (lf 1220629)) (node (lf 516157) (lf 112158642536524) (lf 516157) (lf 516157)) (node (lf 8389402717) (lf 7674728318260832927758) (lf 8389402717) (lf 8389402717)) (lf 3178821)) (node (node (lf 29140078338053) (lf 954857684640317484) (lf 29140078338053) (lf 29140078338053)) (node (lf 125907840344261) (lf 1130485979371716622) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 891809489148756016) (lf 1892455) (lf 1892455)) (lf 3195253)) (node (node (lf 24741897609229) (lf 95665968349230) (lf 24741897609229) (lf 24741897609229)) (node (lf 1053954476615417994) (lf 1130511270421233712) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 1941713) (lf 95668451147822)))) (node (node (node (node (lf 1106053) (lf 98961281417251) (lf 1106053) (lf 1106053)) (node (lf 8707655931444491223180) (lf 900818887963639860) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 61028331806791) (lf 1130537659237564472) (lf 61028331806791) (lf 61028331806791)) (lf 64328208916533)) (node (node (lf 13624270987) (lf 954873085252239432) (lf 13624270987) (lf 13624270987)) (node (lf 101716973625493) (lf 117653516173376) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151126) (lf 7674638242969750470664) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3490065)) (node (node (lf 14429642899) (lf 8456732739) (lf 14429642899) (lf 14429642899)) (node (lf 1126004373065187498) (lf 8456732768) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1585320401323098192) (lf 936830092259754004) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3375445)) (node (node (lf 10847144907794593103878) (lf 810743596881182766) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1035945575462789314) (lf 137998642118676) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1621353597059760200) (lf 9076861034940148318264) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3539325))) (node (node (node (lf 872488965) (lf 100066497396790) (lf 872488965) (lf 872488965)) (node (lf 96218744414351) (lf 963869284625989684) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750395977) (lf 1130533262130511942) (lf 53331750395977) (lf 53331750395977)) (lf 13798732086116386390102)) (node (node (lf 5301723147) (lf 112163273048140) (lf 5301723147) (lf 5301723147)) (node (lf 65424767508503) (lf 918844283468480584) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973401673) (lf 74773770731528) (lf 5973401673) (lf 5973401673)) (lf 3309863)) (node (node (lf 1261056275651919880) (lf 810742496161595436) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 4228309039) (lf 1130504670667014152) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 6789194542823244169252) (lf 1990887) (lf 1990887)) (lf 3375457)) (node (node (lf 12416589991) (lf 963865983540789294) (lf 12416589991) (lf 12416589991)) (node (lf 48933703852101) (lf 1130537656955863062) (lf 48933703852101) (lf 48933703852101)) (node (lf 59930162339885) (lf 1071971067906162768) (lf 59930162339885) (lf 59930162339885)) (lf 94568939257900))) (node (node (node (lf 13221666949) (lf 109955995164736) (lf 13221666949) (lf 13221666949)) (node (lf 11879702701) (lf 900819987475267638) (lf 11879702701) (lf 11879702701)) (node (lf 16309215443) (lf 138004547862632) (lf 16309215443) (lf 16309215443)) (lf 1007731)) (node (node (lf 5436219401) (lf 8322138179) (lf 5436219401) (lf 5436219401)) (node (lf 9076653869361651925142) (lf 954875276826361932) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810635) (lf 9076861010750892507148) (lf 1810635) (lf 1810635)) (lf 3391803)) (node (node (lf 1564815) (lf 94564442964012) (lf 1564815) (lf 1564815)) (node (lf 680003) (lf 828739301008433164) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 1071947978161979430) (lf 7315693637) (lf 7315693637)) (lf 3309929)) (node (node (lf 7181017131) (lf 963865983540903982) (lf 7181017131) (lf 7181017131)) (node (lf 114362699792580) (lf 1130511269750145062) (lf 114362699792580) (lf 114362699792580)) (lf 69826438291503) (lf 810743593928343587))) (node (node (node (lf 10134610055) (lf 117660831105088) (lf 10134610055) (lf 10134610055)) (node (lf 8929043885775664726162) (lf 100064014630966) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510330671253) (lf 6789068426640514777096) (lf 121510330671253) (lf 121510330671253)) (lf 3219847)) (node (node (lf 5704425477) (lf 117658683703382) (lf 5704425477) (lf 5704425477)) (node (lf 516139) (lf 116556554731598) (lf 516139) (lf 516139)) (node (lf 14832804045) (lf 9076734911060837531662) (lf 14832804045) (lf 14832804045)) (lf 3162439)) (node (node (lf 10773348927598900822020) (lf 94566456344620) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125908377247941) (lf 1130504671069667342) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274535) (lf 96764003287088) (lf 7047274535) (lf 7047274535)) (lf 3162487)) (node (node (lf 26941055082509) (lf 819754093462863924) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162573) (lf 138000521166896) (lf 59928820162573) (lf 59928820162573)) (lf 130857723101360) (lf 95665833664558)))) (node (node (node (node (lf 1597573) (lf 954862082686738484) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 7822338320538517733428) (lf 1433647) (lf 1433647)) (node (lf 61028197523471) (lf 107758045659163) (lf 61028197523471) (lf 61028197523471)) (lf 16443662517)) (node (node (lf 3020005387) (lf 109964250021960) (lf 3020005387) (lf 3020005387)) (node (lf 134702859460773) (lf 116554675683392) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804653068487) (lf 7674674271766769500168) (lf 135804653068487) (lf 135804653068487)) (lf 3522835)) (node (node (lf 963870385950048390) (lf 783720897457799212) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389140541) (lf 137999849668635) (lf 8389140541) (lf 8389140541)) (node (lf 876647) (lf 6789194535126662774806) (lf 876647) (lf 876647)) (lf 3424599)) (node (node (lf 11745419399) (lf 7379517380278345973806) (lf 11745419399) (lf 11745419399)) (node (lf 1035945575395639430) (lf 1130538756333289492) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449976939) (lf 9076689904751377694788) (lf 7449976939) (lf 7449976939)) (lf 3441023))) (node (node (node (lf 4630618117) (lf 918834390481076278) (lf 4630618117) (lf 4630618117)) (node (lf 7010555477762724118670) (lf 98964503232564) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12396644407632502292552) (lf 114355115524123) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 16577781975)) (node (node (lf 11745222795) (lf 112158642372675) (lf 11745222795) (lf 11745222795)) (node (lf 65425170161703) (lf 109957605867592) (lf 65425170161703) (lf 65425170161703)) (node (lf 12691792317210438565960) (lf 666609716570521612) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3506477)) (node (node (lf 221203) (lf 810742499382820908) (lf 221203) (lf 221203)) (node (lf 1564855) (lf 74772696489992) (lf 1564855) (lf 1564855)) (node (lf 1925315) (lf 7674737337554715590692) (lf 1925315) (lf 1925315)) (lf 3490145)) (node (node (lf 11879620745) (lf 7527172397661583638574) (lf 11879620745) (lf 11879620745)) (node (lf 57729259970569) (lf 1130504672546062372) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726093) (lf 1108015258624950376) (lf 15906726093) (lf 15906726093)) (lf 918828892922937388))) (node (node (node (lf 2617319431) (lf 112163272884288) (lf 2617319431) (lf 2617319431)) (node (lf 1466419) (lf 7822338321638029361206) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 1130534364192292972) (lf 46734814781461) (lf 46734814781461)) (lf 14020088513050675347548)) (node (node (lf 1225023082331226120) (lf 13087260750) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 35737953558581) (lf 112158642389068) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056415) (lf 7305586271203111387150) (lf 2056415) (lf 2056415)) (lf 3350935)) (node (node (lf 319523) (lf 900814488709169196) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 1130512367516958732) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 7674674293757002055728) (lf 6778560549) (lf 6778560549)) (lf 3195245)) (node (node (lf 15772000427) (lf 954858784957300782) (lf 15772000427) (lf 15772000427)) (node (lf 1663051) (lf 91266444738587) (lf 1663051) (lf 1663051)) (lf 16040943791) (lf 819750800632234030))) (node (node (node (lf 13355901063) (lf 13087014976) (lf 13355901063) (lf 13355901063)) (node (lf 31339638464533) (lf 954873077803057216) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653364884) (lf 6493929528659879837704) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3350935)) (node (node (lf 117110136283283) (lf 117660831416406) (lf 117110136283283) (lf 117110136283283)) (node (lf 417819) (lf 117656200593486) (lf 417819) (lf 417819)) (node (lf 6510338135) (lf 7674521155976508391444) (lf 6510338135) (lf 6510338135)) (lf 3457353)) (node (node (lf 12148056197) (lf 963864884700430380) (lf 12148056197) (lf 12148056197)) (node (lf 8412670170696942895236) (lf 137998239596558) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986798663) (lf 1062946276331290672) (lf 7986798663) (lf 7986798663)) (lf 3277175)) (node (node (lf 90671650296583557193433100) (lf 819754096684089396) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827939109294114947084) (lf 1130534360165761072) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16577896691) (lf 107214061682734)))) (node (node (node (node (lf 1597575) (lf 107214464090164) (lf 1597575) (lf 1597575)) (node (lf 61026184060943) (lf 954862082686828596) (lf 61026184060943) (lf 61026184060943)) (node (lf 100949364644900102929465358) (lf 1130533261996294212) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 134705544077493)) (node (node (lf 5167751181) (lf 112161125417036) (lf 5167751181) (lf 5167751181)) (node (lf 9002857885867424759956) (lf 117656066375744) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568553951382) (lf 7674728314962298044424) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3178789)) (node (node (lf 3825393673) (lf 7822203208151649861676) (lf 3825393673) (lf 3825393673)) (node (lf 11658900736126696718380) (lf 138005219033115) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 876611) (lf 9076590800270807924758) (lf 876611) (lf 876611)) (lf 3211609)) (node (node (lf 15503515783) (lf 7896026214343152943150) (lf 15503515783) (lf 15503515783)) (node (lf 57729259987013) (lf 1130504671606538262) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726059) (lf 1062957271447437380) (lf 15906726059) (lf 15906726059)) (lf 13086752803))) (node (node (node (lf 9463472261) (lf 100062001127478) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959783715618958) (lf 954863182198341686) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839167571) (lf 1130534362313244752) (lf 5839167571) (lf 5839167571)) (lf 2023669)) (node (node (lf 3288457229) (lf 116553870327875) (lf 3288457229) (lf 3288457229)) (node (lf 93696104730989123407855638) (lf 954873080487510088) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761883) (lf 6789194529629104635916) (lf 761883) (lf 761883)) (lf 3326257)) (node (node (lf 1810581) (lf 819749696624312364) (lf 1810581) (lf 1810581)) (node (lf 1441187619047702584) (lf 1130534357481406472) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1597603) (lf 8781587017975575740452) (lf 1597603) (lf 1597603)) (lf 3195235)) (node (node (lf 101166882275492) (lf 900815589428756526) (lf 101166882275492) (lf 101166882275492)) (node (lf 57730333745161) (lf 90166933094427) (lf 57730333745161) (lf 57730333745161)) (lf 15906676909) (lf 94564442988588))) (node (node (node (lf 4764852231) (lf 13086867520) (lf 4764852231) (lf 4764852231)) (node (lf 3691405331) (lf 100062001217590) (lf 3691405331) (lf 3691405331)) (node (lf 64327135043605) (lf 5239505895649074839560) (lf 64327135043605) (lf 64327135043605)) (lf 114852565098911132447113276)) (node (node (lf 10134659219) (lf 116561319559252) (lf 10134659219) (lf 10134659219)) (node (lf 12416639157) (lf 963882476886474828) (lf 12416639157) (lf 12416639157)) (node (lf 1126021967398977738) (lf 7674638246268285353998) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 3473729)) (node (node (lf 1368227) (lf 918828887218683948) (lf 1368227) (lf 1368227)) (node (lf 97926681115943860034904130) (lf 137998105378828) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443547845) (lf 8781478938181588418608) (lf 16443547845) (lf 16443547845)) (lf 3285391)) (node (node (lf 8633859947400709554314) (lf 963865986091106350) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7181295691) (lf 1130537658029604902) (lf 7181295691) (lf 7181295691)) (lf 16040960209) (lf 107214061174830))) (node (node (node (lf 598025) (lf 13087244352) (lf 598025) (lf 598025)) (node (lf 93089501971846011145191444) (lf 109959619084352) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1761367) (lf 675614716802023432) (lf 1761367) (lf 1761367)) (lf 3514795)) (node (node (lf 117110136283269) (lf 10939760736) (lf 117110136283269) (lf 117110136283269)) (node (lf 1548459) (lf 963886874932985940) (lf 1548459) (lf 1548459)) (node (lf 8523604055) (lf 6789194534027151147028) (lf 8523604055) (lf 8523604055)) (lf 3457357)) (node (node (lf 125906229502117) (lf 94566456492076) (lf 125906229502117) (lf 125906229502117)) (node (lf 47834057990151) (lf 1130485979774369812) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911047) (lf 9076861030542101807152) (lf 16040911047) (lf 16040911047)) (lf 3187075)) (node (node (lf 95119232770189) (lf 954862082686713908) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 1130512370469748792) (lf 114912724033677) (lf 114912724033677)) (lf 9224480056519836713138) (lf 98960341893155))))) (node (node (node (node (node (lf 286725) (lf 900818886352986164) (lf 286725) (lf 286725)) (node (lf 130304812884109) (lf 7527172400960118521908) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898132620) (lf 1130533261190987832) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 68727329300565)) (node (node (lf 80396297311661228071944203) (lf 918844286085726280) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 134702322573477) (lf 112158508154944) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426780905495) (lf 6789194527430081380360) (lf 65426780905495) (lf 65426780905495)) (lf 3375377)) (node (node (lf 3691175943) (lf 8456503363) (lf 3691175943) (lf 3691175943)) (node (lf 1466539) (lf 117656066457686) (lf 1466539) (lf 1466539)) (node (lf 1585320401457348696) (lf 7674674278363839266836) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3457359)) (node (node (lf 56628540203047) (lf 810743595673223214) (lf 56628540203047) (lf 56628540203047)) (node (lf 118210990497927) (lf 1130511268542185492) (lf 118210990497927) (lf 118210990497927)) (node (lf 1108016365720617126) (lf 936849884542795832) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3441021))) (node (node (node (lf 1597587) (lf 98964502765620) (lf 1597587) (lf 1597587)) (node (lf 91277957943850287122169894) (lf 954862085371232308) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750412361) (lf 108857557303323) (lf 53331750412361) (lf 53331750412361)) (lf 69826975162455)) (node (node (lf 13758734477) (lf 112156629106723) (lf 13758734477) (lf 13758734477)) (node (lf 31339772796967) (lf 918844280381472840) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973401685) (lf 891787499989942280) (lf 5973401685) (lf 5973401685)) (lf 3326245)) (node (node (lf 5973155861) (lf 6715425585324827770924) (lf 5973155861) (lf 5973155861)) (node (lf 4362592311) (lf 1130493675550572552) (lf 4362592311) (lf 4362592311)) (node (lf 1876163) (lf 936831191771381782) (lf 1876163) (lf 1876163)) (lf 3440987)) (node (node (lf 11879637157) (lf 918829986595995694) (lf 11879637157) (lf 11879637157)) (node (lf 57730333745223) (lf 137998776467478) (lf 57730333745223) (lf 57730333745223)) (node (lf 68726792478765) (lf 9076861042636729712710) (lf 68726792478765) (lf 68726792478765)) (lf 819749701120606252))) (node (node (node (lf 11074117765) (lf 100066497904694) (lf 11074117765) (lf 11074117765)) (node (lf 4362477615) (lf 7527172402059630149686) (lf 4362477615) (lf 4362477615)) (node (lf 14430150867) (lf 138004682096728) (lf 14430150867) (lf 14430150867)) (lf 2056315)) (node (node (lf 3288440841) (lf 6443089987) (lf 3288440841) (lf 3288440841)) (node (lf 135801968320663) (lf 109959485063240) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608356753915930) (lf 882782498684698636) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3424567)) (node (node (lf 1237135) (lf 94563235004460) (lf 1237135) (lf 1237135)) (node (lf 565315) (lf 1130493675819008012) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 792724799788285990) (lf 7047258181) (lf 7047258181)) (lf 3178857)) (node (node (lf 1400875) (lf 918829989817319470) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 1130538757407031332) (lf 110514274869385) (lf 110514274869385)) (lf 69826438324271) (lf 94568939765804))) (node (node (node (lf 10134560903) (lf 117653516058659) (lf 10134560903) (lf 10134560903)) (node (lf 12282388627) (lf 954863185017077814) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726246480931749908) (lf 639585919782993928) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 115457101795695841518534718)) (node (node (lf 3556941843) (lf 116556688949315) (lf 3556941843) (lf 3556941843)) (node (lf 499739) (lf 112158642765900) (lf 499739) (lf 499739)) (node (lf 6241820749) (lf 936826793724870670) (lf 6241820749) (lf 6241820749)) (lf 3195205)) (node (node (lf 55528894341157) (lf 963864884029276204) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713432342661) (lf 1130493675953225742) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449944167) (lf 9076689893756261417008) (lf 7449944167) (lf 7449944167)) (lf 3228021)) (node (node (lf 59926403964965) (lf 819754092523339828) (lf 59926403964965) (lf 59926403964965)) (node (lf 1679437) (lf 1130512369932877872) (lf 1679437) (lf 1679437)) (lf 1941681) (lf 95663954616366)))) (node (node (node (node (lf 1138821) (lf 98966985883700) (lf 1138821) (lf 1138821)) (node (lf 8707709976289488486540) (lf 900818889842688052) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523106831) (lf 1130538758749208632) (lf 44535523106831) (lf 44535523106831)) (lf 13724936101522781798452)) (node (node (lf 13624500363) (lf 109957605818435) (lf 13624500363) (lf 13624500363)) (node (lf 134702591025317) (lf 6443089984) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038389123694614) (lf 792708307113869320) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3522833)) (node (node (lf 12282159239) (lf 13087260796) (lf 12282159239) (lf 12282159239)) (node (lf 1548349) (lf 137997836312584) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 9076861015148939018260) (lf 843877) (lf 843877)) (lf 3391829)) (node (node (lf 10847144912192639614982) (lf 810743598760230958) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 963880284776317062) (lf 137998642249748) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1621353597059760200) (lf 7674737355146901635140) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3359103))) (node (node (node (lf 2483101701) (lf 100060054945846) (lf 2483101701) (lf 2483101701)) (node (lf 131403384971431) (lf 963869284760207412) (lf 131403384971431) (lf 131403384971431)) (node (lf 5436448841) (lf 1130534361642156102) (lf 5436448841) (lf 5436448841)) (lf 13798700558169410289718)) (node (node (lf 3154239495) (lf 112161125793868) (lf 3154239495) (lf 3154239495)) (node (lf 30239992635415) (lf 918844283602698312) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510288981) (lf 9076861008551869251592) (lf 6510288981) (lf 6510288981)) (lf 3326247)) (node (node (lf 1261056277933637652) (lf 7822230229749414133804) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 8523341879) (lf 1130511267736879112) (lf 8523341879) (lf 8523341879)) (node (lf 1892547) (lf 7674638258362913259556) (lf 1892547) (lf 1892547)) (lf 3408225)) (node (node (lf 11879637129) (lf 95663954591790) (lf 11879637129) (lf 11879637129)) (node (lf 57729796874309) (lf 1130538756467507222) (lf 57729796874309) (lf 57729796874309)) (node (lf 68726792233005) (lf 1107999865461997648) (lf 68726792233005) (lf 68726792233005)) (lf 94562496806956))) (node (node (node (lf 13221798021) (lf 109964249595968) (lf 13221798021) (lf 13221798021)) (node (lf 11879702701) (lf 900819989354315830) (lf 11879702701) (lf 11879702701)) (node (lf 14430134419) (lf 138004682096744) (lf 14430134419) (lf 14430134419)) (lf 1007723)) (node (node (lf 1225005487863463944) (lf 13087244366) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 9076626847213796245654) (lf 963882476215320652) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056413) (lf 6493920524759159963662) (lf 2056413) (lf 2056413)) (lf 3473723)) (node (node (lf 1826959) (lf 94566322012204) (lf 1826959) (lf 1826959)) (node (lf 1614019) (lf 1130504670935449612) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 9076861025044543668262) (lf 7315693605) (lf 7315693605)) (lf 3342697)) (node (node (lf 7181033515) (lf 95663954706478) (lf 7181033515) (lf 7181033515)) (node (lf 110514207752328) (lf 1130512369261789222) (lf 110514207752328) (lf 110514207752328)) (lf 61029808201775) (lf 810743594935025710))) (node (node (node (lf 11208351879) (lf 6442975267) (lf 11208351879) (lf 11208351879)) (node (lf 1482805) (lf 100064014860342) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 7674512142180183867400) (lf 134704470204565) (lf 134704470204565)) (lf 3293443)) (node (node (lf 5704687637) (lf 117654187327555) (lf 5704687637) (lf 5704687637)) (node (lf 516123) (lf 116556688949326) (lf 516123) (lf 516123)) (node (lf 1810645) (lf 9076861011850404134926) (lf 1810645) (lf 1810645)) (lf 3211591)) (node (node (lf 12148121765) (lf 954857685445673004) (lf 12148121765) (lf 12148121765)) (node (lf 117111747289221) (lf 1130511268139532302) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986864231) (lf 1062946276331159600) (lf 7986864231) (lf 7986864231)) (lf 3211639)) (node (node (lf 59926672416805) (lf 7896026217641687826484) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551661581) (lf 96764002959387) (lf 59928551661581) (lf 59928551661581)) (lf 7986913395) (lf 107214061666350)))) (node (node (node (node (lf 1138823) (lf 98962489376803) (lf 1138823) (lf 1138823)) (node (lf 26941189349415) (lf 918833286473154612) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644900102929465414) (lf 107760394633284) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16443547861)) (node (node (lf 5167489035) (lf 109959619084355) (lf 5167489035) (lf 5167489035)) (node (lf 134702322458773) (lf 116556554731584) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 828737104132898824) (lf 135804116066455) (lf 135804116066455)) (lf 3375385)) (node (node (lf 1543675913) (lf 7379481350381815316524) (lf 1543675913) (lf 1543675913)) (node (lf 4094074925) (lf 16845176859) (lf 4094074925) (lf 4094074925)) (node (lf 942183) (lf 7305703369191469744150) (lf 942183) (lf 942183)) (lf 3490135)) (node (node (lf 15503581351) (lf 7527091332868290822190) (lf 15503581351) (lf 15503581351)) (node (lf 1646665) (lf 1130493676490096662) (lf 1646665) (lf 1646665)) (node (lf 109412288176133265261412394) (lf 936856480538820676) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3473791))) (node (node (node (lf 2483200005) (lf 918834384642531382) (lf 2483200005) (lf 2483200005)) (node (lf 8781505959783715651750) (lf 900819985864589366) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027432137) (lf 138002668650576) (lf 14027432137) (lf 14027432137)) (lf 16577781943)) (node (node (lf 11745222791) (lf 112163273293900) (lf 11745222791) (lf 11745222791)) (node (lf 65424633159703) (lf 109959484915784) (lf 65424633159703) (lf 65424633159703)) (node (lf 778333) (lf 6493929530858903093260) (lf 778333) (lf 778333)) (lf 3359023)) (node (node (lf 221195) (lf 819749694476828716) (lf 221195) (lf 221195)) (node (lf 1564847) (lf 137997836812296) (lf 1564847) (lf 1564847)) (node (lf 1925283) (lf 936838888352776228) (lf 1925283) (lf 1925283)) (lf 3514795)) (node (node (lf 12416491657) (lf 900815588220796974) (lf 12416491657) (lf 12416491657)) (node (lf 57730333810761) (lf 1130511269615927332) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906726061) (lf 9076870070726705397868) (lf 15906726061) (lf 15906726061)) (lf 94568939372588))) (node (node (node (lf 4764803079) (lf 5235015715) (lf 4764803079) (lf 4764803079)) (node (lf 3691421747) (lf 918834385984782390) (lf 3691421747) (lf 3691421747)) (node (lf 64327403610181) (lf 1130537662727225452) (lf 64327403610181) (lf 64327403610181)) (lf 14020088513050675347516)) (node (node (lf 1225023082331209736) (lf 116554675683363) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 3825655861) (lf 954875277631717452) (lf 3825655861) (lf 3825655861)) (node (lf 1728715) (lf 7674584203072756809742) (lf 1728715) (lf 1728715)) (lf 3375425)) (node (node (lf 352291) (lf 900814489917128748) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 1130517865075179532) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 828759094365454384) (lf 16443613413) (lf 16443613413)) (lf 3244397)) (node (node (lf 11745452171) (lf 954858786836348974) (lf 11745452171) (lf 11745452171)) (node (lf 5302231115) (lf 137999850209318) (lf 5302231115) (lf 5302231115)) (lf 16040911023) (lf 95661806960675))) (node (node (node (lf 13356032135) (lf 8322023459) (lf 13356032135) (lf 13356032135)) (node (lf 64325255864357) (lf 963880277192015936) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098995421161226388) (lf 6789077433839769534472) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3416479)) (node (node (lf 12147925125) (lf 117656200593475) (lf 12147925125) (lf 12147925125)) (node (lf 94905178124558540946620442) (lf 8322285646) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510338127) (lf 675621313871790100) (lf 6510338127) (lf 6510338127)) (lf 3375437)) (node (node (lf 15369412773) (lf 963864886579478572) (lf 15369412773) (lf 15369412773)) (node (lf 8412670172895966150788) (lf 1130534357884059662) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986798631) (lf 1071953475720249392) (lf 7986798631) (lf 7986798631)) (lf 3309943)) (node (node (lf 90673421238059478307651620) (lf 900818886352961588) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724082885) (lf 1130537658700693552) (lf 114912724082885) (lf 114912724082885)) (lf 16443662515) (lf 819754091852234787)))) (node (node (node (node (lf 1204363) (lf 98966986260532) (lf 1204363) (lf 1204363)) (node (lf 25841409253391) (lf 98962489589812) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929432590) (lf 1130534361507938372) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1103514964915290292)) (node (node (lf 11610988683) (lf 112155421147203) (lf 11610988683) (lf 11610988683)) (node (lf 9002839869819446395028) (lf 117656200593472) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108003719927611542) (lf 882780299661443080) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3195173)) (node (node (lf 5972877321) (lf 7895990184446622285868) (lf 5972877321) (lf 5972877321)) (node (lf 12685058221) (lf 1130480481410842632) (lf 12685058221) (lf 12685058221)) (node (lf 942147) (lf 7305739397988488773654) (lf 942147) (lf 942147)) (lf 3277145)) (node (node (lf 100617059360903) (lf 819750796135940142) (lf 100617059360903) (lf 100617059360903)) (node (lf 40136939708425) (lf 1130511268676403222) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943819) (lf 9076861041537218084932) (lf 16040943819) (lf 16040943819)) (lf 783720896249823267))) (node (node (node (lf 10000343173) (lf 107214598307894) (lf 10000343173) (lf 10000343173)) (node (lf 8781505959233624260750) (lf 963870381587300406) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7718215763) (lf 1130537660848177232) (lf 7718215763) (lf 7718215763)) (lf 16577896633)) (node (node (lf 5435940877) (lf 117658683621454) (lf 5435940877) (lf 5435940877)) (node (lf 93696104703966975552176150) (lf 954873080621727816) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 778323) (lf 7674638245168773726220) (lf 778323) (lf 778323)) (lf 3391797)) (node (node (lf 1548429) (lf 819749698503360556) (lf 1548429) (lf 1548429)) (node (lf 1441187619047702576) (lf 1130537656016338952) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8929278100447367282850) (lf 9002947946860493013028) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3228003)) (node (node (lf 96768164659336) (lf 900815591307804718) (lf 96768164659336) (lf 96768164659336)) (node (lf 99135164195684672269221896) (lf 137999715991588) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15906480301) (lf 107213927219244))) (node (node (node (lf 2617434119) (lf 116553870213155) (lf 2617434119) (lf 2617434119)) (node (lf 7717969971) (lf 100063880265782) (lf 7717969971) (lf 7717969971)) (node (lf 102762974726248130400632900) (lf 6493884492663606050824) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 14093884496544902529118)) (node (node (lf 12013707411) (lf 116559172304980) (lf 12013707411) (lf 12013707411)) (node (lf 12416639157) (lf 963882478765523020) (lf 12416639157) (lf 12416639157)) (node (lf 1810525) (lf 792711605648752654) (lf 1810525) (lf 1810525)) (lf 3506497)) (node (node (lf 1400995) (lf 918828888426643500) (lf 1400995) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 1130534357749841932) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 9002839867066505691184) (lf 16443547813) (lf 16443547813)) (lf 3482023)) (node (node (lf 1417261) (lf 963865986225324078) (lf 1417261) (lf 1417261)) (node (lf 15772262603) (lf 1130538757541249062) (lf 15772262603) (lf 15772262603)) (lf 1958097) (lf 918829992434565166))) (node (node (node (lf 13490004103) (lf 8456241187) (lf 13490004103) (lf 13490004103)) (node (lf 93091568025198314593337380) (lf 112155421147200) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426915254343) (lf 7674584199774221926408) (lf 65426915254343) (lf 65426915254343)) (lf 3547567)) (node (node (lf 954862087049461892) (lf 8322285635) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056381) (lf 963886876812034132) (lf 2056381) (lf 2056381)) (node (lf 8523604047) (lf 7674638249566820237332) (lf 8523604047) (lf 8523604047)) (lf 3490125)) (node (node (lf 125906229436549) (lf 94566456721452) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821735768226848834) (lf 1130493676355878932) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040911015) (lf 9076870037741356564528) (lf 16040911015) (lf 16040911015)) (lf 3219847)) (node (node (lf 130303739125925) (lf 963869282075672628) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886822541) (lf 1130517868027969592) (lf 130305886822541) (lf 130305886822541)) (lf 2007157) (lf 98966985769012))))) (node (node (node (node (node (lf 548871) (lf 918833285130780707) (lf 548871) (lf 548871)) (node (lf 6936768500368374268044) (lf 900818886755680308) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854107422429315212) (lf 1071957873766367259) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 68727329300533)) (node (node (lf 9597722763) (lf 109962102161480) (lf 9597722763) (lf 9597722763)) (node (lf 134702322573461) (lf 112158642372672) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038939215151174) (lf 7231916385199915925512) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3440913)) (node (node (lf 5838921751) (lf 13087260768) (lf 5838921751) (lf 5838921751)) (node (lf 2056371) (lf 117656200675414) (lf 2056371) (lf 2056371)) (node (lf 1585320401457348688) (lf 828743701202665492) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3539279)) (node (node (lf 10846928735012479320070) (lf 7822230230848925761582) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127007083520135) (lf 1130512368053829652) (lf 127007083520135) (lf 127007083520135)) (node (lf 1621353597059760200) (lf 1107986671322464312) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3473789))) (node (node (node (lf 7158066364012550996100) (lf 107214464335924) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91277957943850287122169870) (lf 954862085505450036) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436465225) (lf 138001997561926) (lf 5436465225) (lf 5436465225)) (lf 69826975162423)) (node (node (lf 918828891447050372) (lf 112161125564492) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339772698647) (lf 7822338331533634011208) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348809) (lf 936823495189987336) (lf 53332287348809) (lf 53332287348809)) (lf 3162407)) (node (node (lf 5973155849) (lf 810742495222071340) (lf 5973155849) (lf 5973155849)) (node (lf 4362592303) (lf 1130494775062216712) (lf 4362592303) (lf 4362592303)) (node (lf 1876131) (lf 9076861016248450646038) (lf 1876131) (lf 1876131)) (lf 3539291)) (node (node (lf 12416508069) (lf 95662746632238) (lf 12416508069) (lf 12416508069)) (node (lf 48933166964745) (lf 1130533258909286422) (lf 48933166964745) (lf 48933166964745)) (node (lf 68726792429645) (lf 114356189331536) (lf 68726792429645) (lf 68726792429645)) (lf 878301994438541356))) (node (node (node (lf 13221601413) (lf 100064014393398) (lf 13221601413) (lf 13221601413)) (node (lf 4362477613) (lf 900819986267308086) (lf 4362477613) (lf 4362477613)) (node (lf 16309199059) (lf 138005084799064) (lf 16309199059) (lf 16309199059)) (lf 1024123)) (node (node (lf 5435924489) (lf 13087014990) (lf 5435924489) (lf 5435924489)) (node (lf 7010591510958326464662) (lf 109959619280968) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827037) (lf 936825694213242892) (lf 1827037) (lf 1827037)) (lf 3506487)) (node (node (lf 1564823) (lf 954857684640202796) (lf 1564823) (lf 1564823)) (node (lf 581699) (lf 1130494775330652172) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 828753596807315494) (lf 7047258149) (lf 7047258149)) (lf 3211625)) (node (node (lf 3154485291) (lf 918829989951537198) (lf 3154485291) (lf 3154485291)) (node (lf 114912455614601) (lf 1130500274633703462) (lf 114912455614601) (lf 114912455614601)) (lf 61030076637231) (lf 94566456254508))) (node (node (node (lf 11208302727) (lf 117658683621440) (lf 11208302727) (lf 11208302727)) (node (lf 16308953267) (lf 963870384271835190) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400518164) (lf 5534689829625983565832) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3187075)) (node (node (lf 5704425491) (lf 116561319805012) (lf 5704425491) (lf 5704425491)) (node (lf 1007677) (lf 963886874261880910) (lf 1007677) (lf 1007677)) (node (lf 8389369941) (lf 936826794798612494) (lf 8389369941) (lf 8389369941)) (lf 3293509)) (node (node (lf 10773348927599370608674) (lf 94564443078700) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 125908377215173) (lf 1130494775464869902) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986815079) (lf 936845485422542896) (lf 7986815079) (lf 7986815079)) (lf 3277173)) (node (node (lf 59926403964941) (lf 7379517383576880857140) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162629) (lf 1130517867491098672) (lf 59928820162629) (lf 59928820162629)) (lf 15906513073) (lf 107214061436974)))) (node (node (node (node (lf 1204357) (lf 98961281540148) (lf 1204357) (lf 1204357)) (node (lf 8707709974640019669132) (lf 900818889976905780) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61028331806735) (lf 1130512371275055172) (lf 61028331806735) (lf 61028331806735)) (lf 13724904574675183108148)) (node (node (lf 909820592747806859) (lf 109964249792584) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 134702591025301) (lf 8322138176) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116164807) (lf 792708308187611144) (lf 135804116164807) (lf 135804116164807)) (lf 3358995)) (node (node (lf 14429642887) (lf 6641611587432091074604) (lf 14429642887) (lf 14429642887)) (node (lf 4362575925) (lf 137998104748044) (lf 4362575925) (lf 4362575925)) (node (lf 942181) (lf 7674584207470803320854) (lf 942181) (lf 942181)) (lf 3424597)) (node (node (lf 88859811120685952352403462) (lf 810743598894448686) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035937878814244998) (lf 1130533258775068692) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 197919140266056) (lf 891820484265033796) (lf 197919140266056) (lf 197919140266056)) (lf 3383707))) (node (node (node (lf 4630585349) (lf 107214598045750) (lf 4630585349) (lf 4630585349)) (node (lf 131403384971407) (lf 98964368785460) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510223437) (lf 1130537660177088582) (lf 6510223437) (lf 6510223437)) (lf 16577880279)) (node (node (lf 5301723143) (lf 112158508154947) (lf 5301723143) (lf 5301723143)) (node (lf 65424633258023) (lf 954873077803106376) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973385289) (lf 6493893502061884063756) (lf 5973385289) (lf 5973385289)) (lf 3391789)) (node (node (lf 1261056277933637640) (lf 810742497369554988) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 8523341871) (lf 1130512367248523272) (lf 8523341871) (lf 8523341871)) (node (lf 1892515) (lf 7674674287159932289060) (lf 1892515) (lf 1892515)) (lf 3440993)) (node (node (lf 12416508041) (lf 95665833639982) (lf 12416508041) (lf 12416508041)) (node (lf 57730333745221) (lf 1130494776941264932) (lf 57730333745221) (lf 57730333745221)) (node (lf 13429788191944845590572) (lf 9076861048134287851600) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 107213926957100))) (node (node (node (lf 1105927) (lf 112161125400640) (lf 1105927) (lf 1105927)) (node (lf 1450159) (lf 900819989488533558) (lf 1450159) (lf 1450159)) (node (lf 1744981) (lf 138005084799080) (lf 1744981) (lf 1744981)) (lf 2056435)) (node (node (lf 1225023080049508360) (lf 10939777102) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 9076653869361651826838) (lf 112156629123148) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827027) (lf 7674512145478718750734) (lf 1827027) (lf 1827027)) (lf 3506491)) (node (node (lf 122058542596238) (lf 94566456229932) (lf 122058542596238) (lf 122058542596238)) (node (lf 1630403) (lf 882782497342185484) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 7231952435987167510576) (lf 7852564549) (lf 7852564549)) (lf 3506539)) (node (node (lf 11745468587) (lf 95665833754670) (lf 11745468587) (lf 11745468587)) (node (lf 114362699792520) (lf 1130517866820010022) (lf 114362699792520) (lf 114362699792520)) (lf 69826438094895) (lf 878300895061114926))) (node (node (node (lf 13355835527) (lf 10939531328) (lf 13355835527) (lf 13355835527)) (node (lf 29140480991253) (lf 918844280247222336) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269653364932) (lf 666607517547266056) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3318163)) (node (node (lf 12147925139) (lf 117658683932758) (lf 12147925139) (lf 12147925139)) (node (lf 1007679) (lf 117654187327566) (lf 1007679) (lf 1007679)) (node (lf 1810637) (lf 6493929535256949604372) (lf 1810637) (lf 1810637)) (lf 3293511)) (node (node (lf 11611185285) (lf 954857687324721196) (lf 11611185285) (lf 11611185285)) (node (lf 7822338331541218279556) (lf 1130512367651176462) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449927751) (lf 1071953475720118320) (lf 7449927751) (lf 7449927751)) (lf 3228023)) (node (node (lf 59926672416781) (lf 819754094670823476) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939109294114947140) (lf 138000521297968) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7986896947) (lf 95668451393582)))) (node (node (node (node (lf 1204359) (lf 98966986031156) (lf 1204359) (lf 1204359)) (node (lf 26941189316623) (lf 918833288352202804) (lf 26941189316623) (lf 26941189316623)) (node (lf 100948774286038799349235726) (lf 138001863344196) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16443547829)) (node (node (lf 3020005381) (lf 109964250038344) (lf 3020005381) (lf 3020005381)) (node (lf 6936804533563976614036) (lf 116556688949312) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568553951430) (lf 9076626821371245559816) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3424537)) (node (node (lf 3825393685) (lf 7527055302971760164908) (lf 3825393685) (lf 3825393685)) (node (lf 8389107765) (lf 138004682096667) (lf 8389107765) (lf 8389107765)) (node (lf 843843) (lf 7674638250666331865110) (lf 843843) (lf 843843)) (lf 3539287)) (node (node (lf 12282290311) (lf 819750794927980590) (lf 12282290311) (lf 12282290311)) (node (lf 44535120453701) (lf 1130494776001740822) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040960235) (lf 936856481612562500) (lf 16040960235) (lf 16040960235)) (lf 3506559))) (node (node (node (lf 4630683653) (lf 954863182198366262) (lf 4630683653) (lf 4630683653)) (node (lf 8781442908838841073806) (lf 918834384642506806) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027423944) (lf 138002668781648) (lf 14027423944) (lf 14027423944)) (lf 16577650871)) (node (node (lf 95667109314694) (lf 116553870327843) (lf 95667109314694) (lf 95667109314694)) (node (lf 93694038668630720082395158) (lf 109959619133512) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 761939) (lf 7674521151578461880332) (lf 761939) (lf 761939)) (lf 3457327)) (node (node (lf 1220749) (lf 7527091331768779194412) (lf 1220749) (lf 1220749)) (node (lf 11806208975238779568176) (lf 137997836943368) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990851) (lf 936838889426518052) (lf 1990851) (lf 1990851)) (lf 3539297)) (node (node (lf 12416589961) (lf 7822320302841473335342) (lf 12416589961) (lf 12416589961)) (node (lf 48933703852041) (lf 1130512369127571492) (lf 48933703852041) (lf 48933703852041)) (node (lf 130307900154029) (lf 9076897092324469669996) (lf 130307900154029) (lf 130307900154029)) (lf 963864889196724268))) (node (node (node (lf 1543626759) (lf 10939383872) (lf 1543626759) (lf 1543626759)) (node (lf 3557187603) (lf 918834387863830582) (lf 3557187603) (lf 3557187603)) (node (lf 48933972254741) (lf 1130537662861443182) (lf 48933972254741) (lf 48933972254741)) (lf 14020088513050675216444)) (node (node (lf 1204243) (lf 116559172075604) (lf 1204243) (lf 1204243)) (node (lf 4362543159) (lf 954875279510765644) (lf 4362543159) (lf 4362543159)) (node (lf 2056403) (lf 7674593210272011567118) (lf 2056403) (lf 2056403)) (lf 3408193)) (node (node (lf 417827) (lf 900814491796176940) (lf 417827) (lf 417827)) (node (lf 55531042086981) (lf 76971719745548) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676933) (lf 828759095439196208) (lf 15906676933) (lf 15906676933)) (lf 3309933)) (node (node (lf 15772016811) (lf 954858786970566702) (lf 15772016811) (lf 15772016811)) (node (lf 7181279307) (lf 1130533259983028262) (lf 7181279307) (lf 7181279307)) (lf 131407344877742) (lf 95668450885678))) (node (node (node (lf 1122313) (lf 10939760704) (lf 1122313) (lf 1122313)) (node (lf 64325255864341) (lf 109957605818432) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002017000365523092) (lf 7305586267904576503816) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3449251)) (node (node (lf 14295408773) (lf 117660831432790) (lf 14295408773) (lf 14295408773)) (node (lf 1564861) (lf 8456503374) (lf 1564861) (lf 1564861)) (node (lf 8523620447) (lf 675621314945531924) (lf 8523620447) (lf 8523620447)) (lf 3391821)) (node (node (lf 15369281669) (lf 963864886713696300) (lf 15369281669) (lf 15369281669)) (node (lf 1630279) (lf 1130537656418992142) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 1098975073887125552) (lf 6912794663) (lf 6912794663)) (lf 3342711)) (node (node (lf 90673421238059478307651596) (lf 918833285130879028) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 112713566560397) (lf 1130538758212337712) (lf 112713566560397) (lf 112713566560397)) (lf 16577880275) (lf 819754092724666420)))) (node (node (node (node (lf 1335435) (lf 98964368547892) (lf 1335435) (lf 1335435)) (node (lf 61026049810471) (lf 98964368638004) (lf 61026049810471) (lf 61026049810471)) (node (lf 1712209) (lf 1130537660042870852) (lf 1712209) (lf 1712209)) (lf 2023543)) (node (node (lf 13758472331) (lf 112163272900684) (lf 13758472331) (lf 13758472331)) (node (lf 9002857884217955877012) (lf 8322285632) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553853078) (lf 882780300735184904) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3227941)) (node (node (lf 5973155863) (lf 783720899605282860) (lf 5973155863) (lf 5973155863)) (node (lf 1548469) (lf 1130481580922486792) (lf 1548469) (lf 1548469)) (node (lf 106994141370981130044981282) (lf 7674674279463350894614) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293529)) (node (node (lf 127005875364007) (lf 819750798014988334) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852103) (lf 1130512368188047382) (lf 48933703852103) (lf 48933703852103)) (node (lf 9224444023324234301610) (lf 936857580050448454) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 878297596391964716))) (node (node (node (lf 11074084997) (lf 100066497888310) (lf 11074084997) (lf 11074084997)) (node (lf 1450033) (lf 100062001102902) (lf 1450033) (lf 1450033)) (node (lf 5704933395) (lf 1130538760359821392) (lf 5704933395) (lf 5704933395)) (lf 2023609)) (node (node (lf 3288457225) (lf 117653516173379) (lf 3288457225) (lf 3288457225)) (node (lf 93696104730989123407757334) (lf 963880277863219272) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778315) (lf 792710506137124876) (lf 778315) (lf 778315)) (lf 3424565)) (node (node (lf 1810573) (lf 819749698637578284) (lf 1810573) (lf 1810573)) (node (lf 1441187619047669808) (lf 1130538755527983112) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876069) (lf 9076734923155465437220) (lf 1876069) (lf 1876069)) (lf 3260771)) (node (node (lf 101166211170440) (lf 918829986730311726) (lf 101166211170440) (lf 101166211170440)) (node (lf 99135754527527676485877768) (lf 1130533259848810532) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1067481769849749676) (lf 94568939749420))) (node (node (node (lf 4764917767) (lf 116559171977280) (lf 4764917767) (lf 4764917767)) (node (lf 12282405043) (lf 100064014483510) (lf 12282405043) (lf 12282405043)) (node (lf 102762089264516544363790356) (lf 7674476113383164837896) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 14093884496544902529086)) (node (node (lf 12013723795) (lf 116556554731587) (lf 12013723795) (lf 12013723795)) (node (lf 1515703) (lf 963882478899740748) (lf 1515703) (lf 1515703)) (node (lf 6510321749) (lf 7674674275065304383502) (lf 6510321749) (lf 6510321749)) (lf 3522881)) (node (node (lf 1466531) (lf 918828890305691692) (lf 1466531) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 1130537656284774412) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 9076626843361478115376) (lf 15369543845) (lf 15369543845)) (lf 3424627)) (node (node (lf 26941055131685) (lf 95665833902126) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980235) (lf 828759092217905179) (lf 13758980235) (lf 13758980235)) (lf 1958065) (lf 95668451000366))) (node (node (node (lf 13490004101) (lf 10939777088) (lf 13490004101) (lf 13490004101)) (node (lf 93091568025198314593337364) (lf 954875276826345536) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106488855) (lf 6789149491433807593480) (lf 48934106488855) (lf 48934106488855)) (lf 3358987)) (node (node (lf 1237015) (lf 13087244384) (lf 1237015) (lf 1237015)) (node (lf 1564851) (lf 116556554829908) (lf 1564851) (lf 1564851)) (node (lf 1827031) (lf 792714904183635988) (lf 1827031) (lf 1827031)) (lf 3359055)) (node (node (lf 8412526040113556504708) (lf 6715425586424339398702) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 1130494775867523092) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 7305793459875714990136) (lf 16577781959) (lf 16577781959)) (lf 3375485)) (node (node (lf 130303739125901) (lf 98962489475124) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898132676) (lf 138001058037816) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 68727329415253) (lf 98960543318068))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 918833285130903604) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709976289488486564) (lf 7896107282434980642868) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898083468) (lf 1130534360702631992) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 68727329169461)) (node (node (lf 13624254603) (lf 109956397858883) (lf 13624254603) (lf 13624254603)) (node (lf 103916265447573) (lf 116553870327872) (lf 103916265447573) (lf 103916265447573)) (node (lf 103366625961301253300994070) (lf 7305703361494888349704) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3457297)) (node (node (lf 12282159251) (lf 10939777148) (lf 12282159251) (lf 12282159251)) (node (lf 2056363) (lf 117656200904790) (lf 2056363) (lf 2056363)) (node (lf 1585320401457315920) (lf 828743702276407316) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3211601)) (node (node (lf 10847144912193109418018) (lf 7896017207143898185774) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 127008023044231) (lf 81369766256660) (lf 127008023044231) (lf 127008023044231)) (node (lf 197919140266084) (lf 1062950674377801784) (lf 197919140266084) (lf 197919140266084)) (lf 3506557))) (node (node (node (lf 1089541) (lf 100059853537315) (lf 1089541) (lf 1089541)) (node (lf 131403519221903) (lf 963869282746941492) (lf 131403519221903) (lf 131403519221903)) (node (lf 6510223439) (lf 138001997692998) (lf 6510223439) (lf 6510223439)) (lf 69826975031351)) (node (node (lf 1171471) (lf 112156629106755) (lf 1171471) (lf 1171471)) (node (lf 65424767508519) (lf 918844281589432392) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510288983) (lf 936823496263729160) (lf 6510288983) (lf 6510288983)) (lf 3260711)) (node (node (lf 1261038683465875464) (lf 7379508371979579588652) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 8523358271) (lf 1130500272620437512) (lf 8523358271) (lf 8523358271)) (node (lf 1925351) (lf 7674593222366639472676) (lf 1925351) (lf 1925351)) (lf 3318163)) (node (node (lf 11208532105) (lf 954858784151830574) (lf 11208532105) (lf 11208532105)) (node (lf 57729259986953) (lf 1130534358420930582) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792429613) (lf 1062963868517204048) (lf 68726792429613) (lf 68726792429613)) (lf 94562295316515))) (node (node (node (lf 11074183301) (lf 107214598553654) (lf 11074183301) (lf 11074183301)) (node (lf 1369129474381430828) (lf 7822320307239519846454) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14295916691) (lf 138005219033176) (lf 14295916691) (lf 14295916691)) (lf 1040507)) (node (node (lf 5436219405) (lf 10939760718) (lf 5436219405) (lf 5436219405)) (node (lf 9076653869361651925158) (lf 109959619510344) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810643) (lf 1062926485121859596) (lf 1810643) (lf 1810643)) (lf 3359035)) (node (node (lf 1826967) (lf 963864884029161516) (lf 1826967) (lf 1826967)) (node (lf 614467) (lf 1130500272888872972) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 936839987864404006) (lf 7852630117) (lf 7852630117)) (lf 3260777)) (node (node (lf 3020251147) (lf 954858784151945262) (lf 3020251147) (lf 3020251147)) (node (lf 114912455598217) (lf 1130504672680280102) (lf 114912455598217) (lf 114912455598217)) (lf 69826438291535) (lf 107213927465004))) (node (node (node (lf 13355786375) (lf 117653516083264) (lf 13355786375) (lf 13355786375)) (node (lf 16308920467) (lf 100063880413238) (lf 16308920467) (lf 16308920467)) (node (lf 117112149942421) (lf 6493920521460625080328) (lf 117112149942421) (lf 117112149942421)) (lf 3195139)) (node (node (lf 3556941829) (lf 117654187327523) (lf 3556941829) (lf 3556941829)) (node (lf 516147) (lf 116554675683406) (lf 516147) (lf 516147)) (node (lf 8389369933) (lf 8707800029585975410702) (lf 8389369933) (lf 8389369933)) (lf 3342661)) (node (node (lf 10773348923200854310916) (lf 94566322126892) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111478853765) (lf 1130500273023090702) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274567) (lf 936845486496284720) (lf 7047274567) (lf 7047274567)) (lf 3309941)) (node (node (lf 33538393350181) (lf 7527091336166825705524) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535388872717) (lf 96762929217563) (lf 44535388872717) (lf 44535388872717)) (lf 1712305) (lf 95668451377198)))) (node (node (node (node (lf 1335429) (lf 107214463942708) (lf 1335429) (lf 1335429)) (node (lf 8707709976289488437388) (lf 918833285265195060) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 61028197556295) (lf 1130517868833275972) (lf 61028197556295) (lf 61028197556295)) (lf 16443662549)) (node (node (lf 1155085) (lf 109959484866627) (lf 1155085) (lf 1155085)) (node (lf 103915996881045) (lf 8456355904) (lf 103915996881045) (lf 103915996881045)) (node (lf 118211661586583) (lf 7305739390291907379208) (lf 118211661586583) (lf 118211661586583)) (lf 3391763)) (node (node (lf 14429905047) (lf 6715398563727063498796) (lf 14429905047) (lf 14429905047)) (node (lf 4362575917) (lf 137998641618964) (lf 4362575917) (lf 4362575917)) (node (lf 827459) (lf 7305658333195195957270) (lf 827459) (lf 827459)) (lf 3359063)) (node (node (lf 12282355879) (lf 819750793988456494) (lf 12282355879) (lf 12282355879)) (node (lf 8486466154191170060422) (lf 1130537656821645332) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 197919140249672) (lf 891820485338775620) (lf 197919140249672) (lf 197919140249672)) (lf 3408255))) (node (node (node (lf 2483134469) (lf 900819985864613942) (lf 2483134469) (lf 2483134469)) (node (lf 131403384938639) (lf 98964503003188) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223433) (lf 1130538759688732742) (lf 6510223433) (lf 6510223433)) (lf 16577880247)) (node (node (lf 5301985295) (lf 112163273277516) (lf 5301985295) (lf 5301985295)) (node (lf 65424633258007) (lf 963880277192065096) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510288969) (lf 7674485122781442850828) (lf 6510288969) (lf 6510288969)) (lf 3457325)) (node (node (lf 1261056277933621256) (lf 810742499248603180) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 12819292335) (lf 1130517864806744072) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 7674728330355460833316) (lf 1990891) (lf 1990891)) (lf 3473761)) (node (node (lf 12416589989) (lf 95665967857710) (lf 12416589989) (lf 12416589989)) (node (lf 48933166948361) (lf 1130500274499485732) (lf 48933166948361) (lf 48933166948361)) (node (lf 13429720636300764741676) (lf 1108015258624950360) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 900814494413422636))) (node (node (node (lf 1543577607) (lf 112155286855744) (lf 1543577607) (lf 1543577607)) (node (lf 1450157) (lf 918834384776822838) (lf 1450157) (lf 1450157)) (node (lf 64327135158341) (lf 138005219033192) (lf 64327135158341) (lf 64327135158341)) (lf 2056427)) (node (node (lf 1225023082331226124) (lf 8456355907) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 1515577) (lf 112158508171340) (lf 1515577) (lf 1515577)) (node (lf 1827019) (lf 6789077437138304417806) (lf 1827019) (lf 1827019)) (lf 3277117)) (node (node (lf 303139) (lf 7527172396562072010796) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 1130511268005314572) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 7305739412282139934768) (lf 7852564517) (lf 7852564517)) (lf 3178861)) (node (node (lf 11611234443) (lf 95665967972398) (lf 11611234443) (lf 11611234443)) (node (lf 114362699776136) (lf 137999850078246) (lf 114362699776136) (lf 114362699776136)) (lf 13503516619794991923246) (lf 819750793317302307))) (node (node (node (lf 11208417415) (lf 6442999872) (lf 11208417415) (lf 11208417415)) (node (lf 64324987412517) (lf 109956397858880) (lf 64324987412517) (lf 64324987412517)) (node (lf 990909030104334484) (lf 6124994647185017716744) (lf 990909030104334484) (lf 990909030104334484)) (lf 3326211)) (node (node (lf 14295408787) (lf 117656066375747) (lf 14295408787) (lf 14295408787)) (node (lf 417835) (lf 117656066375758) (lf 417835) (lf 417835)) (node (lf 1826911) (lf 6789077440436839301140) (lf 1826911) (lf 1826911)) (lf 3342663)) (node (node (lf 15369347237) (lf 954857687458938924) (lf 15369347237) (lf 15369347237)) (node (lf 8412634141899923931268) (lf 137998239465486) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927719) (lf 1107982273275953200) (lf 7449927719) (lf 7449927719)) (lf 3252619)) (node (node (lf 59926403915789) (lf 819754096549871668) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344237589254090412032012) (lf 1130533260654116912) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 111830139851395719213236274) (lf 95665967882286)))) (node (node (node (node (lf 1335431) (lf 98962489499700) (lf 1335431) (lf 1335431)) (node (lf 61026184060967) (lf 918833288486420532) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364581849158054887438) (lf 138001863475268) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 16443416757)) (node (node (lf 5167489029) (lf 112155421147171) (lf 5167489029) (lf 5167489029)) (node (lf 9002857885867424759972) (lf 117654187327552) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 999917328870719638) (lf 7305793433487435923464) (lf 999917328870719638) (lf 999917328870719638)) (lf 3490073)) (node (node (lf 5972877333) (lf 783720898397323308) (lf 5972877333) (lf 5972877333)) (node (lf 8389107757) (lf 138005084799003) (lf 8389107757) (lf 8389107757)) (node (lf 942187) (lf 792716003695263766) (lf 942187) (lf 942187)) (lf 3178841)) (node (node (lf 15503646887) (lf 7822239238048180518958) (lf 15503646887) (lf 15503646887)) (node (lf 48933166964805) (lf 1130500273559961622) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726091) (lf 107759119564868) (lf 15906726091) (lf 15906726091)) (lf 3539327))) (node (node (node (lf 4630814725) (lf 100066497658934) (lf 4630814725) (lf 4630814725)) (node (lf 8781505959783715651726) (lf 100060793143350) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728595) (lf 1130533262801600592) (lf 1728595) (lf 1728595)) (lf 1112522164304265398)) (node (node (lf 1006739465) (lf 116559171977294) (lf 1006739465) (lf 1006739465)) (node (lf 93696104730989123407855654) (lf 954873078608461896) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 761931) (lf 7674584201973245181964) (lf 761931) (lf 761931)) (lf 3211569)) (node (node (lf 1548437) (lf 7896026213243641315372) (lf 1548437) (lf 1548437)) (node (lf 11806208975238779568176) (lf 1130533257969762312) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990819) (lf 8707800041680603316260) (lf 1990819) (lf 1990819)) (lf 3162467)) (node (node (lf 828759099600830600) (lf 7896107279136445759534) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729796874249) (lf 137999715860516) (lf 57729796874249) (lf 57729796874249)) (lf 15906676941) (lf 94568939520044))) (node (node (node (lf 2617368583) (lf 5235040320) (lf 2617368583) (lf 2617368583)) (node (lf 7717953587) (lf 918834387998048310) (lf 7717953587) (lf 7717953587)) (node (lf 64327672045637) (lf 1130538762373087342) (lf 64327672045637) (lf 64327672045637)) (lf 14020088513050138345532)) (node (node (lf 82814444134824463330082835) (lf 116554675683395) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4362543157) (lf 954875279644983372) (lf 4362543157) (lf 4362543157)) (node (lf 2056395) (lf 6789194530728616263694) (lf 2056395) (lf 2056395)) (lf 3440961)) (node (node (lf 1351843) (lf 900814491930394668) (lf 1351843) (lf 1351843)) (node (lf 46734412128261) (lf 137998105247756) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906676901) (lf 8707691961886615994416) (lf 15906676901) (lf 15906676901)) (lf 3244399)) (node (node (lf 15771984011) (lf 963865984212058158) (lf 15771984011) (lf 15771984011)) (node (lf 5167996939) (lf 1130534359494672422) (lf 5167996939) (lf 5167996939)) (lf 1958125) (lf 95662008434734))) (node (node (node (lf 73735) (lf 8322048064) (lf 73735) (lf 73735)) (node (lf 64324987297813) (lf 109959484866624) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653250196) (lf 7674521149379438624776) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3482023)) (node (node (lf 14295670933) (lf 8322285603) (lf 14295670933) (lf 14295670933)) (node (lf 1548467) (lf 8456732750) (lf 1548467) (lf 1548467)) (node (lf 6376054863) (lf 7674584206371291693076) (lf 6376054863) (lf 6376054863)) (lf 3440973)) (node (node (lf 99517413499013) (lf 94566322274348) (lf 99517413499013) (lf 99517413499013)) (node (lf 47834058006599) (lf 1130538755930636302) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577847527) (lf 1107982273276084272) (lf 16577847527) (lf 16577847527)) (lf 3449251)) (node (node (lf 90673421238057828838834188) (lf 98961281515572) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306155323589) (lf 1130511270958104632) (lf 130306155323589) (lf 130306155323589)) (lf 16577880243) (lf 878301994975412276)))) (node (node (node (node (lf 1597579) (lf 107214464319540) (lf 1597579) (lf 1597579)) (node (lf 61026049777679) (lf 98964502855732) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750412365) (lf 1130538759554515012) (lf 53331750412365) (lf 53331750412365)) (lf 69826975260759)) (node (node (lf 11610988677) (lf 954875276826345507) (lf 11610988677) (lf 11610988677)) (node (lf 9002857885867424645268) (lf 8456503360) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798001593970114710) (lf 7674737322161552801800) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260709)) (node (node (lf 3825377289) (lf 783720901484331052) (lf 3825377289) (lf 3825377289)) (node (lf 1548461) (lf 1130484879457419272) (lf 1548461) (lf 1548461)) (node (lf 1892581) (lf 828744800714293270) (lf 1892581) (lf 1892581)) (lf 3359067)) (node (node (lf 127005338427527) (lf 819750798149206062) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729796874311) (lf 1130517865746268182) (lf 57729796874311) (lf 57729796874311)) (node (lf 1941613) (lf 936857581124190278) (lf 1941613) (lf 1941613)) (lf 810742495423397932))) (node (node (node (lf 13221568645) (lf 100063880175670) (lf 13221568645) (lf 13221568645)) (node (lf 35737416622125) (lf 100063880151094) (lf 35737416622125) (lf 35737416622125)) (node (lf 7718232147) (lf 16845176920) (lf 7718232147) (lf 7718232147)) (lf 2007225)) (node (node (lf 5435940873) (lf 6443089955) (lf 5435940873) (lf 5435940873)) (node (lf 93696104730988573316399126) (lf 963880279742267464) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 778267) (lf 828739303156154380) (lf 778267) (lf 778267)) (lf 3359031)) (node (node (lf 1810621) (lf 900814488306450476) (lf 1810621) (lf 1810621)) (node (lf 1441187618913452080) (lf 666609712476880908) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7315726437) (lf 9076861023945032040484) (lf 7315726437) (lf 7315726437)) (lf 3309923)) (node (node (lf 101166882275464) (lf 7822338317239982850094) (lf 101166882275464) (lf 101166882275464)) (node (lf 99135754527527676485861384) (lf 1130534359360454692) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1957999) (lf 94566322036780))) (node (node (node (lf 4765048839) (lf 116553870237760) (lf 4765048839) (lf 4765048839)) (node (lf 12148170899) (lf 954863183003811894) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632852) (lf 6493893499862860808200) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 14093884496544902398014)) (node (node (lf 945853788350218387) (lf 116561319788628) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1515701) (lf 112158508318796) (lf 1515701) (lf 1515701)) (node (lf 6510321741) (lf 828740403741523982) (lf 6510321741) (lf 6510321741)) (lf 3547567)) (node (node (lf 1351717) (lf 918828890439909420) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 1130484879860072462) (lf 117111747322053) (lf 117111747322053)) (node (lf 1099008066820014244) (lf 7674728336952530599984) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3178869)) (node (node (lf 59926672416811) (lf 95665968119854) (lf 59926672416811) (lf 59926672416811)) (node (lf 15772246155) (lf 1130504673351368752) (lf 15772246155) (lf 15772246155)) (lf 16040730801) (lf 954870335063883822))) (node (node (node (lf 109960357789828) (lf 8456265792) (lf 109960357789828) (lf 109960357789828)) (node (lf 101716973740181) (lf 963882476215304256) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426915254295) (lf 7305658325498614562824) (lf 65426915254295) (lf 65426915254295)) (lf 3391755)) (node (node (lf 3691175955) (lf 8456503331) (lf 3691175955) (lf 3691175955)) (node (lf 1564843) (lf 116556689047636) (lf 1564843) (lf 1564843)) (node (lf 12986944728738600517712) (lf 9002803822876323872788) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408207)) (node (node (lf 1368103) (lf 810743594733699118) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 1130500273425743892) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 891813887195267128) (lf 16577781927) (lf 16577781927)) (lf 3391869)) (node (node (lf 130304812884133) (lf 98964368523316) (lf 130304812884133) (lf 130304812884133)) (node (lf 8117504253868195217548) (lf 101162049536027) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 68727329415221) (lf 107214463828020))))))
set_option maxRecDepth 524288 in
private def p26717 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3bfa781c26b01f53c0663d8d27035a34b40918d329d731b443554e2982a20d1435286e903163ae41bf4d379a6634c406c8f010dda1c9c3a48d350746159c71f8e831dc63a947148d2f0a7a34ec69b8d39069611ac2ca8e1f0c22398a780cc7b00ca34d41d18567068a0dfc75584791a7a3bfe16181109dfb00ec7234efb98f63be601f8ef780c201fa77ac00b016939860a882171cc13bce3528189042a3952778c0351c7e379c74c4eeb9cce3ba672f858a9d7f1cac385c7810e1531ee63d8ee919ee3afc68681431dd53a661a185431d313bae7758cd29dd334cc0908c7a88d30d14774446788d2119a777c34306b93bb60a8818a8dcb05442b486e49d5b0544769821f1d593bae09a80b7196d0686037815905860682774c47d06fd3a7e0a88e9e9dcf15a47574ee58a86158c2c44ee38a823a0a248cde71d051236248848c9dc31aac28e86d10e813b7e1a6807109260e3a76ec4e908e138be27a8e2e8ea31dec3a8476f8a9a116430647578ede1d5a76dc1ed0a920fac7644ed9872601fa76bcecf19ed3b5601f807e8d8f1e3436382f29d7f3afc63d4eaf82a23aba769c56d08220df2768c2a51d613b3e01d807e88ef18d4165447388e6131c23b4ea780be3a9a766c63509350dc61a583709d9700e403f46e5854a062a1fdc34b008a0fea143c6ed0dca18aa13fc28704fe0c22753ceab1d4e399e0a88e669d9316442d74ec7868a0acc74a8eb11d4f3a9c37643fb87f60dba246c48d09b13b160c48ec3842202d23b9c0531d551ce63bd87390a391b9639387728cdb19b437247698ef21da2760c08501693afe08d8d329d7b05440288e678ae6399a75dc343005a0d7275cc4791d6f0a840884eb583aa0c22759c02d1d393ac60a88575031519fe33f80829d5f08540c44ead8dda3a9c0c44eab868a15c423d837e9d2f3a5c3554ea9820a0dfa146c28d01f53a9e39386a89d4b14fc2c5452f8aee18dc29785d49d47162c750ce4b0e853a7e10b81889d3b0d0c2a6845306b939560a18cd2893b0d341e18e548937126c266849c9c0301cc7004e9b888612622f8c5f10ab214ea74cc45506b9371e1a58dc69d230acc7484e978da21d2c2c34e958ae2120c1bf42cd8afa019c1c742cb85960bf41664e93807239e2720c14f1c813a460a88e8c9d1f0544153818b1cbe1632746c56900b6062a1c4c34d07110a7e036838c81f305c407c829b853e0bdc14d4e8b9d1227fc18b89249d130c44186830f125d3a1e32284e7013238e42d581f51d0b1e14357c75b0d5d3a0e2b3858a9d0315740be446788ce136273fc32f0589370e11286471b85059e0a7802f03de059a73ec0d901f539ee07b82989cf302140524e7781b202140124e7582b206862bf81a09ce702d40e78085041939c627e84949cdf0ae4736c7910d871ddc3614e6b888a17e23b0c77b0ec139a60ad81cf0049399e153818a86fb0d141be4e65868a017c1bf47658eb21d92731c1590af614ea730c5890312397e39b87429cbb0edc1cf8b2c9cb730241388b8e9cb3116c72bc7830e1b1ddc3864e55807e0dc22fac53b0c9a17d426c4e5385e61b4c3c686c68eff0c9419b46738efe19cc39585029ca30c443294e4f89c219421adc34306b539361a2837a9c971de43744e49829e059a329c6450ca5391e031807e9c8b06e40e0819100fd390e1a1854307560d6a720c2710a8a00cc0b44e3f8a860eb42c54e3d87a6137c1f74e359c6a140a71dc4e906be0ffa70ec3251c3938e618b85ab0cad38de2828e35867638ce39887330db519a6024836c8ccf001c33486669c63166c1f0439180e20e42717c5050cc238b63c587289c571cb434ac7770d290e461a684930afa0e42714c5630b19389e2a281669c1b00140008e0c9c4b09941844e2389d2100a710c25d058d387e02480fa9c3b0c4419d4e1b8ef21d0a70cc0d90221385e22184d88ecf384c2c5466d8cda1d9a70acb7309b1384e34d87449c231574025836e9c1f1c9c372469b8ef61a6a351c0db061119c633886a29c1b150c2c58de706b9382e3a3871b8eb21c6a704c4d91c0f0bec0a04d7b8ac615946bd438b869a0e2a702c34d0719380e2bc8581046538061a68e009b8b0a0c2ad85f30c35194632286508e0737143814e018b020e326ffc159034137f60e68249046d1bf637e878d0e5137ee07a80ef004937e60e682369bef13a42374df5869a0e426f9c1590b0206826f8c78d0df91d4e3b787529bdf1dec3714ded8e521c3e3c6870e8cef19dc38146ad8f021ab2389cdbd0e551c4639987128ceb19d43884deb8e261ccc36246a18dca1c9c3504de98b16379e371877b0e89379635e87770f05378e0e682329bc3056c0ae83089bbf07341054dc9864637226eecdcd0671376e6e683368d131b6c06786798cf21a226ecc16b063608124aac311061e25526ebc6d50d771e0435d4dd5869e0d4426c4dd3887212226e8c25d1b9f073418d83089b9b36f436a4dcb864a0c8c4c84dc984a60ae26e3c55906e11cde3bc86a48dbb1e5c19b867b8cf61b72332c6650e6e14726e1cdc30cc137163ad87929b871e4c35ac75b0d691ace3c686b29b8303640124dbf888611c26dec7810efd1e2e3c6878a9b770c6c1034db98a3a1d0c3bc87368a130cec19fc78b0f1a1b4a19ec4f30a090b8619f82e10679141e28484b30a0d36de16a83230679) (q (ReplayFast.packedGroup 6 0x36243c08cb71b5a1d143a18def0d363bbc7208169089a342c135803b1db2006c07d4ed9807601847588da3078a01fa113c039010a089c6d681ab0362352c69f85691db2366c1d58ede9db3018476c85450ad201842c487431d62368c1e1807e844f018401c822700fd3b7e01b85450b121d146f7869b06b639241f181db1d25089e0428061044e36cc2b18393078a368c76f8eb11dcf06ac6a54edf8e863b4a76bc2cd1a15089e11380b49da706c469f8ed18a8a162a763c07d1b3636bc6758d271af2015c2a18569036a36246e482cd0b160a9468587451a4a37bc34d80d903623b1669f8ec3806e3bbc0b4844d1e05349e2b48d26880f1b0415c4401880213242034eb78e6e3ac43b9801b1d6d3ac62ba805f1d5b1cdc74ccec303113a56117857b1bfd3a3e08380249d1b00941318e8786620b22234c05d08d13a0628186910e5539ae09a829a83ab075429d4e619bce142a72fc46d01f5390e1f28e429cab0cfc3304e3d8af237d2372c05b0dc9386e2a18e1a8f1b015c3c64d279a4e33da71cc5431d0538c61c9850a9c4f159c1be8e4b0e8632da708c2a1031537ce72587431d0537262a1818a81e303c406f4dc78a82162a63dc03118f534f62a68eee9a7704141bf4d398a82161a69ac03f1a67019c03f458f84be037a2c6c46f09a60ffa285c58f0a161632698c7430b0934be2358dc69a5b0f740464d2b976a1362693ce5f196d34362b3837c99ef015c7734cd38ad2062265bc5430b1131ee1f38e428f1b1dec2ba82150eed1e061f380310a8637a472147778dde3ae40c4477180c238123aec5691d1d1d6e2b48e608eb315a4775456d8ada3ab23a6c3171d0d1d0632784d886f70d2c1bd473f80de3bfa39ec3a31dc517c61a585f08e770d1474a473380be3b42398c14f1c4d1c9e3228e388e4b107c71e46598c8a19620b2c14f02c905a60a7816886b30d0c1ac472385a237220c6c151031906160a8818486ff0d141bf418982a206220c3c151030d1976323865c8cc7191c331465f8c8e197a32dc6470cb5195632286548caf191432b46618c8e198236fc3ad1d311a0636f86808d171b7c345466b8e6619aa37dc7330e611b4639986fa8d2f1ccc34b466f8da219ba35cc6d10d71001e39380068e3b1c9c38e46ed8e4e1bb237cc75b0df11bc63ad86f08d0f1d6c34345ef8eee17ba35ec7770d791a463c086908d1b1e04346467d8f0219f233fc7810cfd1bd63c086f48d931e3436440d78f1a035a041c78d01051afe3c686be86331d6418c47218eb21dc22f7c75d0bdd164e3a685928a3b1d0428e471f8e7e1472367c73d0a391b3639d851c89871c9426146cb8e46130a364c71f09851a4639084c286331b3c18c42f38d9a0bca347c6cb05e51a3636482f281af1a3406b46818d22035a33ec68f01ad020e33e80828cd71a0404140078cd6001a337c66f000d1dee2ba805f08160df23bcc0591da51dce02f8eb08e970e943b9429f869a0a7a374c1571d011b8e3268e6a82cf152c0b346ab869e38c2334c34b0cd117e632685f883b3056c0ec43e1869e0f820bec15702f90db61a5836c86e70d2c1b9459d8c9e16721c7c34d071d09a60ae826886df0d2c1b746a58afa3b7a039c0731be50e361a58e1086f70fe41b7428d86060bfc163420f851a34c4374805919a6050c107435d8ace0d14751837a851b31ec107828d035a34b4699812319ee06ac09a8143196e34ac05c8cd2851b34d463d838d078634bc69983931a4e15a40a8820f00c63bc471f8cf70e8a1d0c3bd87790dc61a943558d2d051a00040c48211036a34ac10a8cd306ba02d2355cd3518f60f0c6978543072615a410783911a7a3bac02b8e54871b349c1a68c7b041e018c1c6852d0af234cc69c874b1a5a34d42b4834d18f6083c03186ab19a63bec69783ad1c7e3bc43a28cf70ef600ec06c86e306ba00923a5cc7b041e018c0918ed68d5731ec1078d350ad205440318057043e062435586d10e9638fc78042cd875a3bc2146c20f01b231ec01d8d350a860d0c146418b8ad20544774818a841f0b34763420984120be410742cd98f606b4166477587863812166cd0d18f634d469381510ad2016c37480671d8e34cc08b8cf71a763a3435586d10e961dd476282cd1de53b1669a86e90ad23b1463d4d3b9a6a31ec02d86e900ce06d46958d330ad205441598d3d0afa34ec669821503121aac368874b1c0a31ec69a8ec5878638fc6974d3b8dd231ec01d80671a6a15a40a8807f07260f0c69785430b121d143a1877b0ef21b8c3528ec506bb31ec01d8d350a860d0c00d8085196e00c4146c35d1d3a11341468d3a9de7381469a857d1a7a18ac2868586859b0d341668c7a9d8f34cc686811d1a590b3623c847f059a34f2754c0671c093a6601a8e989c5315e47024e1b8aca3ba474846e998f634cc3748ea919ee048c0da8d2c9a6f159c7148e1b1d051ba669a8d311a660e8c7548cf7024634b437487790e863b8c31f8d3a8dd334dc69a8d2b0dd2343469881510ace3bca754cc7b1a6e34d43748d0d00c634c42b38d330746036471487790e861632374cd351a6234cc1d18d37023a1ba47638d2d0a8234f431d8d3a87f715541fd46e982a2159c1a28e830e861de435286e91d52062a6e8c32f1ba13c0676a8d2e9a6f31ec6938f01035a33dc6968d33023a34dc6864eff81b2) (ReplayFast.packedGroup 6 0x161a7b4c05306fd16562ca8e629ecf055c0ac81b89ecb15942c54f6387ee0dba3c0c3ab0f013d861f583b106b51d563aa8e0f06b53d7e7028f5d878606ea2d8c5b10b6e14ea7adc5550aa611b27acc4e11bba195a7abc4fd0c6a043c24c4f558c620e042e981930b053d4e19182b506721b0e36186d68b37193c2cd84d89ea3056c0ac823086c710cc1b183ce9e9f042408680249e9b110c2374f4b852608e27a4c1d3046d3d1e26f8f209b8707140578dc29e8b13c427a8a9a9b87090419685cd1b853d0e28380cf1e831a2c39a4f3f87020f2279ec0a102813cee1268f3a9b2b3654653839b1b3d3cee0c782349e7310e4251845e8d571aac26c4ee7861e08fc79c42398ab605f211ac23905fe08d2393c4df1dce1c9a79cc1c503e93cde0c782ca9e6b063c1468232844b17341124f33867e197a798c237035208ea797c6b304413cb60af81f29e570714120874c9e3f3c7c3c14f298b56139c32c4f2789ce1c9a792c17d0ab61902791c2e704f93c861e983f09e3f1c3422f4f1d833639fa78dc0070e3d3c662dc85b30a753c5e193865e9e2b0c5430386548e231c442444f1386ea1252788c25d05313c3e6e686549bb7376c32a4f0d832a0b12785cdcd0cad37ae6f582b89e130ae4736ce6d0cbd3c1e1298de5862a379432a4f058f161982781c16b052d3c0622184969df30f4c20c4eeb80d60092773c7870df613fa76cc5cd0cc137966f2827c9daf198438184189d8f0c0c1034ec5871a11b2761c6270cbd1c4638887949d5315f47544ead8da21e1a687c3e109b131fe3c286f907e131d60c7823098df01c41c5404f809e31d402f805d18dd31d60278c7f00b631d2027c04f00a2014c6874d898aa23622714c0371d1a1a8474e46b58aea0622347c56900a2334c77682530652089435a868e9b5f01b47144d3d88b234f2692c55d1d59342e2a88ec28be717cc134436d808a0db2675c5451b1133262ae804b06e51aae04386aa9957076418440559b5e349402a8cab1a16332405b8cea9d5b012c1b84ceb828633aa6d7c0551956046c6d74ea3843e334a1bdc3c106f5342e02a8cab026a36bc0908d0a9b5b158c2048dac9d3f37bc3a28e3e9a5f0124697437b808a0dea2b7c56f1d3d3a6623c8df49d1b09cc7464e958aa20d6a746c54f02d139de1ed859c9be709741644dc180d23ac26dacef500fd36c61cf85889b5b3a8c1be4da39bd20d6a6cdc061010a3ac26c4c02f03d239226bccead0d31352e02d82a51dd934fe38686ca8f1b01947674777806e0e640b48e131d051b7e2628498844f00dc2a8877704e21b9c338816880ab36bc02a86df1b4637041138db08eef115477742279a7e018c1138d790ace0e8c2a287770f1a36242c581b90e8a1d0c0ac8def0d36392c7208d0b01b201fc7618d9b06960f1c0128dad1a9609ac13980fb08d636d26a5c16502d207a40008cc906fa02142058cea8eef089c6bc8027007e00ec01c8d9b1a16332422a81e90eed1e362a2806300fe06b46a5805f0746159c031878d1a6e366c06c8ed69b831b7c6d180551b5e36c46e081a71a95370601e83a300c6017c6e08d0b01b201fc69b878d0a86366a6e0c03d0ace0e8c03182cd1b3601fc3c6c05f0ace018c1138d79078e36b43c6850b19d636ce3a18e4b1d6e11e41bf46df9b5e089c6bc86df004e00fc01e803b0072366c69f8d0b199211540f48db10eef0eb477d46df80aa36bc3bb8ceb069a018c6d98d4b1c8e0e4c1e183c51b3636c46d685430ad216243c08745199237bc0428edf0dbe34fc68581571b8136ce031807f02b20d34031839307860f146cd8db11b5a142c3a28def0dbe31ec6858e7719911dde02a8daf014e391c1c983c31b3636c42a18df31a96142c3a28def0d361b7c68580d9034e3b1202acdb100aa368c0338db31dce332401c87771a9601fc6f9c3931d8d1dde6928eeb1b5d01566928db319d601546d7847d0eee352c6d881a70ace0e8c69f837f0a8a37ca3bbc47d00aa089c6bc82151b6215d41d1877706fd36ce7738cc91a4a36bc76c8d3f1df20e4c74c8d4b035a36c42a28db31b46017423e85671be60dfa6d9c159072602140308039069a0f0c6cd8edf0ac636cc7468e949d330e4c76c8d3f1d32368c1e18d9b1b6215a476f4e9980b60214030847d0aea0dfc3778eb91d313be67738cc91de701847654ed983663b62773cd251b5e3bcc6758ef91dcd3bfe01e807e9dcf01847734efb8aa239243508eee9df336bc1c98d25044e35e47758d4b023a36240d98d3f1b6200bc0f485450ad21d9e3b387309de7089c05c8d789dd706b476c4ee780fe00ec08b8d0a9da70bfc1054227844e3b9a763c3c31d8d089e1138eeb1a1606d40d88db11b1234fc2b48e411c263b4a113c393044e33ac02b8eeb1a1636bc6d883a30ad2368c03381b50362362469f8e410d321cdc0c4821f1c5236ca775ceeb1b5d3bc6152818a9dd700ec1138ceb1dd6349403180d91de2368c02c807f072606ac0d88db11a9634fc2a28d369de3018c11381ab00fe352c1c983c31d8e36c2775c1b51db304746c442279b623bac6cd8227075a36ba113ceeb1b3606c469f8db1044e33240da81ab1db13bae0d88d3f1b62151477581b51b1206ac6a580611df20e4c1e18da31da6017c0c58743054a3ac4692801b1a6d3bae2b48ee69db300bc2a28d4b0ad2))) (q (ReplayFast.packedGroup 6 0x3e4e32781d1061105e618d81790c2a0a5a111cf9304453ff62df85e88cf319e40684f898636093c0b58f889fa7028c7e94fe7884a0ddc20a4f89852a0a6c7c485fb1fcd3fee127816b03713fe6177821d056d373e12f8dce9fbf02cc7ef4ff79e4e3ab67568f2c9e7b03cc79e4ff582be0a527f9c5fb0ca93fc61af8f4c9fdf08342f182048d5704f405186aa9e5f0c9470e81c51e5e1b4a7f6c4331c753fae07680f300493fa61af84009cf70c7473d4fe78b3e194a796c4e70b563cb27f2c2d514a53f8e18182f903a93f8618182f9052d3f7e05880248bf309842fc466d8cda00d27eec7b70f7614ea7edc2d512713f6612f80249faf09241024fd58c2a1902790c4e709ca2b4a2ccc4e906be166423646b18482071418b84e70b5602646ee86b10da23c845454fd389da05027e8c191016608d233cc6790db507661ed83dd03b13f3e02283ce83ab37840ea83089f9b090c122891c9f9709147cd4fc984c20c227e3c34b069a0f227e2c4eb02813f0e1848de103a214ea7e0c01b022137d61e783c900ce37d27dfc35f07f93ede07b81409f4b090c70e4f2d81323c862108f209bbb16ac7d24dbb8132033a602c1d11ced23fe1918ddc8d5f19ec19c42e9849a17a2155c31f0146082a116ca2f161208b416f84db09962a7c1888dbb0b3e195c3c287890d5e19ec15588ff1c3a0cec4ef82e9064630141268a6912f2063c0f9815f037136ee584822d05be2a7c6dd8f2d12f23e6c2768ae09f370c44793874d0f120ba433d833a9e5b2a7c7cd8fb89ba30cc41844ccf849e05ac7c48294995707442ce4c05864a0c8c4ef8dd114d1166626983fc845b2c2454f831105be08b42cf82ab0b32195c3c287890d5e19ec47f8e1d0676277c1748323049a29a412e818f1d5e06e4796897891ff24144808243048a277c4bc85b30b723e9a2ccc4e709ca2b847de8afe8557241448086110b3208f4121824513be25e40b58f19032606e2116ca9f05be3e6c7dc89791b761914188890311fe0e4c6558a69064636dc16a86d30daa1b6435986ad1b7a1a1c7938ae1063a10cc7de8aff09ca195c32a85a30b4e17f46028fb705320a5c0af822d13be071436381f1011e100c26b83dd07b62bd40ec80af061208840a281490556333a116c24d17be17a46a88135066632e418480bb045a335a7dbc6bf1f7225e41288fb70d8e07144ef4c0597ba2ffc2ee850b180a1d142b187389f7b03dc7d74fb784c22414480824d1f6e17a403a8f851f7705cc0e04fb383a631d2655c25d153e0b7c7cd8fb912f236ec188890512020c7414b815f02e632ac36a8e1d0676277c1748fbb0e9a3eca655c979153e0c4448289010d5a36f47938ae108663eec4ef81c503e2023c20184d707ba0f6c1988caa9f770934197818f0bd20b1c3178f849f73093c7634fb784a23edc7da82b89f6f097c17e831d120a240407e8105160a13f40a680a7016202cc0658025011e03cc0a04fb58c3a19027d9c43315c13e6e6dd83111f361e2433d8e1d0676277c190832314d218e47d8c25d031e0b1a6ddc23d048609144ef897902d607346dd436186c2157a7d7c35f08e516661888905120218543088f9b0f1219ec70e833b13be0c841918a6904ba3eb43278599063a0c227d6c53b1f5206741634fab82e614ea7cdc5fb0c2e3e6c32a4fa98c5e18cc29d4fa784963abc17e8f989f4b02640fa4e8784ba3a1a7cdc4e515fd3e5e0b581c09f170c6c1258179039a081a7c2c5d10ba614ea717c6471c5d0af61cc82bc9bd30ee46f44f83873e3e0a7b9c5691d493d661888f589b5b0e7c6d647778aa21dda6d8c5671b61349e1d58d269c4f0e647134f6d8c2e3db27a3c4eb1f353ca61258f969e2b13c47c54f038ac63a9277dc5411ec9153e2a78f849d87014c7b94eb3883e3d1a6e1c4fb1b853abe18d8f029d4701447514681806e3bea325c0571d5d1926098868081af04c406b45938c96164a2f7c6490bdd19f6098867c8cd704cc33540838266020a33fc1330cfd3a561958ec29a7b00dc74a46b580be1ad239dc4e51e291ba61d78eb2806b00d469e4285862e3ca202ec05d0e75036e14280da8097012c3744fa381ea05027b6c25d01ee3db273fc18f1cfd3b0e27c8ec29f4318bc31985b09f3f0c3c12283349a2b359408d8d149f3b13d42814f9b81ee185c2384f999f2e14ec32682611b9d3e5e0c985d31bc53e565ab84d89f271e2c330865d097e0ab43634f91894e141a7c7c5031f1b38b432f4f8b8942374a63ac32f18e9130e1e984e309853e2618182f702d6081a775c233046e02147754ec786360b7c0b58ec71e051a4617f82f5049e16ec105448189021a427c3c29501da39a22cac5530b290af62b385431d0600b43a287431bde392c77784a31ed10aee15e82e70575036e06d85f299a701446694de98a8637a47594d0b9bde1a6c6854e1980c638627c2c27702d13e0e02f8dac9f0306bc14c4ee99dd206227bac5511ee915b602f856c9eff00dc2a88e489efb15a42c44d3b8e6e392c69d87729ef7150c1ad476f87820fde1fb838c8cdb19b43b74f7986ea0f2a7bbc0ff0ccd3dd601b8e950dce19c47244f7387360df27b8c6af0db136261c683f704151a8601b85510d4236227b1c555007e0f1c7b14e39873238e2350c6a106b53dbe1e18dae9edb0b6c14c4f4b808e3d2a7b5c69b0e8a) (q (ReplayFast.packedGroup 6 0x8d27e4c6270cc53eb612e86150c223eb275ac64f1d693a3e22184e906be11b2722c10b1d1d385e73f81431e750d862eb8f8502e60d847224cbb8c9a3f22020c04100860a6a62fc4e91c2d316e62d8c5f016e02fc65d4dbb9b762b7a79ec4ed063a3cf20ecc2df03b139de18e80f3200d39ae7ed8948917f0cfc11642a9855204a2116c30f0675076680181d9045a2c22375c5fb01c23ce2116c1b7204e25da0ecd00304d6407412081d9153e08b470e8ac5202a39aa0ecd003203a09040e2874d1b86076412e8c7d063a3db4198832d062e071454588c3117e2b345768ae71c3a13b427c84a30872139436986d50dae1e2c38786ad0e1636f434a86610cbe3fd432a85c30b92187430f81410c060b24070873901fa117409486eb1d86121a63ec331201d0766801901d18fa370c12081d91ced2d265488a9709f2189c74a84a30872041438841d9865a370c12081c50e9a0c5c322831d036e2a2c46088c3118a22fc5668a591c3a13b416a86d30daa1b5c1118dbd0d2a170c80f8b49011e024404a8fb702822b9c07080f309ca195432b86030bfa167c0ec80a71e5e40c40c041d9811e13f40a680fd1e9e049c1ee80b7011a0c0c0ec5031887a03fc12c867c98fb400c63e901ca047375427688a898fb370c1208c7d1ced39ee30b8e7a9cef2a2c5768a591c3a0cfc74a4c7d98fa337e30b84eb206531f62888149028a0bfc17e832d1b8609040e2874d062e191418e8a8b1182230c46288bf159a2b9c52c8e1d09ca0b5436986d5044636f42df85c30b92195432b85fb0c0617f42cf829716921ce473b874502e6161c29d8d5519be18c40d181b1016e31f280ed003036e25e41968fcd20462522801c31d036e27743f087e5123a277c18b900304ba3f344d590311eda3e6c193833b05320a5c4e889c10daa03cc07684e509da36f432b859f0d3a009404e83dd080610142198d24a00727740db891d062e3f344d5903113be266c195833b0da61e2c4e584fb1f6a197a0eccb6919ae0c242f381d9080539ae36c868720392d26356831d200607c45a4815f1cd53fd618e808f026a3fd2811ce1d20461b4a34ec3310d39374612e8dd0a06306dc2fd8617206d400e35690030d193f367e69031135540de4d589dd123a277c4e88fcd061e40d60c184e51e1d36ee2108dba9f5703dc73d829b04c23eaa819c0f71b7d1b460ec830887e31b441f85031848609044a44223865a1acc111502f860e02320c1c327067506060c181811e351976194878b0d7e1974363500384a2400c0f8502d89fa0532815cdcd0675089619680af044940a627e810f0299409e6e18af2a0471e2c76c8964a0330a8c3634f99815e033a7c3c1cd0492081a76bc4fb1dad37fe03080650461334605b8c828bf30c6c0bb85128b6713f4086814c836f093c16f81b705fe0bf418d816b1bb204d414a4511889218b430885f8836f14440db8cd110da21c42d94cd1849606da2d9c1cd063605ac2d98206995b0e6464f4c9584ba0b1263ecc9518e60acc63e4765898e05020dbc2df049e144418d887110da06dc0b58cad04ba065414a80f30ec932b628889ab147a093c0b58cad038106de28881b7147a0974162886d10e237fa0dbc5111356093c0b581b7195b3e64288886d10e21d94030807b00ce018c0a68a7509fa2a2c54b80af06ee0414668476582d60c6c3b28dd906063e1a62fcc5f195a031466c4c5b98be316c05d8c889f4f0c0c1054f9982d63e2e18d90229f130c2426b808c9e430a041844f0d81be13541844dff8216041c18d8d5d1cd20094184809b09ae050c0464d5d863605dc07982948ecb027c3b24d5b80c60442658c19d04651d9618d813501363f6414a45b38b2a16cc7cc469f80ca39d234ec10b1e1916b61a9845c8a5712b40974511863614440e6824b0a5623e447e859502d6081c2d983331f3116562dc8f8a8a57144412581cd063609ac188816b20323764103809f0b7216cc16f8ffb1c8a05640c9822d064e14ac3c4867b06720b5441d8fa68a5705ac18d852b01ee3e22295c205040e028c2cf8f210cad144e04f82048a230c6c0ed826b0a5623e447e89dd048605ac12782df1ff60704032851105aa32c453345119a5235542a281650d3a1a7c34d87530eca1d142c385110a2615842b285630b5a182c6ff8d5d1ab2355c6ad862f0b29374e2518dd2a04b03fc072867ca01f18d408782c88a570c6c188816b049e409419382df1ff607040ac80650a561e2433d8fa506721f9416a899b196309740cb8eaf052a184407980ed1e3239a4103452b82b2093c8078f891bfe03cc076852b004a39a46585025849e05ac18d826b045a0b7c7fd81c100ca01fc811c09f007637641818294a01f0b6418d816b04ba0a5407b8eaf0bf6195432984e709ca167c56980a3201d3ede2758fb6a04318843128d318cca34c280fc5fb0c2e19542728ae6a03b2bd4057901b884a034280cc16b05b2063c0dc501786460b5419c42bb820a189c15d5015845a01e45625013862219527fcc4bf0cbd19767fc865c9963026c6ec445188a232c2808c07503813fd67fa81f09f4f3c643088fa6a01f05ac1278208a01b023c04c814109da2b7a805c61502e60a6a804c24f02d63dc62dd82089dcf3dc4773500782e20a52802c1710535400e0af82969db313ec76c50018d5e1e5a7ffc15d1fb1) (ReplayFast.packedGroup 6 0x2aa62178aa8a0c30c747eccde11fb20c2282fc6fb0a09417605e80c11949352610c82151a91416e10f8d6ca0b317ec815c3112056404a82bc4af122526c6217842d1361415627084df09ba2b52829c141004a131c06f50519906322c08f8cfca09f345c645811319f9413637d85069907354c641812119f1412e2578079085e0eea33cc67905c141262788484a08f244418b89ac9f83004c7e04cd78c1e335a160c2c10299411609a847499d3155c0be4cdd99d2411466e42c185820c22822c2a719a93f967f28a2c8a2705b4289504389d611ba160c2c120851c8e19187229f13002c7c4504381ba17de2fb8268a04713ec05790228dbb1b7474a4dcd86220b4439d8dcd0efd3f4e18f8fd29f4713ac18f809f1f45410627e8e9a83eb0c3413e41c7838e02440fa503f808e081281ec0e102be09e27fcc2631cfd3b860a88ee1030d19763c586471ff2197281dc3110cad40e60228e78a06f18b42248494a06b18b43188f18a067103476545f58afa17d2818c03d1c8d40a60758f38a04f0714189868c855716ec15550238b9a3eca32cc3150cb139fe16e8e7e83e71ab4346826f03e51b0e25c8656856f094c1918d7f0d860ada80fc5bf1fe9407616e82c6a02b05bc104472385a21c8a6ddc6131b75403e00d80150169403616982b8a017038413c500784ca0b1a801c25304f53fd6124818f065e378a7e4c327201d39be1958fc90c4e04147374f5384a60b447a942678c9a099c1844de58c0e13940758de49fd313e427d8aec9f9313e47e44fe585a2299a7d9c3d30842106275ac1051d693eb6191832714d11a2634482e0847306e411c81be9f3f16fc11d4f89801202d27c0c331205109b613681f09ea331d41818e7e9e3b11c4222c447088a09a2787c3231f3d08e601e8238851b063c1468f37028631d275ac32b0c4e39bc74a4ead84ca183c3714e6b88663fa272ac17b09a638ea6ddc3690abd1c8e6dd87229c2f057c1044dbb8d860cd26bfc3230671335e309853a99a30d441a5846c99733e0414e4c959972334466b4b49861e07d241dcce3198a02dc65244cd8532011c14b440d8026002405241d9899a05320a3c1d9049a051a1b0c0d3081a032a15dc1d3013a34b2142c4a9152d09860f18652828f0b7c0a341b781c205020bdc35f1bed051e0ec831d02f609741978eb5036e23e447e8fad028d06de0bd81b703b2098415d8147850a0974115832f063a0a6407980ed027204d41b08e7f0286051c63a83071ba90d860128fdf03a63e2215dc25d050a0c442fd82bb120a0c9c0c186d30daa1e2c6de8655096619842df8e168577097418e832f1d6a3eb2142c32f02b23d440a18c9484c305ec13081d88457042c78e41b784ba07640db8261048a1eec3db822a84c30974438886d045739fc73b869d0286041c7d9802483ef0a14545417ba00e07640db81f704a20c0c0bd897714ce2a74191824505aa2bcc7cf86d30db21afc343822b046205fc58482bb056a2c0c07e902c845706dc4bb81d9014e052c6dd825f060a05741f18f3d20463f7a0bdc1f704562d240db85bf1cd609840ae8d7f048a05ec482883b118a36dc19384fb1ca905ee12281d904c205747c2817b0bae3e6c8058135050234a41b08fe49aff06dc0ec85bf1cd621c45458f8502f63fdc1b08a8082f703cc0bd829a969308ac0fb825f060a0c0c0ae900703b206dc11b814b1d5a076411b81b7169209146bf8fdf1f36408a756c25f02ba1eec7ef8d7f81e640125a4c237129221c45458fdf1e7a0a167fb8a80845707640fb826102ba06dc30a822b0b7e3e147358871120a231418b8245064e13ec72a81828457185c0fb85fb03b20c0c12f830502ba401c0db8237029608ac7878285118a3fdc8114285848a0c440ec82370c2e17ec7ef8f3d1f362b8481a8ad28457097c0ae894910e22a2c7ef8f3d15023ab414241f7a00e0c740ec81b703ee23e447e897714ce2a74191830f048a0b545ef8f9f06121b5436b81c30d5a1a547fa8fb719722bf4806809901c203cc0768adf1fbe335c05d80b71aa204bc21984ad158507de803831d036e07dc14c8139026a400c2df8e6b04560d2c1a78871048a3e6c45483718bb60ffa115d00703ee0c7414c8139026a400c0ec85d3052e03b40798e7b0bae176c0b981b70b7e39ac14b815703b23ad429d85111976074c1158025037e019c03d837108022d241228f9b14a62b4c5668ad9154e0b5425183771afd2d2651e8b49153d39ae4a48e6b127225e44b28323062213ec807d0010cc1400e0db900306960d3c1a688710f7620ec12282d51f3635346a78d5511520e641ff84331119400e18e829702ae0a6407680f303b23f7c7a48235032200920fbce7b03b20c748038eb5036e185430881f70ba63f742ed900310e220ec46c8fc7048a0b5444684ad1aa5400e75a853b03aa21b441b824505aa2f7a0fbc6110c2a17ec73d81b70c723c3c18b81f710e2241446c8245206907de18b81d9200e3a1418e8eb50a76403c14a815f1fa239dc80181930386074c11a8583037e00940a1807f01be0f1426385e90282167c04781f6a01f3a14079900e9e1f2524735893912d60c8c18884e51e1e0ce2807c0ed1fbe3d2411a819f0049401e19981d89d0b056c0ac82329a53355c69481ef197107de3298e8503ed400e18e8cbb0466064c29d4fdb8326)))) (q (q (ReplayFast.packedGroup 6 0x142c3a28def0a9a15842b48e5f219115360d381b1036601043ef87370c9a26442a68cf71dda0a845bb8e15218715f47b7c4930c6d385672587370ade3bb41508cf709ae193426884cb09aa3dbc31b8577028638527b7c47906fe050c5b64b7783662ddc70cc14316d12dde02087371cce29160a18b768a9b26440d381b1036601043ef8a451ede38643278307060215dc2a685d49edf430c7b74e19834e2f2c0208e4b17b63aac5e74a45834e06cc5e3850b0e8a37bc01e8301060a29141638e5f1c322df40918bce9c33018c70c838100fd397e0d3834d007a193c32684cb09aa055c770853b1792156c0b98bd9006a397c5be4a45869a193c26b84d10996055c2be86a50bea3b845e783c50aae156c5e48bcd17aa3a645ec4991834e06c40d980410fbe142c3a28def0e6e193c26b84d10996055c0008991148a0d342be85f51dc2156c8668bcf17923a745ec50cd99ee050c5b78b6b1d3a2dd2522c1a7036206cc02087df0e6e43340a18a44a19b069c5e580591edf050c5b24991834e06c40d980410fbe1cdc4c88143148a2f2c02c8b64948b33dc02f8b6c9323050c4c881a7036206cc02087df0e6e00f45228cf716ee0a9c5b44a4596ca03045e683c51c8d26461828301034e06cc16381b100821f7c39b864f060e050c1188991148a33dc10b89b516e529163278b65043226d45eb4991830e26445b283c501822f324dac5790ba91f7e39b8301060a2f145ef85690dca2e5c28587451bde1f7c1638bf5054e399c3b9818700ae2f8c5b38be9136a2f841e18f6f149a2fc42e68a44936b000401e82cd1c1a3a745bf844d17e60a4c73e47df8e6e2f7c28587451bde1b945cb8e4b0c9e135c26884cb02ae2fa43ef8be3069a15f435285f51dc20f142ab855b17c22f945f78e9917e51f7e5ef86e5172e1ad43b98e6504220a8423c852f17e215b4370c14316cd01060d887430082142c5f640418e861b840d981a70a1630045e989b5184e01047538c3e8083069c0d881b30e86142c37089b5184e00f40ab8c4f219a1f7c2bb8ee1182e434402047df97a615d402f81890d521bb47328c4b0ada2dc40a18ba308fa30fa020c6e10c9e193429d8639008231322a6c1430461010661f8023060e0c0426583050bf6153401a84531d3a33445c5835900621f7c07d83e316b208c47578040a1a3069c0d987430a16305c5e986e1136a309c2ba805f219a062435486ed1cca11e4627803d0c9a0c04265830509aa147c2ad81730c6e313416280351716397e06c8e5ea19b313c0d38bd30c9e084410b8c4b219715dc2ea4ee18c9e19340ab834b0aba14ea74cc54708a60f941ac49b5834e2f4c0d981b10c9e0c1c26b84d10602132c26a8157069a432c60b8e99189e17d429e85570ab605bc61f846d189231342298e9d06b200c41f183e516b230d474983c504622dc410a89b49d33069c0d881b32196305c1a1834d17a63004327864d06020c140ab861d0ae60a9c16390cd0a7614f42ab855b189231342f58ee118963a64867c2110ba93a665e982a70ae6019c0c386a70e423a643154ee1842e164477050cd97a60a9c18383010af208cc625821713220e044cc8c3f08fe048c5d18e191715432e1a68bd31802193c18384d70c9a134418084cb060a055c2ae83c30bea14ec62782c70af20a9c1198c4b042e2642864c5670ad22f2a863cc291ec63082862cc411ec630ca861ce4b0e6e33dc5eb8779179543065e78be919ee2dba85fc5430a82307285ec057042a3ba285dc57b037542e61ca83e50a920df4000835a9dd315a47744e658aea39923aac3eb00621d5476d50b784ee340a799c32709f23ccc0c15001a0023c5a82fc4f520be3c5a85ac4ab157142ce26984c908d9425627a9094a16313a423650af84a63ad2856c4f506220c9c28287290e561cd43c58dbd0cf63c5c32a83390c3a17ec855c2cf0c8142a682686da9e3f1cec3038f1ea14f0cb47c74ffb85be3fea7dec6171f793fa627a8fe89db30cb476c4f6d863a3db22a7c0330a9d34de02f8d369d6f01a475b4eeb9d0a3baa852c4af095629c2851c32b131d428631a84949e0b13d47828502a13f0c9c1928323133d416e69782949a93352482d8d42a13b0c5c32a509b85ea0b2284cc55906e5317662d80bd0172030462e4c598192031c62c507f8b0214ea82ed07f1ac9075e0eb859c98c7417483f80c918c541fe82e8ce29937326c83f8ca8871f147c1c7509789a61324238505fa0be1e5284acf8d0a093c167828728a12709044a6509189ea3c5a847c243048a2482846c2fd05ea0a5a845c4f5064e38da844ce3305c1421e00d800d014942060ab9080a10b0c9c7174fb7863a3eda078c44701e1420e03c812ca0fb41f46cb839b1b4142060ad8206a0ff0e64650507d874e0ec46c6507b89be137453e507989c2137446f41838622060a020c0411cf1414e18e8feb1ffe414a5abcb5701862cca83bc1391baa3faa736c4e109ba2a4a15fce6d057d3616193902a9a8b347c6c282b31a893e3e27a8f8ea0eb18fc14e5073863a3ffc14c829702ae3faa838c4ed07f941be0d084948f3b090c122879ca0af09141219056a0db167c2f440f184be03c2835c619052d41a67ad85bc94db10b45364fc386363f0a797c23f1e5d36766ce8da5074e3292833c14301bd419618783110f79418e27084df1505) (q (ReplayFast.packedGroup 6 0xe6c027854307622e543748bd91bde1d142c58f7d21920e445ed4bd98736313c2a1802d07620d6c1f18ebb089a013c1cd8b950dd2193c0ab804701b2049407d817302d616f45ec8c29026a00a45a84bd98c9e135c26884cb069a17d462346e98762150c2b2858b0e8a1d0c6f787371d7a2f643748bce972b0ec42a1864d0ab62fec2b2858b0e8a1d0c6f787371d763af4226861b05262e525fdc55b0762150c32784d70c9a134426581570b120d3429d85f50ac2162c3a28def1d762fec22682930c352fee08f8b9096ef193c26b84d10996307c606834d0be901561cd805516ee34ec0278c4f01b22fec70a8d370a8204946224d37874e049469b80b700d22dba69dcc4f08d634ea70ac39b16ee313c26b84d10996135409281351f2937265e78db382422df269dc55d0c9a186c1498c4f824a047c5c44b95823e2df25bbc05500820e6c0278b2500823b8459983a31d4e2cf42bb8b390ada14360a18b1c80ab15741a58041037e0e6c32784d709a2132c0ab8055165a17d459986410082093c7a58123163d015602081bf0a1a01542f18c2880ab14341cd8041037e15741a5864f09ae134426581570bea178c5ea8055188201441dc875c8a1b0e6c5bb8ee109a215740ab834b0996193c26b85f50a7e15845ca850d17f704945e74b95824a311a5bbc39b0b130494612450d9d2e3af21cdc04f00822ca45e3839b17ee16245fc81bf1dc215e46038c011a763b84600856116ee0edc5fd876f0a191626600839b17ee3b842b0804116522f1c028804f074e06fc2c48bfb16ee1d0c39b8e4b03121dec1088b6900d23b040628b4a96ef3dcc2f18c028b130e9c2c48f730bca300a2c4c3a700a21d0c725837f08f2177c603856d1d6e2da21cdcbc700822ca40278b7717f215d41cd81bf18021624603856d16d232dc034839b0aea01446d945898a860104594839b0aea00b402885890e8a1d0c6f78e4b1ef634342108c4e96ef30045e38157009e01045948051172a302c2b9834d076206fc5bb8579180e32dc69dc7430e6e3a8c70c4b778a8615cc0208b29005a0d0c0a8864f0c9a055c29d85570ab6300c6048b770bd61d1439c8def0b22390c6038c4f8bbe2fea5cac34d0c9e135c32684d109961a94249857d0bea0e4c31b853d0542062c600404f8082013c5948b951731312e2b480511a761d0a5cac11b17f92dde2a183b10b1514365cf8c02805300a429f8f60809f013c286811916ed1a9e08c8ba48c97309460a8c430af23b82286c041166a2c945908e910e6e1d0c3538721054e15a402085870a1a18ac23f8b32809f0104027864b166a2c945908b3d0ad21b942be87371dc21d0c5958e3f1665192e5ca864b0afa312a325c34d0c9e19340ab8ee10a7614f42ad864b1a9615a40288ef10b162e6c5d48ba1189e1d126a5c1191745313e6f786e88c97192c60b83af187d192e1dc83b11829013e1828301058a01043258ee1030a013c6278d4b166a2c9459582a51b91352e08c8c4f8c9a2e8c5d58b9d1736432431b847906fe3a8471c464b8082192c5928b9582322e52325c0410c9615dc59e8c4b82322eaa325c041009e160c32582a516422dde0928ba08c97158477687370e86192c5bb4b9f8a7e161a5bbc5610082309c5bb8dc70c7230b25bbcb2d0e670ee4612464b8ac23bb439b87430082192c399811913332cd41d181868e67010428581191669192e5908ba3074e371c31c8ba8830f30fc1d38b32830b06145998c25073630520c2c18516560e946064185872e0ebc5964041834e06c40d98041072606140c3864b1d521cca3efcb77182a0eac6194733860a0c0416283070c9a134426a90c9092e1dcc31b8577046626443998be317962e746158c25054a085c4cc84a513351cce1d1839f179e43143ef873293232ff41d18bf88e67017c3998b970ade2e9a325c187030a01040d981a70c9643241c98773132234945fc8b9d022a2e14235864096ef0eb41d98c0e936b26d41cf83ab181926d66108399181d26461d1839f179e2ff462390c500be399c3efc53f1d2d1dce3b98399074630523b9cc25075a303210acf6318a506160208185034e2f4c3258c2703622fb40d98c0100820e4c01e830706020c141628ba3054a3bdc1188b71042a26744cf87731336138461f839d21591dce0d38bd3036630045d182a506020c1c0d8803d00820e4c18282c51dee08c45f68b71042a263a325c04100ce0e4c77f454d8c9e26d20c3c041030b0e4c8184041830e01040c28c268083061c0208737036630040d38bd303622fb42a68ba31c96017c2ba86b50ee639942b7864b04220a845bb84790a5e312a0c2c18700821cdc0d98c01034e2f4c0d88bed0a9a2e8c32687df16e2085402b864b030a399c2b082a11ede313a3efc1a7036206cc0c38bed00821cdc6008bd30a9a050c5d1454d8c9e016c6a582a50ade15840c290cf1895061e0208737036606c40d3864f06020c143ef850b0e8a37bc2a682c5132215a467b8e150c9a134426a8b9916c22e84030818717562e7c5ce849700be18dc2b78577174d2e7e32784d709a2132c0ab834d0afa17d477085570ab62e6c5d28ba91d322e7c1e2829e830f2e8426884d50c3a0a9c7538499030e2e7410b8e3d174d385602d8d4b1d2206242b78c071816084486549918a9a069c5ca81b3178e04745e7454d834e) (ReplayFast.packedGroup 6 0xa2c0b8816b1c720a3601687451bde3dec1f180c3017a2d2c73c8b688427013c1d3856700a6190c06a802d057a0a3458b811f04250a361458293057a00b41d3856700a6190c08f8b0f042738e471387450e8637bc72582131ef63da4271843908be0f4c27b8d3e8517156c326861b089a38e46f3821281ab049460a40698c9a15fc1618636809f0e9c2b38053000a06940d1804f1b8e1d0c7258f6906fa11e45fb864f023e04645c18b9b0e7e01bc06c811102860a340cb8b6b0baa104460d404f800a069402783a70ace014c0d1802d057a084c7bd8035089e3b8c3a18e4b1ed20df40348bdf1702030c063c135169501a600281a503462fa408c80c300d22c3c09a8b0c80d30f4c27b84e30bf6190c36586751f6a374a027c541074e1242002c005009e06bc5e28041164a2f3c0618b45026a36ca02ac3a316650016034804100aa03543a18737009e06bc5938005165a017c2b78b390d6a08440638577167a3a445908cf70a19031e32785d4800b01a4020805501aa1d0c39b85690c9e19340ab834d05162ccc00285790a9a3b8429d82111656156c0c48e0d08a62cea002c06900822ce4020804f035e01a459380d50e861cdc2b78001000a015467b8b1d0ad20b7c1458b3306321d146f781510c7a18fc59e8b3b0a8217ac74e87391656164402583c1166e080459780c716350c665938daf167215bc02d82f382862c82145c0690082013c0d7805505be2ccc1c9830705f60eb41d98b2b165e15741bd8d890095035602a850b00d2010406a8b2b00aa15a41c985870a7e2cdc1fb8289965e0ecc59940d5881e0152034c05500d21cdc3a180d5074e142c02a40d580d21cdc3a180550ad2013c144863f0b0e03541db850a851318fc85f835a8427150c1d88eba81070f8c2ab82010b7901a60288055009e06bc03483b907620e9c04140d58a7e15046298c3b0ede30b2041cbe90ade192a034c04f0c7e014402781af00aa10fc06a856f19ee334c108828900d2020c62a8b750a9a30b40a18c4b175101a6028804f035e015421f80d501861d0c2b78cf719a6084460d8b6b169e02141098e91173601a42a68eb11819084e60d864f2196307a041c051009e06bc02a843f01aa0a243a480c30e8a37bc3a390bf19a6084c67b85691dda0ca40a882cf0c860d0c0168f7b1d7600d42278e9d0dd2090c12080830e72096c2f585fd0c020a2c1eb866701fe19f4203428b87e20c641794083809e06bc02a843f01aa0a2401680c90e8a37bc74e8051217e3aec2278457006a3dec1a180c30ec2334c109856f19ee15a47768151059e145c1ea828b07e21684362860b04a6105c748812b0d26020c06b8666882f0154669804f035e10fc06a8213059e15a40288eed065200b4129824301920d0c06187450ade33dc0a882b901fe312c333867f0dfe105c54643f18d2e19ac7bb812a85170f541f88592851342fc7be40d58ad201440a88be1005a150c1458bf30b16150c01683430e8a37bc7bd8ebb006a11345bf8047051203ec06a8667012604d45a3428b8a861934145855b0c3611347778de71ef910fe02a804f035e193c26b84d10996055c1a5855d087e122423585f517ea3bec31f8bf288d712245f18ee317e61574326828b0c3611ac5bf812117d1122677087431c9612245f885790aee2f8c5fa874b17d112267518b670e86392c2ae834b0ad20144776864f09ae1344265815702862e5c748810517ea3da42fa8be2887f01442b7843f0912032461c448980aa142c02a8cf7087e3b842bb84890a5e3a443a18e4b0986015402781af1742050c860452f819230f2244cee10af20324610443f80a215bc02a8cf71dc215a421f8743018612242bc85770a5e2db46178e9102862e72297cee100aa15a467b80510ade10fc3a180c3091215dc7258041098614ba2b6c2df009514be67b8c4716ae2dbc74880851b822e82261c56908d21d2c249ca4517551226725855d16e62d6c1bd8085188630ac758846900d22e9a21fc0510ade3b842ae834b00aa013c32784d709a2132c0ab843f0aee17d46158c430e7a18ec62a443f9ee601442b78ee1091215e421f44899dc2160c3b78c50887f3b842ed8582873715e461343918c9e0c1c18085791b5e08c42ea405580aa2e8c0208b35023630fa02ac041009e06bc59a8bed028602f45b8404f809e01541cd82a3824a30fa02ac04f00822cd2027c39b009e010402a8391164a2cac15180570a190a8e02082a3165a15a4326840f0e861cdc7338eed167a0a84861440f8a860d6e2b485868547150c2b4804100be0e643ac8b3d0546371c31c8b3a8547150c1cc805f0eb22cf41a1856902a22c2c07e86430e8a1d0c3a48def0e6e392c0c48eed06fe343410882a1054611e427b852f167215b420785c5163a1ce40348ec11d6210fc58d80810062001c777835b09c6130c3658649006a17ba1c8c0550736013c07e864307220d142b38053074e124c0168543057a38e471387450e861d246f787371c963aec1ad837f09c610e41e984f70dd21b2c33a84891d7a2f3a374c13102662c440a8800689270e9c0298bc90eba307c28583a700a6159c3a187371c960624776837f04220a8423c852f183615b40a18b6a872301541cd804f02ae0e445e4805109261d741dc8c14892730343268c1f16ee124c2be86a50a7a18dc1c98e108723))) (q (q (ReplayFast.packedGroup 6 0xfdc235456f8bb63f1a2aec72f0d0e034a2adc327065620b2240c6470b7e1ca4395878b1be2198432d82eb064e2144434885907a612042094557865638ba2a6c34f0696176c2eb90708a73150c01b8da28a6b138432b8311062e1eb2298c2cf1be514be27985008a470c9419d45178006081a1ffc34f069613b405183fe8a1b047c67944e3862238d2262c30d05ae35fa261c2dd1e6d11ae1a6834b08d636541cc8491874e3262235c34d0696362c2048d9e88bf140437c872e88ab38cc19c4451883e141220cc5bf0831104627084df115d0df6213880e86b7109c42c42b3885a0df2011c02306b505f609786950dae0ce2011c8fd10e20c441a5835102fa093c20882b308d60b5c19a86d51b7a008c2758ff308d9008e13588fd08a2148c01180110a6a236430d80fb0c0e33fa159c87102fa11ac47e841106220d2c1a88455027a04d416b83390daa36f439d90130566236222ac8fd08aa167c22f85fb0c0e2364244c4eb19a111ae193890488bf05f447e841110e20c4422886590f061e2435e867b08be0b5c791445f91fa21c4188845785ae0ce222ac17d063e093c4388ddf04861f9220bc34f069616ec20b4411869e0d2c26d84e7115216ec208417d8f7605f443888fd049a1f947d281c5047a23f44388311069e0d2c36a86d90d5a1a1c6ee88a909da115404784050bca0ffa22ac1c5069e0d2c5a4859f07fa107406780af118905f643887bb048a09ac008852302fa23f41a5835105ae11547cd82e111521b542768dbd0e76236431f846c88ab1eec22885310a460d3c1a58cf9026a04e469485bd0bc20ffa228c0e106b603ac46c834b06a2410a227c3111bb510fe188901688770c9c7c7441789da10460518404880f10b428243d5875e12ac46f43af86a23d1a1a0c0fd0226053405380cc806b38b427f401f90e213b4428842d003e04f41d7401f90e213ac43084ab09d613b4428887110f2216427983d310c21e6426d85010e561bd43858dbd003e00d41f58e4e806b0e5c1a683410696365c1f6845b1b1a159c2d285a1087634c200fc4db10e20e5c43c885909e6140439586f50e5213b442883d30c8a13ac4308799069a0d041a586030c0e17f43ff801f1b2e0fb46c68567006a161200fc4db0996131429c8019003e113c22c86c920ee2e1a1d7c34b09d621841d78b4d16aa115409c8b3e875f13b4428885907a621c4279842d10f21914275886109b60d2c09c83d509561ca466184510d910a361468d60872f101c1a5834d075e0e5a207cebf08b90ebe83e83a507720ebc6c7439788220d341a5840f072e0e8c64e4411869a0d2c64d440f992e0eb4651440b869a0d448504409876232b2203c39307ef0064008807e87e312bc28343d79f4a22021eac505072313cc27a88d086fb109c44e437b864e0ce21adc14710310d6625588e4863310747e342c389562222159c5fb08e90a8e01c8fce851b35bc2418d1684270f9c35041a3806e3bba0c6c57f0c8105d62348b9882233a646f787451d4903560288ee8800b380400240839d3e3a72027c05908163432020c5d7041500d62d08db8805b397459783a7184100a60a885eb0566147475c818c800b177c1c84003800a000c1c98e010006013c0208b2d0e66309a001c08302ae0014018817302ea156c2ab80d50222000c0d281a30996135401a8bed17be2fcc5f7802908da00b201ac157000a00c40b9817502de156c2ab80d50222000c0d28213006a00140d2800302ae00c42ad811101aa05d40b982131a96300201ac28d006a1a9a146c28d0a1500d60148119175100a628587451bde00d4014811916f204d45a0421389961354236802d04263002016c02d042630245fe8e611d39084e73e8c4e81ab04440018005034a03545fb41118006013c00281a502ae0442041c003009e00140d280828223157401880838b122fe2018c64f0c9a0d3483f4003809e00140d281a30082193c3268157166a2cb41a685811dc214ec29e85570ab605bc0ba8b3716522cec28587451bde2cac1a18b331d32114c74e8b2f06b2000c01883e31636176c59c85630b7e164439c85eb167a020c0d0811d1641020e18383011cf208da027c0050082193c326804f166a159c1098b330a161d0c72584691642020c595834b0aba398c0888b38810701040278005166a159c59982cd163e011c0418b2f0426068c28587431c9611a4590806f02ae178459b8b33166a159c593850b0e86392c2348b21059a2c7c06c8b2f06ea0d4c1e585430bb62ce43bc8755163a2c6c042802511222254425888d0527138485641118ef21432041c0050082013c59a85430426159c6d887810e8a1d0c58d8def1c96020c59c828b217204442ab8b36851715ec327840b0baa08bc58e41118ace193c68690b900022cdc0888f7a810701040278b350a8636c43a18e4b0e8a37bc2b387811636084c32784091b5a42e40008b3701063dea088c2010221084e0208999009f013c00281a503330a8c600411187c616f2027c3a70a16084c002804f1dc215fc0cc81970326193c326855d0696398c1d381a30e86392c0888bf517e201743bc86e1172d04461d385670e86392c7b48479024a047c08c80bd17423f0408880b501b22d7a109c005009e3b842bf83a7034a302c28587431c961d2c5fe404f874e00140d281a3009e084c5ef8bf71812) (ReplayFast.packedGroup 6 0xbe628b8c3684df08f400182139c0206ea088c003060e0bec10283fb0901020e0418c35182e04440608307047a0bec001820503b62eec2a88037035a2f4c724869904260b0c61342139c960e543bd8d9b16e104460418c17186a0d2c08841e7860e0c046d782330b021dc20eececb16b104460418c1700062eec088864f0996135461f81dd0b7a0f8c7ba863f189a11b4229824514e1077661f80031776154401b8b130c86132c26a85530b6e3d6c6268e9d08a61b9c3408aa515722aec33881dd03ce3c9c0b4877d04de1b1c19582dd148d03060648b3481070444001864f0182083c60780370bae30e42b182130fbe14e41f185bd0aa630ec0418c328427000c1078c0f006e08f418382fb03b60814398869b0e8a3b944da83b105862cba060c11106320d442eb83ab01820d6401c81ad00fe2f5c0308d2716e5030606085630756150c001863f0ab638340d6875b175903062b183ab0a86193c10985391da20f8c3a287430d363dfc0ed85bd0aa60d6c76f82f901822dd217cc0370d3605a46f781a3029e0d0c17c8601158e2acc2e0866486b700dc26b84d1099613545ae80831f290d660018bbf04262d6a1a8c11106320eac06483510bae2ce21a8c003164600dc32785631dca14e43a283e30d363dfc0ed85bd0aa62cec0418b32869f08f41a6c00303750c660018bb3063207a45a7834f069a2f240018bb30a8a00e41a890bd1dee2daa1a8c0391a6626d21a7c0c9035a2caa18cc319069b03245954319860e08f417d8003063208145d985450072175c60d81ad17923e0c6998c0c86330c6459587df047a0c1c18085d7035a306c5e48233042e244a18cc00317660edc01587310bae1a6c60d87450ac63b42088c00302220c6431f855e8633305c3ef8011182e000c5d98c1903d6152c60784cb09ae0ff4183823d05f6081c327864d129e1ebc1f485e90a7642ec5a78e631d262f2485e8b6a8223132c26b83fd047a000c18c85490c7e157c1a6834f0222083c28b80371ed61cc2088c34f00060eac19e8bc102222eda1a7c01100060c1c11e82fb040e193c3268bbb186a07ac1f2894f0f620e542f4839b0a750d3600884cb09ae0ff40018307047a0bec103864f0c9a158429d834d177630d40f583e50f610d360ac85690fbe2f341f2888286970ea461f433d8a9200dc0f58766863330dc62483ab0c7e004462480030c9e19342af8c53063215842b4853b02b22f5218cc003177a00dc0418c4085f300dc6f7869b0346181c0b442c380ce3b2a159c55900610616213833c808b05042378471008a15641fa836e82970c0c17c82948047008c0a58cc507ca330a0a5c3e907d6364a011cda7198e0f9c6cc401f895625ba00cc245045900460118011003e122400c841d0851006600c814b0022007c244818520f20d6419384f50a0a1ca439a878b0cf63c5c19c861d21550616188830d103d052e00f8489003200441ac82c307aa41e41a6834b07921074856401f803e17ec00c80110c2e0f54161835920f213d480987870df60c6200fc5fb003200441a68351094e007c40f890b11e20c3416b84f5064e0ce4369878b1e2e1874738401f8032138418890130f0e1e2437d867b087e007c27784f50b0a102c423401f8032141420e8397003e3f1c44a401f864e0ce416b837c8033004425384ab10d221844408cdf091213d43ff88790bf60c5427086550f0e1bec1ad850480230ebc00f83af10f213841c8872b1b7a1ca43c58881069e0d2c1fb88691d2a20b40088dd510b23b643ec80190f5a14d4793859f10a241c421983971095006619882b3039a092c0a5823680230ebc43c84e107221cac6de86f50e52220426883d7069a0064008834f069606121fbc87909c20e443958dbd0dea1ca4440834d003200441a7834b09fa37541eb81858f5a14d4793859f10a241c4219807f030a212a1ebcdd50f160c7c20b88510b26092c1fb8481011e167c7598858875f0ffc48584e1062210441c887290e6a1c3c33d83d7087e0b8419d87f1108e0b3c16b8321104a0ebc12e818f11ca39fc63e8e2101fa23d430e8f1487230e4428144118566090c12287f10f8e3fd420b8847116610fc21690a887ff0c9c1ff8411048a08b427186db0df6141c20e842f1f8e2242208c7c109c61e7419384e106223e747c787350c3a19ec21f83390f4a0b3c16b818f065e38843d043ff864e104412183ff0e561cd46de867b0bca1fac27083112026195c19c85fb0b3e0b5c7dc87cc8bcb0acc7fa84f50e521e2c78b861d0e6a19ec3958dbd064e179442084e10622404c32b83390bf6167c16b8fb90fed17961a683511d2a10fc73888f08823179427187eb0bde1b6c37d83ff9f3a141c1ff84108bdf0acc6db8ff51081138e19384f509c2138a2f2c5e5082e10422f2c32709ea3c1471a85cd0622232a18cc3190a09115e18684568bbf18d4261459390b23b643ec43ff883a0ffa203c4f5080d0b0e1cb82c28b13138484e458589ea13c447a457787a615be19685cd015e3b5a2adc003176e2ecc2298bc08a9b19cc32b45178006083c0f58be489030c1c28b446b89ca10e40758f1e87ef375417d830700060812159c0230a9a10442a685bf07ee0acc27a90851c5e1414428855b0e5212047c08df1014e3ecc42c4429872e3f1c16142b38a9a0aca1fbc54d1166176c2b788950852)) (q (ReplayFast.packedGroup 6 0x2df2027c003009e2efc5de8b630a7e0be2027c5691da21d143a1869b0e6e013c5b48e410dca2d7c77e8b60809f15a476887431c961cdc2a2805705f23bb46038c39054e0a940278c57174e1a9461540c18bce1f7c01f8ef7060213442f387df007e03020e4c02d000606e20ccc0830746017a041cbfd04e6311202fcc2d04e62fe202ac00300aa2ec45e0827516f5015672d827304ee2e02029c003178609c45c84039805a00e40cc8b34807300b401c8c011c8e00ec5c58123187d00e60168ba31802047461f402d805a014c02a8b35010606d46138055166a2fb401c806100062eec765807f035a2d64005803f17a607a460b857500be35e47bf403997da2dc402a8b3509a20c0405c8b5900720306723814c8107014c0168055166a019c0418b71036a2fb405c81dc810706d40f380c080ab01542f38bec80ab30fc0618b59024204d45c540538106014c11e800300aa01d40dd40558106014c17d84cb00aa0d3c03382c3022301fc01d81408183019c6da405580a6020c11e802d0182044431f828900aa1dcc8648003007e07245da8bcb0b0e1d143a1869b0e6e33ac67b8b5116da0fe473c41c98ee600fc864823d0746161c3a187371dee43020c5c003176e07ac0c5411182221dca0c5d0c50ee503060298083219218fc31e828904de1d0c39b8e4b01822f6c6238c2f19ee11a424940c1869e13542688495000609bc3a287430d361cdc0608bb5179633ac67b8b511de62db2060ce4b0e6e08f402e80c1179e430475b8ba08183000c23d8eab1cca01345d68ecb19d62d12041c02d083a000c31e81ad1c02020c5918b3d165a053c2a28565068a015431f8e8316762ccc3a287430bd611ec72587690e7218ac314837f1c9a0cac02c85c107b23b5a02ac0551659020e700808300a605fc11e80c1005a10741678003060e0bec2f082dd05be081c0c58ac7149a29e45068311020a3d4a0c5c18b064e3a2419c86d30db61e2c37d8e951f2229220c5c9f3215e28ca060c02d0c7a107426884d5092a2b0455f8a7305262af2041c3b9074e3092029c02d0182020c5e28053035a2c9a029c63d00a62fd45f483b91eca1d0c725874b1c022f8a041c00302fe06ec2ed8053010615a40c5858b0e8a1a6c5f881c90bc22fba0e4c16705f22d1c7798b66831715a45f483a3075a2f8c5f080671ec62fbc5cf87450d36059c7658b468183179c01640838006179c5d7402d818200b4029c63f051100b6179802d00a603040c58319059e000c32180831efa1d143a1869b0e6e334c194863d17862c6401581690e62094c81386c10572046c6234083818200b402982f30632020c3a28f7c8107020c10e80c1005a0bcc18c856902a21a6c0e487388107020c016805301820bcc0c58319056215a41678893111e162c424874306220cdc39b86d319a61e2c76c8886843b020c016828b00a60304179818b06320ab41588569059e190c2f586210b162b1c3a1863f0e6e2c5c62a8a7919a6087418881cb9ca60cda0e4c083005a0a2c02980c105e6062c18c82ad056208bc16780030c86072c56381bb14f20c4419b86d30daa36f40e4824f12ad07260e485a30d861b1a0e5c5690006190c2c587430e6e334c2e181cb18722efc58a802b02d21cc405f83130d1d0c661a88bcc83170bcc0608053010600b4145800306322efc5eb854500a2062a18cc2f30182014c001834d00a20d2c18c863d17850d36060856300a600b40418003175a2f1476887450d360d345a281670bc62f521a6c02d069a0bca1a8c0c5168a0d3609a8dc88697158c00180511dda1cdc3a18efb063218fc5e043198a8a062a179c22f0182014c041802d0516000c5928b391646151417c8b1d00062c8c2b48ed10e861cdc31e8b3d1d220bca117c0c100a6020c016828b045e06d40018bc5175e2fc45b3854505f3087c02b8ee8845f06d40308003178a2f945d785691da201fc3a2803f007237bc5f08c7b168d03060418bed018230d405f8b71187e050c08d8ba280a7020c029822f17d9014e041805305f22f92145c5dd17da2f9414582f987662fa2145c5dd17da000c5d78545178a15a431f863d0b162fcc5fa87450e861a6c39b854f1d222dfc5cb8efd06990a2600185450a822f02137cf7d0b1615945ed422f80a630d461f83b5018306d459a4053836a0a241db83b9186500b6041802d0bba08bc5f28b67035a02fc593402d810606a45f68be517e200b45f18003175e15140d68dad00a62c9a016cbf117da158c5f2802d02b200c40d68b2701822f842aa85e88183000c5d78545006e368c1f28bef0aa62fcc6f48be8805b030470081b5005a30d459a83a1184d03067008bed17ca0e7c5f1408381821344180808300c601840a6408381063b54060c23d0106000c13782f9063203041078bbb177a2c8c5da83b70a7e36c42f487430376392c027822f16c5030611e8003018200b42a281bb0a161d143a1869b1c961cc4000802b165e2cb46d68d0d05162ce2060c0c118690c6617c823d0222193c2aa83fb0b7a175c18c8c35166a03145ac431980220c6411e80030c9a00b43d7895712a216c40dd856103263b4448987450b9a1a6c6758b5a8633000c1a542f980060be41fd83190697083c59180c516850c660f48b5301922c6a17cc23d05f2032418c422f8c9e15ec11785d48633000c59181eb166d) (ReplayFast.packedGroup 6 0xea627086db0df6061446643a7895608521cdc4e120550e5e213852e872b0c9471a439188663efa1c5ced9067e1dfa1bfc2d105c10df619183250fa10d760bd81351c750bce31382f286b70b5c1acc2531bc90d4616e8640869f0c9c1a6c3190e750d2e03c852a867b125424b861d01fa3c2218cc789060319ec22b42f989c238da179c25320190b0e62d8c5d18b231840618cae823f0b0c63b8d1d023e33c2161c2c318d6046468142c3822a044c64842bf81a23d0428242bd846e3a140b340c780060c1c24082050bae031a15cc4f7084a0ddc20d42b3885e141a158c2431f310a961e984210d0e1be433b80cd07de105403a83531ef10a2e11f877e85133d040684287894e140a13bc4f1042909d6216850684e3112c084849884df006c00a801084b7356c0068e46845f0c44785833a844f0c941218e3683ff0c9c22b41fb83f607fc184421d80da0e2a10ac4dd0a0507a621c84f1090d079e02e8483050d0046008907283bb00447e141d580223ffa0e4c01120a5068e0088fd883330044830418d80223faa0c5c01119ad061e0088e4482eb004481a416980223eaa0b3c0111fbd059600881d481b300447f140c780223baa041c0111f4101be0088f1880d300447c2405f80223ea202cc0111e9d015600885b080a700446fd404f802239a201cc0111cc500de008853a804b004401240339c0a149c1f0403180ce1dd2017c5651a7100b627084f50a9900162728f1e8003013c7008011005e00c4002804f02b200e401680030c9e135c32684d1099613540008d2b0ace00cc01b80530afe14ec2f8853d00aa3a0c02487431c9611a41bf8b9300b2068406c8fdf16c5014e0018bb10c8234bc0918b7a806f013c017800109aa135c00184d1099634ac019802d0062001417d8305006e187424a8a0720b6190201bc011009e00bc00084d509ae000c26884cb1a5600cc01c8567068a00b4018800502b205fc327864d05f60c145e1857f0a7617c429e8555052e3a0c1ae8bbd1002282c5068a070e8613ec24b863501fa06844f28f870656249c15f85a304b61992019c00308f211ec23e8bc300d22e4a000c011005a00e40278031000a0564001864f0c9a0bec268830509aa151401b85591a5e14ec14a85610afe162c24a87450d3600045068a0702d2065c01989e50c4e2e42000c01100721514016804f000a19343278159006200dc2ac853b0ac2162c3a3871b0e86392c3a2869b00060c1417d8d2f052a186c22684d509a215fc24a85fb005e014c02f8eab08f600045608abf06ba12c4398819309c242744db877d0f163b6202fcbf904e22e12029c053181500de008802d009e00c40ac864f0c9a00dc2aa818d0a7500de01680390a8a013c0178005006e300c6148c530ace3a0c13987450e861a6c725864102d211a40008ba506fe11e40344037805a00e42a2804f005e00c4002803700be01542b38e8300921d143a1869b1c96059c23480c704e604945d4806f167500de001830505f600b414b80050c82187401b8927049e120201bc005141a07ac50489f309ea0c9c45f8f16805f00c4002804f007200b400184d709a2132c26a8bb717fa15140c38c251d061d1434d8e41171234bc62280831d1a0594015802f16663e540d583fb17d207ac6204031800a013c01c802d006230547008003176e00dc2a2864d184a1ddc741826b01061d146f7869b03463dfc226861b0aa631040f58e4317d2179c6194031800a013c01c802d030e062c2a2803117ee30342b38e830e8a1d0c34d8e4b1c8211a40928b8317362cac01d806f80de01fa018c03117f2159c2a282bd1d060b3459487450e862e040cc8e4b02e900c62a28e290062072415e8c2d03ba00dc2a2864d1bde1a6c0d18f7f02d21134135861b0aa630a40f58e4317c6179c61041c98a8a193426884d5165a2cec3bb8e8304d61d146f7869b034634f47bf844d0c36154c31c8b37092a2cf42d5847b157d00c67148545006230b40e481dd8e8a3d9431c8c2e8393089c5c28199023a2e72018c065044e38a42a2864d0eee3a0c13587451bde068c2268ecf171e18e430d81ab0aa600c20ccc0d90076342a0c5c00309ae134426584d5176634ac2b38003057a0b34591878d16f5061e700804e80632e345bf8b910aca0cf2002c04f007208740168039009e00142fd80030a8200c45db80831c0230942b38f6b184a0e7c0c38003176e05940c581e8806300142fd80030a820ee41d183b31c022ed40cc8b2d18423d8c61485db1856158c5cf87450d3605940f581ab17c500160ac800517fa264460483ad006215645fb400583ba07240ac81e707460ecc1d68005045e08541378031218e1dca137c5590aa6306210acc3b042a3072002c3ad07660e8c0ac826f006209d42ac8c3b000a315213ac7df000a306a137c0110c9e19343b98c2d18561564731422f83ce0e8c00185631c021dcc6168bb51a5e2e145cf8e131c81079e62281e7043b38043b941e983562fa20f3c01100062edc2a281590c9e19342ac8d2f0a762e242b08f6b1c8107760ac83b9074e0ec46228c25056630520e4c15916662cec1d183ad165a0acc595404f805a000c02781bc818319ec80b404f809e01847678ef30996381a027c02d0072072406085dd0bce178c001804f178e2eb45ea8b6517ae2f3478187450d3602ec7208b45026a))))) (q (q (q (ReplayFast.packedGroup 6 0x14be281834306920d14394872b0e1e1c2c243811308b9127661183c316610e3e033838f0939145e26e84f90c8e0d241a38e8088bf117c1f744d19212240c27884e506920d14268851704ee208c30e87290e1e121c07e8105108a0cc4296c2db1be514ae1a28347084e02bc28086fd0829149621388568a2f0d241a290491bda09da277c3db006d13461a183490e76181c72c417d80f205f21b3c3671e99122e062817c8903097463e44698bf6195c2cf859888cb0d141a38421082911861a483450c4e122a1fdc4fd1e010fe623084b508c90fde09a903f01f50f6609c814c8753097416c8e770d3a00920e5c3270c8e071418781ca8087073417b8263040e106c0218024872313ac029847486fb2aa456f42f9839212dc2b742b1865e3cd210cc433079d0016255873b000a1e1c25d86fb074d07be1248c7483930cb421385cd1c5d063626f840683170c3c8454187828e28220bac12318cd003e007848082d3003c2344167801e07220aec00f0319056e007818a82b3003c0c34157801e05d209fc00f02d104e600781668107003c041406f801e01ba034c00f00d1017e007805e80b3003c02c4055801e0152029c00f00a500de0078036804b003c01240c787a60862010c59f1ff9007608b81231a21005e08b812118e1003e00b813902ae056c18f82051ece0b7405190810b3e003c010839102b204fc190815d018e00720acc01702720c7c0ad81571ece0b7416f82cf040a04d409e83d910d904fe16f8159027e22ac4838875103610b426f830d211504fe0ac8017045e04fa0aec37d07ed02962138e36802f093400b401d863e378200bc24f002e1f5400b87a910fa370c42a4017802e1f843db88c11b86240200bc5e70bc608f400b8157003a02d4052815d0fce1ef446380af084e32bc67381ef041d057611e80a520ca179c2f184e105621f743d983251e560be4276840309ae0ea421788851cd622dc1a6880b05be05721d4d08b11990ac62709065047a109c84583a8814b4194007801d011e02941fc833b0db21a1c1fd83f909c240ac2fd833b0db61bec36c86870562132c271908b085e12ac2538885116e3a3c45d43fb8fce0fec4634493885a422a1d4c23d07510be683288990fb6124c2798427064a0be21d4c7ed12020ea470e44cb89c20612249c5330a5a149429b88f90fc23f7479588a482bb003c0ad801702ba055c00e831d03460a5c1909058891305bc7c3448189d6014c6df4469816602c401281871ff111561268453837e00f40dc44298e8a104220cc0a70831106e1258dde881334140898c92856f0c3415b41e9894207a20fdc00303f50eae1d58408882f0b4c85744118ac62e7a138c4fd04e109be006826e81b30bfc06c42fb85f61202205c5b5180907ce18981f2830305440c043ff86521972111c64704450ade16882b687cf0c3439142ab861a3d4a10cc4f71fcd036618380d8842f0734155420388aa140a0acc3e7047a056418f908082b30ffc1f381590b3e16ec10182430fb5080e11e83f904861f9c18884e70cae3d9c3c482cf0d5d05661ff83e70faa102c1018875014621340ac8de110fa085c2e68854842f175c2f08c39085a21b20acc14906421f54273815910fa21b42168e2f042e08642f08cd488170f9c0ad8157047a0c7c10243ff87ce05640ad823d063e420419985d7046507d6168825303e90ff62798e3687f7109c7cc42b1920223343f6842705610fe619383250fd90fde41483290fa908be270822e87eb18142ff851c877b01e41de43eb85b23ec21f3c23d02710f9616883d7862223fc32a43d5869a0b9c6f243af89c2404a1c8c63f1ecd04e67b381390c7e21d409fc2df0ff60b744148253059e04fc6f2885c827f0b7c3fd82dd1052094c43682cf0a5a056400b815709d621f427a832b215e219427e8443067a3d7c23641399ece18fc09c8f6705be0b74167813f102a20dc47c83d904a613ac6f288d4827f3d9c16f8391099613ac09f8de107ce23841908821069a241a1c8c3911ece0b7c744813905ba0b3c1d7832707ce0f9419c8dbf0da61b543c58dbd21220f5431383d6875f0ebc42143919ece0b3c16f82dd027204f41ec800f003a02941f288211086241c12983231eb237942cf839111c10f967b382df1d120b74167832706721b4c3c583e707ca3a543d1883d094e091427143e79ece0b7c74482cf064e0ce436d86fb09ea0f9c1d388da87cf13d41938f67059e0ce4369878b0cc216fc36d86fb09c23d64282859f083a17a21f2cf67059e04e46df88ed1eb2167c1c843d9902a20dc47c89011f5a094c75a834d11d236fc46a41399ece0b7c16e82cf001e008407d813502721e8c41b824505c21b546de83d907ab1e8c41e8f2707aa20c21ecc5fb0b1220f209ccf6705be003c01080fb01c20b3c0ac8157027217ec31d8e89075e06ec03a8d7f0da61b5436b878b1b7a1a5474a812701fa410447687b50b1223a209ccf6705be0b3c74483af1afe1b4c36a86d70f1636f434a8e9502723d9c16f8135001e00841ea80fa82733d9c16f8139001e008407d80e1059e05640ab83d709fa06ec2218159001e005c0ab807500fe049c07e8f011eba11b21ebc8ed11423c9c3da43d582b2003c00b8157037601fc219835f216638ea1c8c159001e005c0ab81bb00fe0e441af90b2875f1f0c48089071e1e) (q (ReplayFast.packedGroup 6 0xb9427580f710de0b5c47d83150c8a36fc2218f570bf620e412983d7087e0c8c299434785ca240c172821511d612a444588c3028e205c07b88fb09d60c9c22b86d50dea0d0c0bd835f1caa111c6fa83c9070a103a1a1c2e506860d1c453849d084213441f743cb89f23f221aec04509b103de09a82e510de0b9407b8345864e240a07bc2e501ee205c16b80e111f60d74453845f0fc60d1447584431eae20e41218fa50daa1aec0fa85fb1d1e222c03c88c3015e109433c434585ca0d7445380f7102e0b5c10a8343068a12a4445835f1fda42cc1ed83dd02b6014c1e583851afa348431d847f1b210f2e029807100c60f2a22fc2e512060b9410a80f501de04e419982bb06ce23ac254888b01ee205c230883902b205342678fec86cf13f402c814c86bb0b9447d84e701ee205c1ae84eb0b561ee422b86d51b7a404c2fd86bb063e167c20d87e307c60b5c18a80e104860d9c475844309fa3d5c41c825304f2057c1068307860e07440e78d0e86cf0b9448184611e6620e430e835086bb0b9447d84e701ee205c18cc31920750b9610a82e506ba0d9a207c09d014200921c7cc9919c202f46af4367895623721aec2e512120b9410a844d068e21dc19384af094e223c4778cdf06ba207422b86d30db61e2c6f886fb21220634464861d115a15bc29590410fd2029c15d834989d6043402c805306cd0b9610a82e5094e12ac47188f310fe110c7ab88450a6a10fa178c3430692181c39d8e5708c50b961788215094e219c172829285e3085425784ab09ea13843228349068e0e3c28287290e561cd43648dbd0cf60bac17186550bf6103c275844308e203dc22f8e8f026e038427a84e10a0a1ca43c583470692191436482eb0cbe1874171872b1b7a19542fd86570b3e0bc435d82930c820b3c3fe8857109e09e40e48f2702be1f5c7c387aa88bf200c22b8848881f0a4c42f438f881e0d762138443083a221c216889b0a5a0d7c1ae860f0c263cfc2774215871e117c29c84650429121e2758dbe88cb191c27084f506860d241a283471d02140c39786f108ca412c4248c1118460f042928c3088cb13841a484f50a061cd433d83470c8e3a04171802d05d63e3c782851b0a2a138c21f862b0ed61db43a8875709c2140c39a867b0e561bd43948df10686145428785191f4a121c2e785af08ca02e43924215871e085447742e5884e22f210ac45f0a7213d443b8215115a137c29782e5103a0b3c16a8481107d085619384f50c8e085446e854101c203dc40e845705ae1b4c36b878b0d2a4244095861d01fa41022a0c4ed06860d147f8888f1192108c283872f0de2412a10ac349068e13741d382151d021cd407082e30cf63f4c19d82450f7d103e21388b8842b0d0c1a484dd081e085229cc45f071e23ac29c8147102e0b5c437453b832e00da29cc86f064e14e407084fd11f60c4419c86d30daa1b5c3c5870b0d2a14ec46b812b01fa3a6c30e865f09f6230a29dc3430692139422e45398a72235c4378147102e0f5447d453990de110c2758647064e36fc66f88fb0bf63d5c40b831110720ce41eb82530a671b5425c849d0d1a1aec6de8fd304f6194c0f187b88a5b226c45c8e8f110d117e1a183471212240c270845f116210b443f85071f961cac39a87c50dea19ec18f83ed07de3e942cf808f08361fba22fc38f11e624242968cdf1046110c481887f1eae2114168845f09e6233a296c8e30a5a181c411887f1e7a14cc29bc44b021203b42c74533920614cc29ac6db0df6132c46745339f4a10fc3f7884502723e02296c8e3120613841a1834908b61c343c18903075e21fa295c345068e145e279841489a3023c04c8141063e1ee224ec4e109ce229a243c4e10c8a0d241a382451d020bac71a42e586920d1c28185170e520b9417186c888bf13841888516871f0e3c24e8487020a03f4278845f09a2217c42788770c8a13841a18349068a0d1c2818e810e5e1bc4825884906be3042268c0fd020a117c29584e111ba041441f8f6d103a242419384570db61bec26885068a5713c42958343068a140c39786f1209614b47b688331f7a20ba296c52f06860d241a3880710060d7c2968c111d0114b61a18c128a5713c441a83310a5e20442788349068a140c394870f20921874296445f89e20d241a284df0a061ca438790490c3a117c42f88350a5e0cc4296881088bf137c28187291be2117c0478fb70a6a14bc3fa833109be14bc0478fb70a061ca46f88345068e10b404c879f101a11942958413014e14cc3e5453589be0d141a3882b066210b404c87ab10ae11942958413014e1f5c299c5bf1bf914be18682d70a2f0d241a3820305d60bb474044c385920b2c13181950049117e1a1834709be10b422f4487893a0d141a484f1090e19d4396850309c2130c43b44d1884e2322261c49d09e20d141a484870cea1cb428184e1071e237424e84f1068a0d2424386750e5a140c27087910e2a19ec48483271d2a115c41f8f6d1039127648184f906920d140a3886f102e0c9c230845710721b4c3c5870f1e2e121c30e80fd11860c9c22b86d30f163b6426187e288c313e41958627020a118416982531bd50e3e268838f11f6051c437834f102d0e3e26883430a2e3044268851709ba13e42268479068a1274611838f0a5e2cc224ec4d10a2e137427c8345093a) (ReplayFast.packedGroup 6 0x15460c28a1e86b30b4c1ac454f80da00922a6c9f512fe14644fb4009802a002407d454b998a359405c8ce281cb0394003454983be1d0a2a2c13104aa072a2a1c4ab1c6909b6356830d064a071413690268a83027c012416382c2058c296417b888e05ea29cc2bb02b108ae0e9822b002103b616c816b04ba37440a5869d1aba073c07680248a6b151c23145338e3a0bba297c5c90b86118e2318ec88a5b001c177452589c214143898f268a3b05ac0de43618b9e1d5c1b044d189f63f2225dc64d1c491276315872103c9118e3a9836087eb01e480d40f781ee0fd2014c0f70051060607b818087ab03dc810439181ee19ba1b0c0f70d990bbe07b871e844f03dc39c41f381ee14720f2c0f70d9d077e07b8664800f03dc0034199839e05620c1c18303322a5c5818147144e0b5c18883d515f22bb40ef8971048a3f2c1708ad90da61b543c58b051fd20c9c7e4865f0b7e17042e381e5083a109455e81f30b3e0ba20f9cdbd066639440c585fb03863ebc07780f50b32178c15e41e58b7e3f2c56c8147144e0b5c188864511ce07cc25c82270b3e169c0f28079157a10cc17441e581ee091417086d90d0e1b4c33c8361015202b404a81e50d8e17b412a8f1a844f03dc0a38a2705ae091417086d51b7a1ab47e58ad907aa2be418888e71ca2071c0c585ff0c0a1c7c113807500f22af410cc35f0431089e07b82ef05ae091417086d90d0e1b5435d867906c202b404a81e1000e038c13c41f381ee051c51382d7048a0b8436a8dbd1f962b641ea8af9062219144738319213a167c2d385fb0bfe1b3c38f87210c56094c0f98079157a10cc2cc41f381ee091417086d90d0e1b4c33c8361015202b404a81e5000e04c436341df95da051c51382d707aa2be41998311063e092c0e682171f462b6458284e708420f4c7f4832706323f2422b859f0b7e1b546ef82bd0dea36f4047809b002a111c1f7901306a617ec1c8419983062c0c54b89d715da0c441928147144e0b5c12183350da61e2c76c8b04831736f4322903b1ca212e40f94183833213840ef818b083a109c216842f044e2b2c557821712c6091457884f5064e060c6c2822f0db617ec2cf86fb08c5085e1258216844f10bc2168427083a1384113824513922b2c55783251f4a40ac11786db0bf6167c37d849d08c70e9c2cc8ae4844f10bc2168427083a13844b189c915962abc7d285bb01463f4c36a86db1cd61004070870b0df62b941a984ab074e12ec22e418b89c2089c1228fcb0316118c2688add0e561cd46de867b075e10fc17085fb14ca0b5c2978a2a88c7091418884e10a59089e18884e1044e0ccc231823d0a4a258c27984cb0e521cd43c5867b087e24dc4ba8327210a0ce432f85bf059e187479a45258666138418f825f039a134439587351b7a19ec81d843f0a4a167c193841b05f6299404f830918ea098c09c44d1830a1342292c4e1087e115c51589eb203e4212231c31109c2422c231825f15e214945154463a11625d2113c31109c2089c296823d048627244ed84cb064e1cac39a8dbd0cf60ebc81d84570bf6167c231452da116276c578832507f9089e48d822712c5149626582d72111089e279822683bf077c0cc443d81ee17ac30186cf0e3e1c84003862b087a40920efca890a4a077c4a384cb0e5e1a1c3958dbd0dea1ca46f8878b063e084421384f310c61384125821714fe0f4c12f89fb062a1cec32b86550b3e16842d28ddf011e1c9429683a9153514b607b85ff07ea1c7c35c8e0f048e034c03c8eba8753171c32d85710825097e12581cd063e0ccc2ca8cbb0bf201a411b82bd01da373c12f84d520cd077e54d84e1062e132c3958dbd0cae169c2d1859f0caa1ca43c58ff714fe109c0ef83a913f617fc07b84f310c609342968a3b0656155c32f85bf0b8e17a439c84330e8a29cc01784af1ad10ea6270831709961cac6de86550bf63fdc53f8427049a0ea2297cf3d063a097416d8f11045609bc0ae81eb82720aea0efc0f709c20c5c265872b1b7a19542fd86570b4e168c2cf872d0d2a1aec3948ff714fe109c4318645047a07ac0ef83a913f617fc2968a3b0656155c16982530b7e171c36382790bd21c7c098813301ce10cc0038a73020612bc841452d85ba063c22a8169057605647a843a989c20b7c79e826f02720aec1d48011147614547e8452b8bf63ee2292c9a915120be454d451b81463dc225bc08f06a60fba0ccca9903322c1a234c2450315066628d89d908d20ccc19384b712e6092c0e6821715b6137c0c690850e6a16fc33d8de3046e115c03580b1145205742fc819903aa13548338138896f2bbc19384f5048a08b40c586d30db21b6c25b84db09ba137c6f886870df62bec56d8507095e2afc219835f1bea0f241e78375070a01d420a80d3014e023c15d80530b19146e17c8aee8a33408c3818ed88a2b16fc2ab450f8df612ac28344d18a0a127627a8af088d3109c57742f9884e0be2232c4690ca9118e763898688c301bc021445f864e0c3c76c823f0a110d1e20f85cd21090d162fd864082f703bc0bd43438c2e3a3a178c6310c5a00da172c1d302b103de17288fb01ee235c178881705ca051a178c4e501d60bc210ac2d707a903de172886f068a0b9410a8147102e117c47584a9111613ac07b886f068e230c47d84570daa1bd4219834288bf))) (q (ReplayFast.packedGroup 6 0x2f466645239a1232940898d2283df07340f7408d804a1504046451d89c2137c4e143ed87a6137c39283ed011e167c20d41c9934e072454a4513884e10bc53741c983922a1a26ac9a114f2072453744c98b3e0c6c6674345847a0d141cd4071888612540388e9a893b0c8c192899489270cfc7d2449189e60f4c20f841483cf15c40f344818486148a205c4431ead047e318811e87fb011466e8a4087b30f645808aeb06220ff21ecc2930b150eae6e5839b21690d3616f864085fb0b6c240429d898e1b7a13fc3dd00a501b61ed8404808b2a3c05789ae8013002403685370136027c012804500c201ac16f851c808b0c7c004804500da04d427e814d05fa05ac14e863f05290836144850681b713cc57b406d801201b418f816b01b50776023820c81e718e431e829880db13f402280090a2209fc0a480f300da126c24b863109aa18f41a6830302f207721a6c31f069903ce004853701e609fc0a4831f009e0d367f7828180063c8213fc009008a13f40a682ff063e05ac7f7420d89ea3e342bd41779b2a0eac2488d8a808f0c9c0a54045863e00240188537028a050c02281410992011c0bb80da82970cb485140db9fde0c0c83a814a808f043402c804f0119011629b810d0062043c18f80f302ba013c04684d704fe0c2414080db041a055c320403181361272004c031008a011c7e981fb042e00247c083d9213e1b6c1a686fb09e6132c1d38b00808b011402343f7885e109c55a43d9a13e115c2b3898c870f10bc2168aaa860b109c2168ad084eb0ccc1ec408985aa0b5c4f84047806202240fd8047060a0e1c09e809b013e09d431a8f811d9a09c42a7427589fa09d4199824b029a0bec05381390b1e112c138859b0e82125c30e85e91bc60f441ba841d02fe0fdc25585070e5237c428b8493143d0fde51282b714c50e1e18f841b04ea3e047ab80090ec90c16087814304ea09241fb404789fa178c2f081570bae09c418284990936131c224806f070e150418f814101f6011c01d856500120b0a182c10f028a050c6fc827483f7280454a8aa1000b03ac002408989d6110c27e831f03f6102c82083fb0c7211c409a841b0112053417f830488173e8c18f8109021a0164027809b060b093c10541fb88863d5c7d184fd063e178c2f081571d3609c4086814502860164027809b1fde0b0c0fd81b30be61902160c55d0a0d00c618280311fa60b042058217001300248078584881713f40a680a30d210c1616080311fa6042407d8e1f008e028c2dd851b0bce1002160c031008b13f427684430582028c7d18fd301de0114180d04107f615f408f42c18b36102a08fc44302b60bc41b490b0808b04340a18059009e34b2018c03109be13841808fa309ea011407e810f021204340a28143009e2b3c50a8a8314aa0be418682d70556270c7e4817f1f3d011601884df09c20c0427a8a1515060c3416b832706721b4c3c5865f0c3a4102018c3011f4613ac22184fd063e01140878109021a05140a18059009e026c04684d705820c2413485f30a5212542368e0500620f041618641035e3fba05ac42f084e10b4551404589fa01140a6833306420c0422184f50932187432f87950f161bec0c681850afe1582022c30109fa01141fd808989d6110c18f806d016a022426c864d00060004739838100dd01167d184eb088613f418f80b3016204e402980df060a13642c78527001e0fec24c846f008a17ec30e863b00620f04289855b023d144e848878f0f2a36f437d9013031a06145674301a0aa0c021fbc10d0212013c1fb449d813e01621f2c42f14d90c060ed8479060207341f2814304920fde084831f00b203ec04d8141099202321f2c47903b60c0419984fd029a1654006809f0496073418f83f71bbe08140a081fb098e126431a85f6849307341248512860315ec39a867b0e5636f4394878b09ea0f942b7832721220c042ac86610ad60a841888657075e3e942a385910bd61f2424e459582920c7c0e6813904ce112c05384fd02d216522bdc4f5030a15ea2cac249039a13d4794806f091201a401b85e90b3a10741e885050e52126424b878b1be218741ba90910cbe10541958a368b1f13f4058858f0271164e00485859dea03ea1f2c5530a9a0be42c28a86858b098c162430186020f922c7c44b1a1d163604f816d0411144e18f85128b172ba417c89d28a83026c2a045858e762a322c0c375093d0d365758a1f069a2bda2bfc6d30e52115c0c68a0e8af706341d38ac88aa741544d6897f134e154c4d14555950629f439d89f484eb427c82a8575062209d425589d515ae1554575457595ee29ac4f0818505aa090c8444275a13e0c4413a89cf133e13cc16a820284eb0c441218fa51c6a1b6c27986fb04ea2b42249ca5d15d60d6457b43e5a0aa0f944c28a23092628421f2c32709ea12ac1d3843b1e0a1cac39a856b1b7a19ec2b3898b07ca26022b3c2431f4a36dc4f7452f8622422a1f2c3110caa195c21f86030bfa16843e7849c86030c3419384f520aa159c180889f14a226fc56a82d107ca0c647e486050bfe14ba2b7d0550ace0c044df82f91591159e186832709ea0b5c255820286030c9c20383010e6915960e68fd68ac329ec0e489a28ab7109c2168a7a8ab328744c5834714291556121842d07f9124e18882430925154e39d8713080d) (q (ReplayFast.packedGroup 6 0x15a05bc325016d02f6187823f211502de11f822c8117002400f4087865a173433184130c3a3c4a028c30f051500fe01a8ed880471384297400b8016008c2ad8427085a00244ac8245093a08b436d86fb0da61e2c1828acf2122138430e857b02864102015ca7b0132250a011c0090056007e01f801f05f2008a00fca8d003e2692015c00900a200240154023804626b2035d093135d015e6db893c8047269448880231345007e53d8f2b1285002e005841d0012007c028c087007e418c27a856100a2090429289ac80a3250c17c8910803f002400584350bc2176c2f3841d005600fc0a5801f20c6425430e84fd0077110c038849507820e04035401f8726107482a801f1c5e336c6b48d6b1e061d0c39b8e4b0ef2358403983c51a92350c6698c8a8057427c01d85d519be1b6c00f904c804713cc292400b8012002c01184270ab60c14216849d09ea26f44ac8a4f159e090c18782d5045e00860108fc88047002c27e800900460e4c015805100f6015c2218f47016e121c09a808a816f18e42c78238811713ac2218487001e11b404583df07860d941788494810f090c122892101030a4c48f40578726015c6d28ce30a161d0c39b8cf71a8e01cc0d6869f0ae2190202bc1c904860914255891880a3002466c8d671aca007c2218f470b0a00ec28587430e6e01446a0859b0acd01462b48057031202bc10d8a8d14f61d344a1402b80120f3c1e68073037e15b40dd40238016002427e8023033a40cc015854b20ae4292015d0550b6a152a011c00100120b0c09e813b026a00ac1b6838f004602f463183ad214a090c12289128047008c67d402b88860d72011cc8902423592005c00909fa08f400584270ab60c14216849d0baa225c4de8959149e2b3c36986d50dae1b6c0e2830f05aa13846c2822f0f161aec34a86fb044617ec2a38591212215ec2b584870c3a18842218f4701c203bc07a80711d360bbc507802501fa0aac12985450102049c02882790056001a005c00b0bba178c004823d0046023c843840d0546009405a808700ea06ac06982c10b621a1c05b86d9028a0722043c2a307260f341e780730702021c221813509d6056c2384087803e0dcc6a38ce31b523694652853d043e0352011c23d09fa021c0d881ab036a01f403d85b1004602de27e844300d60f0c1b283fb206e00dc05a834880d713ac236846f02b602d40294023a0aa008c03586410c3a077401f909f0baa0f6428786da8047008c2888537004a02d405b855f006d008e82a803b0392008c0fd40b78a22185401b40b587be075a043c3cd079e20ec1ba807307060d4c00f8fb709d6012c0de82cf0c7e36fc070803b088618f40078499011603f41e880868077427c01d4087807e418c2b084070e521cac3968df10dea1a540438126811740bc233408787de02dc04c8517128500fe55089af129a3cac542403b8baa1b4c36d878b0df600ec27084df0a3a2b8c76c8ace80770e1c0c2803395ee25a47e58ad0803f41542b781c88017002405a800b081a3b2c11e84fd003e0534190803b07f600ca01dc4fd00e638143188e9b047a41541b685531a8e364c6918da5194a36ac1d88e1a803f04f4000801f026e00ce82a836d02ee13544aa909f1c6e422c2798ab4803f123c26c80870065002e2ee85e3047a13f4005801f07f6053424b83e520aa0bd417f84c709a61124225859d028216f40d881ab0076166407d80370c2a423200fc00b0bc6002411e84fd021a022c0d881ab036a3bf403f803f003e0676275858a803f13f40ce84950c82131c2fd814106160c7400f419da0aa083c30e863903ba0a6c1d5857f03f615d40ce8fcb1261022e27e808b026f000422184eb0b36125426c863d0c7242cc1c681bc811741542de400b801213f404581b51a6a3aa4033807f001600ec0198137029a0bd414e8140826f01cc00085e3047a123c26c84db09d604dc1f887350cf6051485283fd0047008c2b04145a13e175209bc23d09aa427c4aa834521162b1a045c073000213f42e784431f6e13ac0458e9b057e18e476281bc811713f422184eb09b2042408681451c0a00cc294851f0016022c134836f061204dc23745d5845a0cec188896712f60be448f45538aa642922e7d055047a16f641d85b5a14a15be84f855389560f620e4d07b0956072211cc63f0471126e5388a77000a27ca1f2c63d09350df67448202857f18f424c401fa0aa0df400f8075007e0eac27a908b07ca0afa1d5c57f03f6008c25783aa87cb42942a9814b1e0a087c6a3401f86fa41542b7801e86fb10b421783e513620df45018aa51b9a290a2b7c83b214a0e1e744908a803f0e1c2bf81fb1076007c2558fcb1601066e0e6819a80cb05ac7cb8f8b03720194008809b0add16c61c085988b3701cc83745998c62160a230ccdb017e322a139c4f31df109967159082833b09cc85b419b83360c24132819d08c1037e18180df009d02f66b38ca7017a33922cac5071e8203321dec4af0779162e221858b0b0a01fa2c7c0730929162e01f803b08dd161603180671e0106860d084968aff2b5c50b800515c5003600d800d201e0d9a2becca5198a030c6b2457187920f34035c03f213101860358061037d05d68288c83024a05d22b7c16b1fc237622b3c0731cea126a2aece010929153e67e8d53022a345a293c12119f6) (ReplayFast.packedGroup 6 0x3fec326853a80573d14253842d15421c9c4a6831f09be140439686950e5636f450081b1062a2a5432b865509d6167c2fd802b039a092c17d804314820414169812b0666038478e83088057137c2538f45085a14043958dbd062a195c2d081b1152a1954393894d063e26bc27584df094e10b4280872f0e5237c4395887b151e01140eb80c70922172c53c837901ee0a940478093012e05041c880e108820954080867c803f002c0c1802b031a1ca43c58e950e5636f406a801f02770b74126818f08aa05a463a82e51ea1007e216801e8057002c7a2802a818309240b481ee8057002c0c184a7031a1ca43c58e95018204ec12f802a82770304046c31f05b609746ae817906623e4c02f8e870216041c0278dd109ae050c04640c18016060c0c687290f163a543958dbd0dea10b418f84a709be030451f89e303620c5451c802d0caa13ac2cf85fb005607341258333083628dc17d83ed06120d4c22290448057263c0158a3681830c7c19880c1039a092c02184bb0b7201bc0348cb08183002c26f8183031a1ca43c5872b1b7a37c421681db094e03044bf87d3135a0c544d2802d0caa0f4c1d485a10b4a17fc07b81df0d721d0c1238587049e35a2060c54d0016060c25384df00560634853861d0e5636f454683150caa17ec1a8404384960734198831f08360bec04d819b061208c4059804280b7189c388403f8416082418181cf02da056416440338016060a015c4df083e00fa005c02b001200cc10782730016415402d40b9817238d202dc05b0182257c5688ad7048a13cc2a140c181820b5449a8a4f00bb109c234400b805600cc139800b00b70c9c1918a56801700ac019827319be016c004820f06721b6c37d800b15c6132c568400b806600ac66f805b0012083c19c86db0df61b6434386d51b7a1aec369878b0016191c27a90910cc218742df805d0bf60ebc52a895d142a2b3c12981f5048a109c0c2827b0a0e12e4090868d03c2034a05cc20305aa02e2060c3390db61bec2bd405b85ae016a05cc2451269022e27084688067156c015800b018228d4542832b09ea418c5418009128214142ab90950e5616fc30e8dbd213a17ec02e85550a6e00cc05880b30272057416f900480bb13f419984eb1b7e09c403880f5001e04e432081d31e61016e16a89e68077109c567403385be093413b402b885a00ac004800b018200ec02d830f0065016e01d800b001200ac060897b062200ce02d8032807700ac26f84690056002c060818d0e6a19ec39686950e5e1a1c3948df109be417c30e90850b7e13d4323800909fa00ec17183111d1224ec4b38cdf05aa36dc1e9896d047a1b2425584370276030c05c812d092203f42c0403b80120dec16a8293127500ae2ad800b04e600ac04584fd09be13d428285250e561cbc3968a3f01321bd434386950aae0cac2df90950c3a093401d813b13fe0b4c02e413b8a6e0b7c13b80a7027203340b8901080bb2a4c25584fd0666137c4ff80eb02560d2c07e849b029a029c152822c80772a34759859f0bd200ec21a402b8012252c499894d0012137c27a85050e521cac397872d1be21afc6de86870de21a542ab832b0b7e425430e823b128a00144928537063a00ac167824d1fa209dc058813902ba05c414d81c10bf601f4328843520d900ae28884ab0c3a1e9c199802b00ea01e449f824d05be3d547ea81c117fa19041418164805712ac31086250c3a1c2c27e833309be11e4096812f01fa03fc08182af068203a40a6802b01260e4405385c1087a04ec3778491027a017211dc4fd0666110c7a38943092a4104038892507a60dd407e82d3062a094c20a82b50caa029c0bf85fb0476074c0074277866608dc7a483031cee0d9a045caa10132022a139c0c1001509a627984f5151d030608785de80b713cc02d823901821cd212cc24d0ba63f6a11cca6b0a4a24f20cfc19f046908b65468005150d00d627a80350cb5088e21e82590721022e26f808a843f12bc563421b93c23c9c49041a183421252107c30f062225720fdc42f07790236027808c81db0c7c07641dd89be0d1a02dc4df08a100a602d802883af107c13941c9851e0a020dac4a104ed06c6251846a82b70cac0ad41ad8012060a0d5c32f07d50676195833c805315cc014415b820a0bca0a5c3330579015e2708056828b12ac26e814a80430b5c010831880af0c44101400b82b6051402b8427137a2b3c2708fa50db61bec568857b08863d5c0054177864a0c9c4e2415b885a015a0a5c2d7061a080a0a2c55b00ad04f607e845b07f210dc089849f06ea0eea09dc35706aa14b206aca3f1e4e24ca045c5251e4e16ac25e8c7e80af022c02b80d5138a270c28e832709ea141439a867b08ae10fc4c082fd1325035619280d515a22b3c01184f509c208f411f850512b21cac39a8dbd0cf640ec80984570b3e17ec7638a0e81ab13cc00480d50a0a13844ae845f15c5035639487350f1619ec76c80b712bd015e045800900ae035448b89cf139a13d429240d589be13cc22887350cf603541888525087e2484487832720be115c19c8331021e1874298890c81ab278409b832708ae0bf44c5405789be015c05e80d50a0a13d401940bd95ee02f44b34137923e2674187901681ab1cd433d8fa480af0c9426f84f3068e114439a867b08ae02dc498824305fa)))) (q (q (ReplayFast.packedGroup 6 0xc4427081e7133e13d40f48097094e1cac71a802d1b7a09142cf83af0a56243a0f4c183035a243c12284e30956337c4cb41e780160f8c27082431f4a0e6c11786d30daa1b6c3c586ad0df602ec0c28a5c82a307840a884e105aa10fc1eb86d30db617ec3c586fb03ce424430e834c83cf06144e7415183c20c8c270800b05aa10fc1f18f5907ae1b4c36a86db0f161ab437d8097035a02ec0a8818512d1054e25782b282a3138421f86db0df6025c0c18cdf038a08fc16a83d70bf60c8c36a83110c8a061457584ab074e141c25f868d04a2054416f8d5282a30c7465c82df01c204d42458cbe8177151c18884e109ea19848488505074e17242e185eb0c1a1d7c3b181df0ea6054c0a8814f1d923cbc11f80bb03e1078627081e112fa3e9436d86fb030a27a20f0c2d506460c442708f591afe0f5c36986db0f161bec2708097035a07840c2898283c30c8c0f089311db224a20f0c54709c2168c2a884f508be198484883a70b9217ac306875f1012077a0eec25306261b540ee86bb2005077632286d30daa1b1c6de826083b717042e3822683af1004711836909dd062e0c586d48397329c6ce83a3193d0126024836e802f413c00b8ced0236319a0e4c28514e906ae07e817f0555066e7a5846e83331004201836b07ba00920c6c2d5064e1b720bcc2d1200505de20c823082ab054c0aa86c6827b04f41c4416d847e0b4412981ca829b099c0a5413d843a15e470082348173138481d403b848a4222019c4a709ea0cac313805b096a3e3a005c01f001600cc2708ae28017002c00f803309c22b6c2539055096a12cc541803b142a3db452a805b9d2a041402d403b8016007c56d84a703fe1b6c37d803b0a0d00ce00f800b027a00cc56e8ae3012e0c4439587351b7a19ec1d790170bf6295c19880b9063a0b6c12e808d1e22133414b895f039202dc11589c48173007c5718311202e295c50b82d708ae0b840bb80c1048a257a019c13d003e002c019831d0306129c04b843b0e561cd4313870b1b7a19ec05c8a551eda2b5409d806512ba02dc4e140b98876187419384f5003e0c4427183af2076080c11e85fb0b3e0b3c0a68ec70171053618e833104ba3a1c0468f11099a0a5c0ac81c903a63e94122891480670c9c00f8033094e025c21d8f050e561cd430f86230c4e36f433d81ff142a20144f383af2076151c2c881df02761d3c4c080b70b5d04f600f813d150904a62538439012e1cac385845d0e5a1a54394870f0f16429c76c861d0c4637cc17780fd0dda07a47618128827b007c0058183012e1ca43c58e95146a04ec04b87290f16268c76c8a7a82570b5c186833481db28dc1bb8a3281ab173473740c78c0e40a2046c31b06620b6c12e8f11099a0a5c7c981790392017c04640bd816e24ea04bc4f1050d024e19284568057038407a80ef025603f413a401f8016007c015842d03063e4427887350cf6024c04b80bd05aa08e205ec2e1048a24f421f897a8113022404082e11afe091449e40978276024c00f800b030610b47c887350cf61cac6de802b04363e9405b897a8127007c00581830056024c04b825f085a3e4439a867b0e5636f437a86bb0e5213c404480bd13e210fc51840bd863e137c18684c508ae29ac17382eb05da08541d7865714ba298c2fd859f07a60fb42758f870d920d4c0af8437201611d204bc183085a3e4439a867b09be025c16a899f1f4a29aa04bd09f094e13c4170820304860c444f0409381820c7c00f800b030610b47c887350cf61cac38584df0056024c7b680971f4a0194580409780ca2752049c01f0016060c2168f910e6a19ec015809305ae26347d28a308127007c015800b030610b47c887350cf60b84121898d13c23e4439a867b08ae0bb417582e7061a0b8411e831f0e5636f437a86bb0e5213c426f8215075e195c4ea85fb0b3e273c1e986c9086e024c07081351c2e09e2049c4eb028212dc23a4081861e0c34498406584ba0b640b582950dd63aba015c01f09be002c015842d0306417c234862700ca020449d842d05250206005801f0056019426f842d08d2024c26f905f0c3a06ac0404093831a1cd433d84df085a07747d280bc80cb063426f842d0306417c3138093012e1cac6de825f133a0b7c12783af0bf6019204bc18d0e6a19ec26f842d0306417c31381dd1f4a296a049c4df085a097482f861d05b605e412e8d5d063a0cc47438f931c42041c085804f097614ea046c1991d0d00ae00f818d0e6a19ec0ff84df085a42142df800b0306417c313861d094e11a419384f500563a241be8923070e1204167823d05622432015c01f031a1cd433d81ff09be10b484285bf0016060c82f862700560c444f7808d1fea262a046c18d0e6a19ec0ff84df04221562015c01f031a1cd433d81ff0e5636f437a87291be2137c21690850b7e002c0c1905f0c4e188c30f861d094e0c9c27a82031c6a1204167823d063e00ac3f989ef12fa00b432a81cd066637f4124859f0b4216944f4814b1e52029c17d848903be0fb4351826702ca031c24887430cda32dc06e81e719e900ae18f8ff5131600b4198859f007e163404d81590985007e26f800b0306129c7a2801f085a140439686950e5636f45508727129a00ac049808d1481024e08282df049e3e5c03280750bf604a432880e10991010e7c9817901da) (q (ReplayFast.packedGroup 6 0x21ec54780451be236f434386f1084e019c32a865714f217fc3028079017a0ddc15c904b019a3b6c2e281b883ab002406d8315000a138454a80a515d5036e06d800b00122a8457b809309e6068e36d86fb00ce068a0a2c6fb03cd036e00480db15422c04192814483731d3c2e581de814b13cc1928243014905ae6de816a83470fdc282850709c2087a0cfc009135a00144d3417b863e15046ef40ab89c213c4186800b05ae129c04b8fd30146015c395873501c20b9c35d8dbd0cf609e432b82e102be167c11e820880ef01dc055820c81e3129c13280f080cf10cc10c835f02f60f24033840f1c7609fc72a40bd80f212bc05e40f189e210bc07841998496378a0c0c2f72135031e51f80c7147105e6260841282e70b5c192805681f30b5c07c41718c0a14ca0b3c4e9033101ae847806a82cb0c340bc40c789ca031a0b0c0091311057618f8fd3028213ac6648204810f13ec0434133847e09b2094c23f0a8903e627a8327040503ce17b814081a7193c1ed848c816f00447448394816704cc0b08180813b3a5419f84c480c70aa40974039884e016a008c26b0012093416f826b0012004430b80f900c609ac004801106660c7473d8039060632ea031c09d02710046008800a802b0e846d0401184d6002419982df049a02dc000831d09da3cf4008807f002a02cc0cf81911fa237fc03181b9060609d40b98d2501a60a64267813506e1004679e82df06663eec0e081bf0326064400880d38c220a4409440b784d6002412682df027610cc0b2807500f601f418e80d3030600442fd86150c2201a42f4859f00aa09640c980a70162050c0ea815d02ce023c25380f309e2068c2ca80b702e235120d1c4e10ce6393a0b8c0b700660b54550401184de07ac0084165849a0b7c19981bf1f7607a40e08191000605c418e81a305760754008861102c904fe631846120b904a66e281648073096418e8129046208dc2e880390c3204fa0cfc5d3033d04a6181812901b107a60c981be834702cc0588333038206fc1148171034506861b58df681a70ccc29b8f3d02720aec1b340b98a1a31e200fc3e3003d01ce03981a0810b0214012405b89c21374574404d89c213744e94043884e2692004c04d00b625fc4d7800b135a13840048183094e00cc04b898f0e560cc412e82db0e1636f405c831b008502e616d825d066226b42708911208e162401685fb0b3e0c742768f6d1e22034c05c89a68013002448889a505fa011c4d684e1084e061484a872b0c3a36f42c485fb069906de1fa81ed0b2906d61e88c5e82d710cc23241518372114c6744149885e109c502404d80b601344fb82f9140104de047841d03ad04a60b9906a81e3129427f404d80b6013205ec427015e0a241cb409d828603c2026c00b017a04a466f8e6d05fa002419684f50c8e0be45468853146e2a1c4a184ab074e07141208317214e3c14394872b005a189431085c30d6636f42cf85a7213a07cc11385fb0e8a013404e80a704420a9c15685870d8e0b7c5ff404d8a6e3cf40a482ff0bf61ab418b8241038a11e402681f102be0b7c846404d811e02540488d2d004a0134111409d9e7a337c276831d06ce02741ee8403080a34b4219830305be349414b412983060be4546803305f2129c00584ed1e7a0c742708097214e1cac30e870b026e214c51b8a8706620b6c7438159025202740db8f3882530cb425384e11e0a170c853861f0bf6180c78880e1025104de7b68a36817b002c550864509c202f40c181ad05fa337c4a6806b14822a540e28317065212ac1348a8f008a140c213820d0e5201e435982df14f208842198d811862406205ecaa1017a138404b872f0d0e1cac6de870b094e13b418e894d00d60c5c32b859f151e011409b83f5011e29e47db814108662a540708401087216b209bc427015e3d0a069c4d70da102ee03c842f01a5023630b808c8173038409a843903d102de2138a5a80cb18bc756405b8172016c03280bb13150196005833105b6097417e818300ca278405b87290f16424430e8df30d3a041c4e684271eda274c26e8469123e103c80440b782a606d44dd8fbd13a501960a8872b0e6a1c2c33d8481016e0c2c03280bd12f5019617c813712ce13740324151836a3e4421381379eda2ba202dc0b900b6262c005899d02a21cd433d81371b6e08f40b5851a82a3002c0a989bb02a227820f3c4271f21054627a8033074e060c1a189d280b7002c02d80bb94620be450e405b848602ec02d87350cf636dc05b893b017b05ac127851a80b7129c2788097036a054c25a80bd00b62b1c7de8b00817b292c7de8a608177090c0c181ad01761cd433d8db7017902ee0a980bb05f213cc56383a706862c0205dcaf709ea0e9c5748343156502e605d815100160f8c18884e101721f244c6832703ce025c253872b09c600b47c78f051b7a0914311861f0b2214d41d741e789c206b44868469084e260a05cc00b07c6138416d825d05fa060c04b84a70e561c2c6de80b9075e167c2fd8547011a079c193869d1eda0c7479e84ed04de00444ea8f11081e0f7421c80e103d316b420241e789e20c442708e35211e09147c78f050f36188c30f859108c502ee0a8832500160f8c27082431f4a0e6c11786d30daa1b6c3c586ad0df6025c05d818305fa15420f0c0fd2105054684f815103c2) (ReplayFast.packedGroup 6 0x278c19585571f1e171c02282ef13e601e402d8063015a02a407480e4805700a401980090002004409d89e28053002c0048217000200444988a1f09e6109c5008081048a28c42708e37064604ec4f84005895627e2000c00b001200a40028047000213d40ff86d30daa1b6c3c58dbd0df63c5c30e802b09c2404c04b85fb03064104221810d00a63b72015c02b005200040ff86db0df6002c0028153084e019c559402b8052000427a81ff0da61e2c78b861d0db61bec004800b008e00147c88183088613f474d807100b2014c0d040018012002c0238005042e00a401a84e10072060c22184fd00ce00047ab8c5f00560f6c36a811f1b7a01c404990128073138400480970e6a19ec09d802a806b002c0048005042e00a416b897b15ee091427981a305c10016004800b042e00a418682d70422001427a832703fe3f2436986d50db61e2c6de86fb1e2e0e9c2b5803509c23d6480984cb0b22151c2ff88b506c100d60058009006a060c0148217000a13d40ff86d30f163c5c30e82d7061a1b6c37d827102a60e9c7e485bf008e2ae41268fd1004a01f41b14035805200240058217000a07fc36d86fb012e00e47c8400585ae00ec002896f006a2baa01dcaf709e62c044bd803b074d013627e83491d35011e05882ba806b091484484ca8057004404440298056002c2768009008e138418a8035094e12bc0c1804d088601dc265872b1b7a19542fd90b108e20dac07784fd005209d2026c315000a13840058009214a10cc54384cb084e1cac6de86570b3e093409d85e90a2a28e201ac0090016085c02383150056138427a84ed0a061cac6de86550bf6013403380010a2600d40c184431b7e13f485880f501de04d462f858b02720fcc41d40358056011c004800b042e013418a802d09c213d4281872b1b7a195403385130bfe181439786f1082e01ac2d1813b146603b44138035146d01ae09d893280b701e421381b6809b0c5427084f50a061cac6de86550c0a1cb434a872f0d0e00b4002800b0012216c4a285a306662a1c213804d030613f40218a3906560b4c2ab8f8f0b8e03dc0228a7100f2420c09780ff0206039c1a08091072101161c98044809b002427084f50a061cac38584170276031a023c00b008e019c0008a77095e013454c8443151a108c283872d0d2a13f47ab8c5f147e0f6c16981e106010136004802b082e04ec51f40478012002c10b802b09ea010c4398a3f1cda2a4c4a5832b05a6094c25580eb074e0c4c7828f8f0e561cb435d8695151a09f41a584270b82182453b804587aa10cc6d2401f865e13b40c7801f203a028407a80f280572a8418a800509c2002c2768009152a010c52082d3008a060c54784cb0e561cb46de86950caa17ec27e80671b7e29e4257802a808b010c52082d31542001454a84e100160414078806714f1010e09d8008805304e415d8058803f0b740b485391e6d002602d802909ea00240ff86db0df60e9c005801f02a6010c03389bb099626ca021c01f009a06144e3402980b613d4022800b09da007c00489a9033e26b427e844309c20c540d680431222141403387290e561cb47ab858b13421e2c6de8695008e263c03984af00f2197c32a865705a6320409686050b4600a202dc045003e00244d789cf05ae278427081ad030a01ac8444045803e002427884a7008a016c16b832703fe015c36d81451399016e253804500b60254004800b003e1f4c02189a51222411c4d6850709c200b4395872f0b4e168c6de86f100ce19544d085ff06ee00d60fd80a5006a188c2a4802e814b076c2144095808a129c005801f001216ec7e980a301c2016c7358095061a0b5c19380ab02fa26ea04ac00b0b76028c253804500b639ac7e980e1063e002420b84ed003e010c4d2898f1342141c198807906ee1cbc39686f10d2a412c0978353059e1014127803f07b6146c0b7805e80b7007c004819f009a0c3407c40458016007c00489af139e0c3416b84271f221cac39a86bb0cf6115c17082e7047a01ac28d903d1fa5007e02282f900160cb427a800900b6007c25384af030613f403b81ff04861b4c3c5865f0c3a01c403380011566317c1cd83dd012717ec007407780ce29ba00fc05b008a0be419684f50012007c0c181ad09fa01dc0ff824302e602dc369896709721e2c0b6865f14b618740878e9a80ef007c0d68183001613b417c89430482019c53785130b1601e464585e71949007e17c800b09ea007c0ff81730db61bec03381531565007e17c801f00160cb427a8853151a138418a802d0a063c1485387290e5e024c2e485c30c3e019c34382410b4e29bc28981f3017601dc04a80910722095422080e30202035a02dc04505f2002c19684f50012029425384ab095e06b454388b512c22ab418682d703fe090c219805b15d23f2409486d30632113c2df85c90b861e2c2cf85470bf617fc32f85e903ca089c30e87210e8a19040d481af0c563d940b68bb901662f42052c04505f213d4004805b0a061ca439a878b0cf63b640ff822c81270c5419687290e561e2c6de86610cbe195432b85c90b86187c3028462808b002406d831509c2002c0ea8045035a01ac05e8093014a1b6c37d806702a62ad205ec4e100162a3c26580bd0e5605ac53c404583aa002406d831509c2002c27884a7012e05cc394872b0e5e))) (q (q (ReplayFast.packedGroup 6 0x187403884951c020664040801f1f9617ec0488047001d04260c38095064e115c369878b0276024c76c8088820703f400b40ff89263b62067c16b036e02540c3834f000d015e12c805681770c4418b80f0816305946eb84c4815b051412281528153002c05780a08053036c05780c6804f07541228100800f06fc0fb816f06460b5400c8129061a094c10d817901d202ac0c5802904220ccc05880a7015a02a481680fd021a042405d80f9048a3c3c1f386d30daa189412686bf056a05fc0c482310d52070c0e9868d06ce04c401380068177092c0e68dfd0a820c7c0bd82310aca17640d382c2816305bc16a801902520c3407480ab09f60ccc0c781030c3a02c407c824b1bc608cc07f40b1803204a418690170db21a1c16a810301d209141fa80bb049a033c0d5827101fe02c409c804d00fa0d8c1e78cc90375033e20e8433019e02640f8402981d202ac0b781f3048600a210dc417015508660ac82c5004907fe20b81d483970f4c21083ee838f13b427581a902de00640a2822b0e761df43c580db007203040638ed9016d00a676c87970cf638741708019005106860ff80b6802b072c10c8015043632820c9ce031c09058e0a98f270291040e2df80ab09a203a207fc019025205fc15b861d015603a418682a1005213ec7e485c10c4a188415581ab045202c426286d90d0e1b5435d86ad04a6040c07f80e9061a07dc0c985e90b3e053407c8245038e0fd40b180bb04f2013407581a0829b0ccc18f8249029a01ba119c01902520b5c18685e70bc2176c11981f3046e06fc80b86d90d0e02ac20b81831fa203a427d818f0c3a06ac0538239048a03e4138817a83570ccc81681ab046908e6074841d003204a416b868907ea02ec21981f104e202640bd80f8846f107400c812905ae3fd479d80f9014e091433c868900f2026405d843303e108ce00c8129061a1204369878b045f02ac76c80e8826704cc09a8d06803b153c00e8ced023a33e2116c2d505ae0792115c14502de06a41ac81d4844b0894063832d016d089619383250141022e04582d702d5081610281a2844705841218144844305b412180d88317191c32280aa80a30c940e2818b00a1087e08f84d1017908766c38d8307d2330210dc219073e32a210cc1cb002a0ecc1ce8ca2802b0edc1da80148397072c6ce83b9074a367a107c583200e00da0c7c327200104960a98097031e105c080412383b6198a05cc20f017204940918c64841f31cc68f812119dd0836059809700163fdc055420583e6079c1ac8160836302c406c81f303ea3fdc06b4001814600640a2816f000206a47e9821700b606c40c1405b86623e040068592800316ec06d8e6b042e031c057831f1fa6038405b832d0b9a102c198816b00f210940c1800106ee0ae402d87010e0a187434a868b025e0fd4167823d007d080e81180da83ff370c06d41c9844a036a000c0010391061e000818683f700047d641f7800223da0fac001123907ce00089dc83e3000456f41ef80022b320f6c001114507ae00088d283d3000425841e78002266a0f2c00113d907860008a5283bb000452441d5800228f20dfc00114cd06e60008a68836f000455b41af80022b4a0d6c00114bd06a60008a90834700044e841a180022bf20cfc00115fd063e0008970830b000455e417d80022a5a0bcc001160505ce000886a82df000454e416d80022a020b5c00114e905a6000881282a7000449641498002284a0a3c0011441051600089fc82530004516411f800228ba080c001127103e6000897681ef00044b240f38002256a078c001129103be000896a81db000421840e980022bca072c00115cd038e0008a5881b7000454540d98002270206bc0011395031e00089aa817b000450d40bb80022b0a05bc001153d02ce0008ae08157000458440a18002277a04bc00112f102560008ac481270004558409180022a9a045c0011411022600089b8810300044a9407785ba06fa035c4e7000901762dc901480b713dc33187910f2619d433b81790909015e03480d9046d013e17a8ed2808b073412782671f0e122403481a50465004600080111335010e000892d12ee1cec4b5403b8002252454e8a810d6226aa01cc001129207dc54e401f8002254c5048ac3003e292201ac563059900ce0008fcc805b3b9c028402b863e013c2a08204805300047f24023995600da00fc245003d0086191801f862a0cdc22784b903b900660008146802300045348a590a32294a005c00115e9002603d81ba800b0c54193802080030004008800b0012085c01480050046006425780670292282c04589268033001400880090016085c744802300520c9c00080670292141c39487350f1619ec8488019202e187400f892280470014014800b0012085c0008011005a12ac4958a19005609142138022805b00a4002832709ea002c00482170002004401584e300ae091416a813b124500ae511892f143a137402e4005800200440058005005612bc03389f280570014014800b0012085c0238333000200440158183124a27dc21385070e561cbc6de868713fe3a2c270909d005a17ec74789f300b6029c816810d001d00160008011000a00a427a800b0012085c00080110ff227e449289f713fe3a2c73683a7084e00b4395872f0e5a169c2d18dbd0d0e1a5484e85fd0086) (ReplayFast.packedGroup 6 0x13442cf80a502c2063c2df824d0bd210740048079022a018c22c801e805f00640068129003200340a2811f027601ba006c019005e0cc402181c705ba04ec03b8183021e3e0431a8477001a016c7c48181032a02140a04077808600bc0b7813b018e06a430384e501d602dc79c87090d6637c403b820302d901de09d80c7000203c401981c50391010e021802f00ee090c03dc13b03e501de16b8043005e0b84369878b027605f2021c02f042a067c07280ff0276068a017c00700ee01f400c800700ee01ec0fd83150c8a0134129835b03d6067c20b845703061b4c36a8dbd01ca093427d84d1031e16fc2b585c10c4206ac047821700860914010860503be1c5c3a1802f17d63554363814307ca070c6b4816b0115023e0cf80e509f606bc00e806a80f701ec03ec1b9069e06b203dc4c5040a1b4c1218dcd0f1606140cf4077803208aa037c16101fe02f2030c0610c7a01ba030cd4f00c23442037c1090171018623e8d5280bf3214643811d1919016608280388027004c702405386220e2a027c52106d20f8201cc13100f204b201ac0b30842002a00ec0090869004605e84210291002600c8011086600e410683270316179c2f085db00123a24119833b0da61b5435d86f51b7a058c39d82d7003a008c16e8d5517ba35646ab8e3102aa158c2c8853f0e8a1a6c11385ff04ae09f413d868d01ce078c398402381c607847968100803b0b5c193818d003a18f431f802317d635a46b88d731aee35d40aa816b0b2215ac3108170804738c46bd87450e8e1c6c0b58d6f1ad62f9c6b686210a7e05542c88226803b35540ee8d5280230064011824f00220304004804d011e10742ed813500ee029c0a18689009e0202008c023026a026c04f824f001200440ac82dd0039004620e84330036008c09a809b013e023c1278009009a004401a8059009f00741f283c5002d00d60c18081082e02a4344401b80360582011c31f00460174219824f001210742ed85e1012a082c0e7803500a601ec10581d10606082401f804d009e18f431f81a50dc600dc1c28582809f018464a4035849e1634027831f01f600340c1805d049e00fc037822b040a004400d8dcd082e067a011c00900460f1c1e2807d00f6176c02e824f006a0cc42f08209034e06cc08c80b500be083a01ac24f009a00d40d985e1041100d667c8d551aa6353401a8d588047093c01180950bb20c7c6ef409586663ca40e6824f063e053420d4023849e10cc04a806f083a004404e801b06b2011401180e501fe067a011c24f0012040c011404582da011406d402380ba093c00483e7055618740bf81bb02be02c42fd909708e6176c2f083c10b06008c37182f71f4d0276102831f1f89025600482dd02e901be00381f1015603a409d851903e5008e037802280ef0ccc6fe404d845a07541698144808b146405b401b817a05242bb811e8013006c11e813b00660c7c004805d0bc200fe10581d105ba017c01f400980660c7c00d8331047a027c09a809b02b20024022854104c63c32022c01b047a065403d807680130cc40fe81f9008a065400440459ce6076406f401b800e10cc00c80d5048608b400d822101ae05840f384e704a6028427d809d040a0f5c0c184eb0bf6067200dc0d5000e0c4400c822d0bb610cc11e8173008a05240f7810d039a092405984fb069e02740a5818f035e060c00d861d0099011600c85db047a0334056831f039a09242f081bf05f60ccc0a5819906121a8c02281a701ba0252066c17304a603540038311003208b412182450bb608f421985e11afe1b5435d80cd04f2057c0db822d000e139c1eb85fb06b203bc0928fd1035606c400740cd803203541168173000e0c446bf86d90d0e139c1eb85fb06b2178412285db083a038406680ef090e0492066c31f0836023c19981991bfa05fc05382ab022603320b9c0d5003208b400385db086608f40f080270326139c18f81cd049217847c3841b02be026c10a81ad09d605cc2fd8fd10296014c223847082e70c4432a87830f121af433d827b05ce0ce206ac019000e10cc0b680db02e607540e3814505a6094c0f485fb0c0e18142ff81a9016e13ec06a8183033b110c23683c109fa067206ac25305a639bc06a815b03b61b0435b86f51e5a091a0f4c019000e10cc0e38145062a0754169816d09ce036c040822b007219547838443063e1e14070846f0df205040e5c353011e072a0eec16b1c1638c20e9c0b7048a025a0dfc0ad044606de18f8f86832700640f2416582ca04e40f74189823632ca0c3c079027203420c2ced901c905f611781f282f7079c0dc8ed901c505ae1c981e881db0e4c076401f877e007a0b2c42b003d04e6212801e826312a400f411d8732007a02bc24d00ad0466198821880bb093c02e403f866200fa08bcf2503810456256801e82130a3423e847b1a3102e6689828d08fe358a03cc079003d02560848095017104360b6824501e5042605c8409022e046c63440cf8a46033c08b812118ed033e6848cf1023631aa04ac115023a0464636409386ee007a048ced9023d022e1998e03032604f414f85b28113323c68d81131a0100561e68015003d02060a2817d03fe02da00fc16b030e006404a832708ae1b4c3c5808b061a04240ee809d030a13f40498ed909f6134406780070112197c2df84430666)) (q (ReplayFast.packedGroup 6 0xce436a86bb0da613ac005801104a6003c0068fa3063e000c12780d707fe18741388071005615040af900b0281000e10b801d0005003600980190002001c0058011001e005c017831103f60ce436b8695001213ac00680f700423f2c2fd81ef1b7e038401940118012005c22184fd002600640178001000e0c440fd83390daa1bd4369878b09d6038c0bd84fb09a2093478b85bf0c3a09c424a80150022008a00ac24d1fa2005200bc013003200bc0008007062207ec19c86d30f16060c016800b07963a542df817b0666093400b8217039a3ca400e814d0bd1005e000800700260064017831103f60ce4369878b030600b40058e9502f6093436b86950daa1bd4004800d0046019c09e803901fa0182005c001000e002c00781b88027006400081d5028a05bc00780da800b0064002400d8002001c013800f01b6091407b40058542001c0a28311009a002408f90170da61b543c58dbd1d2a060c27e8443017a003400284fb0b7e05840c7824d0c3a3f441388495002600562a08094802713ac0b1801180ce00c42c58212801f0a8400786d3002207ec22b4011801e004c00e86f30542013400480b702da3cb4078801508f2000c06390230e0219dc3c98010802b0a840404013801e1b4c3498683001213ac150804d00ce01e409c801f0656115c02c818309fa110c019858b01c236fc7e98031003608f41268028801f094c0048df10d7e004c05b800f0142090c057837f0db21a1c00a8067030d005601a820d01a2093c00b400f854202dc0fd804d06660934007818309ee041415a817f002a00d405983d3041a07340bb8198802b060c0048067042e01e4049813d03a6344c12d8c86801f093400484eb09fa110c00a8067042e011c2c5800e802b002400e820d00070094275844309fa0c1c126846f002a057400182010d560ba2009c6bf1be21e2c00484eb054201340ad832b0306110c00886d70dee115c009816d09ce408c79680c701e20734125802508de072c0ae4025863e092c0e6813500820252009c0090d7e056c0c1844309fa13ac150806700f204e42c58013004a085c023800f8062006c0dd8191001d00c622180030096317c0cd90b2804b110c6f8878b00e6031c0dd8087000606d2009c6850dae08f4126837f005100460048183088613f41958253062a13ac15086bd00260384238846f0bf6400c0af801100ce0dac2c5801b049a01cc0de863b04e201c4012840f07ba382200dc1c1037618ec2ae4011801213ac22184710c1e184c23784fd003a00540088333049a01a402b85e9207241a42cb8e08802b13ac22184fd063e093c1838141040e00c40ab8e9a80271af434a80090306110c27e831509d609f413c85fb0c0a17fc0a78dbf08da03d40198013002a005c126824f002300ec00880ff1f9607d200ac4fb089a049c09780fd02d63a6c38c861d0245004e00e807902ca162c0248b2f002a147c009801a806713ac0338079024e03f4180904101a60fea017c001009900b60c98e95023d00a601480d0803f06e408f84c5016d005e03a801d003e050c00b8135005a34542be80c3023632d2016c0c50192062465e401780ea033c0648016803f01d4161813f026a149c05f80c90242332a00dc66906de013c233401181660364079816d03c207bc11f82d500a5003610f8144800b024405e4001800204ec019813b044a0014008800103160024205801b015607dc07c81f302f207c418784f90676003436986d50c46187c3c58f6d0cc20b7409485c301320b5c016859f0b52089c119874508222ffc099821c8037001400880010032006c0a98fcb0291006e00880050276089416e80010012102c0c180bb03160cc400d809703ea03fc07b401b82561b5c34a86d30f161b5416b8fcb01b202cc0f6805101fe13e400686610b4e168c30e86230c3e089c3838745082235545ff85e7204e360c12880ed059203f401c400582760044000800908160cc41128183003200cc744833b0dae1a54033801b015604a400682d70c3a00e400280fd005d006e004806700f2000400480190066019c16e806508160cc400f8005005e042c083840f006e178c00d403782ce31bc2f381c10096017a017c2dd09d2019416582c90302065c0ca826300aa103c0a081d701ea179c08b401f805e00240008011003200cc744822506761b64343840b0306019430e863301063ccc00f80d1026e032a002c2dd00ce13a400282cb030206547658110800b0b7403384e900ca042c77e8ecb00fe05041b5803d05ee00142db8dba805f00040048011003200cc74482250676019c16e86d70d2a102c0c184e902c201ec05082d7007204c403c8f3301fa04bc30e8483059606040708e01032a05047658088803f02bc005401b80aa065c0a840118276031c00081a101e10016198869d058e0b240cb8107006e0154207806c800300042dd831f0146093c02e803e80030004004840b0306023400e80c105ba093c002801100363542008c01d006a004427c801f005e07c407f81ee805f108403580e8803f035c21080d8800b002420581830486088c110807b0142139c27c800480370b5c00d40018182031c0008044801b13e419385091e2d002600c800d023e051c0b48145064e00bc003804d03ca0c44272833907ae1b5436c86d70c0617f46de86f10d2a02f481d80ff09f6) (ReplayFast.packedGroup 0 0x640008003000a0792001c009002e13f40098019005e0004003831103f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26717 : (runProg 6 (evenMask 217) (s26717,get4 s26717 0) p26717).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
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
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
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
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [12] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [12] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [12] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 51] [12] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 51] [12] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h56 h64 h72 h76 h80 h84 h103 h108 h120 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u126 := (R u128 (R u124 (R u120 Z3301 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have u79 := (R (R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96) u112 112)
  have u78 := (R (R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96) u112 112)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u14 := (R u78 Z671 78)
  have good : Claims4 f s26717 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4429,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1140,(R (R Z5607 u96 96) u127 127),Z1140,Z1140⟩,⟨Z1973,(R Z6512 u116 116),Z1973,Z1973⟩,Z2956⟩,⟨⟨Z194,(R (R Z4552 u96 96) u127 127),Z194,Z194⟩,⟨Z1341,(R (R Z5720 u96 96) u112 112),Z1341,Z1341⟩,⟨Z2203,(R Z6811 u108 108),Z2203,Z2203⟩,Z3368⟩,⟨⟨(R u12 Z516 12),(R (R Z4706 u112 112) u127 127),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1492 93),(R (R Z5852 u126 126) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2457 u16 16),Z7239,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3683⟩,⟨⟨Z953,Z5512,Z953,Z953⟩,⟨Z1799,Z6192,Z1799,Z1799⟩,⟨(R u113 Z2617 113),(R Z7705 u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4466 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1169,(R Z5633 u112 112),Z1169,Z1169⟩,⟨(R u8 Z2034 8),Z6572,(R u8 Z2034 8),(R u8 Z2034 8)⟩,Z3012⟩,⟨⟨(R u78 Z291 78),Z4598,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1360,(R (R (R Z5752 u96 96) u126 126) u127 127),Z1360,Z1360⟩,⟨Z2243,(R Z6849 u108 108),Z2243,Z2243⟩,Z3495⟩,⟨⟨(R u12 Z580 12),(R Z5430 u127 127),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1553,Z5968,Z1553,Z1553⟩,⟨(R u113 Z2507 113),Z7353,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3735⟩,⟨⟨Z988,(R Z5532 u96 96),Z988,Z988⟩,⟨Z1825,(R Z6268 u108 108),Z1825,Z1825⟩,⟨Z2742,(R (R Z7776 u108 108) u116 116),Z2742,Z2742⟩,Z4320⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4508 u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u8 Z1204 8),(R (R Z5662 u96 96) u127 127),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u45 Z2096 45),(R Z6636 u108 108),(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u124 (R (R Z3102 u108 108) u116 116) 124)⟩,⟨⟨(R u8 Z363 8),(R (R Z4630 u103 103) u112 112),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1402,(R Z5778 u127 127),Z1402,Z1402⟩,⟨(R u45 Z2306 45),(R Z6986 u116 116),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3574⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z5455 u96 96),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1659,Z6040,Z1659,Z1659⟩,⟨(R u49 Z2524 49),Z7570,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3774⟩,⟨⟨(R (R u84 Z1041 84) u116 116),(R Z5554 u112 112),(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨Z1845,Z6392,Z1845,Z1845⟩,Z2801,(R Z4364 u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4528 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1287 93),(R Z5691 u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2160,Z6740,Z2160,Z2160⟩,(R Z3235 u64 64)⟩,⟨⟨Z459,(R Z4670 u127 127),Z459,Z459⟩,⟨(R u29 Z1468 29),(R (R Z5810 u112 112) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2332 45),Z7129,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3632⟩,⟨⟨Z900,(R Z5481 u103 103),Z900,Z900⟩,⟨Z1750,Z6108,Z1750,Z1750⟩,⟨Z2575,(R Z7653 u108 108),Z2575,Z2575⟩,Z3843⟩,⟨⟨Z1101,(R (R Z5586 u126 126) u127 127),Z1101,Z1101⟩,⟨(R Z1920 u103 103),Z6456,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u128 (R u120 Z2880 120) 128),(R Z4402 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4437 u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1144,(R Z5612 u112 112),Z1144,Z1144⟩,⟨Z1983,Z6524,Z1983,Z1983⟩,Z2966⟩,⟨⟨(R u65 Z233 65),Z4564,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1347,(R (R Z5726 u96 96) u103 103),Z1347,Z1347⟩,⟨Z2212,Z6821,Z2212,Z2212⟩,Z3397⟩,⟨⟨(R u79 Z551 79),(R (R Z4731 u126 126) u127 127),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R (R Z5868 u112 112) u126 126) u127 127),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z7265 u108 108),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3707⟩,⟨⟨(R Z959 u20 20),(R Z5516 u112 112),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1812 u103 103),(R Z6208 u108 108),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R Z2651 u20 20) u56 56),Z7725,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4470 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1186,(R Z5641 u126 126),Z1186,Z1186⟩,⟨Z2041,Z6584,Z2041,Z2041⟩,(R Z3020 u60 60)⟩,⟨⟨(R u8 Z304 8),(R Z4604 u112 112),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1370,(R Z5759 u126 126),Z1370,Z1370⟩,⟨(R u12 Z2251 12),(R (R Z6863 u108 108) u116 116),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3505⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z5435 u103 103),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1564 29),Z5988,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2512 113),Z7501,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3758⟩,⟨⟨(R u84 Z1020 84),(R Z5536 u96 96),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1829,Z6284,Z1829,Z1829⟩,⟨Z2753,(R Z7799 u108 108),Z2753,Z2753⟩,(R Z4326 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4515 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1228 84),(R Z5667 u112 112),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u109 Z2121 109),(R Z6656 u116 116),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u8 Z372 8),(R (R Z4643 u103 103) u126 126),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1409,(R Z5789 u103 103),Z1409,Z1409⟩,⟨(R u109 Z2315 109),Z7029,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3591⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R (R Z5459 u96 96) u112 112),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6057,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2528 49),(R Z7614 u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3799⟩,⟨⟨(R u29 Z1051 29),(R Z5560 u103 103),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R (R Z1865 u108 108) u116 116),Z6412,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,Z2805,Z4369⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4532 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1304,(R (R Z5701 u112 112) u127 127),Z1304,Z1304⟩,⟨Z2180,Z6753,Z2180,Z2180⟩,Z3320⟩,⟨⟨(R u12 Z474 12),(R Z4674 u112 112),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u29 Z1474 29),(R (R Z5821 u103 103) u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2360 109),Z7150,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3642⟩,⟨⟨(R Z907 u20 20),(R (R Z5487 u103 103) u127 127),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1755,Z6128,Z1755,Z1755⟩,⟨(R u49 Z2579 49),(R (R Z7667 u108 108) u116 116),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3850⟩,⟨⟨Z1107,(R Z5590 u103 103),Z1107,Z1107⟩,⟨Z1940,(R Z6468 u108 108),Z1940,Z1940⟩,(R u120 (R Z2889 u116 116) 120),(R Z4415 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4443,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1148,Z5618,Z1148,Z1148⟩,⟨Z1996,(R Z6541 u108 108),Z1996,Z1996⟩,(R u124 Z2976 124)⟩,⟨⟨(R u8 Z250 8),(R Z4584 u126 126),(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1351,(R (R Z5733 u96 96) u112 112),Z1351,Z1351⟩,⟨Z2232,Z6831,Z2232,Z2232⟩,Z3410⟩,⟨⟨(R Z562 u76 76),(R Z5420 u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1504 29),Z5902,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2495 49),Z7332,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3719⟩,⟨⟨(R u84 Z968 84),Z5522,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1817 u103 103),Z6228,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2682 49),Z7739,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4478,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1195,(R (R Z5652 u126 126) u127 127),Z1195,Z1195⟩,⟨(R Z2051 u56 56),(R Z6601 u108 108),(R Z2051 u56 56),(R Z2051 u56 56)⟩,(R u124 Z3033 124)⟩,⟨⟨(R u79 Z340 79),(R Z4619 u127 127),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1378,(R (R Z5763 u103 103) u112 112),Z1378,Z1378⟩,⟨(R Z2263 u60 60),(R Z6910 u108 108),(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3533⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z5442 u127 127),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z6001 u108 108),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2516 113),Z7531,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3762⟩,⟨⟨(R u84 Z1027 84),Z5542,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1834,Z6360,Z1834,Z1834⟩,⟨(R u120 Z2763 120),(R Z7835 u116 116),(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z4334⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4520 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1254,Z5673,Z1254,Z1254⟩,⟨Z2145,Z6676,Z2145,Z2145⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z4648 u103 103) u127 127),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1414,(R (R Z5795 u103 103) u127 127),Z1414,Z1414⟩,⟨(R u109 Z2320 109),Z7059,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3613⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5465 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6068,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2532 49),Z7635,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3811⟩,⟨⟨(R u93 Z1077 93),(R Z5567 u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1871,(R Z6425 u116 116),Z1871,Z1871⟩,(R u120 Z2817 120),Z4374⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4536 u96 96) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1321,(R Z5710 u96 96),Z1321,Z1321⟩,⟨(R Z2185 u108 108),Z6767,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3328⟩,⟨⟨Z495,(R Z4688 u126 126),Z495,Z495⟩,⟨(R u29 Z1478 29),(R (R Z5827 u103 103) u127 127),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2383 45),Z7180,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3656⟩,⟨⟨(R u84 Z923 84),(R Z5494 u112 112),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1762,(R Z6148 u116 116),Z1762,Z1762⟩,⟨(R u49 Z2589 49),(R Z7673 u116 116),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3855⟩,⟨⟨Z1116,(R Z5597 u127 127),Z1116,Z1116⟩,⟨Z1948,Z6480,Z1948,Z1948⟩,(R u113 Z2921 113),(R Z4420 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4452 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1158,(R Z5625 u103 103),Z1158,Z1158⟩,⟨Z2001,Z6552,Z2001,Z2001⟩,Z2992⟩,⟨⟨(R u8 Z263 8),(R Z4590 u103 103),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1356,(R (R Z5741 u96 96) u126 126),Z1356,Z1356⟩,⟨(R Z2238 u108 108),Z6840,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3488⟩,⟨⟨(R u12 Z573 12),Z5424,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R Z1526 u14 14),Z5946,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R u49 Z2500 49),Z7341,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3726⟩,⟨⟨(R u84 Z972 84),Z5526,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1821,Z6252,Z1821,Z1821⟩,⟨(R u113 Z2714 113),(R Z7749 u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z3930 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4495 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1199,(R Z5656 u96 96),Z1199,Z1199⟩,⟨(R u45 Z2084 45),Z6616,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u128 (R u124 Z3079 124) 128)⟩,⟨⟨(R u8 Z356 8),(R Z4623 u103 103),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1383,(R Z5772 u126 126),Z1383,Z1383⟩,⟨(R u45 Z2301 45),Z6971,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3551⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z5449 u112 112),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6016,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2520 113),Z7542,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3767⟩,⟨⟨(R (R u84 Z1037 84) u116 116),(R Z5546 u112 112),(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨Z1838,(R Z6377 u116 116),Z1838,Z1838⟩,(R u120 Z2773 120),(R Z4351 u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4524 u96 96) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1266 29),(R (R Z5682 u103 103) u112 112),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2156,Z6713,Z2156,Z2156⟩,Z3183⟩,⟨⟨(R u65 Z434 65),(R Z4656 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1441 84),(R Z5802 u112 112),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z7110,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3617⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5473 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1733,(R Z6080 u116 116),Z1733,Z1733⟩,⟨(R u113 Z2556 113),Z7639,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3823⟩,⟨⟨Z1091,(R Z5575 u126 126),Z1091,Z1091⟩,⟨(R u45 Z1885 45),Z6440,(R u45 Z1885 45),(R u45 Z1885 45)⟩,(R u120 Z2869 120),(R Z4380 u96 96)⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R (R Z4548 u96 96) u126 126),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1328,(R (R Z5716 u96 96) u127 127),Z1328,Z1328⟩,⟨Z2189,(R Z6772 u108 108),Z2189,Z2189⟩,Z3337⟩,⟨⟨Z505,(R (R Z4702 u112 112) u126 126),Z505,Z505⟩,⟨(R u93 Z1486 93),(R Z5838 u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2394 45),Z7227,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3675⟩,⟨⟨Z927,(R (R Z5502 u112 112) u127 127),Z927,Z927⟩,⟨Z1783,Z6172,Z1783,Z1783⟩,⟨(R u113 Z2613 113),Z7680,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3866⟩,⟨⟨Z1127,(R Z5601 u96 96),Z1127,Z1127⟩,⟨Z1963,Z6500,Z1963,Z1963⟩,Z2942,(R Z4425 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4431,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1141,Z5608,Z1141,Z1141⟩,⟨Z1974,Z6516,Z1974,Z1974⟩,Z2963⟩,⟨⟨Z218,Z4554,Z218,Z218⟩,⟨Z1342,(R (R Z5723 u96 96) u126 126),Z1342,Z1342⟩,⟨Z2209,Z6818,Z2209,Z2209⟩,Z3392⟩,⟨⟨(R u12 Z520 12),(R (R Z4707 u112 112) u127 127),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u93 Z1493 93),(R (R Z5855 u112 112) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7240,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3684⟩,⟨⟨Z954,(R Z5513 u103 103),Z954,Z954⟩,⟨Z1800,Z6196,Z1800,Z1800⟩,⟨(R Z2626 u116 116),(R Z7706 u116 116),(R Z2626 u116 116),(R Z2626 u116 116)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4467 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1170,(R Z5636 u126 126),Z1170,Z1170⟩,⟨Z2035,(R Z6573 u108 108),Z2035,Z2035⟩,Z3016⟩,⟨⟨(R u78 Z293 78),(R Z4601 u112 112),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1362,(R Z5753 u103 103),Z1362,Z1362⟩,⟨(R u12 Z2246 12),(R Z6850 u116 116),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3496⟩,⟨⟨(R u12 Z581 12),Z5431,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1554 29),Z5976,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2509 113),(R Z7370 u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3737⟩,⟨⟨(R u84 Z1016 84),(R Z5533 u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1826,(R Z6272 u116 116),Z1826,Z1826⟩,⟨Z2743,Z7789,Z2743,Z2743⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4510 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u8 Z1209 8),Z5663,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u109 Z2110 109),(R Z6640 u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3105⟩,⟨⟨(R u8 Z365 8),(R (R Z4631 u103 103) u112 112),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1406,(R (R Z5781 u112 112) u126 126),Z1406,Z1406⟩,⟨(R u45 Z2312 45),(R Z6994 u108 108),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3575⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R (R Z5456 u96 96) u103 103),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6048,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2525 49),(R Z7571 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3793⟩,⟨⟨Z1042,(R Z5557 u126 126),Z1042,Z1042⟩,⟨Z1848,Z6396,Z1848,Z1848⟩,Z2802,(R Z4366 u127 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4529 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1292 93),(R Z5692 u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2161,(R Z6741 u108 108),Z2161,Z2161⟩,Z3237⟩,⟨⟨(R u12 Z462 12),(R Z4671 u127 127),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u29 Z1471 29),(R (R Z5816 u126 126) u127 127),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2334 45),(R Z7145 u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3633⟩,⟨⟨Z901,(R Z5482 u103 103),Z901,Z901⟩,⟨Z1751,Z6116,Z1751,Z1751⟩,⟨(R u49 Z2576 49),Z7658,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3845⟩,⟨⟨Z1102,(R Z5587 u96 96),Z1102,Z1102⟩,⟨Z1924,Z6460,Z1924,Z1924⟩,(R u128 (R u120 Z2881 120) 128),(R Z4403 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4438 u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1145,(R Z5615 u126 126),Z1145,Z1145⟩,⟨Z1984,Z6528,Z1984,Z1984⟩,(R Z2968 u60 60)⟩,⟨⟨(R u65 Z239 65),(R Z4571 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1348,(R (R (R Z5727 u96 96) u103 103) u112 112),Z1348,Z1348⟩,⟨Z2215,(R Z6822 u108 108),Z2215,Z2215⟩,Z3399⟩,⟨⟨(R u79 Z555 79),(R (R Z4732 u126 126) u127 127),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1500,Z5874,Z1500,Z1500⟩,⟨(R u49 Z2490 49),Z7285,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3708⟩,⟨⟨(R Z960 u20 20),(R Z5519 u126 126),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1813 u103 103),(R Z6212 u116 116),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7733,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4471 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1187,(R Z5642 u127 127),Z1187,Z1187⟩,⟨(R u8 Z2043 8),Z6588,(R u8 Z2043 8),(R u8 Z2043 8)⟩,(R Z3023 u60 60)⟩,⟨⟨(R u8 Z306 8),(R Z4614 u126 126),(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1374,(R Z5760 u127 127),Z1374,Z1374⟩,⟨(R u12 Z2255 12),Z6876,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3506⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z5436,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1566 29),Z5992,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2513 113),Z7504,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3759⟩,⟨⟨(R u84 Z1021 84),(R (R Z5537 u96 96) u112 112),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1830,Z6288,Z1830,Z1830⟩,⟨Z2754,(R Z7801 u108 108),Z2754,Z2754⟩,(R Z4327 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4516 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u120 Z1231 120),(R Z5670 u126 126),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u109 Z2122 109),(R Z6660 u116 116),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R (R Z4644 u103 103) u126 126),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1410,(R Z5790 u103 103),Z1410,Z1410⟩,⟨(R u109 Z2316 109),Z7041,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3594⟩,⟨⟨(R u80 (R u79 Z759 79) 80),(R (R Z5462 u96 96) u126 126),(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6060,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2529 49),Z7625,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3800⟩,⟨⟨(R u29 Z1057 29),(R (R Z5561 u103 103) u112 112),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6416,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,Z2806,Z4371⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4533 u96 96) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1307,(R (R Z5707 u126 126) u127 127),Z1307,Z1307⟩,⟨Z2182,Z6756,Z2182,Z2182⟩,Z3325⟩,⟨⟨(R u12 Z475 12),(R Z4675 u112 112),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1475 29),(R (R Z5822 u103 103) u127 127),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7165,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3644⟩,⟨⟨(R u84 Z920 84),(R Z5489 u112 112),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1756,Z6132,Z1756,Z1756⟩,⟨(R u49 Z2586 49),(R Z7668 u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3852⟩,⟨⟨Z1108,Z5592,Z1108,Z1108⟩,⟨Z1943,(R Z6469 u116 116),Z1943,Z1943⟩,(R u49 Z2895 49),(R Z4416 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4449 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1149,(R Z5620 u112 112),Z1149,Z1149⟩,⟨Z1998,(R Z6543 u108 108),Z1998,Z1998⟩,(R u124 Z2986 124)⟩,⟨⟨(R u8 Z251 8),(R Z4587 u127 127),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1353,(R (R Z5736 u96 96) u126 126),Z1353,Z1353⟩,⟨Z2235,(R Z6832 u108 108),Z2235,Z2235⟩,Z3432⟩,⟨⟨(R u12 Z567 12),Z5421,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1505 29),(R Z5930 u116 116),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2496 49),Z7334,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3722⟩,⟨⟨(R u84 Z969 84),Z5523,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1818,Z6240,Z1818,Z1818⟩,⟨Z2705,(R Z7741 u108 108),Z2705,Z2705⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4479,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1196,(R Z5653 u96 96),Z1196,Z1196⟩,⟨(R u120 Z2068 120),(R Z6604 u108 108),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u124 Z3034 124)⟩,⟨⟨(R u79 Z343 79),(R Z4620 u127 127),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1380,(R (R Z5766 u103 103) u126 126),Z1380,Z1380⟩,⟨(R u45 Z2297 45),Z6920,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3536⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z5443 u96 96),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z6004 u108 108),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2517 113),(R Z7539 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3763⟩,⟨⟨(R u84 Z1029 84),(R Z5543 u103 103),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1835,Z6364,Z1835,Z1835⟩,⟨(R u120 Z2764 120),Z7844,(R u120 Z2764 120),(R u120 Z2764 120)⟩,(R Z4338 u103 103)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4521 u96 96) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1255 29),(R Z5675 u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2150,Z6680,Z2150,Z2150⟩,(R Z3180 u64 64)⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z4653 u112 112),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u12 Z1416 12),(R Z5797 u112 112),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2322 109),Z7087,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3614⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5468 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1712,Z6072,Z1712,Z1712⟩,⟨(R u113 Z2553 113),(R Z7636 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3813⟩,⟨⟨(R u93 Z1082 93),(R Z5570 u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z1873 45),(R Z6428 u116 116),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u120 Z2820 120),(R Z4377 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4545 u96 96) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1322,(R Z5711 u96 96),Z1322,Z1322⟩,⟨(R Z2186 u108 108),Z6768,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3331⟩,⟨⟨(R u78 Z502 78),(R Z4691 u127 127),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u29 Z1483 29),(R (R (R Z5830 u103 103) u112 112) u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2384 45),(R Z7181 u108 108),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3671⟩,⟨⟨(R u84 Z924 84),(R Z5497 u126 126),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1763,Z6156,Z1763,Z1763⟩,⟨(R u49 Z2590 49),(R Z7674 u116 116),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3856⟩,⟨⟨Z1117,(R Z5598 u96 96),Z1117,Z1117⟩,⟨Z1951,Z6484,Z1951,Z1951⟩,(R u113 Z2928 113),Z4421⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4462 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1160,(R (R Z5627 u103 103) u112 112),Z1160,Z1160⟩,⟨Z2002,Z6556,Z2002,Z2002⟩,(R Z2997 u126 126)⟩,⟨⟨(R u78 Z281 78),(R Z4591 u103 103),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1357,(R (R Z5742 u96 96) u127 127),Z1357,Z1357⟩,⟨(R Z2239 u108 108),(R Z6841 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3489⟩,⟨⟨(R u12 Z574 12),Z5425,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1531 93),Z5956,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2502 49),Z7344,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3729⟩,⟨⟨Z979,(R Z5527 u112 112),Z979,Z979⟩,⟨Z1822,Z6256,Z1822,Z1822⟩,⟨(R u113 Z2719 113),Z7761,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4313⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4496 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1200,(R Z5657 u96 96),Z1200,Z1200⟩,⟨(R u45 Z2089 45),Z6620,(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u124 Z3082 124)⟩,⟨⟨(R u8 Z357 8),(R Z4626 u103 103),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1384,(R Z5773 u127 127),Z1384,Z1384⟩,⟨(R u45 Z2302 45),Z6974,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3564⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z5452 u126 126),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6020,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),Z7543,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3769⟩,⟨⟨(R (R u84 Z1038 84) u116 116),(R Z5549 u126 126),(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨Z1840,(R Z6380 u116 116),Z1840,Z1840⟩,(R u120 Z2776 120),(R Z4352 u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4525 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1267 29),(R (R Z5685 u103 103) u126 126),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2157,Z6719,Z2157,Z2157⟩,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z440 65),(R Z4666 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u124 Z1443 124),(R Z5805 u126 126),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2329,(R Z7111 u108 108),Z2329,Z2329⟩,Z3618⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5476 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1735,Z6088,Z1735,Z1735⟩,⟨(R u113 Z2557 113),Z7640,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3830⟩,⟨⟨Z1095,(R Z5576 u127 127),Z1095,Z1095⟩,⟨(R u109 Z1905 109),Z6444,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u128 (R u120 Z2874 120) 128),Z4386⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z4549 u96 96) u127 127),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1329,(R (R Z5717 u96 96) u103 103),Z1329,Z1329⟩,⟨Z2197,Z6798,Z2197,Z2197⟩,Z3339⟩,⟨⟨(R Z509 u76 76),(R (R Z4703 u112 112) u126 126),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1488 93),(R Z5841 u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2396 45),Z7230,(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3677⟩,⟨⟨Z929,(R (R Z5508 u126 126) u127 127),Z929,Z929⟩,⟨Z1786,Z6180,Z1786,Z1786⟩,⟨(R u113 Z2614 113),Z7683,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3868⟩,⟨⟨Z1128,(R Z5602 u96 96),Z1128,Z1128⟩,⟨Z1969,Z6504,Z1969,Z1969⟩,Z2946,(R Z4426 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4433,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1142,(R Z5609 u103 103),Z1142,Z1142⟩,⟨Z1975,Z6517,Z1975,Z1975⟩,Z2964⟩,⟨⟨(R u65 Z221 65),(R Z4558 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1343,(R (R Z5724 u96 96) u127 127),Z1343,Z1343⟩,⟨Z2210,Z6819,Z2210,Z2210⟩,Z3394⟩,⟨⟨(R u12 Z522 12),(R (R Z4708 u112 112) u127 127),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1495 93),(R (R Z5856 u112 112) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7241 u108 108),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3688⟩,⟨⟨(R Z957 u20 20),Z5514,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1801,Z6200,Z1801,Z1801⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z7716 u108 108),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4468 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1172,(R Z5637 u127 127),Z1172,Z1172⟩,⟨(R u8 Z2037 8),(R Z6576 u108 108),(R u8 Z2037 8),(R u8 Z2037 8)⟩,Z3017⟩,⟨⟨(R Z296 u72 72),(R Z4602 u112 112),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1368,Z5754,Z1368,Z1368⟩,⟨Z2247,(R Z6856 u108 108),Z2247,Z2247⟩,Z3498⟩,⟨⟨(R u12 Z585 12),(R Z5432 u96 96),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1555 29),Z5980,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2510 113),Z7390,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3741⟩,⟨⟨(R u84 Z1017 84),(R (R Z5534 u96 96) u103 103),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1827,Z6276,Z1827,Z1827⟩,⟨Z2751,(R (R Z7797 u108 108) u116 116),Z2751,Z2751⟩,Z4324⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4511 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u8 Z1215 8),(R Z5664 u103 103),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u109 Z2115 109),(R Z6644 u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u8 Z366 8),(R (R Z4632 u103 103) u112 112),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1407,(R (R Z5782 u112 112) u127 127),Z1407,Z1407⟩,⟨(R u109 Z2313 109),(R Z7009 u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3578⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R Z5457 u96 96),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6052,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2526 49),(R Z7581 u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3794⟩,⟨⟨(R u29 Z1044 29),(R Z5558 u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1851,Z6404,Z1851,Z1851⟩,Z2803,(R Z4367 u127 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4530 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1293 93),(R Z5697 u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2162,Z6748,Z2162,Z2162⟩,Z3318⟩,⟨⟨(R u12 Z463 12),(R Z4672 u127 127),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u29 Z1472 29),(R Z5817 u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2335 45),(R Z7146 u116 116),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3639⟩,⟨⟨(R Z905 u20 20),(R (R Z5483 u103 103) u112 112),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1752,Z6120,Z1752,Z1752⟩,⟨(R u49 Z2577 49),(R Z7660 u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3847⟩,⟨⟨Z1105,Z5588,Z1105,Z1105⟩,⟨Z1936,Z6464,Z1936,Z1936⟩,(R u120 Z2882 120),(R Z4404 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4439 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1146,(R Z5616 u127 127),Z1146,Z1146⟩,⟨Z1987,Z6536,Z1987,Z1987⟩,(R Z2970 u60 60)⟩,⟨⟨(R Z244 u77 77),(R Z4572 u112 112),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1349,(R (R (R Z5730 u96 96) u103 103) u126 126),Z1349,Z1349⟩,⟨Z2229,(R Z6823 u116 116),Z2229,Z2229⟩,Z3401⟩,⟨⟨(R u79 Z556 79),Z5418,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1501 29),Z5878,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2492 49),Z7312,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3710⟩,⟨⟨Z962,(R Z5520 u127 127),Z962,Z962⟩,⟨(R Z1814 u103 103),Z6216,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z7734 u108 108),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4472 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1190,(R (R Z5645 u112 112) u126 126),Z1190,Z1190⟩,⟨(R u8 Z2045 8),Z6592,(R u8 Z2045 8),(R u8 Z2045 8)⟩,(R u124 Z3028 124)⟩,⟨⟨(R u8 Z307 8),(R Z4615 u126 126),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1375,(R Z5761 u103 103),Z1375,Z1375⟩,⟨(R u12 Z2257 12),Z6889,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3528⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z5438 u112 112),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1568 29),Z5996,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2514 113),Z7514,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3760⟩,⟨⟨(R u84 Z1023 84),(R (R Z5540 u96 96) u126 126),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1832,Z6352,Z1832,Z1832⟩,⟨(R Z2756 u56 56),Z7810,(R Z2756 u56 56),(R Z2756 u56 56)⟩,(R Z4328 u96 96)⟩⟩,⟨⟨⟨Z88,(R Z4518 u96 96),Z88,Z88⟩,⟨(R u120 (R u84 Z1234 84) 120),(R Z5671 u127 127),(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,⟨Z2136,(R Z6664 u116 116),Z2136,Z2136⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z4646 u103 103) u127 127),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1411,(R (R Z5791 u103 103) u112 112),Z1411,Z1411⟩,⟨(R u109 Z2318 109),Z7045,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3595⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R (R Z5463 u96 96) u127 127),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6061,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2530 49),Z7633,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3808⟩,⟨⟨(R u93 Z1070 93),(R (R Z5564 u103 103) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1869 u108 108) u116 116),Z6420,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,Z2807,Z4372⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4534 u96 96) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1315,(R Z5708 u96 96),Z1315,Z1315⟩,⟨(R Z2183 u108 108),(R Z6757 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3326⟩,⟨⟨(R u78 Z491 78),(R Z4686 u126 126),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u29 Z1476 29),(R (R Z5823 u103 103) u112 112),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7176,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3649⟩,⟨⟨(R u84 Z921 84),(R Z5492 u126 126),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1760,Z6136,Z1760,Z1760⟩,⟨(R u49 Z2587 49),(R Z7669 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3853⟩,⟨⟨Z1111,(R Z5593 u112 112),Z1111,Z1111⟩,⟨Z1945,(R Z6472 u116 116),Z1945,Z1945⟩,(R u49 Z2908 49),(R Z4418 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4450 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1154,(R Z5623 u126 126),Z1154,Z1154⟩,⟨Z1999,(R Z6544 u108 108),Z1999,Z1999⟩,(R u124 Z2987 124)⟩,⟨⟨(R u8 Z259 8),(R Z4588 u127 127),(R u8 Z259 8),(R u8 Z259 8)⟩,⟨Z1354,(R (R Z5737 u96 96) u127 127),Z1354,Z1354⟩,⟨(R Z2236 u108 108),Z6837,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3434⟩,⟨⟨(R u12 Z568 12),Z5422,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1507 29),Z5938,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2497 49),Z7335,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3724⟩,⟨⟨(R u84 Z970 84),(R Z5524 u103 103),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1819,Z6244,Z1819,Z1819⟩,⟨(R u113 Z2708 113),(R Z7742 u116 116),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4487,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1197,(R Z5654 u96 96),Z1197,Z1197⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),(R Z6608 u116 116),(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,(R u124 Z3035 124)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4621 u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1381,(R (R Z5767 u103 103) u127 127),Z1381,Z1381⟩,⟨(R u45 Z2298 45),Z6924,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3540⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z5445,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R Z1627 u16 16),(R Z6008 u116 116),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2518 113),(R Z7540 u116 116),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3764⟩,⟨⟨(R u84 Z1032 84),Z5544,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1836,Z6368,Z1836,Z1836⟩,⟨Z2770,Z7846,Z2770,Z2770⟩,Z4346⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4522 u96 96) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1260 29),(R Z5678 u126 126),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2151,Z6692,Z2151,Z2151⟩,(R Z3181 u64 64)⟩,⟨⟨Z406,(R Z4654 u112 112),Z406,Z406⟩,⟨(R u12 Z1419 12),(R Z5800 u126 126),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2323 109),Z7099,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3615⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5471 u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1729,(R Z6073 u108 108),Z1729,Z1729⟩,⟨(R u113 Z2554 113),(R Z7637 u116 116),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3816⟩,⟨⟨(R u93 Z1083 93),(R Z5571 u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z1879 45),Z6432,(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R (R Z2839 u103 103) u127 127),(R Z4378 u96 96)⟩⟩,⟨⟨⟨Z141,(R (R Z4546 u96 96) u126 126),Z141,Z141⟩,⟨Z1323,(R (R Z5712 u96 96) u112 112),Z1323,Z1323⟩,⟨Z2187,Z6770,Z2187,Z2187⟩,Z3333⟩,⟨⟨(R u78 Z503 78),(R Z4692 u127 127),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u93 Z1484 93),(R (R (R Z5831 u103 103) u112 112) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2385 45),(R Z7182 u116 116),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3672⟩,⟨⟨(R u84 Z925 84),(R Z5498 u127 127),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1765,Z6160,Z1765,Z1765⟩,⟨(R u49 Z2591 49),(R Z7675 u116 116),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3857⟩,⟨⟨Z1119,(R Z5599 u96 96),Z1119,Z1119⟩,⟨Z1957,Z6488,Z1957,Z1957⟩,(R u113 Z2933 113),Z4423⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4463 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1161,(R (R Z5630 u103 103) u126 126),Z1161,Z1161⟩,⟨Z2030,Z6560,Z2030,Z2030⟩,Z2999⟩,⟨⟨(R u78 Z282 78),(R Z4592 u103 103),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1358,(R (R (R Z5745 u96 96) u112 112) u126 126),Z1358,Z1358⟩,⟨(R Z2240 u108 108),(R Z6842 u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3491⟩,⟨⟨(R u12 Z575 12),(R Z5426 u112 112),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5960,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u49 Z2505 49),Z7345,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3730⟩,⟨⟨Z980,(R Z5530 u126 126),Z980,Z980⟩,⟨Z1823,Z6260,Z1823,Z1823⟩,⟨Z2731,(R Z7769 u108 108),Z2731,Z2731⟩,Z4316⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4506 u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1201,(R (R Z5658 u96 96) u112 112),Z1201,Z1201⟩,⟨(R u45 Z2090 45),Z6624,(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨(R u8 Z359 8),(R Z4627 u103 103),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1385,(R Z5774 u112 112),Z1385,Z1385⟩,⟨(R u45 Z2303 45),(R Z6975 u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3566⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z5453 u127 127),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6024,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨Z2522,Z7544,Z2522,Z2522⟩,Z3771⟩,⟨⟨(R (R u84 Z1039 84) u116 116),(R Z5551 u103 103),(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨Z1843,Z6384,Z1843,Z1843⟩,(R Z2785 u126 126),(R Z4362 u126 126)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4526 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1281 93),(R (R Z5686 u103 103) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2158,Z6723,Z2158,Z2158⟩,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z446 65),(R Z4667 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z5806 u127 127),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u45 Z2330 45),Z7120,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3619⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5479 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1736,Z6092,Z1736,Z1736⟩,⟨(R u113 Z2558 113),Z7641,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3837⟩,⟨⟨Z1096,(R (R Z5579 u112 112) u126 126),Z1096,Z1096⟩,⟨(R u109 Z1906 109),Z6449,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u128 (R u120 Z2875 120) 128),(R Z4390 u103 103)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4550 u96 96) u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1330,(R Z5718 u96 96),Z1330,Z1330⟩,⟨Z2198,Z6807,Z2198,Z2198⟩,Z3361⟩,⟨⟨Z512,(R (R Z4704 u112 112) u126 126),Z512,Z512⟩,⟨(R u93 Z1489 93),(R (R Z5845 u112 112) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z7231 u108 108),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,Z3680⟩,⟨⟨Z934,Z5509,Z934,Z934⟩,⟨Z1788,Z6184,Z1788,Z1788⟩,⟨(R u113 Z2615 113),Z7688,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3873⟩,⟨⟨Z1131,(R (R Z5603 u96 96) u112 112),Z1131,Z1131⟩,⟨Z1971,(R Z6508 u108 108),Z1971,Z1971⟩,Z2952,(R Z4427 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4435,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1143,Z5611,Z1143,Z1143⟩,⟨Z1976,Z6520,Z1976,Z1976⟩,Z2965⟩,⟨⟨(R u65 Z227 65),(R Z4559 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1345,(R (R Z5725 u96 96) u103 103),Z1345,Z1345⟩,⟨Z2211,Z6820,Z2211,Z2211⟩,Z3395⟩,⟨⟨(R u79 Z550 79),(R (R Z4730 u126 126) u127 127),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 Z1497 93),(R (R Z5862 u126 126) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7242 u116 116),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3690⟩,⟨⟨(R Z958 u20 20),Z5515,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1811,(R Z6205 u108 108),Z1811,Z1811⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z7718 u116 116),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,Z3878⟩⟩,⟨⟨⟨Z35,(R Z4469 u96 96),Z35,Z35⟩,⟨Z1184,(R Z5638 u112 112),Z1184,Z1184⟩,⟨(R u8 Z2039 8),(R Z6580 u116 116),(R u8 Z2039 8),(R u8 Z2039 8)⟩,Z3018⟩,⟨⟨Z300,(R Z4603 u112 112),Z300,Z300⟩,⟨Z1369,(R Z5756 u112 112),Z1369,Z1369⟩,⟨(R u12 Z2249 12),(R Z6857 u116 116),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3503⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z5433,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1557 29),Z5984,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2511 113),Z7493,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3756⟩,⟨⟨(R u84 Z1018 84),(R Z5535 u96 96),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1828,Z6280,Z1828,Z1828⟩,⟨Z2752,(R Z7798 u108 108),Z2752,Z2752⟩,(R Z4325 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4512 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1223 u20 20) u56 56),Z5665,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u109 Z2116 109),(R Z6648 u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u8 Z369 8),(R (R Z4642 u103 103) u126 126),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1408,(R (R Z5788 u126 126) u127 127),Z1408,Z1408⟩,⟨(R u109 Z2314 109),(R Z7017 u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3589⟩,⟨⟨(R u80 (R u79 Z757 79) 80),(R Z5458 u96 96),(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6056,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2527 49),(R Z7605 u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3797⟩,⟨⟨(R u29 Z1050 29),(R Z5559 u103 103),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1857,Z6408,Z1857,Z1857⟩,Z2804,(R Z4368 u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4531 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1299 93),(R (R Z5700 u112 112) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2171,Z6752,Z2171,Z2171⟩,Z3319⟩,⟨⟨(R u12 Z473 12),(R Z4673 u112 112),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u29 Z1473 29),(R (R Z5818 u103 103) u112 112),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2337 45),Z7147,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3641⟩,⟨⟨(R Z906 u20 20),(R (R Z5486 u103 103) u126 126),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1753,Z6124,Z1753,Z1753⟩,⟨(R u49 Z2578 49),(R Z7661 u116 116),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3848⟩,⟨⟨Z1106,Z5589,Z1106,Z1106⟩,⟨Z1937,(R Z6465 u108 108),Z1937,Z1937⟩,(R u128 (R u120 Z2886 120) 128),(R Z4414 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4440 u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1147,(R Z5617 u103 103),Z1147,Z1147⟩,⟨Z1989,Z6540,Z1989,Z1989⟩,(R u124 Z2975 124)⟩,⟨⟨Z247,(R Z4583 u126 126),Z247,Z247⟩,⟨Z1350,(R (R (R Z5731 u96 96) u103 103) u127 127),Z1350,Z1350⟩,⟨Z2230,Z6830,Z2230,Z2230⟩,Z3403⟩,⟨⟨(R u79 Z557 79),Z5419,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1502 29),Z5886,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2493 49),Z7323,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3716⟩,⟨⟨(R u84 Z967 84),(R Z5521 u96 96),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1815,Z6224,Z1815,Z1815⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z7735 u116 116),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4475,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1193,(R (R Z5646 u112 112) u127 127),Z1193,Z1193⟩,⟨(R u8 Z2048 8),Z6596,(R u8 Z2048 8),(R u8 Z2048 8)⟩,(R u124 Z3029 124)⟩,⟨⟨(R u8 Z310 8),(R Z4616 u126 126),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1376,(R Z5762 u103 103),Z1376,Z1376⟩,⟨(R u12 Z2260 12),Z6893,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3531⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z5441 u126 126),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1590 93),Z6000,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),Z7523,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3761⟩,⟨⟨(R u84 Z1026 84),(R (R Z5541 u96 96) u127 127),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1833,Z6356,Z1833,Z1833⟩,⟨(R Z2757 u56 56),(R Z7825 u108 108),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z4330⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4519 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u120 (R u84 Z1240 84) 120),(R Z5672 u103 103),(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨Z2144,(R Z6668 u116 116),Z2144,Z2144⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R Z4647 u103 103) u127 127),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1413,(R (R Z5794 u103 103) u126 126),Z1413,Z1413⟩,⟨(R u109 Z2319 109),Z7057,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3602⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5464,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6064,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2531 49),Z7634,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3810⟩,⟨⟨(R u93 Z1076 93),(R (R Z5565 u103 103) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z6424 u108 108),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,(R Z2810 u56 56),Z4373⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4535 u96 96) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1316,(R (R Z5709 u96 96) u103 103),Z1316,Z1316⟩,⟨(R Z2184 u108 108),Z6766,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3327⟩,⟨⟨(R u78 Z492 78),(R Z4687 u126 126),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u29 Z1477 29),(R (R Z5826 u103 103) u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2382,Z7177,Z2382,Z2382⟩,Z3651⟩,⟨⟨(R u84 Z922 84),(R Z5493 u127 127),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1761,(R Z6144 u108 108),Z1761,Z1761⟩,⟨(R u49 Z2588 49),(R Z7671 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3854⟩,⟨⟨Z1114,(R Z5596 u126 126),Z1114,Z1114⟩,⟨Z1946,Z6476,Z1946,Z1946⟩,Z2916,(R Z4419 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4451 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1155,(R Z5624 u127 127),Z1155,Z1155⟩,⟨Z2000,(R Z6548 u116 116),Z2000,Z2000⟩,(R u124 Z2988 124)⟩,⟨⟨(R u8 Z260 8),(R Z4589 u103 103),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1355,(R (R Z5738 u96 96) u112 112),Z1355,Z1355⟩,⟨(R Z2237 u108 108),Z6839,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3437⟩,⟨⟨(R u12 Z569 12),(R Z5423 u103 103),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1509 29),Z5942,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2499 49),(R Z7336 u108 108),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3725⟩,⟨⟨(R u84 Z971 84),Z5525,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1820,Z6248,Z1820,Z1820⟩,⟨(R u113 Z2713 113),(R (R Z7748 u108 108) u116 116),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4494 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1198,(R (R Z5655 u96 96) u103 103),Z1198,Z1198⟩,⟨Z2083,Z6612,Z2083,Z2083⟩,(R Z3051 u127 127)⟩,⟨⟨(R u8 Z354 8),(R Z4622 u103 103),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1382,(R Z5769 u112 112),Z1382,Z1382⟩,⟨(R u45 Z2299 45),Z6951,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3546⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z5448,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R Z1628 u64 64),Z6012,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2519 113),Z7541,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3765⟩,⟨⟨(R u84 Z1036 84),Z5545,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1837,(R Z6376 u108 108),Z1837,Z1837⟩,(R u120 Z2772 120),(R Z4350 u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4523 u96 96) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1261 29),(R Z5679 u127 127),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2153,Z6696,Z2153,Z2153⟩,(R Z3182 u64 64)⟩,⟨⟨Z429,(R Z4655 u112 112),Z429,Z429⟩,⟨(R u12 Z1425 12),(R Z5801 u127 127),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2325 109),Z7107,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3616⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5472 u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1730,(R Z6076 u108 108),Z1730,Z1730⟩,⟨(R u113 Z2555 113),Z7638,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3821⟩,⟨⟨(R u93 Z1088 93),(R Z5572 u112 112),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u45 Z1880 45),Z6436,(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R u128 (R u120 Z2868 120) 128),(R Z4379 u96 96)⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),(R (R Z4547 u96 96) u126 126),(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1327,(R (R Z5715 u96 96) u126 126),Z1327,Z1327⟩,⟨(R Z2188 u108 108),Z6771,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3335⟩,⟨⟨(R u78 Z504 78),(R (R Z4701 u112 112) u126 126),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u93 Z1485 93),(R (R (R Z5837 u103 103) u126 126) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2393 45),Z7207,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3674⟩,⟨⟨Z926,(R (R Z5501 u112 112) u126 126),Z926,Z926⟩,⟨Z1770,Z6164,Z1770,Z1770⟩,⟨(R u113 Z2612 113),(R Z7676 u116 116),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3861⟩,⟨⟨Z1120,(R (R Z5600 u96 96) u103 103),Z1120,Z1120⟩,⟨Z1962,Z6496,Z1962,Z1962⟩,(R u113 Z2934 113),Z4424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4464 u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1167,(R (R Z5631 u103 103) u127 127),Z1167,Z1167⟩,⟨Z2032,Z6564,Z2032,Z2032⟩,Z3011⟩,⟨⟨(R u78 Z290 78),Z4593,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1359,(R (R (R Z5746 u96 96) u112 112) u127 127),Z1359,Z1359⟩,⟨Z2241,Z6848,Z2241,Z2241⟩,Z3493⟩,⟨⟨(R u12 Z579 12),(R Z5429 u126 126),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5964,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2506 113),(R Z7346 u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3733⟩,⟨⟨Z981,(R Z5531 u127 127),Z981,Z981⟩,⟨Z1824,Z6264,Z1824,Z1824⟩,⟨Z2734,(R Z7770 u116 116),Z2734,Z2734⟩,Z4319⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4507 u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1203,(R (R Z5661 u96 96) u126 126),Z1203,Z1203⟩,⟨(R u45 Z2095 45),(R (R Z6632 u108 108) u116 116),(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨(R u8 Z360 8),(R (R Z4629 u103 103) u112 112),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1386,(R Z5777 u126 126),Z1386,Z1386⟩,⟨(R u45 Z2305 45),(R Z6985 u108 108),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3572⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R Z5454 u96 96),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6033,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),Z7559,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3773⟩,⟨⟨(R (R u84 Z1040 84) u116 116),Z5552,(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨Z1844,Z6388,Z1844,Z1844⟩,Z2787,(R Z4363 u126 126)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4527 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1286 93),(R Z5688 u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2159,Z6736,Z2159,Z2159⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z455 u77 77),(R Z4668 u126 126),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R Z5809 u112 112) u126 126),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u45 Z2331 45),(R Z7122 u116 116),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3620⟩,⟨⟨Z883,(R Z5480 u127 127),Z883,Z883⟩,⟨Z1749,Z6104,Z1749,Z1749⟩,⟨(R Z2574 u116 116),Z7644,(R Z2574 u116 116),(R Z2574 u116 116)⟩,Z3842⟩,⟨⟨Z1099,(R (R Z5580 u112 112) u127 127),Z1099,Z1099⟩,⟨(R u109 Z1917 109),Z6452,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u120 Z2876 120),Z4396⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4551 u96 96) u127 127),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1336,(R Z5719 u96 96),Z1336,Z1336⟩,⟨Z2199,Z6809,Z2199,Z2199⟩,Z3363⟩,⟨⟨(R u12 Z515 12),(R (R Z4705 u112 112) u127 127),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1490 93),(R (R Z5846 u112 112) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2456 u64 64),Z7235,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3682⟩,⟨⟨Z936,(R Z5510 u96 96),Z936,Z936⟩,⟨Z1789,Z6188,Z1789,Z1789⟩,⟨(R u113 Z2616 113),(R Z7698 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3874⟩,⟨⟨Z1139,(R (R Z5606 u96 96) u126 126),Z1139,Z1139⟩,⟨Z1972,(R Z6509 u116 116),Z1972,Z1972⟩,Z2953,(R Z4428 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26717 ok26717)
