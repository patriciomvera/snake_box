import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s24581 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94562496806956) (lf 57349) (lf 57349)) (node (lf 1433647) (lf 1135043457217167406) (lf 1433647) (lf 1433647)) (node (lf 7449747471) (lf 5239505895649074839560) (lf 7449747471) (lf 7449747471)) (lf 136905641205941)) (node (node (lf 1122439) (lf 16644595776) (lf 1122439) (lf 1122439)) (node (lf 9002839869819446395028) (lf 117654187327552) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 7674521152677973508110) (lf 135804116066455) (lf 135804116066455)) (lf 1148555360443547838)) (node (node (lf 14295408787) (lf 1144009971319816220) (lf 14295408787) (lf 14295408787)) (node (lf 4094074925) (lf 1130517864806744072) (lf 4094074925) (lf 4094074925)) (node (lf 106994141370981130044981282) (lf 7674593214670058078230) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522863)) (node (node (lf 56628540203047) (lf 954857684640202796) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166964805) (lf 1130511269750145062) (lf 48933166964805) (lf 48933166964805)) (node (lf 59930564993069) (lf 9076626843361478115376) (lf 59930564993069) (lf 59930564993069)) (lf 3162467))) (node (node (node (lf 1204363) (lf 954858784151855150) (lf 1204363) (lf 1204363)) (node (lf 131403384938639) (lf 9371900851529957670964) (lf 131403384938639) (lf 131403384938639)) (node (lf 794705) (lf 7674728314962298044424) (lf 794705) (lf 794705)) (lf 136905775538391)) (node (node (lf 42334217805837) (lf 954875276826345539) (lf 42334217805837) (lf 42334217805837)) (node (lf 135801968418967) (lf 963880277863219272) (lf 135801968418967) (lf 135801968418967)) (node (lf 778315) (lf 6789194530728616263694) (lf 778315) (lf 778315)) (lf 3449251)) (node (node (lf 14429642899) (lf 117653516058652) (lf 14429642899) (lf 14429642899)) (node (lf 12819292335) (lf 882782501033508876) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 7231952421693516349462) (lf 7852597349) (lf 7852597349)) (lf 3408193)) (node (node (lf 11208532105) (lf 1117010366875484204) (lf 11208532105) (lf 11208532105)) (node (lf 48933703852041) (lf 138000521166896) (lf 48933703852041) (lf 48933703852041)) (node (lf 16980484269) (lf 7674728341350577111096) (lf 16980484269) (lf 16980484269)) (lf 3482023))) (node (node (node (lf 9463472261) (lf 98962489499700) (lf 9463472261) (lf 9463472261)) (node (lf 1450157) (lf 900819987475267638) (lf 1450157) (lf 1450157)) (node (lf 8929188018558074372242) (lf 7231799293808627335180) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 9150697582724241866934)) (node (node (lf 95667109314694) (lf 136353803845699) (lf 95667109314694) (lf 95667109314694)) (node (lf 1515703) (lf 1135043459230433356) (lf 1515703) (lf 1515703)) (node (lf 1810525) (lf 8781541969884674048014) (lf 1810525) (lf 1810525)) (lf 3195157)) (node (node (lf 10478020865789331144716) (lf 1144030862041055260) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1663171) (lf 1130511268139532302) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 8781587010278994346006) (lf 7449944167) (lf 7449944167)) (lf 3391821)) (node (node (lf 11745468587) (lf 7527091332868290822190) (lf 11745468587) (lf 11745468587)) (node (lf 5167996939) (lf 138001863475268) (lf 5167996939) (lf 5167996939)) (node (lf 16040943791) (lf 1062957271447437380) (lf 16040943791) (lf 16040943791)) (lf 3383707))) (node (node (node (lf 2617434119) (lf 112161125400640) (lf 2617434119) (lf 2617434119)) (node (lf 31339638464533) (lf 963880277192015936) (lf 31339638464533) (lf 31339638464533)) (node (lf 990909030104334484) (lf 882782498684698636) (lf 990909030104334484) (lf 990909030104334484)) (lf 2056435)) (node (node (lf 1204243) (lf 139654620758083) (lf 1204243) (lf 1204243)) (node (lf 1564861) (lf 1144050659156279382) (lf 1564861) (lf 1564861)) (node (lf 6510338135) (lf 891794095985967124) (lf 6510338135) (lf 6510338135)) (lf 3326245)) (node (node (lf 1351717) (lf 1116988376642601004) (lf 1351717) (lf 1351717)) (node (lf 7822338331541218279556) (lf 1130538756333289492) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108016365720617126) (lf 8707800041680603316260) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3178841)) (node (node (lf 90673421184014633310388236) (lf 900815589428756526) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130306155323589) (lf 1130534362313244752) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577896691) (lf 9076897092324469669996) (lf 16577896691) (lf 16577896691)) (lf 117653516083228)))) (node (node (node (node (lf 286727) (lf 954857684640227372) (lf 286727) (lf 286727)) (node (lf 61026049777679) (lf 954862082686713908) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322920488879407054918) (lf 7674476113383164837896) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 139104664330421)) (node (node (lf 1646729) (lf 139648916504640) (lf 1646729) (lf 1646729)) (node (lf 31339772796951) (lf 16643784768) (lf 31339772796951) (lf 31339772796951)) (node (lf 1108003719927611542) (lf 7231862345302922264590) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8523849793)) (node (node (lf 954862087049461892) (lf 963869282075574300) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8389107757) (lf 1130534357481406472) (lf 8389107757) (lf 8389107757)) (node (lf 1876163) (lf 8781397859094644441110) (lf 1876163) (lf 1876163)) (lf 3424565)) (node (node (lf 10847144912192639614982) (lf 1135001672419377196) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874311) (lf 137999850209318) (lf 57729796874311) (lf 57729796874311)) (node (lf 13429788191944845590604) (lf 7674737344151785357360) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3178857))) (node (node (node (lf 7158066364012550996100) (lf 107214061436974) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8781442908838841073806) (lf 136351522226228) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6510223433) (lf 891787498916200456) (lf 6510223433) (lf 6510223433)) (lf 140204444672183)) (node (node (lf 112159649513604) (lf 136353132675139) (lf 112159649513604) (lf 112159649513604)) (node (lf 9076653869361651925158) (lf 1144024264971386952) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608356753915930) (lf 792711605648752654) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3383707)) (node (node (lf 1237141) (lf 139646432968732) (lf 1237141) (lf 1237141)) (node (lf 17114325167) (lf 76974069055500) (lf 17114325167) (lf 17114325167)) (node (lf 7315693637) (lf 7674728322658879438870) (lf 7315693637) (lf 7315693637)) (lf 3522881)) (node (node (lf 12416589989) (lf 1144008871808598060) (lf 12416589989) (lf 12416589989)) (node (lf 114912455614661) (lf 1130538758212337712) (lf 114912455614661) (lf 114912455614661)) (node (lf 130307497500845) (lf 891813887195267128) (lf 130307497500845) (lf 130307497500845)) (lf 3252619))) (node (node (node (lf 11074117765) (lf 1144013272338382900) (lf 11074117765) (lf 11074117765)) (node (lf 7717969971) (lf 9371900852629469298742) (lf 7717969971) (lf 7717969971)) (node (lf 64327403610181) (lf 7305703363693911605260) (lf 64327403610181) (lf 64327403610181)) (lf 16712122612)) (node (node (lf 3288457225) (lf 16643784771) (lf 3288457225) (lf 3288457225)) (node (lf 16711622837) (lf 9298122900026426048596) (lf 16711622837) (lf 16711622837)) (node (lf 6510321693) (lf 78072305614862) (lf 6510321693) (lf 6510321693)) (lf 3326231)) (node (node (lf 85837127663780156267462668) (lf 1144031961552699420) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 55531042086981) (lf 1130534357884059662) (lf 55531042086981) (lf 55531042086981)) (node (lf 7986864231) (lf 7674593222366639472676) (lf 7986864231) (lf 7986864231)) (lf 3408207)) (node (node (lf 15772016811) (lf 1116992774823395374) (lf 15772016811) (lf 15772016811)) (node (lf 1053954476615417994) (lf 1130538759554515012) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 140203773452463) (lf 936857581124190278) (lf 140203773452463) (lf 140203773452463)) (lf 3244417))) (node (node (node (lf 10134560903) (lf 116559171977280) (lf 10134560903) (lf 10134560903)) (node (lf 93091568025198314593337380) (lf 1144024264971190336) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106587207) (lf 76972793987084) (lf 48934106587207) (lf 48934106587207)) (lf 114852565098911132447113276)) (node (node (lf 12013707411) (lf 94562295316508) (lf 12013707411) (lf 12013707411)) (node (lf 1564851) (lf 1144052852273938528) (lf 1564851) (lf 1564851)) (node (lf 8523604055) (lf 6125057705276382412822) (lf 8523604055) (lf 8523604055)) (lf 3260711)) (node (node (lf 10773348927598900822020) (lf 810742495222071340) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630279) (lf 1130511268676403222) (lf 1630279) (lf 1630279)) (node (lf 197919140266056) (lf 90166933520420) (lf 197919140266056) (lf 197919140266056)) (lf 3359067)) (node (node (lf 97318390243469) (lf 1117004869451481134) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960629957) (lf 138004682096728) (lf 130306960629957) (lf 130306960629957)) (lf 9224480056519836713138) (lf 16644333596)))) (node (node (node (node (lf 1138821) (lf 107213927219244) (lf 1138821) (lf 1138821)) (node (lf 91277957943850287122169870) (lf 1135006070465888308) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12322920488879407022094) (lf 6124994647185017716744) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 9298262528114529304756)) (node (node (lf 11476787339) (lf 918844288233209928) (lf 11476787339) (lf 11476787339)) (node (lf 65424767508503) (lf 139654620758080) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106603593) (lf 7231871352502177021966) (lf 48934106603593) (lf 48934106603593)) (lf 211114689265728)) (node (node (lf 10256777044238822162438) (lf 1144013269854748700) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16980091053) (lf 666609718919331852) (lf 16980091053) (lf 16980091053)) (node (lf 1892547) (lf 7305703369191469744150) (lf 1892547) (lf 1892547)) (lf 3211577)) (node (node (lf 12282290311) (lf 9371846803936382615596) (lf 12282290311) (lf 12282290311)) (node (lf 57729259986953) (lf 1130538757541249062) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726093) (lf 9002902917461288992816) (lf 15906726093) (lf 15906726093)) (lf 3309929))) (node (node (node (lf 2483101701) (lf 1144009973803499566) (lf 2483101701) (lf 2483101701)) (node (lf 35737416622125) (lf 1144050656874577972) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839167571) (lf 74773770731528) (lf 5839167571) (lf 5839167571)) (lf 140204310421719)) (node (node (lf 1171471) (lf 963886881576763476) (lf 1171471) (lf 1171471)) (node (lf 1515577) (lf 954875277631717452) (lf 1515577) (lf 1515577)) (node (lf 2056413) (lf 882783598196326414) (lf 2056413) (lf 2056413)) (lf 3293449)) (node (node (lf 1515671) (lf 963882476215304220) (lf 1515671) (lf 1515671)) (node (lf 4362543153) (lf 1098955283147685900) (lf 4362543153) (lf 4362543153)) (node (lf 16443613413) (lf 9002893895968383074326) (lf 16443613413) (lf 16443613413)) (lf 3260741)) (node (node (lf 101166882275492) (lf 810743594733699118) (lf 101166882275492) (lf 101166882275492)) (node (lf 114362699792580) (lf 138001058037816) (lf 114362699792580) (lf 114362699792580)) (node (lf 69826438324271) (lf 101162049798200) (lf 69826438324271) (lf 69826438324271)) (lf 3187075))) (node (node (node (lf 13221798021) (lf 100066497658934) (lf 13221798021) (lf 13221798021)) (node (lf 12282388627) (lf 9371909859828724056118) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632900) (lf 8707655913298387664908) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16712122552)) (node (node (lf 5435924489) (lf 138546787385411) (lf 5435924489) (lf 5435924489)) (node (lf 499763) (lf 1144030862041153620) (lf 499763) (lf 499763)) (node (lf 8389369933) (lf 7674521155976508391444) (lf 8389369933) (lf 8389369933)) (lf 3473693)) (node (node (lf 122058542596238) (lf 138555109113884) (lf 122058542596238) (lf 122058542596238)) (node (lf 97926681079912863791333380) (lf 1130500273425743892) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798631) (lf 7305793448880598712356) (lf 7986798631) (lf 7986798631)) (lf 3539279)) (node (node (lf 26941055131685) (lf 918829986595995694) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928551661581) (lf 108859906392134) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040730801) (lf 9076861042636729712710) (lf 16040730801) (lf 16040730801)) (lf 100066497314844))) (node (node (node (lf 11208351879) (lf 117660831105088) (lf 11208351879) (lf 11208351879)) (node (lf 101716973625493) (lf 136353132675136) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426780905495) (lf 7231790287708884205582) (lf 65426780905495) (lf 65426780905495)) (lf 1139548160517701820)) (node (node (lf 1220629) (lf 136350984929308) (lf 1220629) (lf 1220629)) (node (lf 2056371) (lf 1130480481410842632) (lf 2056371) (lf 2056371)) (node (lf 2089183) (lf 7305649325995941199894) (lf 2089183) (lf 2089183)) (lf 3375405)) (node (node (lf 12148056197) (lf 9297969755648862617644) (lf 12148056197) (lf 12148056197)) (node (lf 127008023060679) (lf 137998776467478) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315742763) (lf 882796793409601574) (lf 7315742763) (lf 7315742763)) (lf 3539291)) (node (node (lf 130303739076749) (lf 9371900848231422787630) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 138005084799080) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 136905641320661) (lf 139646432731164)))) (node (node (node (node (lf 1138823) (lf 1144008871808360492) (lf 1138823) (lf 1138823)) (node (lf 131403519221903) (lf 918833286473154612) (lf 131403519221903) (lf 131403519221903)) (node (lf 6510223437) (lf 6789194527430081380360) (lf 6510223437) (lf 6510223437)) (lf 69826975031351)) (node (node (lf 3020005387) (lf 109964249792584) (lf 3020005387) (lf 3020005387)) (node (lf 93696104730989123407855638) (lf 954873078608461896) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761939) (lf 747675610448707598) (lf 761939) (lf 761939)) (lf 3285391)) (node (node (lf 1499287) (lf 1144014369366392860) (lf 1499287) (lf 1499287)) (node (lf 8523358271) (lf 1130494775330652172) (lf 8523358271) (lf 8523358271)) (node (lf 1990819) (lf 8707655918795945803798) (lf 1990819) (lf 1990819)) (lf 3473723)) (node (node (lf 127005875364007) (lf 9371864818334892130348) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745221) (lf 891809487940616219) (lf 57730333745221) (lf 57730333745221)) (node (lf 16980484325) (lf 96764003287088) (lf 16980484325) (lf 16980484325)) (lf 3244397))) (node (node (node (lf 4630618117) (lf 918833285130903604) (lf 4630618117) (lf 4630618117)) (node (lf 1369129474381430828) (lf 136351656181814) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16309199059) (lf 7231790286609372577804) (lf 16309199059) (lf 16309199059)) (lf 140204310192311)) (node (node (lf 122887) (lf 1135023662652096579) (lf 122887) (lf 122887)) (node (lf 171528109367350) (lf 9371909871923351961676) (lf 171528109367350) (lf 171528109367350)) (node (lf 1728715) (lf 7674737325460087685134) (lf 1728715) (lf 1728715)) (lf 3408145)) (node (node (lf 101165137297544) (lf 1144026463994478620) (lf 101165137297544) (lf 101165137297544)) (node (lf 614467) (lf 1130485979371716622) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 8707754997987748134934) (lf 16443547813) (lf 16443547813)) (lf 3293511)) (node (node (lf 101166882259080) (lf 9297969756748374245422) (lf 101166882259080) (lf 101166882259080)) (node (lf 114362699776136) (lf 1130537659237564472) (lf 114362699776136) (lf 114362699776136)) (node (lf 7449927727) (lf 891820485338775620) (lf 7449927727) (lf 7449927727)) (lf 3473789))) (node (node (node (lf 2617319431) (lf 1144014371850010678) (lf 2617319431) (lf 2617319431)) (node (lf 1482805) (lf 1135043457754038326) (lf 1482805) (lf 1482805)) (node (lf 121510330671253) (lf 8707691942095406694412) (lf 121510330671253) (lf 121510330671253)) (lf 1040507)) (node (node (lf 1225023080049508360) (lf 139646433230915) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1007679) (lf 136353803927638) (lf 1007679) (lf 1007679)) (node (lf 16980353237) (lf 7305793440084505690132) (lf 16980353237) (lf 16980353237)) (lf 3195173)) (node (node (lf 1351843) (lf 6715398563727063498796) (lf 1351843) (lf 1351843)) (node (lf 112713432342661) (lf 1130517865612050452) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911015) (lf 891802892078989348) (lf 16040911015) (lf 16040911015)) (lf 3539285)) (node (node (lf 59926672416781) (lf 136351119310894) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724082885) (lf 1130537660177088582) (lf 114912724082885) (lf 114912724082885)) (node (lf 15973613744) (lf 130849266532440) (lf 15973613744) (lf 15973613744)) (lf 112161125400604))) (node (node (node (lf 13356032135) (lf 13087014976) (lf 13356032135) (lf 13356032135)) (node (lf 134702322458773) (lf 116554675683392) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116164807) (lf 6124994650483552600078) (lf 135804116164807) (lf 135804116164807)) (lf 8523735135)) (node (node (lf 46732801122309) (lf 95661806960668) (lf 46732801122309) (lf 46732801122309)) (node (lf 4362575925) (lf 1130500272620437512) (lf 4362575925) (lf 4362575925)) (node (lf 843877) (lf 8781388851895389683734) (lf 843877) (lf 843877)) (lf 3359023)) (node (node (lf 125906229502117) (lf 1116992774689177644) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 1130538756467507222) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9224444023324234301610) (lf 91266445148198) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473761)) (node (node (lf 8707655931444491223180) (lf 9371909855430677545006) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898083468) (lf 1108015258960576620) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 139104933028069) (lf 810742501865848876))))) (node (node (node (node (node (lf 90117) (lf 107213926957100) (lf 90117) (lf 90117)) (node (lf 26941189316623) (lf 1144050656471924782) (lf 26941189316623) (lf 26941189316623)) (node (lf 7449698375) (lf 6493884492663606050824) (lf 7449698375) (lf 7449698375)) (lf 136905641074869)) (node (node (lf 13490004103) (lf 138549404860480) (lf 13490004103) (lf 13490004103)) (node (lf 9002857885867424645268) (lf 136353803845696) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568553951430) (lf 675618016410648590) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1148555359906676926)) (node (node (lf 12147925125) (lf 819754091852234780) (lf 12147925125) (lf 12147925125)) (node (lf 4094074909) (lf 137997836812296) (lf 4094074909) (lf 4094074909)) (node (lf 1892581) (lf 747680007421476886) (lf 1892581) (lf 1892581)) (lf 3178801)) (node (node (lf 10846928735012479320070) (lf 963864884029161516) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729259987013) (lf 1130512369261789222) (lf 57729259987013) (lf 57729259987013)) (node (lf 68726792429613) (lf 7305793455477668479024) (lf 68726792429613) (lf 68726792429613)) (lf 3195235))) (node (node (node (lf 1335435) (lf 963865988708352046) (lf 1335435) (lf 1335435)) (node (lf 131404458745999) (lf 963869282746941492) (lf 131404458745999) (lf 131404458745999)) (node (lf 53331750395977) (lf 882780299661443080) (lf 53331750395977) (lf 53331750395977)) (lf 136905775538359)) (node (node (lf 112711552835723) (lf 112161125564492) (lf 112711552835723) (lf 112711552835723)) (node (lf 135802505322663) (lf 9298122893429356281928) (lf 135802505322663) (lf 135802505322663)) (node (lf 778267) (lf 7231916388498450808846) (lf 778267) (lf 778267)) (lf 3482023)) (node (node (lf 12282159239) (lf 6442975260) (lf 12282159239) (lf 12282159239)) (node (lf 1564855) (lf 1130511268005314572) (lf 1564855) (lf 1564855)) (node (lf 7047258181) (lf 7674674279463350894614) (lf 7047258181) (lf 7047258181)) (lf 3440961)) (node (node (lf 12416589991) (lf 9371909854331165917228) (lf 12416589991) (lf 12416589991)) (node (lf 57729796874249) (lf 138000521297968) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906480301) (lf 882806687940509752) (lf 15906480301) (lf 15906480301)) (lf 3359091))) (node (node (node (lf 11074084997) (lf 107214464090164) (lf 11074084997) (lf 11074084997)) (node (lf 1466419) (lf 918834385984782390) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 7674584201973245181964) (lf 1744981) (lf 1744981)) (lf 9372063017957162926262)) (node (node (lf 1006739465) (lf 1135024762163740739) (lf 1006739465) (lf 1006739465)) (node (lf 16711622839) (lf 1144050658485190732) (lf 16711622839) (lf 16711622839)) (node (lf 6510321749) (lf 9076689875064563744782) (lf 6510321749) (lf 6510321749)) (lf 3277077)) (node (node (lf 10478164980977407000588) (lf 117654187327516) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1728707) (lf 1130512367651176462) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 9002947939163911618582) (lf 7986815079) (lf 7986815079)) (lf 3457357)) (node (node (lf 11611234443) (lf 7822239238048180518958) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 1130533261996294212) (lf 15772262603) (lf 15772262603)) (node (lf 17114718439) (lf 1071964470836396100) (lf 17114718439) (lf 17114718439)) (lf 3408255))) (node (node (node (lf 4764917767) (lf 112155286855744) (lf 4764917767) (lf 4764917767)) (node (lf 64325255864357) (lf 109957605818432) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269653364884) (lf 891789697939456012) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2056427)) (node (node (lf 1543675923) (lf 1144052854756982908) (lf 1543675923) (lf 1543675923)) (node (lf 1548467) (lf 9372081014206750490710) (lf 1548467) (lf 1548467)) (node (lf 794719) (lf 891794097059708948) (lf 794719) (lf 794719)) (lf 3162407)) (node (node (lf 29140078338053) (lf 9297942734051098345516) (lf 29140078338053) (lf 29140078338053)) (node (lf 8412634141899923931268) (lf 1130494776001740822) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 197919140266084) (lf 8781587017975575740452) (lf 197919140266084) (lf 197919140266084)) (lf 3211609)) (node (node (lf 90673421238059478307651596) (lf 1117002670428192814) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724033677) (lf 1130538760359821392) (lf 114912724033677) (lf 114912724033677)) (lf 16443662515) (lf 10939531292)))) (node (node (node (node (lf 548871) (lf 963864884029186092) (lf 548871) (lf 548871)) (node (lf 91276186993368266130636814) (lf 963869282075672628) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12322848423588385046542) (lf 6493893499862860808200) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 134705544077493)) (node (node (lf 1138699) (lf 139646432993344) (lf 1138699) (lf 1138699)) (node (lf 65424767508531) (lf 138546787385408) (lf 65424767508531) (lf 65424767508531)) (node (lf 1108007568553853078) (lf 7305649321597894688782) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8523620417)) (node (node (lf 1237015) (lf 98962489376796) (lf 1237015) (lf 1237015)) (node (lf 8389107741) (lf 1130537656016338952) (lf 8389107741) (lf 8389107741)) (node (lf 1876131) (lf 9002758787979561713686) (lf 1876131) (lf 1876131)) (lf 3359031)) (node (node (lf 12282355879) (lf 1144008871808335916) (lf 12282355879) (lf 12282355879)) (node (lf 44535120453641) (lf 1130533259983028262) (lf 44535120453641) (lf 44535120453641)) (node (lf 13429788191944845590572) (lf 891809489148756016) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3211625))) (node (node (node (lf 1089541) (lf 136351120121902) (lf 1089541) (lf 1089541)) (node (lf 8781505959783715651726) (lf 1135006070466150452) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027432137) (lf 891787499989942280) (lf 14027432137) (lf 14027432137)) (lf 136905775440087)) (node (node (lf 918828891447050372) (lf 1144026466477916236) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9076653869361651925142) (lf 1135043458961997896) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827037) (lf 7231952417295469838350) (lf 1827037) (lf 1827037)) (lf 3178761)) (node (node (lf 10134659209) (lf 109957605818396) (lf 10134659209) (lf 10134659209)) (node (lf 2089151) (lf 137998105247756) (lf 2089151) (lf 2089151)) (node (lf 7315693605) (lf 882787996242837526) (lf 7315693605) (lf 7315693605)) (lf 3547567)) (node (node (lf 11879620745) (lf 1135043457082949676) (lf 11879620745) (lf 11879620745)) (node (lf 110514274869385) (lf 1130511270958104632) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127393965) (lf 891813888269008952) (lf 139104127393965) (lf 139104127393965)) (lf 3277175))) (node (node (node (lf 13221601413) (lf 1144013269854871604) (lf 13221601413) (lf 13221601413)) (node (lf 12282405043) (lf 963870382258569270) (lf 12282405043) (lf 12282405043)) (node (lf 48933972254741) (lf 7674638245168773726220) (lf 48933972254741) (lf 48933972254741)) (lf 136905708437688)) (node (node (lf 5435940873) (lf 16644595808) (lf 5435940873) (lf 5435940873)) (node (lf 16711622837) (lf 9371909876321398472788) (lf 16711622837) (lf 16711622837)) (node (lf 6241820749) (lf 9076861011850404134926) (lf 6241820749) (lf 6241820749)) (lf 3375389)) (node (node (lf 1237135) (lf 16643784732) (lf 1237135) (lf 1237135)) (node (lf 46734412128261) (lf 1130537656418992142) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449927751) (lf 7674638258362913259556) (lf 7449927751) (lf 7449927751)) (lf 3440975)) (node (node (lf 15771984011) (lf 9297978763947629002798) (lf 15771984011) (lf 15771984011)) (node (lf 1679437) (lf 936857582399258694) (lf 1679437) (lf 1679437)) (node (lf 1144045712696983726) (lf 8781587036667273412678) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3342721))) (node (node (node (lf 11208302727) (lf 116553870237760) (lf 11208302727) (lf 11208302727)) (node (lf 93091568025198314593337364) (lf 954875276826345536) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254343) (lf 9076861010750892507148) (lf 65426915254343) (lf 65426915254343)) (lf 1139548161054703836)) (node (node (lf 14161191059) (lf 918828887084204060) (lf 14161191059) (lf 14161191059)) (node (lf 1564843) (lf 1144052860461236348) (lf 1564843) (lf 1564843)) (node (lf 1040479) (lf 6493992586751244533782) (lf 1040479) (lf 1040479)) (lf 3309863)) (node (node (lf 12148121765) (lf 7822230229749414133804) (lf 12148121765) (lf 12148121765)) (node (lf 5839069255) (lf 1130512368188047382) (lf 5839069255) (lf 5839069255)) (node (lf 197919140249672) (lf 9076861023945032040484) (lf 197919140249672) (lf 197919140249672)) (lf 3391835)) (node (node (lf 130304007577765) (lf 9371864819434403758126) (lf 130304007577765) (lf 130304007577765)) (node (lf 121509793800333) (lf 138005219033176) (lf 121509793800333) (lf 121509793800333)) (lf 2007157) (lf 16643547164)))) (node (node (node (node (lf 1204357) (lf 136350985904172) (lf 1204357) (lf 1204357)) (node (lf 91277957943850287122137102) (lf 1144013269854847028) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12322920488879004368910) (lf 7305586267904576503816) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 9298276040562678857908)) (node (node (lf 13624270987) (lf 954873085252239432) (lf 13624270987) (lf 13624270987)) (node (lf 65424633159703) (lf 1144052852273938496) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348809) (lf 7305658328797149446158) (lf 53332287348809) (lf 53332287348809)) (lf 3187075)) (node (node (lf 1252047979033059334) (lf 100059853537308) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 138551150149804) (lf 1130484879725854732) (lf 138551150149804) (lf 138551150149804)) (node (lf 1990891) (lf 7674638250666331865110) (lf 1990891) (lf 1990891)) (lf 3277113)) (node (node (lf 15503646887) (lf 7896125292435443646508) (lf 15503646887) (lf 15503646887)) (node (lf 48933703852101) (lf 828759096714264624) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726061) (lf 9076689893756261417008) (lf 15906726061) (lf 15906726061)) (lf 3342697))) (node (node (node (lf 4630585349) (lf 98966985769012) (lf 4630585349) (lf 4630585349)) (node (lf 3288719405) (lf 9372080995515052818484) (lf 3288719405) (lf 3288719405)) (node (lf 5704933395) (lf 9076861008551869251592) (lf 5704933395) (lf 5704933395)) (lf 140204310421687)) (node (node (lf 3154239499) (lf 116559172075604) (lf 3154239499) (lf 3154239499)) (node (lf 35737953558581) (lf 9371900864724097204300) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827027) (lf 882783599270068238) (lf 1827027) (lf 1827027)) (lf 3326217)) (node (node (lf 1220745) (lf 112156629106716) (lf 1220745) (lf 1220745)) (node (lf 11806208975238779568176) (lf 1130537656284774412) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906676933) (lf 7674737329858134196246) (lf 15906676933) (lf 15906676933)) (lf 3293509)) (node (node (lf 96768164659336) (lf 7822230230848925761582) (lf 96768164659336) (lf 96768164659336)) (node (lf 936859236700815496) (lf 138001058168888) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449960495) (lf 9076861034940148318264) (lf 7449960495) (lf 7449960495)) (lf 3219847))) (node (node (node (lf 1105927) (lf 100062001127478) (lf 1105927) (lf 1105927)) (node (lf 16308953267) (lf 136351656443958) (lf 16308953267) (lf 16308953267)) (node (lf 102762089264516544363790356) (lf 9076590794773249785868) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16712106168)) (node (node (lf 5436219405) (lf 138551552344160) (lf 5436219405) (lf 5436219405)) (node (lf 499755) (lf 1135043459767304276) (lf 499755) (lf 499755)) (node (lf 6241755165) (lf 675621314945531924) (lf 6241755165) (lf 6241755165)) (lf 3490077)) (node (node (lf 303139) (lf 139654620758044) (lf 303139) (lf 303139)) (node (lf 97926681115941660810297348) (lf 1130504671472320532) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6912794663) (lf 7674728330355460833316) (lf 6912794663) (lf 6912794663)) (lf 3375445)) (node (node (lf 24741897609229) (lf 954858784151830574) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344237589254090412032012) (lf 138001997692998) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906513073) (lf 114356189331536) (lf 15906513073) (lf 15906513073)) (lf 10939269148))) (node (node (node (lf 13355835527) (lf 6442975267) (lf 13355835527) (lf 13355835527)) (node (lf 134702591025317) (lf 1135019264605519936) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151174) (lf 7305577264003856629774) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 9335178535360133824700)) (node (node (lf 46731190509587) (lf 1144008871808172060) (lf 46731190509587) (lf 46731190509587)) (node (lf 2056363) (lf 1130481580922486792) (lf 2056363) (lf 2056363)) (node (lf 6510338137) (lf 7674584207470803320854) (lf 6510338137) (lf 6510338137)) (lf 3391789)) (node (node (lf 15369412773) (lf 9371756731943835041836) (lf 15369412773) (lf 15369412773)) (node (lf 1035945575462789314) (lf 1130533258909286422) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040960235) (lf 7674737338654227218470) (lf 16040960235) (lf 16040960235)) (lf 3318163)) (node (node (lf 130304812884109) (lf 963865984212058158) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707800064226900869260) (lf 138005219033192) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 136905641320629) (lf 139648916504604)))) (node (node (node (node (lf 1204359) (lf 819750794189783086) (lf 1204359) (lf 1204359)) (node (lf 96218744414351) (lf 1117004869854134324) (lf 96218744414351) (lf 96218744414351)) (node (lf 663629) (lf 7674638242969750470664) (lf 663629) (lf 663629)) (lf 13798732086116386390070)) (node (node (lf 3020136461) (lf 136352864206915) (lf 3020136461) (lf 3020136461)) (node (lf 135802102669479) (lf 1117009269242888264) (lf 135802102669479) (lf 135802102669479)) (node (lf 761931) (lf 8707610878401625505806) (lf 761931) (lf 761931)) (lf 3293443)) (node (node (lf 1761431) (lf 109955995140124) (lf 1761431) (lf 1761431)) (node (lf 4228309039) (lf 792710508485935116) (lf 4228309039) (lf 4228309039)) (node (lf 8929278100447367282850) (lf 8781442895090918227990) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3506491)) (node (node (lf 8486322024707295297670) (lf 954857685445673004) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166948361) (lf 891809491497566256) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676941) (lf 1107982273275953200) (lf 15906676941) (lf 15906676941)) (lf 3309933))) (node (node (node (lf 2483200005) (lf 954862082686738484) (lf 2483200005) (lf 2483200005)) (node (lf 11879702701) (lf 1135007169977516086) (lf 11879702701) (lf 11879702701)) (node (lf 14295916691) (lf 7674512144379207122956) (lf 14295916691) (lf 14295916691)) (lf 9372063017957968363734)) (node (node (lf 385039) (lf 1144030862041055299) (lf 385039) (lf 385039)) (node (lf 171528109367348) (lf 136353132838988) (lf 171528109367348) (lf 171528109367348)) (node (lf 2056403) (lf 891790797451083790) (lf 2056403) (lf 2056403)) (lf 3457297)) (node (node (lf 237595) (lf 116554675683356) (lf 237595) (lf 237595)) (node (lf 680003) (lf 1130494775464869902) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 8781541974282720559126) (lf 15369543845) (lf 15369543845)) (lf 3342663)) (node (node (lf 1400875) (lf 9371756733043346669614) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 1130538758749208632) (lf 1663051) (lf 1663051)) (node (lf 8523735087) (lf 936856480538820676) (lf 8523735087) (lf 8523735087)) (lf 3506557))) (node (node (node (lf 4764803079) (lf 1144014369366499382) (lf 4764803079) (lf 4764803079)) (node (lf 31339638579237) (lf 1144050657008795702) (lf 31339638579237) (lf 31339638579237)) (node (lf 134705007206549) (lf 8781478918390379118604) (lf 134705007206549) (lf 134705007206549)) (lf 1007731)) (node (node (lf 1225023082331226124) (lf 139651063988320) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 417835) (lf 1135024762163822678) (lf 417835) (lf 417835)) (node (lf 16980353229) (lf 882786896731209748) (lf 16980353229) (lf 16980353229)) (lf 3227941)) (node (node (lf 1368227) (lf 783720897457799212) (lf 1368227) (lf 1368227)) (node (lf 125908377215173) (lf 137998642118676) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577781959) (lf 891802893152731172) (lf 16577781959) (lf 16577781959)) (lf 3359063)) (node (node (lf 33538124849165) (lf 1135002771931004974) (lf 33538124849165) (lf 33538124849165)) (node (lf 130305886871749) (lf 1130538759688732742) (lf 130305886871749) (lf 130305886871749)) (node (lf 15839396016) (lf 1108015258624950360) (lf 15839396016) (lf 15839396016)) (lf 112155286855708))) (node (node (node (lf 1122313) (lf 16643522595) (lf 1122313) (lf 1122313)) (node (lf 6936804533563976614036) (lf 136353669611584) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118211661586583) (lf 6493929531958414721038) (lf 118211661586583) (lf 118211661586583)) (lf 115457101795695841518534718)) (node (node (lf 10182981046450943836164) (lf 963865983540641820) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4362575917) (lf 1130504670667014152) (lf 4362575917) (lf 4362575917)) (node (lf 942181) (lf 6494001593950499291158) (lf 942181) (lf 942181)) (lf 3408175)) (node (node (lf 8412526040113556504708) (lf 9371765739143089799212) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575395639430) (lf 1130517866685792292) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941613) (lf 9076861025044543668262) (lf 1941613) (lf 1941613)) (lf 3490145)) (node (node (lf 8707709976289488486540) (lf 136351119573038) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449747531) (lf 1130538762238869612) (lf 7449747531) (lf 7449747531)) (lf 139104933028053) (lf 810742495423397932))))) (node (node (node (node (node (lf 155653) (lf 900827139401121836) (lf 155653) (lf 155653)) (node (lf 61026184060967) (lf 9372080992216517935150) (lf 61026184060967) (lf 61026184060967)) (node (lf 7449862215) (lf 6789032397843495747592) (lf 7449862215) (lf 7449862215)) (lf 139104664461525)) (node (node (lf 1122437) (lf 138546787147840) (lf 1122437) (lf 1122437)) (node (lf 1499191) (lf 1135024762163740736) (lf 1499191) (lf 1499191)) (node (lf 999917328870719638) (lf 8707538820807587446798) (lf 999917328870719638) (lf 999917328870719638)) (lf 9408965512754617893054)) (node (node (lf 14295408773) (lf 98960341893148) (lf 14295408773) (lf 14295408773)) (node (lf 8389107765) (lf 137997836943368) (lf 8389107765) (lf 8389107765)) (node (lf 1925349) (lf 747680008495218710) (lf 1925349) (lf 1925349)) (lf 3244337)) (node (node (lf 10847144912193109418018) (lf 94564442964012) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 40136939708425) (lf 1130517866820010022) (lf 40136939708425) (lf 40136939708425)) (node (lf 59930162339885) (lf 882802289893998640) (lf 59930162339885) (lf 59930162339885)) (lf 3309923))) (node (node (node (lf 1597579) (lf 95668451147822) (lf 1597579) (lf 1597579)) (node (lf 7010555477762724118670) (lf 9298122882434240004148) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436448841) (lf 882780300735184904) (lf 5436448841) (lf 5436448841)) (lf 140204444672231)) (node (node (lf 112711552835717) (lf 112156629106755) (lf 112711552835717) (lf 112711552835717)) (node (lf 135801968320663) (lf 136352864403528) (lf 135801968320663) (lf 135801968320663)) (node (lf 680011) (lf 7305703364793423233038) (lf 680011) (lf 680011)) (lf 3514795)) (node (node (lf 14429642887) (lf 16643522588) (lf 14429642887) (lf 14429642887)) (node (lf 17114325175) (lf 1130512367516958732) (lf 17114325175) (lf 17114325175)) (node (lf 7047258149) (lf 828744801788035094) (lf 7047258149) (lf 7047258149)) (lf 3473729)) (node (node (lf 11879637129) (lf 136350985355308) (lf 11879637129) (lf 11879637129)) (node (lf 57730333745161) (lf 1130534360165761072) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104127590605) (lf 882806689014251576) (lf 139104127590605) (lf 139104127590605)) (lf 3424627))) (node (node (node (lf 13221568645) (lf 136351521988660) (lf 13221568645) (lf 13221568645)) (node (lf 3691421747) (lf 9371864823832450269238) (lf 3691421747) (lf 3691421747)) (node (lf 48933972369477) (lf 6494001588452941152268) (lf 48933972369477) (lf 48933972369477)) (lf 9372058511608756486326)) (node (node (lf 3288457229) (lf 1144031961552699459) (lf 3288457229) (lf 3288457229)) (node (lf 16711622839) (lf 9372081008709192351820) (lf 16711622839) (lf 16711622839)) (node (lf 6510321741) (lf 936826794798612494) (lf 6510321741) (lf 6510321741)) (lf 3162391)) (node (node (lf 10478164998020038606868) (lf 136353803845660) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1613893) (lf 137998239465486) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 82470352125974) (lf 7047274567) (lf 7047274567)) (lf 3490125)) (node (node (lf 15772000427) (lf 7896026214343152943150) (lf 15772000427) (lf 15772000427)) (node (lf 13758980235) (lf 1130534361507938372) (lf 13758980235) (lf 13758980235)) (node (lf 16040911023) (lf 9076861041537218084932) (lf 16040911023) (lf 16040911023)) (lf 3473791))) (node (node (node (lf 4765048839) (lf 112163272884288) (lf 4765048839) (lf 4765048839)) (node (lf 64325255864341) (lf 136352864206912) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002017000365523092) (lf 936825694213242892) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2072701)) (node (node (lf 82814444134824463330082835) (lf 1144052852273938499) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1548459) (lf 138555109113952) (lf 1548459) (lf 1548459)) (node (lf 8523620447) (lf 81370840498196) (lf 8523620447) (lf 8523620447)) (lf 3211559)) (node (node (lf 10773132750418740527108) (lf 9371729710346070769708) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8412670170696942895236) (lf 1130500273559961622) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1621353597059760200) (lf 9002947946860493013028) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3277145)) (node (node (lf 90673421238059478307602444) (lf 9298059828740921819182) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306960662733) (lf 16845176920) (lf 130306960662733) (lf 130306960662733)) (lf 16577880275) (lf 6442999836)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94568939520044) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 91277957943850287122169894) (lf 98962489475124) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12322920481182422974478) (lf 6789041405042750504968) (lf 12322920481182422974478) (lf 12322920481182422974478)) (lf 9298276040563618513076)) (node (node (lf 80396297311661228071944203) (lf 139651063988288) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 31339772698647) (lf 139646433230912) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 7674584203072756809742) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8389402689)) (node (node (lf 1252030384766599174) (lf 136351521865756) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 12685058221) (lf 1130538755527983112) (lf 12685058221) (lf 12685058221)) (node (lf 1925351) (lf 9076545764274534137878) (lf 1925351) (lf 1925351)) (lf 3424567)) (node (node (lf 11745419399) (lf 900814489917128748) (lf 11745419399) (lf 11745419399)) (node (lf 57730333745223) (lf 1130534359494672422) (lf 57730333745223) (lf 57730333745223)) (node (lf 13429720636300764741676) (lf 891809490222497840) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3228009))) (node (node (node (lf 872488965) (lf 136351119335470) (lf 872488965) (lf 872488965)) (node (lf 8781505959783715618958) (lf 1144013269855109172) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027423944) (lf 936823495189987336) (lf 14027423944) (lf 14027423944)) (lf 136905775440055)) (node (node (lf 112161729912970) (lf 1144026463994478659) (lf 112161729912970) (lf 112161729912970)) (node (lf 9076626847213796245654) (lf 1144050658216755272) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810643) (lf 7305739393590442262542) (lf 1810643) (lf 1810643)) (lf 3211529)) (node (node (lf 12416376981) (lf 1144024264971190300) (lf 12416376981) (lf 12416376981)) (node (lf 4362592305) (lf 137998105378828) (lf 4362592305) (lf 4362592305)) (node (lf 7852564549) (lf 882787997316579350) (lf 7852564549) (lf 7852564549)) (lf 3178821)) (node (node (lf 12416491657) (lf 1144050656337707052) (lf 12416491657) (lf 12416491657)) (node (lf 114912455614601) (lf 1130512370469748792) (lf 114912455614601) (lf 114912455614601)) (node (lf 9298226494919463764140) (lf 936849883469054008) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3342711))) (node (node (node (lf 11074183301) (lf 100060054945846) (lf 11074183301) (lf 11074183301)) (node (lf 12148170899) (lf 1117010367546572854) (lf 12148170899) (lf 12148170899)) (node (lf 64327403610133) (lf 792710506137124876) (lf 64327403610133) (lf 64327403610133)) (lf 136905708437688)) (node (node (lf 5436219407) (lf 138546787385379) (lf 5436219407) (lf 5436219407)) (node (lf 2039993) (lf 136353669709908) (lf 2039993) (lf 2039993)) (node (lf 8389369941) (lf 6124994653782087483412) (lf 8389369941) (lf 8389369941)) (lf 3391773)) (node (node (lf 1564815) (lf 138546787385372) (lf 1564815) (lf 1564815)) (node (lf 97926681115943860034904130) (lf 1130538755930636302) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449927719) (lf 792723700276658212) (lf 7449927719) (lf 7449927719)) (lf 3457359)) (node (node (lf 8633859947400709554314) (lf 9371765740242601426990) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928820162629) (lf 1130517868967493702) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960209) (lf 108858631192646) (lf 16040960209) (lf 16040960209)) (lf 94568939094044))) (node (node (node (lf 13355786375) (lf 116561319460928) (lf 13355786375) (lf 13355786375)) (node (lf 93091568025196665124454420) (lf 963882476215304256) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106488855) (lf 6124985643284297842702) (lf 48934106488855) (lf 48934106488855)) (lf 1139548161054703804)) (node (node (lf 12013723795) (lf 963864884028997660) (lf 12013723795) (lf 12013723795)) (node (lf 2056383) (lf 137997836312584) (lf 2056383) (lf 2056383)) (node (lf 17114587351) (lf 6789140491931134230550) (lf 17114587351) (lf 17114587351)) (lf 3326247)) (node (node (lf 11611185285) (lf 810742497369554988) (lf 11611185285) (lf 11611185285)) (node (lf 4899528711) (lf 1130517865746268182) (lf 4899528711) (lf 4899528711)) (node (lf 1925227) (lf 7305793449980110340134) (lf 1925227) (lf 1925227)) (lf 3440987)) (node (node (lf 103915460010125) (lf 954858784957300782) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886822541) (lf 138004547862632) (lf 130305886822541) (lf 130305886822541)) (lf 68727329169461) (lf 138549404860444)))) (node (node (node (node (lf 1335429) (lf 1135001675037114412) (lf 1335429) (lf 1335429)) (node (lf 97318524477583) (lf 900818887963639860) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712209) (lf 7674584199774221926408) (lf 1712209) (lf 1712209)) (lf 2023543)) (node (node (lf 909820592747806859) (lf 963880284506996808) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 93694038668630720082395158) (lf 918844281589432392) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287332425) (lf 7674593210272011567118) (lf 53332287332425) (lf 53332287332425)) (lf 3195139)) (node (node (lf 12282159251) (lf 918834384642424860) (lf 12282159251) (lf 12282159251)) (node (lf 4362592311) (lf 675616918174089228) (lf 4362592311) (lf 4362592311)) (node (lf 1925315) (lf 792716003695263766) (lf 1925315) (lf 1925315)) (lf 3359035)) (node (node (lf 15503515783) (lf 918828888426643500) (lf 15503515783) (lf 15503515783)) (node (lf 57729796874309) (lf 1130504673351368752) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104127639757) (lf 8781587024572645507120) (lf 139104127639757) (lf 139104127639757)) (lf 3178861))) (node (node (node (lf 1409392645) (lf 98960543318068) (lf 1409392645) (lf 1409392645)) (node (lf 4362477615) (lf 918834384642506806) (lf 4362477615) (lf 4362477615)) (node (lf 7718232147) (lf 6493893502061884063756) (lf 7718232147) (lf 7718232147)) (lf 140204310323415)) (node (node (lf 122891) (lf 116554675683395) (lf 122891) (lf 122891)) (node (lf 1405158271937331252) (lf 963882476886474828) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1827019) (lf 8781532962685419290638) (lf 1827019) (lf 1827019)) (lf 3358987)) (node (node (lf 1515669) (lf 136353132675100) (lf 1515669) (lf 1515669)) (node (lf 565315) (lf 1130538755796418572) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 891795195497594902) (lf 15906676901) (lf 15906676901)) (lf 3162439)) (node (node (lf 101166211170440) (lf 810743596881182766) (lf 101166211170440) (lf 101166211170440)) (node (lf 110514207752328) (lf 1130533261190987832) (lf 110514207752328) (lf 110514207752328)) (node (lf 8523735143) (lf 7674737355146901635140) (lf 8523735143) (lf 8523735143)) (lf 3375485))) (node (node (node (lf 1006706695) (lf 136351656992822) (lf 1006706695) (lf 1006706695)) (node (lf 16308920467) (lf 1135007169977778230) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726248130400632852) (lf 7674674273965792755724) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2056315)) (node (node (lf 5436219401) (lf 139646433230883) (lf 5436219401) (lf 5436219401)) (node (lf 516147) (lf 1144050659022061652) (lf 516147) (lf 516147)) (node (lf 8389369885) (lf 7305649324896429572116) (lf 8389369885) (lf 8389369885)) (lf 3522845)) (node (node (lf 319523) (lf 1144052852273938460) (lf 319523) (lf 319523)) (node (lf 117111747322053) (lf 1130511268542185492) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577847527) (lf 882795692824231972) (lf 16577847527) (lf 16577847527)) (lf 3391829)) (node (node (lf 26941055082509) (lf 963865983540789294) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947084) (lf 1130533262130511942) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15973843152) (lf 9076861048134287851600) (lf 15973843152) (lf 15973843152)) (lf 4496818204))) (node (node (node (lf 11208417415) (lf 10939531328) (lf 11208417415) (lf 11208417415)) (node (lf 103915996881045) (lf 1144026463994478656) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215151126) (lf 7674512145478718750734) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2089087)) (node (node (lf 46732801122323) (lf 810743593928343580) (lf 46732801122323) (lf 46732801122323)) (node (lf 1126004373065187498) (lf 1130485978969063432) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6510288977) (lf 738672809240461334) (lf 6510288977) (lf 6510288977)) (lf 3457325)) (node (node (lf 15369281669) (lf 7527091331768779194412) (lf 15369281669) (lf 15369281669)) (node (lf 963880284776317062) (lf 1130534358420930582) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040943819) (lf 891803991590617126) (lf 16040943819) (lf 16040943819)) (lf 3375457)) (node (node (lf 6936768500368374268044) (lf 1117010367009701934) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898132620) (lf 1130537662727225452) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104664576213) (lf 139646432993308)))) (node (node (node (node (lf 1335431) (lf 95668450885678) (lf 1335431) (lf 1335431)) (node (lf 131403384971407) (lf 9371864822732938641460) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510223433) (lf 7674674271766769500168) (lf 6510223433) (lf 6510223433)) (lf 13798700558169410289718)) (node (node (lf 5167620109) (lf 1135017070347386952) (lf 5167620109) (lf 5167620109)) (node (lf 135802102669463) (lf 9298113886230101524552) (lf 135802102669463) (lf 135802102669463)) (node (lf 1007709) (lf 8781397854696597929998) (lf 1007709) (lf 1007709)) (lf 3318163)) (node (node (lf 14429905047) (lf 112155286831132) (lf 14429905047) (lf 14429905047)) (node (lf 8523341879) (lf 1130500272888872972) (lf 8523341879) (lf 8523341879)) (node (lf 1876069) (lf 9002803823975835500566) (lf 1876069) (lf 1876069)) (lf 3350935)) (node (node (lf 11879637157) (lf 9371900847131911159852) (lf 11879637157) (lf 11879637157)) (node (lf 57729259970569) (lf 1130512369932877872) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676909) (lf 9076861030542101807152) (lf 15906676909) (lf 15906676909)) (lf 3162479))) (node (node (node (lf 4630683653) (lf 963869282075697204) (lf 4630683653) (lf 4630683653)) (node (lf 11879702701) (lf 1144014369366474806) (lf 11879702701) (lf 11879702701)) (node (lf 16309215443) (lf 6493929530858903093260) (lf 16309215443) (lf 16309215443)) (lf 9372063017957968363702)) (node (node (lf 11745222795) (lf 117654187327523) (lf 11745222795) (lf 11745222795)) (node (lf 12416639157) (lf 1135019264605683788) (lf 12416639157) (lf 12416639157)) (node (lf 2056395) (lf 891790798524825614) (lf 2056395) (lf 2056395)) (lf 3522833)) (node (node (lf 221203) (lf 136353669611548) (lf 221203) (lf 221203)) (node (lf 1614019) (lf 1130500273023090702) (lf 1614019) (lf 1614019)) (node (lf 1099008066820014244) (lf 936831192845123606) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3457353)) (node (node (lf 3154485291) (lf 819750793988456494) (lf 3154485291) (lf 3154485291)) (node (lf 630859) (lf 1130512371275055172) (lf 630859) (lf 630859)) (node (lf 13503584176538450182190) (lf 936856481612562500) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3539325))) (node (node (node (lf 1543626759) (lf 109962102112320) (lf 1543626759) (lf 1543626759)) (node (lf 31339638579221) (lf 9372080996614564446262) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470204565) (lf 7305793435686459179020) (lf 134704470204565) (lf 134704470204565)) (lf 2072827)) (node (node (lf 1225023082331226120) (lf 138555109433468) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 1007659) (lf 1144031961552781398) (lf 1007659) (lf 1007659)) (node (lf 138553297895628) (lf 882786897804951572) (lf 138553297895628) (lf 138553297895628)) (lf 3260709)) (node (node (lf 1400995) (lf 7895990184446622285868) (lf 1400995) (lf 1400995)) (node (lf 117111478853765) (lf 137998642249748) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577781927) (lf 936838888352776228) (lf 16577781927) (lf 16577781927)) (lf 3408215)) (node (node (lf 59926403915789) (lf 1144009971319963694) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713566560397) (lf 138002668650576) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986913395) (lf 1108015258624950376) (lf 7986913395) (lf 7986913395)) (lf 112163272884252))) (node (node (node (lf 4899020807) (lf 16644333632) (lf 4899020807) (lf 4899020807)) (node (lf 9002857885867424759972) (lf 1135023662652096576) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653068487) (lf 7231799294908138962958) (lf 135804653068487) (lf 135804653068487)) (lf 1148555360443678942)) (node (node (lf 10182981059645083369476) (lf 95663954444316) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362575901) (lf 1130511267736879112) (lf 4362575901) (lf 4362575901)) (node (lf 827459) (lf 7231871356900223533078) (lf 827459) (lf 827459)) (lf 3457327)) (node (node (lf 1368103) (lf 900814488306450476) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 1130500274633703462) (lf 1646665) (lf 1646665)) (node (lf 68726792478797) (lf 7305739412282139934768) (lf 68726792478797) (lf 68726792478797)) (lf 3514795)) (node (node (lf 8707709974640019669132) (lf 1135002771931267118) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449747527) (lf 1130538762373087342) (lf 7449747527) (lf 7449747527)) (lf 139104933028021) (lf 819749701120606252))))) (node (node (node (node (node (lf 155655) (lf 918828892922937388) (lf 155655) (lf 155655)) (node (lf 61026049810471) (lf 918833285130879028) (lf 61026049810471) (lf 61026049810471)) (node (lf 7449665551) (lf 7231754255613330292744) (lf 7449665551) (lf 7449665551)) (lf 139104664461493)) (node (node (lf 13490004101) (lf 138551552344128) (lf 13490004101) (lf 13490004101)) (node (lf 31339772796967) (lf 1144031961552699456) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553951382) (lf 8781325797102559870990) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8523849825)) (node (node (lf 14295670933) (lf 954862082686615580) (lf 14295670933) (lf 14295670933)) (node (lf 4094009373) (lf 1130533257969762312) (lf 4094009373) (lf 4094009373)) (node (lf 1990885) (lf 8707610882799672016918) (lf 1990885) (lf 1990885)) (lf 3391797)) (node (node (lf 10847144907794593103878) (lf 136350985093164) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933703852103) (lf 137999850078246) (lf 48933703852103) (lf 48933703852103)) (node (lf 68726792233005) (lf 882802290967740464) (lf 68726792233005) (lf 68726792233005)) (lf 3342691))) (node (node (node (lf 1335443) (lf 95663954616366) (lf 1335443) (lf 1335443)) (node (lf 8781505959783715651750) (lf 9371909858729212428340) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510223437) (lf 7674737322161552801800) (lf 6510223437) (lf 6510223437)) (lf 140204444672215)) (node (node (lf 94567463469188) (lf 112163273048140) (lf 94567463469188) (lf 94567463469188)) (node (lf 7010591510958326464662) (lf 1135017065582428232) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 614427) (lf 7674638246268285353998) (lf 614427) (lf 614427)) (lf 3547567)) (node (node (lf 14429905047) (lf 138546787123228) (lf 14429905047) (lf 14429905047)) (node (lf 1564847) (lf 76971719745548) (lf 1564847) (lf 1564847)) (node (lf 7852630117) (lf 7305793441184017317910) (lf 7852630117) (lf 7852630117)) (lf 3506497)) (node (node (lf 12416508041) (lf 1135001672419639340) (lf 12416508041) (lf 12416508041)) (node (lf 99135164195684672269221896) (lf 1130537658700693552) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 139104127590573) (lf 7674737348549831868472) (lf 139104127590573) (lf 139104127590573)) (lf 3162487))) (node (node (node (lf 10000375941) (lf 1135006070465912884) (lf 10000375941) (lf 10000375941)) (node (lf 3691405331) (lf 954863183003811894) (lf 3691405331) (lf 3691405331)) (node (lf 48933972369429) (lf 6789194529629104635916) (lf 48933972369429) (lf 48933972369429)) (lf 136905775554745)) (node (node (lf 5435940877) (lf 16644333664) (lf 5435940877) (lf 5435940877)) (node (lf 1515701) (lf 963886874932985940) (lf 1515701) (lf 1515701)) (node (lf 8389402717) (lf 8781587005880947834894) (lf 8389402717) (lf 8389402717)) (lf 3277079)) (node (node (lf 10478164998020038606860) (lf 1135024762163740700) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 46734412161093) (lf 137998239596558) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274535) (lf 9076861016248450646038) (lf 7047274535) (lf 7047274535)) (lf 3359055)) (node (node (lf 11745452171) (lf 819750796135940142) (lf 11745452171) (lf 11745452171)) (node (lf 15772246155) (lf 1130537660042870852) (lf 15772246155) (lf 15772246155)) (node (lf 17114718383) (lf 936857580050448454) (lf 17114718383) (lf 17114718383)) (lf 3211649))) (node (node (node (lf 9597689991) (lf 116553870213155) (lf 9597689991) (lf 9597689991)) (node (lf 93089501971846011145191444) (lf 1135017065582231616) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1761367) (lf 936825695286984716) (lf 1761367) (lf 1761367)) (lf 8389566573)) (node (node (lf 10134659219) (lf 819749693805658140) (lf 10134659219) (lf 10134659219)) (node (lf 2056381) (lf 139654620758112) (lf 2056381) (lf 2056381)) (node (lf 778327) (lf 9076861015148939018260) (lf 778327) (lf 778327)) (lf 3227943)) (node (node (lf 10773348923200854310916) (lf 6715425585324827770924) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670172895966150788) (lf 1130504671606538262) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1621353597059760200) (lf 9076734923155465437220) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3342681)) (node (node (lf 95119232770189) (lf 918829987938271278) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 138004547862616) (lf 130306155323533) (lf 130306155323533)) (lf 16577880243) (lf 13087014940)))) (node (node (node (node (lf 1106053) (lf 94564442988588) (lf 1106053) (lf 1106053)) (node (lf 91277957880799342247591950) (lf 136351521964084) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12322920488879407054862) (lf 7674485120582419595272) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 9150688575524852891828)) (node (node (lf 9597722763) (lf 918844286085726280) (lf 9597722763) (lf 9597722763)) (node (lf 65424767508519) (lf 138555109113920) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348821) (lf 6494001589552452780046) (lf 53332287348821) (lf 53332287348821)) (lf 211114689265760)) (node (node (lf 1252047976952643590) (lf 1135006070465789980) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 16980091061) (lf 1130481581190922252) (lf 16980091061) (lf 16980091061)) (node (lf 1990887) (lf 7231916392896497319958) (lf 1990887) (lf 1990887)) (lf 3178809)) (node (node (lf 15503581351) (lf 9298059827641410191404) (lf 15503581351) (lf 15503581351)) (node (lf 48933166964745) (lf 1130537658029604902) (lf 48933166964745) (lf 48933166964745)) (node (lf 16980484331) (lf 8707755012281399296048) (lf 16980484331) (lf 16980484331)) (lf 3260777))) (node (node (node (lf 1409359877) (lf 1135002774548742190) (lf 1409359877) (lf 1409359877)) (node (lf 1450033) (lf 1135043457619820596) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 936823496263729160) (lf 1728595) (lf 1728595)) (lf 136905775308983)) (node (node (lf 112161729912964) (lf 963886874261880899) (lf 112161729912964) (lf 112161729912964)) (node (lf 9076653869361651826838) (lf 9372081006510169096264) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810635) (lf 7674674275065304383502) (lf 1810635) (lf 1810635)) (lf 3260681)) (node (node (lf 1237129) (lf 954875276826345500) (lf 1237129) (lf 1237129)) (node (lf 4362575929) (lf 1130534357749841932) (lf 4362575929) (lf 4362575929)) (node (lf 6778560549) (lf 8781532967083465801750) (lf 6778560549) (lf 6778560549)) (lf 3195205)) (node (node (lf 12416589961) (lf 9372080991117006307372) (lf 12416589961) (lf 12416589961)) (node (lf 114912455598217) (lf 1130517868027969592) (lf 114912455598217) (lf 114912455598217)) (node (lf 1957999) (lf 936849884542795832) (lf 1957999) (lf 1957999)) (lf 3449251))) (node (node (node (lf 13221666949) (lf 954863182198366262) (lf 13221666949) (lf 13221666949)) (node (lf 16308936883) (lf 9298122883533751631926) (lf 16308936883) (lf 16308936883)) (node (lf 64327135043605) (lf 792710507210866700) (lf 64327135043605) (lf 64327135043605)) (lf 136905708437688)) (node (node (lf 3288440841) (lf 138549404860512) (lf 3288440841) (lf 3288440841)) (node (lf 516157) (lf 1135023662652194900) (lf 516157) (lf 516157)) (node (lf 6241820701) (lf 6493929535256949604372) (lf 6241820701) (lf 6241820701)) (lf 3440925)) (node (node (lf 1826959) (lf 139646433230876) (lf 1826959) (lf 1826959)) (node (lf 97926090784102505085681668) (lf 1130494775867523092) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986798663) (lf 7674674287159932289060) (lf 7986798663) (lf 7986798663)) (lf 3490127)) (node (node (lf 1417261) (lf 900815587818078254) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 138001997561926) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960177) (lf 1062958370959196230) (lf 16040960177) (lf 16040960177)) (lf 98966985670684))) (node (node (node (lf 10134610055) (lf 117653516083264) (lf 10134610055) (lf 10134610055)) (node (lf 134702322573477) (lf 112156629106752) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426915254295) (lf 6493920524759159963662) (lf 65426915254295) (lf 65426915254295)) (lf 1139548161054572732)) (node (node (lf 945853788350218387) (lf 94564442800156) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1466539) (lf 630578722877046792) (lf 1466539) (lf 1466539)) (node (lf 1827031) (lf 7231862349700968775702) (lf 1827031) (lf 1827031)) (lf 3162411)) (node (node (lf 15369347237) (lf 1116991675177533484) (lf 15369347237) (lf 15369347237)) (node (lf 98531217821732469624815622) (lf 137998776336406) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449976939) (lf 882796792335859750) (lf 7449976939) (lf 7449976939)) (lf 3473755)) (node (node (lf 130304812884133) (lf 1117009267498057774) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132676) (lf 138004682096744) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139104933028083) (lf 138546787147804)))) (node (node (node (node (lf 1597573) (lf 1144008874291871788) (lf 1597573) (lf 1597573)) (node (lf 131403519221927) (lf 7822338320538517733428) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436448841) (lf 7305658325498614562824) (lf 5436448841) (lf 5436448841)) (lf 69826975260727)) (node (node (lf 1155085) (lf 109962102308936) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407855654) (lf 1117004871196311624) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1549287205854937160) (lf 747675609374965774) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3219847)) (node (node (lf 14429642899) (lf 100062001020956) (lf 14429642899) (lf 14429642899)) (node (lf 4362592303) (lf 1130485979237498892) (lf 4362592303) (lf 4362592303)) (node (lf 1990851) (lf 792716004769005590) (lf 1990851) (lf 1990851)) (lf 3391803)) (node (node (lf 100617059360903) (lf 1117004869317263404) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120437257) (lf 1130511270421233712) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307900154029) (lf 9076734929752535203888) (lf 130307900154029) (lf 130307900154029)) (lf 3195245))) (node (node (node (lf 2483134469) (lf 900827139937992756) (lf 2483134469) (lf 2483134469)) (node (lf 4362477613) (lf 100062001102902) (lf 4362477613) (lf 4362477613)) (node (lf 14430150867) (lf 7674485122781442850828) (lf 14430150867) (lf 14430150867)) (lf 140204310323383)) (node (node (lf 3154239495) (lf 136353669611587) (lf 3154239495) (lf 3154239495)) (node (lf 171527639580724) (lf 1117010369022967884) (lf 171527639580724) (lf 171527639580724)) (node (lf 2056415) (lf 9076680867865308987406) (lf 2056415) (lf 2056415)) (lf 3375377)) (node (node (lf 1515657) (lf 1135019264605519900) (lf 1515657) (lf 1515657)) (node (lf 581699) (lf 1130484879860072462) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 891795196571336726) (lf 16443547845) (lf 16443547845)) (lf 3260743)) (node (node (lf 101166882275464) (lf 1116991675311751214) (lf 101166882275464) (lf 101166882275464)) (node (lf 114362699792520) (lf 1130534360702631992) (lf 114362699792520) (lf 114362699792520)) (node (lf 69826438291503) (lf 891820484265033796) (lf 69826438291503) (lf 69826438291503)) (lf 3416479))) (node (node (node (lf 1543577607) (lf 1135007169977540662) (lf 1543577607) (lf 1543577607)) (node (lf 8929043885775664726162) (lf 1144014369366736950) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726246480931749908) (lf 828739304229896204) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1024123)) (node (node (lf 1225005487863463944) (lf 139648916504672) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 516139) (lf 9372081013107238862932) (lf 516139) (lf 516139)) (node (lf 14832804045) (lf 7674584206371291693076) (lf 14832804045) (lf 14832804045)) (lf 3178789)) (node (node (lf 352291) (lf 6641611587432091074604) (lf 352291) (lf 352291)) (node (lf 125907840344261) (lf 1130512368053829652) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911047) (lf 7674737337554715590692) (lf 16040911047) (lf 16040911047)) (lf 3424597)) (node (node (lf 59926672416805) (lf 95663954591790) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939107644646129676) (lf 1130534361642156102) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15973843120) (lf 129749620686936) (lf 15973843120) (lf 15973843120)) (lf 109964249595932))) (node (node (node (lf 13355901063) (lf 6442999872) (lf 13355901063) (lf 13355901063)) (node (lf 134702859460773) (lf 963886874261880896) (lf 134702859460773) (lf 134702859460773)) (node (lf 103367511432038389123694614) (lf 6051207674188580175886) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 8523800687)) (node (node (lf 46732801187861) (lf 819750793317302300) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548349) (lf 1130494775062216712) (lf 1548349) (lf 1548349)) (node (lf 12986944728738600517712) (lf 8707601875600417259542) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3506477)) (node (node (lf 99517413499013) (lf 819749696624312364) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035937878814244998) (lf 1130537656955863062) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040943787) (lf 891803992664358950) (lf 16040943787) (lf 16040943787)) (lf 3408225)) (node (node (lf 8707709976289488486564) (lf 9298122879135705120814) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854107422429315212) (lf 1108015258624950299) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104664576181) (lf 878297596391964716)))) (node (node (node (node (lf 1597575) (lf 954858789453594670) (lf 1597575) (lf 1597575)) (node (lf 105015105872015) (lf 954862083492184116) (lf 105015105872015) (lf 105015105872015)) (node (lf 663625) (lf 7305793433487435923464) (lf 663625) (lf 663625)) (lf 140204444672243)) (node (node (lf 5167751181) (lf 1144024269602144328) (lf 5167751181) (lf 5167751181)) (node (lf 135801968418983) (lf 9371900862525073948744) (lf 135801968418983) (lf 135801968418983)) (node (lf 778323) (lf 9076545759876487626766) (lf 778323) (lf 778323)) (lf 3350935)) (node (node (lf 12282159251) (lf 116553870213148) (lf 12282159251) (lf 12282159251)) (node (lf 8523341871) (lf 1130504670935449612) (lf 8523341871) (lf 8523341871)) (node (lf 7315726437) (lf 9076590800270807924758) (lf 7315726437) (lf 7315726437)) (lf 3375425)) (node (node (lf 12416508069) (lf 963864884700430380) (lf 12416508069) (lf 12416508069)) (node (lf 57730333810761) (lf 1130517867491098672) (lf 57730333810761) (lf 57730333810761)) (node (lf 16980484301) (lf 7305793459875714990136) (lf 16980484301) (lf 16980484301)) (lf 3285391))) (node (node (node (lf 4630814725) (lf 98966986031156) (lf 4630814725) (lf 4630814725)) (node (lf 1450159) (lf 7896107283534492270646) (lf 1450159) (lf 1450159)) (node (lf 14430134419) (lf 6789077436038792790028) (lf 14430134419) (lf 14430134419)) (lf 9372063017957968232630)) (node (node (lf 11745222791) (lf 117654187327555) (lf 11745222791) (lf 11745222791)) (node (lf 136901614297269) (lf 1144026463994642508) (lf 136901614297269) (lf 136901614297269)) (node (lf 1126021967398977738) (lf 8707754993589701623822) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 3522835)) (node (node (lf 221195) (lf 1135023662652096540) (lf 221195) (lf 221195)) (node (lf 1630403) (lf 1130504671069667342) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 8707800033984021921814) (lf 1892455) (lf 1892455)) (lf 3375437)) (node (node (lf 90068884478223274941366282) (lf 7379517380278345973806) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7181279307) (lf 138001863344196) (lf 7181279307) (lf 7181279307)) (node (lf 17114718443) (lf 107759119564868) (lf 17114718443) (lf 17114718443)) (lf 3359103))) (node (node (node (lf 2617368583) (lf 109964249595968) (lf 2617368583) (lf 2617368583)) (node (lf 29140480991253) (lf 954873077803057216) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269653364932) (lf 7674728317161321299980) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2089211)) (node (node (lf 1225023082331209736) (lf 138555109113923) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 94905178124558540946620442) (lf 1135043459901522006) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1826911) (lf 7674737328758622568468) (lf 1826911) (lf 1826911)) (lf 3309861)) (node (node (lf 1466531) (lf 783720899605282860) (lf 1466531) (lf 1466531)) (node (lf 125908377247941) (lf 1130534358286712852) (lf 125908377247941) (lf 125908377247941)) (node (lf 15503777959) (lf 936838889426518052) (lf 15503777959) (lf 15503777959)) (lf 3424599)) (node (node (lf 90671650296583557193433100) (lf 7822320302841473335342) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 121510062301381) (lf 138002668781648) (lf 121510062301381) (lf 121510062301381)) (node (lf 111830139851395719213236274) (lf 9076870070726705397868) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 116553870237724))) (node (node (node (lf 1188989884648439812) (lf 16643547200) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 9002857885867424759956) (lf 1144030862041055296) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976533143) (lf 7305586271203111387150) (lf 122609976533143) (lf 122609976533143)) (lf 1148555360443678910)) (node (node (lf 12147925139) (lf 136351119163420) (lf 12147925139) (lf 12147925139)) (node (lf 8389140541) (lf 1130512367248523272) (lf 8389140541) (lf 8389140541)) (node (lf 843843) (lf 7305658333195195957270) (lf 843843) (lf 843843)) (lf 3506479)) (node (node (lf 30239724199943) (lf 918828887084367916) (lf 30239724199943) (lf 30239724199943)) (node (lf 44535120453701) (lf 1130504672680280102) (lf 44535120453701) (lf 44535120453701)) (node (lf 68726792478765) (lf 7674674293757002055728) (lf 68726792478765) (lf 68726792478765)) (lf 3539297)) (node (node (lf 8707709976289488437388) (lf 1144009971320225838) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436399631) (lf 1130538762775740532) (lf 5436399631) (lf 5436399631)) (lf 136905641205973) (lf 94568939257900))))))
set_option maxRecDepth 524288 in
private def p24581 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x87c098833f06f611fc24086848d331a643b284968d0b3654342847b1b2d31fe19f8053023a0dea389c55f067e014c389837a98df14bc0058001089609841a98e27056d24d64cb8935013e23c2389c71300a608fc08e8e2a8d0b197c3424713819e0154029814b167a1c4c1ec8ca28e270154067814b0abe01f419f805306f632a423381290d8231ba15cc2b90f1e185e3cf871288f7194433b8a5a800f0a1406780d100fa015c02c805b00aa014c0048001000e11ec30b8d3318fe344467f821502b6066c29f819d1a6e31f667885250ace1e2c34b86d902ce07742e98d388c2f0a1402b805900aa014c30b8d131a02391c7154617867e0a1402b805900aa014c3988cfd19f631e45b183a906ea0f7c72185030aae156c6848d0d0ba6341c30b80c1029e00440498c8a98e710dc1b2461780b2015c682807d0402185a398c05700aa014c2af8e2b0e6231f4687447b850a033c068807d00b2016c02a805308f631cc65c8d891ae608540ad819b0ab206740d181291b9637246ab8da70e66337a639c47b18e6324a64ac33d02b201440144c9380b2016c02a8c8f8296324a645c365191310dc25f4c7388f60a14067807d00b6015402980090002056c639819b0a7e052c6528cbd18e3067464585250ace1e2c34b86d902ce07746384c7388f6033c02d80550296329402a805b042e33043c0c05b00aa04a40988c730f0232b2638c5d3197d1e0603e805b00aa067465e8c8b0e6709842a4c00900021504292878088f7001c14280d100b2015402985491c561a741428e2b0296324459d83d987520cfc72183750a06143423f847b07be12fc1ec83c900220d8a1efc3df085915262a48007019e034402c80550d3a080402c80550e66052c64883a900fa016402a80531c8632642ab855b193a327c30b85d319351cce0a58c8e8a93033c068807d00aa00240008129026215240a58ca718ea32bc10b819d198e3314646854119291526029855f000e033c02a8733042a15243988cb28a93157c03e80cf000e1ccc0ce8215042e04c40948055067e014c00480011c860dec1d4848118e232d46558c89196e152464ac52504c21e062b381690ec7342c3c5473380a6157c02a814b19461cc61d48e428dc314ec02883628c2f152400580090a3e15bc2b387890d261e043ce85010c2e16f2361c7730e65001e714828501a2015c02c805b00a6001c3618d331c563402361c0cf01a201f402c805b00a604a43618d891ae6371c0ad819b0ab206746e58cd51b911b0e068805900aa014c715869d82963252003ce29050a033c03e805700b2016c0298763000e344467f815b033615640ce8d3b1a6e1a7c6784007850a38a43b1805700b2014c7158d05019e33ec68180070dc203ee2e88d08800f014c1428e2b00ae01646818d050a46033c67d807d00f6002c0048007000204e4666844b06a61cc439986990d3a1b0c36f80fb0136059c0d48ce88ec704a43b1814b19751b06225800700021b02685c7b30db1335671d869f0896335265dc07d00b2016c02a8053192632ec639815b0336112c2ac8cc11c7632f23b1c0531c560cfc03e805900aa014c00580010296325c6368c990896148c71d8353193a1cbc2ab869706f61d8c23384968dc301f402b80591c76389434f844907a233a46858d0702b2013429a81eb04f205ea34fc5410a4600240008e250ace027c3c981670d3e1b82728cc9d1c8b112c71dc00b0002148c2a08e509c5308fc19380cf00fa015c02c805b00aa014c0058009000239146888cfb18f60cfc0ad82211c52345c68d85230a8215943c586970db21cbc1a8835307a2027c22584491a32059c6678d1d19d60134298827902f607bc71d4e538a4639462b38e0906a51b0624b8e110ec61ecc04e86c101f5393e1dc8e429c9b1e7c3b24e4b8bc6095a724c33f06e9391e64082151a0139160a5811b194a38bc6474e419c82390e19f83769c6f344419f8e369c83155c2af82269c6b0cfc71a4e3f82da00a271ec65f0d0538ee0e0814b017a344467d8b650052157c17a859304aa146a63ec21518f938e632f819b0ab215743424e379a2233ec71ac55f06ed38ce0ad819a8e8f1d1c3e08774820b0404082802888c3135c2304e31867e0dea717c33f1c5b157c1bd4e2b82b6157c0cd4e299a2a052c6544e278e5e1ecc3884e258a823832711c7c10e8d38863cf86c28f331ea43cc47c98f521f2270fc65d0ce138763d9872e9c371dd43adc7c10eb51d3636687768d471a8c3a646f38f6e1bca354c6a90e8e104270cc42b07711a86350875e9c2f002c00480010a5e0d440b48e158e661dcc36f4e1389b60fda708c00b00020d3c24b872f0f661d8a707c7090f5e1b3a33fc65f0cfd383600580010a460d44705c5671c131cbc3d9878a9c0f07041134e058d4a1eea701c5550c7938060ae815f05e937fe0e081fa9bfb197418885ab0ce50a6618a82989bf702c435186bb01b51bbe39086cd8f6e1b320dfc6930dde06fa383c7210f6e1c1a6fcc341068612fa6fbc43108e937d60e0830d05e937ce09d84d502890a6612282989be314dc1b24def8dae1ca63d886e28d4f1a9c39447018d4e1c026f6c2110f8a1bf63d086fc8df31f0437c4deb886e118a3dfc7c10f7d37a618681f68d4b1a943694de78276026c0a38de581b6378e36687b70d71265e04d809d132d) (q (ReplayFast.packedGroup 6 0x33ae675807e99db1cd43d886ab00fd33ae359871d0f261592674c7730dd5337e28f856699ab15543228cd38a26172a668c6830f111a5e0178696999f08140c34ccd866a14b422483528d2f04a466b448b867e0eac34b4489891212cc2454cc780f238d2662c437090d330e2f085370a3533060998cd6997f112c1a94cbd867a37c2088c0570222001403f4cbb808e31c265cc293194932de38e87930ac532d619b836f021e1b1c39b44718a9e11c41b74cb39916016c656c79100fe32ae3b986b0855f156c0368378855b0ab417482ae9953010463e467182a619c2652c1551939328e0aa828f0312327e3818568993b151c03081888c8f1784323864086e70cfc1b94c9b82aa038c146818902221ba4363c79f0d8d0a0e039837685030a0c17182809933046c2778486992f12c425583250d01324e314800a9923078c647c7b90deb1e8437a4c8b8a8a159a643c1bd0421321629d817a853b0a9414e81b09907023c0534c818bc2183263fc321054d31f604780aa98f7039c04780288c871784307463f8c7e143c3214c7982b631de2ae819a98eb03040e1808f03f91c363d7870c98e707dc0ff81c3015131c604780a898df10e42f44c6d82ba070c01447a9851e06223cec01d0a351e0619b806506dd1d5e0ad85590a351c163d487048e6315940c387038e521e2236cc7b10e051b0639a87b10d551a7e3d787568d2f01141b246958a3619842f284be8d270cd41a846838f621cd20b3c15302cd19c61308525007605a2309c5230732159a2dec15500c20a340c3856d856e1b8c3d8870e8a931824337445b877a13141e9445982360f7e2778150815f13c41958682815b02b400880ae87b3197c27686390d010dee21585da84eb18142fa851a843f136c338421b8d5a085e00686970d2903ee03b80fa83bb197c30f8681096617a20a6c7bf0ee903ee19f84810ab60dea004c52502cd001e1ec8057000e016c0678d11001234ec06885d11a6500261ec8057000e016c69b8541001101f6162865080170c9433f400987b2015c003805b00b233fc0678d111a6e0344699807d001200040ce8c7c800f0f6406780d100fa015c02c805500f6014c19f80071a2632046808e470abe38ac0ce81a319e6002c060837b1c86004401080931902053c0a68d411a7a0ee42928b6d067e04e410f863908f2172c25f85cf0a0a15b422c856b1a7e0d9c3c581dd07961a5c3cb858c801734f42a085251a460cfc00480010d3e159c694878b0d2e1b640b4816704b2098413181dd19a2350c69f804f08ba14dc1b3859f0c2618443118650800f0f64067805700b2001c67d80fb00b2001c1ec805700a6015463c8d0516c60cfc10b80c1029e0044049800b19fa0ea41ef8e4306ea12fc2818c72842f016400383d900ae014c6828541019e33ec03e8201001633f41d485d31c86341c2ad856f0a3e34342b587890d261e7433b85bc8017015c02c80cf19f601f471283d10ba6341a003c00707b2015c02a800b042e1744643421780160f64003805300aa015c10b80c1012602440a7814d0abe390c1d481a3033a38ac03e807b027217445ba8cf90a9234ba10bc215042e321a005c0070abe0cfc1ec80cf00ae016402d805500a631ec71b8d1b06f60ea41108d0f1c560b041ec8057019e01f468a84670d82333c02a8c7b00a608840608091004200440a7814d00f606e468a846716ca087c14f82f504ea17340848d1908860f447084007801606741ec807d00ae01540048001000e320c63b85410a4a159c3c586970db2059c0ee85d31909001e00580530abe068c0ce83d900fa015c72183a9000e3484692869f19d9001e029821b0182024c04880210022053c0a6855f1c860ea419f837b0016068c0ce8e2b07b2001c03e805708b633d45b88d451a5a31bc669854980420044029855f067e0dec0d1821f053e11e417a84bf0a92041c26c8241062515260108011021209641878e170796137222dc3d900fa015c03d8139043e11e43988cef16d212fc2a4825904c6042422d8d308e631504706869f07a2174c67b421f8556121c12584370211086e00582150316002c1ec80cf00fa015c02a8731033a320c34f8c768017157c19f83d9019e015c02c805b00aa014c63d8e3706f60ea468b84671a2a343c10d80c1002200841ec8057019e01f468b8e45199e1504005869f088611246758d1d04f2042210dc3d900ae01540678c7b00fa086c10f854116ca056c706800b0d3e1b041e8844919d6333c68c8d1d009a09e4298817b031607bc17a80e91c950f66068805b00aa0f643c0814b19711e0602a805b00b20f6464783d9019e016c02a805302b6052c65287811982085c2ac819b197a0a94661854300b601540678ca5197a01f4004800118e11e061ec80cf00b601540a5878119491d962ae86508d3b15042b4447f8c3a13ec2b3400b8016000472943d988fe034402c805507b21a72389c25305e90f6623f805500b2052c64b812918da1c4c1ec47338c06193a1ecc05500b22cec19f807d00a60f641bd8c991922155c728471388fe015402c814b192e04a46368b3b00fa014c23386c107b2324223fc47f0abe31fa342cd0b0e2111fe23f871301a201f402a80531c56085410b819d034632bc6638cc5191a04a43998c7488ff157c63f8713019e034402a8ca70abe001c0298e2b0442) (ReplayFast.packedGroup 6 0x1cac07246d58e561b5235ec72b0d791d3e3be877a8e8b1df43a7471d8efa1d12359c71d0d6500363b9800c8e731dcc39c47438f421d0a39ec7a10e791aee3d086ba8ed71ebc3b547098f5e1c2235fc7b70d7d1a6e3db869a8e831edc3a045df8f82177a38bc7c10e2d02363e0808c8e171f04385476d8f3e1eaa2efc7a30bbd1dae3d285de8a031e1c28047698f0a1402254c77109511c6e3b684a88e331dbc25447178ed212a235fc76b09510b7e38d82de8d6b1c6416f469b8e2e0b7a072c6bf01c9023635a808c801b1a6c00647b180ca33da157c33f055d0a8e1c782a285070cfc141479382b232123aac66118dd087e32e821e8bd319842f441cd82ba073233ec65f0cf91a0632f868087930d041e4417b82b205ea1b0c33d06c10d9e19e83668af3198c2bc466f8cba19ba336c65d0cd919ae32e866a86f30cfc1bc425782be095a220c343088119ce32e867286c70cf41b146ed8ab634e21ecc32507b102be32f80ae8dc301e471546c5867a1b8234bc4db1bf907fe1f1836281d703ac09781fe89170e6434b43658bc219120c4c54702aa0fac0c441ff81d61bb40358cf303fe018c6ab855f0eaa390a0ffc6c501d61bb403583650916157c1bb41f983f20b940ff46ed8d8a1bb23b3c06d06eb0cfc23383748ddb03ac6798d4900c20d946af85471a9e122c1be8d5d19820cfc60a80ea891735746798365067e03ac6af8d4f0f6235240aa8547051a3274376871d0ece1e4c30985671aa614741d5848b0886125c60ac46708de0abc6b347b18eaa03ac39883648ec301b47214755811203aa0cdc03d03351cd62ab8e428e6301b471a46d38da60b7c3be871a8e071c74376436581d604cc1b243518072027c1a846c5826e03aa358c155040a1cc21b2cd571abe35741c68cd70a8a0cdc07586b119e611b41b787350f621d8424b8443089a112c6b28d530a6e0cf4022808906c91ac609780ea8d2f00f43098e09033511f63d483eb8e06159a075cc151abe33bc075429b80f2390a10ac77703471edc3aa40eb982a068c6a4805901d6085466b8cfb034635246af85470ad21ac460a4215982a068c6a48d5f0a8e343a0d1c1a301d5066e19a8523197d04d6019807e81d704d40758d4b182a11f414d805300b2015c02a8d4919e632340ad855f042a049c0cd429b853604a46af8d5d1a9e11f460a8cf307d6359c364855b067e1b1469e8d5f195a1a5c6a946c5982a33cc358c13508ce1e243c887b10ee61b14358807f000a043a364c15b03690a6e23e8c151abe04d466b8d310d661c743c981390902359c2a18568826b327c09a812d196904d66798c9f0d92352460a8d5d00ae0a6c09a46478dde0cca14dcd5f0a8e1acc358871d0ee61e4c3758567197214846b3829b1ac9068e07581a31a950a6e6af829b1a92151c35986b10e3a1dcc39d86eb194a0a14323855b1aae345619b8d3e8537157414d8646993f327c0948cb4995b00cc6568612996b30543648d4900b2357c2a38d14993f30546a78d5f19e6015c3648d490a8e327c3d643eb88de0faa364c3dd08f91a5e6af856719be14846b08d65198615cc34e8d6288fb30546ab805b08fa33cc34b8d5f0a8a310a23ecd571aba11b436443eb85220fac2a1847c86a70cd41a94c7782aa06223d6c1550a8e3482364cd5f0a8a0cdc60a805b06de1cd43d886ab00fe001465a447f80ea056c1528c7688fb1e4c3d6847e87d71c7435986c9022103ae60a8d5d07d608bc0d980eb1a3633ca075cd5f074a015c23e8d3100fe03ac66b447d9abe0e94359871d0f2611f469ec4f90ad511f62b48d5e81d703ac0198d5287d70fac19f822f08fa06ca34bc69700fd11f603c8e2c87d730546ae822f1aae34f40d9805b1abe15141d28d4119ae00bc03f847d0d66153c38e8d670f260faa6a0c05b1abe151419b83a5025a11f46798d3f88da0dba69ec22f037134566878cd6999f0554667475f89521d7c3d7876c9a27151c67a4d0f805e01fc621c6b30e3a1e4c2b44b7b8a42322a1f5c55d0536191c2b285211ac90f7603c8e2e81d7013c19e815b16f603240678c8d188601c40478d0f00520fac1ee80eb1a2511f66af83910a8a1ce439a87730f621e44355807f1a2a337c6b0447988fa11e269dc6ed0a021c743c34377867e0dda69cc33f00ee12041bc4c9b80c2326a683c4d708c50dde1be83768f6701642a88d068f2f1ecc3cb456d851e15b43d44d3383b214a41e8858c9983326c66047158f821c5416f4cf582aa33d2698c02f00fd34be187827a9a530a3467b4d078f52177430e8d070dd90ab631782ac9a3b019468e4d258c5e1222371c33d06c91b6636c86e29a471ec43624d21851a062268ec54f19d21ea60aa87a89a3703240a58c8c8b1b15bc2c64d1988ce18fa149c337052611c467b8ce999d21ce268bc05900fd1cbe39787b30d5a01fa68ac0cf188600cc0178d5319ae0fb4687447988f212fa09ac13500fe00bc66b4d1389de12fa688c2010181343e02380c918e23232686c7b30e5e3332684c61f0a350a8e02d854e853f0a7c15182f49a0f1c743d647838f661e0c28047a78f621e9a682c08f0181340e0aa80590f5315443d44d0186620aea67ec33500660d4a67dc12d19e533e60198ccc99ef05542a9818899eb080c0c3454f866e153c235836e99e3013c09c4cef874a357265bccb70dd9))) (q (ReplayFast.packedGroup 6 0xa6c6e84c8599561e4427c451399561e4401a8c330722322a087c5130a0a183a070cc8501c231ac01a8c33000e043c01a8c3301c231ac016807e990b32ac3c8810f1bbe1a746ee440580a21b8a200ce090d25043e6ee8035021e30ca070cddd006a30cc070810f874a376a070c0351866043c6ee80e11ad6149468a8ddf0a8200d46758c32821f015c02a8d470296332a070cd15006a30cc0708ccb00aa01fc0708ccb080a37446ef8ddd0a8232ac3c887b30aca371428e8d0f08023752070c04902b234542028dd1067e377401a8c33011e01cc01480e11a4201fc35587291a4632142338121021e351a690c0351866015c02c8d471af604847174c8580e6030471882010abe321268dc2090f6d34562028dd1006a30cc0158031006635ac6e2853b1a1e375401a8c33019603546658d9d1a2307a46414d0f875207fa202c0351866016c6ef8ddd0a821014015804b1b8a333e2918cea990b1edc6bd44059bbe10142038cca8f5b11746ed877b1bc1101604780351866101401880331ad637140548c8307c607a46ea80d51b39101604784051b8a1eb46ea83e301511eb61fe8dde880b377c6ee85410a46382c6ee8523006a30cc02d80971bbe15045fb8bf900fe1aac341836f080610141fe87ac83ff012c0ff47ad86a61a4c265843107aa1d0c38c47a58a9a333a3b3cd9d006a30cc0648cca8e63119c71846858296351a2dec3c30af1113612582aa88971a1415b42bb80de33ea10cc06f1a0907566658035019630ca01bc03703aa059a0d7c03d04c205a20cdc03b02d10596030828d18ed04ae34f871a822f0c346ff40fd822e03ba071c44b06a500d6097803480bb09843388685057500d66ee805d1ba201b401a853f1c86376c02e8dd106fa0eac6e284f90f16387407e403580ba3744036803501c6119c0958e2f1af504ae233812b18dd038e6a380e31af604cc6738c9b1a1d04ae1be81ae81c7022402e87311ba101766a38035199601746ed846d025635ec6ee81a10a8a0e346b5836f0a4a038a095c46d00ba04ac6ce82031bba154c1c687a506dd03f60cd821881c7334464540359bb600d46358d0f1a8e038c07e87111a1637740b28d6a81fb35ac07e82851bba0ac46b58067025614940d88cf71bbe15042b1878b1a160596338821881fb0adc130821881c7023c03381ad034236cc6bd8ddd00c2151c3d6828d0dd21ca436387890c26371464a80e1021900d66a38ddb011232146e28045026e04cc6d98ce701c600d42de87671ad609840b286dd1c4203f4221844d0dc614dc6f047678266339c09b8db3034235ec6ee85471a7a326c3b38dd08b7b01140958d9d039e07541198d6b03421e4c6bd8ddd04b2151c2de4c858256367401c8c851a2207546b581ad034234546d94d11826e04cc6d98ce7089634446b581a11a2b35ec68d8ddc9a2314bc0b38e1506a532161cc8ddc825704ac694476388da376a34ccce908da0d4634c8736835f0eac688412b825604cc67381af035637746d98d6b0a8e19c43b18d1482570df40958ccb00be04cc6738ddb1bba0e342a38dd100da06bc0d58db31ad619c436b8729030e082439a8dde843304cc673412b9bba04ac6e28d21025637140d58d6b1bba086463581a506a104ae0448045035635ac6ee821918d600dc29281af1b6606946bd8d3919ce32140958de11a8e098c03081691bde1eb269cc1af1b6637740d58d6b0a4a34e43388d3f9a161e2c2b14d3d8aa604dc09781331b66351c2b58ce69a73151c694c1a51af5346e0308c9f851a327a1a8c0370a4a35ec2a387b30f163874685835102cd0866020808f043237540d281af035635ec6b585471a5237141ca8d1a9a5334a41cf8dda9a5314942a38db300ce15943c587890f1e342c67d86170ce2374467383ab190a37840958263056e0a346a34219811e019c10c8ddf0a8201040d58d6b1a5237141f18c709a53346c690c3991bb5346e01f85250aca1e2c70e8d0b0d26059c1e581cf1951086610c80c09a2b06ac6b585250acd344e10c8d049a2337146ed8ccb00be151c09b8db3193e122c1468ce70256351a687c1371b650fe602c8d3087e70fcc25783f8869f00f41a74cfb8aa601943948d11030d33de1108cf38ab238ca677c0e3021933a60318d1499af17bc28d4cc38dea1ad2660c6bf0eed1d561298754997f382427c4cb588ba0d9a1a7c44b069d32ce19282f4995b155c7184ca380c21eb264fc523031132762908566991b14b41a9456b88da326a2b4c25101dd13e62b584f90ad1321622e8cbc98df01b47244c1589e2054204ac3c501291f0602f8d128f6f151c0c347b38a4615923d7cce90f611eae32985e10ca11e8e3d18d59071235a23d2c73b0e06061a3d1c39f070e356a1bcc55f06f11e862a38ca28f3f0e446594787860e379a358c5470d610d4619a83508f0b151c2b4447d8a8e11f22b6c0590ad91df60ad8e3883ff0cf40ff477b871a2dea3b9c28f0f651dc602c8cf48edf0cf4661429380ca0a4a238c33708e11cae0328d288013054c00445498cba152222dc41908b5051609d81448cd3195c334416582a605920b4c15302d1051e09d8146829304ec0a44141827605020a1c13b02850d3619a834c869f0cd41a7429985660a620c1c15503050dbe19b836e830f05540c3418582aa061233dc6590cf5066e1cc819a81cb) (q (ReplayFast.packedGroup 6 0x38e62e085c50a3537de02880a69ac3151c66f41d5860e07526a7c23d1c71346e2708df699eb14846e54639864a18e23b5c4191ac11b7e26d8d4e8cb70c3436f43f9874a0fe22efc0591a3504f602f8cf481cb04f407241bf8cb6177a09fc65b0ed5023609f808c82af055c0df4e2d8476394a6cac3071b2938a61878e2c99f30c2c7144c8d873633e201ec03d19191ee618487b888e3018c23843e98a6a0fa2027c537009d0de603c83788f2701443c94e53865217240c78e069b2b134c6ca4e5189a6191c6ca4e4b861e041c304827e98ff062c63f4e4785f608dc1994e45899e34f2710c4d31c4138ee71c851b0cc2093c6fa4e39831e17147034e378b8e02ba6fbc48f1bed038619080e09c6b0ef426584a89c5f046419182a69c5b17f43364e2b85de0b8c0b581f69c5313540a34e2785d60b8412085a303f538960388c788b5716ac10f4e21813a051a70bc3290b8e19fa684c6251a11385619584f1015e1a042e18d08982b0cac60a42df862a08c40de833305be0a1c10543e9809207c40bd43db87b60fa425f4e118066148c3cf4cb5806214943cf47b780b21eda027c04f19690fae1f581869c1b0a340c4403f807e14bc0b3479d803e1e720d7c52f035d382e2a385649bfb148c34946c587520f861f086c49be3042c09c4ded86d20ed26f3c0410151378639083328907189c2414ddf88da00da299c48718dd0ebe198885e86c714cc02283af06c537762f785e89ac701346b146b180ca1ac26a5c02d1a95376e02d836e9bab05640ad81b09ba30cf419f83b49b97150c2b3436387c20d8a6e2c5fb0cdd36ce28685ac9b3b0f441ce86929b2f0274403454989b20c3c2a4435188d60d442a74d958142051a6bdc18b058206da6b9c2cd027201340dc4d6b8b22166c28d41d588321314050814703aa3582093c4ef0c5e049c24347238c560dc42e2818f0ac11c3638687229acf198c1acc575097d049621583590771048609081250051359627286590276132435f4d6384f233da6b0c4c507a9357e2cc858f0a3535762fb86070a35355e27084e5150d354e28785030c1d353e2cf83f69a8f132469e41e58d7a1dfa0f0c1e505a6078269ec3070136051a67fcdbd185e0e146e440e989a203a43dc4ceb85f608c46754cf78a7205ea116c62709da1a02114c22d05d608a2675c1bd03c5339e218871698d7171c63546398c72304a635c3291c79310e2dd8210986716ec6f6867a982f17b41354c13823a0aaa608c21103b6103a5fdc1d104cd2fe6314868097ef1be410847b98b0e134433443d5877a0f523d6c5fd0cdd1d8e00687688ec316742c9851a8eb312d41fa473783220a9a21dc43b01dd1bf636a87588dbf05ac13e46c1886e1212357c08103711a162d08e1e86ef156c1b9429b848a1c52111c301099602840f3c0f70291076e380875083ab1d0c36841138ab61d82074c7b90e860f52070c18b0449014e02980e100ca018c60840e180a6305c0308c1280a7015c02c805b19fd00de02c838f0aa601fc360836e806b14bc01b400983aa038401a8c330012014c02b805900b6351c6bd8dd10ab2088437081271c6100260ed8dd11bba03842ab81d500e60ddc01a8c330012339c0178c85022500260ed8dd101c2155c0ea807306ee00d461980091b8a00cc03f8cab0f223774070855703aa01cc1bb84f8801303840ea80730aae00246b5804d1bba0ddc01a8c3317f603a4635802d1a9632ac3c881e70a8e0a6c6bd41e7806a30cc5fd80e103aa00246b5804d00e603a4635802d1bba155c1bb8c431a95076e0048d6b1bba00d4619836903b600ac019802f005a37146738c6b0a76079c3d686e31a2a0f8c1db41e79bba151401a8c330722076c0168c6b03ce08040ea808f0f2203040378d3d1a8d079e0ea80351866076c0168c6b011e00cc6e2833d005e339c0158ddd072215140048d6b02b203840f3836f0e6e1cec36387030d661edc6bd80710a2600a414280e70222351a0f3c0351866076c0168c6b005e339c0198dc5005600246b581d501c22fec074806f0ec6351a074c08f0a760cf40ac802901d203fc0bd81ed03ce0bd411180c083b700d46198ddd0722151408986ab0d0633ac0ed451380e233da0edc68503a9044e01a807f186500266ee81d5016203842d7803518662fdc5fc81610062044c6e8805b0722076c0388d7b036608bc03f852500621ab43558d0b0e5200240b487b7060206f437e41db9bba044c6e881db18d600d461983910062352c292851283b700d40b081d503b60382089c16103aa038401a8073022631ac0edc08f1a2606cc11080c0822700d461980cf01c2155c0ea807306ee00d4619803102261b7c6558d4a822703840ea855700e60ddc01a8c330062076c6bd81130d5e352e003807e82270754070807319ee0a142ab8e3108ce00d461981270d8e351c02b811283b7377401a8c33006200240e981db0a4a05a407081d5016216bc5fb8bf90a8e0fac37ec54700b21edc63b824506361ad610886fd0d69352619584f10d01350e03987349a8332146984c8d889e323269ec73919d51d9e2a3861281c700bc1cd80e283ab07546ea80e10ba21d9a202c53b080934e62f18256853713e40708559006a0a6c6194d298eba11ca025c04b06c1348629280369a2b14ec028836699d733a46ed4ccb8aee073214dc37d0722) (ReplayFast.packedGroup 6 0x391a31cce9506b60c3431c894f1b120bf4323463986b6197c1868e95065602bc6a48e010b5e16fc2e18ebb0b4219b42fb86070c713aee186894d13fa0bf405d83330e3e1c8437c86cd042238840dd824102d62af42d181f69ceb0bf47104e6f93fa269c736c1bd1cdd3626574894f0b42087c17e8e6c91ab252c7108aba86b70b1c1ad4633825e35ea1adc8d50c66199412c868906b608fc1938e37129e39d44d484d50da208dc35d809b1552107c3c380df016201ec22c81b703722b74663817306d636246c68c49073a07fc6c14eb9895a12e41fb4eb7864e116272bc161050138ee0978c1491ab18cc344823d03820c340b581f70b3a164c1938e3711ae236c71d475989561d623ddc7bb0d4a3882319c63311aa092c75b8e970d1227fc4d48317037a395c3658e749caf27fc37c8e2f02fa395a75bc30d11aa092c319868911ae236c5738eb59d3a3ab2759c62f0ca13ab619181190556398c752c663038a0bd274ec30d02f2180413e48d58c663a7434489ff14ae26a446c88d5011a253a73ace7513513a76319868915ce2fde3b186508c6702bc2d78e9d0c660c941258119182a0aac05886291d6518ce74e80af0b5e199412c867506b613c419586330162054422c810b0176257c4f088fd13e6107c735836b09ce1b2c711875b0812129423b86151a9118ce74e8e970cca096433a835b1d5a02bc1958e951d3a3a5c2e185bf0b5e3acc7528eb50c662fdc4084eb59d4e3aca74ec30d1d3a02bc19584f100ea160a756c95f13c223f426a8eab883e1e1a74ec24b1cf137d620f836b08151d8e120816b0b061abc63c4583848205ac0d8444185b6081c14b43fb849a37d2196c0bf1d590bfe1ad8e9d05fe0cb422083fb108626144eb81bd0466092c717811902fa305449180b11cd61b2c37c8e81041d0fee1ad8441065a28dc4c283fb1c6e275a1fdc87710e60234491417f82c209ea046c0bb063606f411983090cae04ec26a809b0f0e39ac36586d10df21c5435d86f504160844123824901ae078c0ef854d02fe16cc1fd8583006202343b14e79864a197c717811905ea30540e18e5f80e20302220ce9d1cbe0bfa1adce9d05fe0cb473c835b08813a4e6758e918dea1b423f3c42b0b4617523cec0b1182911062208e5f015e27ec2d780bb1d6505de0bb8c708c731904749845888830cac2788ea5015e352432985bf0b8601d431386010f3a38c422082770362174431bc089076d18ce05785bf0fce1f8c70a44419a92189c05785c306563a9430085bf0f3a38c4278865f1c0211043b78151025e0ed226ec7450e4d110605785c30b7e38543ce8e9086b7092c717832502320aac31b8c1500e218cc2788639018238c40108025012602bc32f85bf0eae3aac0b985cf0ba20d6c1d8844106ae137425f4eb39d2e27ec4d2894b062e2fde0de8bf71cd5210e11f88429d630d541f94e799c6e0cb2268c4d10b0e39e23bec47f0efa01c460a40758a261df403a81509d5f0d5c7434ead817a00a2755c173011206e2754c24f0bd1204640688110a353a9e30086529d4b093c2f981dc9d47134426a89329d4318043254bf797ee1b2a38ec233037a0c242688587013e398437b871d07a93a7e05880d69d3b0b1c17f4e9b8b8e176273bc6371ced3a66743800f008a38c41db4e97846a08dc4af4e95862e0c544e34e938f3a146c748c0250181182e12782f486b70d6c305853c9d1f24ec7108ab08a0f141c28186408f331e6436d4e8d85ea38040e2851a8bcb179428d4e8b80ce3052743c3b9076201b47184e8386aa0fba0e6c091039939fe278867c85ff0cb474182ff145139de319851a9087062c2cdc089036d0bfe5158a0d05fe20fc4218e771c6e26d411a83171d1625b40de8e7f0de2398450c85910b363a1a745c83f1086164c2ce8e879a12194273cc09f07ab106c1ea4e77941a0bfc41f88431cf239dc71b89b51d0e25b40de8e7f0de2398450c842b0baa16fc6a48d0906ae3a2604483b89cc3161c7304e7f8df239fa743c8430ca2187c12080890bae06e40db85bf02de1d5a742c1c50b793a0e1668a289cff39fc0574e818b5e02ba73fc5af1cdd39f62e38e7b847a175a73cc3171c6e26d273bc22f046a175c2e389b4865b0cb45164e759cd6253a739c089036939c6120837a865b0cb45734e6f81760842736ce21157d39ae26a8d3c9cd308fc71c85d69bd305ac0e08de89ccf146c731819905510cb61968ae89ccb05840f04e638c4618b428d465b847a196c1748e3a9cc3027c0f14e5b882a01ec06f4e598422324637c871e865b2a3417f88db11ae396416b8317065a0c544ff8a57057e194c32885eb0c0618042f9862d15a238e428d84cd1cb6164c2c8857b13522afc334809f1921396654682ff0596194c2f5860315a2133472c857b0cd21eec3528e691ccd396673189ff05963984329860315a217ac17f8e591cd226a272cce650baa10542158e589ccb06f42d780bb04221bec3668e649cd30b2c72fc2411cbd398e16586530c062b4426685f30c0217ac32882ff11b6235c71c8e5b0af619a43dd86a51cc6399e4d48e659c8a253a731c8d711b638e411e85930382146c2ae8327044d398611782371352397e0448e5d82d606e272dc5d70baa08f420a842b1352396655f809f0b0e0ef40744e578176082a72ac30d047a05e4729c1c103ed)))) (q (q (ReplayFast.packedGroup 6 0x106c3c34733860e3914747421b843601fa388c67b0c2a19422c1c6d50b0514c629885d48e1f170c33f417f8b7e05fa37bc41b0c8f02ec06d427b838208ec0fb420d84f6083413d82c70c8d09be177826f03ed1a960618c188cf30c3430385a70cd9050e04e81428cb70c2c6f94639887a18842f98ea88c5b046c24445918706309a13dc2c704f501a60348e8a8b071ef4334427b848205ac0dc816b0002160c1868133050209ec49185eb0b2238aa2d8cc0b186a034465340c79816300c0638c1a8b231354185857b0b4619a43dd8a6e8b07000454544398c2a19ea1adc37d0acd0b7e0dc81b1051701ac63c427780d633ca124c1230e6d07863148d488337167472a40758b7601d2086c62f182501d605d8212806313c41958074800300c40f08001046e0b1c14489a480030784124819b0632000415882cb1d7a1c8436688d5000a00c2000c031051600c40f08001000a0a242a48d890da21d0c46588c71576265c269810d049f15ec1ea410d861e19b42fb86071cd100161878c90800307841248031061e066c18c82590a923244056828b1b12093c13b86d10e420a1412586f51d7a0adc388870f1a16348c00085fd1c5209f432585990b1e0564311862d1cc6204475088288003092c1428549061e197412c89fb157626945668997037a33ac0ef857b0b0a0464191866d02d23aec0278001000a0d2c0868c4085170a244a54277861e32442a482491b12093c35286fb0e4209dc144c5fd0ca509de09d865913f6269452980bb05bd093e36682491cca18e2124c2fd05f623ba0f0c2c703c1083618785aa83c3301c018417385a60cca018c03102e6092c61c82cb1cf105fe2c885bc82e700c41ad85831872066c4a689a7013608dc16588d3119e0c6433a8659041a078411f817305c20b940bf86d10d761d8c2f982771c7206e4115807b1d3d05fe1658173047e234c4678d3d1c8a1304567860308c61ccc21b843902fd08364a689a7013608dc16582fd11a6233c75f86d10d7608fc32986010be609e471c81b91cb617620f0c9a7013608dc16582fd11a6233c32d81bb047e05cc10686d10d761bd412485f31c7239a42ec857b082a078406f816100f606e2124c28104fe058412781e1048f15ec734420d859605cc11f88d3119e34f472284c1159e180c13f84630c9e0ba4127843702ff191471c818f044d00c61ad894d0b06269c04d823718720b2c17e819b063227f40de8031049605fc36586f11cca39140ef8e57159d05fe37c8e2f02fa16ec106403183360d6c61c858313fa29540bf89a7037a253404d823705960bf418c86590cb600c47498ebe82ff0b2c170817f048e2b3c30181070501091e4d381bd129a08dc17e813b0632196472286cb0d9a1a9437c875b0e2a1c8416f8ebd01620a1c144828b08b2083456d86790862101c23b417f859609dc3294031863225344d381bd013608dc16582fd02762344466865902fe3af432d8ebf0d961b4435286f90e2a1aec37a82df048e09241438ceb03be02cc05b820d0a5616bc2db85b10ed2175400684150062037a32dc09b0276196c0ef816104f60a0412186030e2a2b3c3658e448cb704ec37886f70e2a1a941218e4504fe180c567417f813604ec38f87210e2a1b3437982431cca05fc0ef458391b608f41ad8c390596234c4678de90b26160c0c7865a9d5b1554322465b8b3a1d842f9865a91b70c3461c82cb06b6234c46788db04963ad2725c6150b5e19ea46dcc390efb0b2c5fb432f82d609040fc419b865e066c46d8ead0bfa392c4d4894f01360c3c714866f0af6130426d877d157e3b06368874307a93ab6197868f11b5392e2fe830f0cde12ac63548db86b6066c71b8ae883370cbc165835b0336092c76085fd061e392c13f827d01e2056476188db129e27fc56882fd099e051436886f51c5219bc2bd853509b62afc04e8ceb1d5a26a2761c629192e19ba760cae9064a18a408c82aa83370cbc737819a9d43026c18785491c5232446c48e938af63a4a737c5fd0ec70b2c329468f8b4238a20cdce95065e0d6c574876313fa269c0de894d013608d417e8ae904b21a3c3e38d0b1cde1b2c378814103c6077c295819a9cdf1be405785af1cdd05ce30081730501395e3018e568ec70d6c1658ec10ec63a82760c8d3119e385605785bf1c293afe0788107028a133c5674ebb84f60bd40b081bb03bd18e6366877d05fa3884379830f1b122654304809b0c7139960788107028a0504267809b13351df626d84d91b1118e633982810af6399203ac77d00ea39fa197c32f04960af431c8e79823231fa197c2c7065d18e6197824b0c7230e432e830f15ce0c9408c80af05ea30542df81cc98730d6c5724639861a18e4186835b065e092c73c8ae8865f0cbc71b8ae6865f0d6c19782351d2e27f4603c30d0c733244323432f86b6096431c832f129627ec3478ae50f8e0c3c2a48c911a162b3446a8abb0da2027437a8647134a02b40de8ceb03be15ec2c281690cda00ac01d834b0062181c1b38c07026630e2323c30f048205ac2d08c731c56040c13d46399d2a0d6c31c8ebd0e421b343238ae9129e0c3c2a48c911b11191e75e80af0b5e191c187854919223aea75ec3331c8e0bf44774ebb8e3e1c8437c86cd1b1223f473688ee9b130bf47478e211c8a2652648c59f043d191e4d38e6f1922) (q (ReplayFast.packedGroup 6 0xc1c0a34aa3823a349254ecac91546123c54e4ac98926125456448b19162225424788929163124c24a88b081fb03fc07e45378a6e0d9a770c0c3019203140668c08980303540698c009dbf006400780a69dbb157c28d4edb94fa123c54241cb839615e276ccec71d93308c7648c309daf08cc4c54ed5846a08dc4b24ed394d2125453f4ecb82b23b2a0bbc30d03ee05dc0fd4ed1873a36ea304c5a10c113b3e26487869d9b0bf40a34ec79d8e36fc1c28dcc9d9705740fb4ec9870630a2763c391073a36da762c4c5098629aa023c04718f903f621f80fc9d872cac0678b029d8318645414ebf9252027453a492f89921314261892e980b301460c80d3183909be186826e8d932b842478ad487df136c1f7424d82b21b2207ec24d01f936ce2818db2926f131c26484c5126d3a361868e8c9d7b068c228493f898e1324261893e9d77371c6e98391185932ce32f824b19653ad60a581388be317c45414eb182361212755c09d11d13a8611989d49d3f29ec24a8a64852f0c5414b45f1891e29ea2c3c4e108e503a62c3830901d1145e28b85110c81006e00d800f0211160e2f88582986713646194733827603dc39985f281db03b40a84e9789b209d4337426781ee099c2f9460d8a7218326f4c5390c2103b607682f4983737a451542a1837a1ad212bc02104ad03b615080ec8d4b0c543524041808231c2008c011183517966fc85e5097d190e32186808b4f169c2f3c5f90cd903b607682578bce095a72bc2cd0ca52fe627580bb1cad079e18184cf03cd0b6e26c845e84bb04545fc414982760b6c12e81489d2717ac3354601863a1802748c4ef19893a3e122826a9d170be417d896c98ff094463f4d3b82aa34ec0c24e658c42399273cc6210c561d82732c62b1ad510e63e284388d2b156c34a48cb837a08cc4654e5b837a0c0434d4e578b7633aa669c3050cd1143e2878cd298ff0b0c63f4e5586220bd2715c18b058238ba6f1cde30ded383e0b781f88d4b0acc3524df382de06c269fc2cd036d09ae181826a879302c4625426b84d617ca049c09307910086010801b0181128e1088c110df6128c34d429b86360a6a2d4c16f0b5207e2383c3030be6383c3834ca79512329c5294d218476062c1908e0686cb19441b286528a4b149469f8d2084ab198412a82f48027008400980a88c0313a43004269848a0acc1344de9856629522d5c3110b5505b60b68085037137160b786109b1323544674cf389b23712675c3bd0836103a135c0f704d5335e0b680a503f1332e06081509987167c3354ca7856628a2647c3150632295a644c2b304391b7e19e834112be1b7a2d2c4db0b490b5e0d882d7036d312e08c8c149887134c1ea45a58b4a31062fc866a9873136c10f866f0b2a169466b4c358bf6194a619c5fb0cd5306e00780c084bb098412e8cc303bd0b6e18082da982f17846a9863c982713643074c0b8da6050212fc25f03bd300e60180e0980f16bc2eb4c0385de31fa121c1bd062e082c34d817d048638ba5fdc2b314ad2fe61288c7e932f0c5c723421d862a391a048c21d01211cce36586cf0e2a1c245fd42db8d961b4438a86f504b50b5e0218cf684b70b6c12d81de842701ec06c420f84260b5c107470d88563ac2352c6a505311c1e07b8c168d4b1c3419946078bfe194a2f9c303099e03dc0a242678d9e1c24133426986661c1c134426b9c1e09aa2c1c5ff0a35093e26a830b0b0633e2123c023002a02a2106ca5315ce186456c408d988e1a946504001811a083400089851246026c2f9830f0a92324453c8a6f0e66133c3688743048e093c3364247861e32445378879064e197470085f70c0e091c1ea495f804a005c0534609861e182426c86728ddf1bbc72348db862a0cca2f9c2c70be5235e1aa84608c6718cc63f48d590ea1a2446b487382ba056c113460b831e08a2300c6190cf5048e21b84d706aa117a08fc123023e00a22f9c001124608340008985151639ac36a87bd09aa0c240468a8b10ea21e471b80c70ca617ac30085f3048e19a2140c6610c15011e023804905011eb618787ac8b63135c64440918122332a063c87315c9030e06385b10186032c62548d382161e72439c87315cd0236163808c821b0c8c08648a79146229c01448cd864a2fe2465c31f017616ec275841b077a3042439c68915110926191824884fb3a5c13e89d69053269c34489a88f7313ac619406b836206e40358e328e6f10ac2ea42ff837a1ee2046c08d0e6d09f611a82331309023613e808d061e0bfc2a4866d0cde15ec26d88cb060e026c11981bd0e66078e74881e284fb0bfc046830f0cde1304336857b19221524106895f13ce026c7608732811b1cdc000813b05fe083454589d7130a195c1848e6b013608cc0de86cb0da21bd40ef8161050220a413e82e1151239ac36586f9037a08cc43b8873025202343dd8a37151a18a415548298486092c38a831b146d11d62738e230eb6103c252847485ff0bfc39bc00112450bfe17f8609061e324441488cb060e026c11981bd0e661b4437a81e30af600041878e1f098208cc6488a6f01761cda465c20d00022612414c00113ad0bfe106825900022a2c4eb898509aa39ac11986cb0df220a417f8a6301763aaa414c98513ae08cc408c1bd0f770c7c05d8c428f730c243dc8c8f1cc11d8e2ad863c8e6f) (ReplayFast.packedGroup 6 0x15c2ad8695079a14e45c08b8f0d8e2e1c08986ac81570164055853f0ab62fcc5bc8ca30dd61ca465587890a660e945f546c7873a04d2055c059067e198c3308159079a146c28e853901561b1c2a380591c1a159c5b48b7716de044c3c546c781562f045f880330ad701fc3568be50227387464640ab815604465e0839b17c902ae1d2839d177d014e17882ed054e01b405583cd0226014c3638111160a2bdc64f8afc82231b1c088856a8d8f198432f8b7116f22dac5b48ef70c8a119c1b78cd11915044614681110e56328c5e941118cc2197c37486eb0d8e32ac088807f08ce00cc396c645179115ae5c48b831c222e02055c06d00a6123429f80ab17122bdc5b18b8307221cb42b586aa8e5b0e446a5807f163200bc0f48b4f1ac62e3c64e87890ad71a0c3d340ab8a7e01b4029848d015615545f98b0d16f22f6c1c88ca30dd61ca465587890a67352c03f8c9d166a00bc5ff81e91ac62d82055c06d00a612342b5828d15ea2dc45b58b750722101c59c85330f2232ac1fe8b6d0e5a2da40288d4b162e023c0f483e301551cb61c88cce8ad714fc63b87290f1215ac0368bd317ae1a7457f864f874a2f3a2b5c53f18ee1ca43c486eb19561ba430b850300da09042b5864f092f2c141c684968c9f01b41c882b71de609643c9456b80da13e458282b700fe0964015817a8a672bd45b88b7507221a7224bcbe507222c0a246c06d036d0eb614782af8cba197c51c8a590d12296a089c11316062f3c1c28bbe8227044c57e838f1779044e1c0839b15fd01b60d081ab035a01b41be82af025e123408982f105da0a9c1798661096e197c25d8ef7090a0eac3228555044e14cc1d68b9d17062dac5eb8bcf051a08144e28493138d0eb61c68389170e3bd41d684968a672ec41c68bac892f01943958b650f4a2dd2246c12f055e01b40d681a10a6612dc25d848d1dee0bc417682a706fa0eac24b8bcf080a2eb45c18b6b17b60a342378c9b149a2d5c22e864e8a6704bc036837d096e12ec2994497871a0e245c38bb117d63bd403287a9075b147c65b43ab87560e0c1c68bbe87572f3c1cc8bbc855f04bc0d08b89035a2ecc5b882af17a6154c0998be50ad62d72157c1ab174606845c4806d06fa06b409782af040a080c5f78d43168d0abe5c48bb316e20df41d58d4317de15340998be516ba326c233846f055e2fca1d5cb8917662dc414682f105da0a9c1be82f3044a05945f7813316ba0eac2a68c9b08ce0aba1d5c65f139a19dc5f941658cc6197c4df406d834206ac0d683ab174601b43948bb3171205940978b7082cb198c32f806102ca0a343d2853f03061cc45f743ab80da1ca40d681ab0342198c176865f05e21cb427c878b1c3a04bc15384970a8e1f0451f8661096e197c25d8b6716722dbc0338b9516f20eac5b5848500ca19143d2855516e90eae33184bd096e12c40ac833f0ab61a541e685350a722da45b98b7707562db41d68282972b2dbc25b84bb0c2a0a3c68e8487030a2dac1028cad16e928fe03081651972061c3d28bb7177608042934497834204bc036868316c6125c77b8b830f4f33a45c34497825e06845b181ad16fe0bc417682a700da13e43c78e4d0f4e12dc25d84970ab62e445c3848708de0a440448a3e892f2e5419f86630cc205641e6851b170214e45c7849717220a442ee861d08de2e1a24bc6610cbe125c3224b95867e198c330865f02b214fc2a183cd0a362e445c085390c8a2e3c24bc467170e112424b49df8ab6120432249bf8aae172a396cb7d0e522e54651812f16c901b60d5878900da13e45d1406d8f121cb40d681a109f22ecc5c4806d17a626fc68e8be4937f06840d6878909f22e24396806d17a6154c0328bf3137e061c37587390f02119c654855513bd32a65c4855300ca061c37587390f022fbc2038b4702962dc42368be493bf1984176865f05e2191409782a6937f2fcc0d08b890cc6197c100820517de149e2aa85ca879b198c3308159067a14ec28d43ab8a4e11241e6834c80db06845c481ad0356198c17984bd096e0bb425884bb02b20cfc1d58bc100da2fcc34a851d0a6a14e40b78be508be2fb45f88449199a0d3401c83cb079a2cb45ef8ca9075a08945a3820313bd01b60d081ab035a0eac5e08335067e2e245d986630cc20bb432f82f102b218542a8828f055226fc28d851d0a6a14e45f68bf10bba34ec5f7806d0e6308042e5406d97120a3c2a8806d030a1ba43b687310c3934ee102856f1a7526fe5c4828f05e60bb42ab822717de081404489be87570cfc5c48bb30cc60bcc25e8661096e0bb425882f102b214ec1d586950a362fcc1548557051e089c5f78205137d3bde2a2854717053bd65f3836317b91ac677a8b4316761ac45a44ef58e521f045c6840717053bce5e98bc1070a2c12631c5230a422f1a630c553027a37bc01f4c5d98ba0e0c1c68c6098bb31741cc8c629de332dc3e04eef866208e2645c5230706322a1f5c54707d5333e0198545199d3bb603282050f4a1b6636c82388ebf0f0c1fa44778ebe11da3c0c5530f013bae26b845e9dd31d3427b4ee78b3e30ca772c3290cfd16562ca85bc9dc70c0c0a2414389a6050a421c2c11085169e18885a684bb0b0412e4ea3898e3a8a728c3071ca135ce0428d72937b0c744de4d2586320c5c18a89cc9847308c1ca8c309593))) (q (ReplayFast.packedGroup 6 0x1b401c8aff0a8e198432f803d0f121ca43d48c77161a0a144ef403d80da1d9c581403980da322c291838300ca11f458683350a8e0554576810b0caa197c3c587890f2238743948683030e31dc1b78201050a0a1c23384e719aa2c2420384030b662bcc3c1806f1a0a33ec21a8af1011600e400683530d26132c71a871b01ca00f409f4055801201dc02980551c220e4402d8b810f422f2427c839100b6151432f87890e521a0c0c38c7706de0804142846719aa2f14203814b16810156004807700a6056402a8b8100b202ac3d083a5177d02ae5de86610cbe2f2415784810ab61bb428e864506fa0a140c4405580ee014c291839d00aa039c0558e1d0f16159c7058ef701f62e42055c07700aa0e74291817119561e4470580aa82e301dc02a82b70155039e1ce85230a86159c3c587891c3a1ca468180ab971e32345c34055873a148c01986630cc2197429c80e70a86159c3c587890f2238743948cab19fa1a4c6818443079618440b8816b0b5a2e2c055807f1632015463e8b3a81cf14e41ce85230cc612f433084b709620564073833f0a361a5429f85670f2232ac1b340e7873a148c0198b831c161e4465580e7179d0d9e5c882b780b21b1a157c663097a12dc2588bc9177a0cfc34a40478e5e33f2004c07700da06dc00482af06ce0adc1c88047070a00b46428d1686cf0adc22e8366870b01b40db8385079a197428f852116662fd40f483ed1b650e1603b806d036e002415782b7008e0e4402d8369079a14fc029865f08fa062470582850f121ca4341818706de02ec23383850ca618fa1c2c561166a2d340378d12808f0f345c38385005a2c640f487931ac62e3c3bd87890d060a8c5c88555171a101c1fe8b3b170a0f8c023438586ea1e7c0f585211ac62e3a15bc39100b60adc6a08b4e856f0e4402d83cd056e0e141c8802f16b62d6468e8b610aaa0ff45af42b787220f3402883eb005e0adc5ad81e907c6347463e8b61166e15542038b5e87d70e4402d8385990a01fa1b3c3690a7601440368367080a10ac1db43759716147c3cf42b7805a00bc58942af801201b403b805315ee01b41e68b03071a34745868555054f2c24203829182962bca004c53b067a01b403b8663097a12dc17684b105e205640048af715fe1a541548b0d051e0f342ab8b09096e14ec0ac833d0962198c25e8695161a197c23d4009879a01b40db865d052200245ea81eb1b66174c1f68bcd01a22c92004c29100ee01b40db83cd0a760d1419e8663097a12dc258865d0cbe056434a800903d61b143c98db304b20fb432882a70ada2fac5f184f5018d0a9e15780d1163100265c5800917ce01641d287a0852301dc03681b700a60a9c1e68557096e14ec0ac833d0962198c25e86950a3e14fc15b82910ac62e1c3c883a51956352c58c8d0f170a032c0a58b3a856f147c1e6853f17222ff45f58059074a337c1f58791041232ac5a68d4b056e2cd2153c51f00ee01b40db83cd0a7e2e0c1488bdb0aaa2f5c15387890f221ca465585df16862f3c1d28d4b164a0ade0f4808f1bed0a9e3278d60852332dc68140e7874a345a03bc05300da2bec5bf82a717560dd45d683cd0aae2edc5d9807700a20cf40ac82910f121e443948cab0bbe2cfc5d883a507f22d4c0738029011e0ada148cbb3052213e21bacbb3054e2eac1e6853f00da2bec5bf805900a60e440db8375175e13e43c48729030e0ffc1008b3f00de34140688b1e86eb0e441ba8d610ba62ed21bac39100b21e243c887291956061c10085d1176e101c59f806f1a0a0ade6a58b1e854f2dfc0368afb054e2eb42a98385056e2eca153cbb316fe0564029806d15f601641538bbb0aa20e7415bc4fb0f650a9e19f8663097a198425b84b10cbe1bb4240855b0d2a0df4322851d050a06245d9405380da12340298afb16fe2ecc5b380590a8e0a9c5dd82b706ea2eac299c46f0f6513ee02c846f8f2232ac363437580da2bec5d982b70a8e198c25e84b70962056419e853b0d2a2eb41ba87890d0633a45d84375896e056419e84b10cc612f429d8695175a01b457d8bb3056e151c2378bb906ea07ac66f8bb488df1dec5d84375896e056419e84b10cc612f429d8695175a358c5a9802f1bbe2ec215bc39d07222eac5d6855b07990a9e036805315f62dfc02c8b67176632e4375872919561e24153829119ea2ee46b18d3116a50a9e120848c85230e945d840ab805a147c6ce4053891a01b402980ab05222e245b880590aa2340c3758cab054e2f04019807f06fa3bcc2b68259056e090467b817b17e2140c3b9846706e50ade007804d16ba0dd464d42a7971209043c982590ad90a462468053054e150c0558241052213e42b183a3073a0e4427d851f055e0a3c68186e90eda19dc30d42af970a2e045c186c517150a463c4878f0f221ca430b8cab1a062d8c02b8291056e1b1c12c879317010a9e0298543091a02ac30a82f105da0a9c120846f16c62e3402b82910ba2173c5c28b8b07460abc28f85650c961e446b18cab1a622d3a237c0590f420e941ce839102272f3c5df8be90aae0f32055c06d160a2bdc57a8cb90e521e24374876d051e151c036856309f618742378b0280a71234036805301562c1457b8af5161a151c651855b0e520f343c48afd0c262c0a055c33f0cc612f425b84b102b202ac5c48b631722) (q (ReplayFast.packedGroup 6 0x1cb2015c39100b611bc5bd400980da0024015803715ee00e45c0803d1c222e0a01ecb87067e0e7433184bd096e12c40ac803d17221a5429c8b8f197e323201ec39d0a4600cc330865d0a86372c245878b169e38741388077199a110c6f48b8e807301b401b8af7001206a45be83cd00722e0c2ab80d5170a1b142eb403980da00dc57b800903522df401c80d5170900e601b8009005606a45be806d15ee2e1c1c88369079a14fc01c802d005e2c645a783e3009e2e3c290877b0f121a0c1518ce917222d8c2aa814b0d6100e601b8009005606a45be806d15ee014406780c916322cec1f18c7d03e20dd201bc009059a01b40158547006e00240d48af9007a1e243948053050a1a0c3c5803916161484581805f15fe01641be8399073e2bf458083e100990166585828500de2c342ee833f160638740aa86630cc212c432e84bb02b201641e6851b15fa117c29a833508922c1c3c18ad30afa0d3202cc28500de2c3457c82f305da155c1138b0900b208141b889e280df198432f876280bf197c032838d0a9e1e0468c8b0c80b32be417982ed0cbe089c5848205140618644fa4053830a1ec4100820515fe059458440398cc2197401c403d805613e401b806d007a2bf4015854706fa158c28f8b0707c22c041cf8b02807b00dc01e802a806f00ac01b87290f12014c1c8878480a700dc39487890dca3874015800900b2014c1a2805f17ba044c1d1869c80b30164029c06f18c6014a037c6610cba09cc29c8611088601bc03bc523073a33f2037cbbf00bf0e943c2405980a6147c27c837d074a0f845f340538a8e158a026c53b05e60b9c25884bb080a07fc23181fb00bd00de02c802b001206a401b83a5073a0e445d087a5022500de0158009006e01340298784809b00cc026403780b200ac01b80770f2232ac363805380b200240d4802b006e014c06787890f4a1f043db8201178a2d04591808f015632e45b4806f02ca33ec5de40ab978a198c32f8527179101de6318e0a80a7151c02c8533172d013629186610cba09cc29c861108860d4c7048e0a806f00ac00481a9079a00dc02680530aae1a745d24053809a2e745bd8ba7190a14ec330865d04e6184422e8b5107f22e82026c3cd0f121a0c0268ba50aae15545ce8ba905462e82026c7b70402177c59e8053009a2e7a029c79119561e242a380531a962c72029c6830a76343c0478ba1173a33a467d806f16c901360688b1d011e0ff45ce8073018100de02c87a5006e013406a8be0809b00ac27c802b0012151c02c8c770f8200dc1e68555009a1edc0298cb9019e197c3c486830f02186403b82c902d626b41188a9080ef00240d480ab029601dc58740ab962e01de1f485da80a703545f1404d879a155c06a8bcc807309cc306403780b21e9401587c1079a151c01b8789019e00e42ab8555009a2d0c5ed8cb902962daa026c3cd0056151c3e080590f4a00dc3c487911956033c01c85550d060024036804d0f822fac7618b451972023c15d8b6e809b151c67483f905462de40968b6080731a0c29d8b49165e343c0478be917ae33ec674806f16e900de27c802b801206a4036815917462c145c4804d005600dc03b833d00a20f3429f85570aaa2f4c5f9829316e202ac3758771168e014c01c40ab8e7202aa01cc0590cc6197c01c8bf30aa2061c10085cb0aae2f4c67680ab85462f9201cc6630cc2197c2aa8e030b960a1401c407780122f04015804d00da2c14163803317120164330865d0c1a15ac5f840398402060a01bc037005600240368b05171201640d48ba317de1e943758cab007204d45e04039971201645d18bef0f4a1bac0678b2d0e72153429d8d0f17ca2f4c674803916e100de004806d160a06a401b8ba280bf09c43c9405380de00b40178b2d18f62d72015c06d160a0444004806d160a06a4029802b17a5014e036808b16090136166800880732e8c17982ed044e2fbc2038b4700de033c6828b2c805714ec5d1802b165a343c01bc0d517bd00ae0678ba2801301b40298077001200e40db8b89005619440268bc1079a15545f784b7006e05642588663097a0cf434a8bd3080e01560a58b46809b00dc03683450066017c0268be51a2e1ab470e80ab17da14a402a80e31ac62d72055c6630cba07ac2d68d6307960d3c5ae404d80da0d1402f80370cc612f4258865d009a2fb40f585ad047e174c5ef83f1019608645a3405f86fa1bb4779404d97e214b401b82e705e20154026812904fd01362bd8bf1068a12f425884bb02f601340248b5d08ca2cb41fb8265089e0f4450b4055806601640f48b2d07a21cbc34940378a72395a015c039001201dc02986630cc2197c0ac802b079a2f0419a8037067e146c28e85350a7205bc5f68bf100aa120431d405597120554176865d05e20aa45f98551051e340c2ee870314b225e42bf8500806f002401583cd171201b45e98ef300be198432f863b0c7a119c1428054805700e40048b8900b201b40db80530cbe14fc288805f0ab615545e98bef005618fc1428c770dd632ac01b8b2d1a96022e1c78be4806f2fbc5e98037080e2d1a01bc04902b2023c08f402b88ce2f9401b8407005600b45a38d111659017e0048b8900ee0bb417882a9075a2fca02ac7af0f0100e6004806d1609002603b805300da002402a8af715fa00e402f82908073) (ReplayFast.packedGroup 6 0x154c09e86e70e0a080c63082391ad20cc40d68db0807f0cf46df80770a22007c0d381a5034236c46cc8d690662039401f86db0dba1c1430b8239040238cc1428133056a0984672403b80a200d407380770a22007c19e8545070632c46e0851f00ba355402f803b1ade069c0d28da31b0a01ac03282011c660a1419882b90ac501ae19e80e7070601dc2a28051196200d46e0851f00ba355402f803b1ade069c6d186db0ce201aa032c7051ddd00ee03b833d00ca361409e86e51a16059c01d806b8266336a032c33d0ba2090411f8dc304121fda02fc0e707060cf403b8051196200d46e0805d1aaa075c6c285d1080e370a02ec51f0a8a06ac0d08d851de235ba028c01f006a039c19e8025018208fc02883831b82147c2eb8545040208846b78065196e061a028c025003e030407380510a96154c6ec82211af1014601a8dd7004a007c03b8051018208fc6cc833d1b7e0804073805d044235e403281870dca1b9c685870500be35a4072803e80bf06b46d883310472073c0ec895f18d1017619e8dbf1bae366410083270796005c03b80e71bb20db402e81a11af2381c0c386e50f2e320c6998c6880bb375c2948d6901ca017c01f405186fa10b201ac077004a00d41f38de6806b0d041a1803507ca01442e980ef18d2366425f814f018a3322028c03501ce0cfc19e838318ba01442e98d8480a30f94073838300a20cf4062814f196100d607380770a2a1444284833d0ba6173402e8d9918d236fc6ec81371b620cc408985ad039e3bb46bc81a11ad200d436b86db1a461c1411c820100d604bc09982851a8a33940318cee82271684401809f10c9017603b80e7067e0cf42a2838318ba36146e1805d0b4204dc19e8d850a12005c6d183311102194c2fe817b0a4a355202ec33d01ce0e0c03b85150a1216b40e781371b460cc409781331a56336c02e8d55034235bc10286d9194503be19f833d07562f92073c077067e039c6ba81a71b5206946c581a11ab23734198805d01dd039e19f807701ce04dc6d440e7867e039c6ac80771b9a04bc0998d3519c204466518def0ce103be0998ce081cf0cfc19e8db700ee37342a38523035a36a40978d35196e328a072cd6903ae375a071c0e31b760e0c6e940e387120dfc6df4077867a0cfc03b808b9d8e0e3c1d2839b1b7101e62fd807880ef0cf4045807701570e041c68c2480ef0cfc19e807681170cfc19e8ec880f30cf41a182da80ab13b402a4077983e01be1cc8c2a80db08fc2eb4051867a014202fc7990b19016e1ce859080b308f408b4055867e0d0c2414053867e0cf404483b480a32efc6fc404d8d9e1a7c229403d84c200ec0b481af0a5636e41b18dce8073011465e40378ab61dba017c6030ca500ae70d84f680130024017837d198e00bc015806d15fe193c5e9402f806e00ac004819d005e2f4c0cf803900da198432e803d009a397427c878b0f223874655807700a6110c5b5861102522f642278b56809b00dc015802f001206745ce80cf164a01240648c83168500f601b802b005e00240ce8b9d019e2c9402480c9168600e45e98523006605bc63e83cb080213e201bc039005e00240ce8159006e14e40b78175007a01345d180cf01922cb46418b46809b014406780c9009a2ccc6418b4a80a7015c363405196ca015c23784f8807b00f45d180c900a900f6019803d019e0324026814b1695013601984f90f1638746fe8c8d07962cac63e8b44807b2e9c27c8ba11a1a1e2a01cc039005e00ac004819d02b22ef45cb803702de05d406780c91646320c5a04039807200bc0158009033a0bc425d81590a760f3401b819517a62e745e684f90f2232ac6a580c9164a2d0c1f18cbb011e052c0778c948073002403680390abe0f3420a855f00f2393a01cc02f005600240ce80d5173900de3318661067e3b72017c02b0012067c0ce806d0cc619840ac8aff067e157c1e6851b0a722c2c57e84b109762c0c22f844915f22bec329833114f500ae004806d0cc619840158b050a8a00bc58184f90f121a0c6748af5006e2bf419e853b0eae0a9a01bc00900da00ac581802f033e0da425884bb068a0ed401b85391616117c2248653153500de036802b0012067c1b48345076a00bc0ce815915f62be433186610662217c53287650a3500be0368497005700ac0458009033a00ac5d1805b005e0f342ae8bf3006e1cec359807f005a2cb45f283510886035468a83e317bd00de0158009005e0f342ae8bf30cc6198419e853b0eae2fbc2038471168e052c5b8402f86d2016c0158009178200cc03f86ab0d061ab470e819d033e2e8c5d9806d0cc619840ac8be5076a32341518bf117e614e42ae83af0a3500ae1c884f9001200ac1e6855d0cc6198429d833d0eae0e440ce87890d0600bc5d48ba508e2101c5b2814b167900be1c8805b0f121a0c3c88cab01aa00bc1518d311a962d845f18b3501920f8c65d8b4c805f016c03f802f006e04a45ad403796de11c45f5402b9c2200ac5e383910a8a016c01c80371bb500e639d87390d661e4403f8d4b19be00bc5918bc316aa09e41f4403788ce002401b8b6900722f241518bbe8073198432f855d054a191201bc46d177d00ae1c8854500120674330865f00562e5c64e87890f221a0c6558ddb08ce352c59180c9168201c4047814b01822da40c5818f08e2))))) (q (q (q (ReplayFast.packedGroup 6 0x476162811c84ff136413f405585ce0152151c5971d09090e1188242851f0c1c3994149860e05220c2c321030909a618a826884b70be4352424d85a2096a123c4e71be9057e1848e6080eb0c7c03a415d863611020a5c31f0f7104261628eb2818b13b40f88680814f0c4405340c18cba3952053c5a11d95009e18880c480470acc728401d8842191a00ac015062205740ac85a1048e07f200ac0150046029c013815f09b60074000859f0cd61f8c0608ee7118d03062f5883f0a161464459860f04560b24428401d8182108400e40c1845e087200ec02701821f3417e801d00461a2c40b82a31a920c3c30a87f90296042c08c86a50ff903060138109018238dc15740c18212009c0ad801d02b2008c06082af1c760a3a084c027046e057c76780b1021232442cf82e108b20932147cc15026206d2126cd470d9a1ddc36886bb01361324271820309ee208c415848f1866207a084c2371d9e02c40ad815d064e08fc112402782be005401388750ffe1f4c26482bb1a8e1b343bb828f09c613dc648859f061e20cc43e8c33021221a412680f7085630ea143c233050d0a3e2108874849b21a424a885c82bf087400e802302be0cac278824d0262054411f80c0849b0a3c126415f865a0a3c10e815f058e09320afc22f047e0bb421382f302be1f4c40e828781763b3a0afc15b02be0b6c34587f3109239441588e2f050d0bb61768860865b08741178015003a009c0118001101a229c41f887502b6057c3f1832d1ca20ac41598e2f10a10cb60af8315062e21447158824851f04cc14742f38ffe1a2c40b42ed8d1622aa147c21d026e01ec11782ed051e0bcc06f832d114610a4044888e865b109c2128089112d0bce14786b90d9a0cb4179883f0ff2351c3e7432d91461f6440384c915910bce35d87250d721b3417887cd02b6057c3e98e2f19121f42178c3031c410bb60af81591a5d0aee04d809d0ffe16ac430428f85760a3a16dc319062e20c2164c15b02be0b1471742bd8c4e194215dc09b1b2d0ae621880e6856f0c543778e6a83a704ec38f87210e2a1b340e98ac8856b0b346ea42af8d161fca156c4db198508766ea82cd04390a9e3438882854b1a3434588e28547197c1958e00843b21f46ea82a30562204c42a87e9043a1c843668d47118d0a8e1608dd480bf108402f427584ea231a14ec42b1d050a4e00e80231c6e0302148c2450e0d0a3e3e6809f0fb1091e00a8023014e16ac123428791120acc42c411d823a0ab213fc5fb1bd509e634d8de0818b08f4062427590fa1a3446e42738c4a187c0b88c3284e3163c1388e3d095612d470f82e50af109c617082eb1c3e099625785788017063c00542398c6a07a2115c2b31d1d030e0618ee11802303c0678c368433027c04e88f2842b02ac60f4209845621cc0ce40198032003c054403f807e3882102c4e7083e0dac20841c983921652101c2350c8d080631285c91dc903661de841b0d761d0c35180d907a6102c03d83451bd907fe0f280dc83e318d431880ee83c7026c0f18d4683d7123c21884f7042a11520f4c4ed0cf9039e26780f701cd021e04380830051077633784ab0d0238040c441d980e639220ebccf318660b8c17081dd0cfe170c0b841af8c8232cc31d4017802e3a320d6c0171d2d06a600b8582823f005c08f41a7802e39920d2c0171cf1068600b8c38833b005c1964195802e38520c7c0171ced062600b8d08830f005c3b04185802e399a0c1c0171c7105ee00b8e6882eb005c7314121802e0482082c017020905c600b8d5e82d7005c6b5414f802e357209ac01718d9044600b827481df005c28d4029802e00a2029c4ed0c4e19f201ec01703f607dc0478e3e803f2b0c3458a70802f03bc00f80ef007a1a2c00b8053113d01e61918119057a113202ac2f300a9017e27184f680ab00240fb403b9dd217ca012c3911841007e0a78055007a007c0128e37018238ec6e880170076227403c81110fae0bf44588135112a224c44884e1083213dc3bb86cd028e17cc02f868f106d05a63a1877881c70ca4071414f9a92053c08d81190a2d059e2d7840882cb0cac11641558d461de427b414f803e00940a5c4f1065638dc665413f9a920a7460a413d817633aa09ac4c9098a1f72096c3230232113208bc3110b4219b2089c3110d0904462d586de81df005c029889881cf17cc37e845481cb1c8472340e38b8e08aa062c5a11ca501de26d87ac80d70c3c13f406589de3ac202fc7d711220284402405d834e0ed2028c5d1015d00fe6758e230d9500ee01d803d802e014c42f403b80a6005c3468898806b18443294017806a21e401a801709261254438886d1102015403c888d0d0e221a01ac077026e00d400b807700760cf401e8381071a369201ec33f067a36ac1cc8d9e80770cfc19e8331007600f46c683991b0500f619f81ab034a00fc1cc8d5b1aee04bc0998d3719c60a3401e8261089500fe19f833d1aa236e46b6812f0266349c0888cd880770cf41c0838d1b0e06940978d711a5a04cc2a9846d1936337201ac017067e00d41c083990726372201ac017067e0cf401a8db9073e36d201ac38d070e36f200bc33d01ce038c01d803500a2332401f8d7901ce01dc00b8d990ba2101c6ec40178aa60cf46df8509002e04f4374861700ba073c072817b035a09646808db080bb) (q (ReplayFast.packedGroup 6 0x19d41b38023099204ec19b833902ca352405786250b5e03ec1b682c70e921084204436d89fe13f419b86570d221f243c6856317a103ee71880fb00e630521b1c629119a12cc19e8c971926170c2df8171188203ba19ec2531bb90b66011868d0d160cf418a82d906da078442b42d9862a0b641b18315062e078471b881a86c70d9c01184c902760cd419d833910b6042446283d709c213646198ee70e2e044c2bd88ad0e7e0f9c40c433d80461a2c1b3868d09920cf41f0836307220fc41fe884a87e318e471485fd059605c4315864c8723059419e4363804605941b6433d80461a3419e836306da22e4461848f0722211c1f6c2cb07973a9c0ca4363867a008c345836709920f5c1b183f107fe0fb4457880b0be6045c36785eb0d3e0f2a1f6c3f10046123c1f643f183ba0fb41c8836f0ff50fb6404836f8b4e06521b1c1dd07e20ffc1f6883d03ba0d8c6a483670046132419a833b066e185430f86250b0e05c43ae836f0cd50d8e011836706760cdc26d88391b2a0d8c36541dd8cba1eb4714830f0bfa12b425585990b1e07740c482e90bd219f42e1817087db0ffc1b388af07da20ec36587ad1b2a136c45043ff87fe39bc41d43ff8046123c737883c87e30d9c01184c907e222bc1fec5f30d9e1a7c1e583f98bd6395a1f8c36705fa008c1f8848f03c2213c15983f90d9a1c8419982311c6e20821fcc0231a8e0d9a1f8c02309c20d9c264839107da1b2c3ba81471b2a13dc04b88a1082a32442d2859f05c20b943ac817f03121a021f6c02306760cdc1b1439180460d9c2f980f70d9e1a7c1c843d780460d9c19d88bb118a123c1f8881907ae22b426d859f0f5a0fb433543f186ce0cec08b868f07db17ac073884a87af0d9c01184c9066a0ce40508d950da21b3c3a1869f07ae0e442bd80f71c52212a19ec0230d161a341b384c9066a0ce41f588e509b230cc77381130af622b440c80a1067a36521f5c2cd07d3181c0ca43e5859600ba19ec33d0da10d8e1b18d4887c3059445d88e5186609cc2cc858f079b18ac31080ee823f071c08f402387c2232443b802311b219641b3813b066a0cec19c868911a20f3445284d30e2e1b2c39f875307ca2104714868f0af6203c1f3c0a107ad0f961b384d307ca203c089811709b217ac1e588b487cb0d9c26983350672028411183d7116a0f8e2bd8c32879b008c46c88770d1223441f088c90cb20d9c09d833b06723b9c26d859f116a1eb433584cf108217ac38b83cc87c3008c27588d8879b1d4c1e5402390ee0f344688367119207846a488530c3e189418a83e1114a38dc0ca8171104e169c714880f108208c401143e1879a234446481e110a602bc6a483e1116a0d9c26d85a50f5a062442085731d2608aa1f0c3cd11a2075c46443d18b7e09c21e6c32b09e21a0471e88c90c2a189c2d788bf06ce135432b813b06760cdc19c84e70e320f34351810b0f3a104a1e6c36709aa195c09d833b066e0ce423b43cb86ce0cd419d80f708ad0d9e1b387e484bb021412e808100510ebe277812102a10d9e3f5836707961f8424787df075e1fbc34687d487971f5434581650fe90ebe3ea868b03ae1fd20d3c651034e0dea1d6c3551c310eae460848f116d0e76437848f10d50e4619a833b0986114a11cc5c30471014e2e1805286cf0d9c3f287e10faa1a2c3fa81650fd50e16195845886ff138c20543678faa0d9c1bf87e509c202bc2d7842102a90d9e1b387e486ff1f9426187df098a1f6c26387ef1dce1faa1bac41b07a504ae19a833b0672130c095436f8bd63af20aac33706720554204436d8d1a1a2c47243678d161fd2035c2bf00d50d8e3ad86150b0d0d0619d833706810d462f78182869f156c141434d817630421a1c61508e50d061638d28825704ac229433f8496043219ec74307ad0cb61e28104861313bc36040338a5e0e6c01942f3848205bc0dc42e789c61c7c3938e230e9e103c24d84f6818f031c173868d0d162baa173c0c705ce2a3a176c19d02a10b9e3438a9084f30c6432c81bd05f609e216dc1c105c609440fb8047009200a2035c24b00d50b2611e81830bad0b1e19c833b0d7d0ad64b2868b12b50a965148acd0bda2b92149c23b01c10886110808f1cbd09d626987868363000450a4015802a06c20ebc01503ad031600a80c4801700540054087802a021a0f8c01503e100f600a803c806f005401b421d802a17920d6c015035906a600a81a8823f005408f41a7802a069a0d2c0150349068600a81a0833b00540ce4195802a06520c7c015031d062600a8188830f00540c34185802a06120c1c015030505ee00a817a82eb00540ba4121802a0482082c015020905c600a817082d700540b5414f802a053a0adc0150edd044600a811081df00540774029802a00a20acc107014f0a7425c88d6802b056400a821d014e09d20acc2b5002b056471b801502b50566120815882b70a946c44159802a05644178815119e0a1c3f64159802a056415288d482b3056c0ac832b09e20a4c0a88131025e06d2153c32701810a9615282a7111109ee0b7827a85772b147108954855f136c33941b1817e02f4014811f18fd010e11f81b7008606c2139c5fb0c91011e11e8dfe806700cc02341d784e617ec0eb426985f209a2030c0611c190a1e2108286853b135c14e40ab871e02aa02dc39500b5) (ReplayFast.packedGroup 6 0x4765518cc702390cfe15f833e84f709ec014405b81762772012ccff00b600946da434d86320ce618f89bc85db0c9c17643379ace0a8a16dc43703520f341af8eea84f704d404a40478b42011a0e4c4c7098a2b120c2c27b0305030612085d681730c44679402381822a0416c80230002288c05c89f312862b642cf84db0b4a3b9c648866b158e0b8c2f585ef0456060c52581c9030902e60008a2305f208d418b80bb128604ec2d5899f037a026c05c8add0cb216ec3dd86b506821bec379824c81730ab46a480af0bc2170c2df80ef0b4a2b62011c0c115020b6455a841b1286027473a86d10d76080c4f980231c6e2b72011c94309a6027473a86d10e860f542bd841b0d76080c4f983bd07a61b5409d88bd0cb213ac2548ad904e230cc4cf8ac7046e09d41a3834b0866037c05c80b5004509c62d081170b4e17bc16440c185b2030426d859f0cd617ac648830f05c609c471b82db0d162b844a48a270b4a3b9c2f78acb030608ac0e48a51030b0b140c242db84e238dc64882f709b6167c33585ab1242260c6ab84c90136051c21086cd15061ddc2d28ee70bde13dc53b8183092a1cdc53042718b5609c434583390b4a065419b42719242260c14389d483bb171c1388c6b0956385c312861f08e605c462040c1884203041f380ad08f61a2c16d82d903ba38dc55c894913462b8409d8e75046e138c0ea86d10d9a1b542bd87430eee30cc22d84f71596111471a82dd847e2c6a0eec421018211ec34582dd0672077455c8949134627e405d82748673251419c89f483bb02bc2d782d908f61a2c22580c105ba10841f382db03ba0d8c2388367089a3b341a68930889b1b34390844d06650d3647688fb037a138c1de834c818311ec34582d9022e1684225802703820c9c29c80c10bc60b22225c48b1572252422589f9013a378c73a448b9a9202bc2f085af0b8616fc077814f0bf211c455b894513ea138c241c0bb007d11ee5368921013a04ec21382db05b211ec5438d570cb22a0c24189831a8e1b2c36886cd0e861ddc27b83bd03aa116c38b857b088a30cc53b44838b42045c34785a70bde282c16482f113aa1206365847d9c462fe223dce37015e27542d785c30b7e138c14380bb130600fc08b8303029e282a23bc697004e14e40e083270182353c2f18183054603ba239c1891dc9097e37982f9062e06f412f8e5a88e30bf417c890885b71324262893085b30b6c0c0ca8515b6060411a82d913ed11be71685c7065239f433f861f030d11962ae864485bb0b74232418d831a020469f416d859a05b2225ca87046a27e21acc2cd0ca22fdc32987ab1b8a0b7a16dc18105b611bc71b8359089511be1ac8a8085b70b7416d846592ba08d44c142db85b608d434689f285b72a0416d8d49150618a41ff446389c60c2c740803e88bf01ec1d644038606051a0c0c40315b62a140c082d99c6e0b62227c74d1ce906062018a8508062b6c16c840315be100c4a382fd15b613244fb8317015e07842d78d49149e138c21080bb0c2a0fb451282b304b605cc19984f70e3e1c8439286f91c461b3435d820f082217cc06e8181071e1a62226c2b10ca511061a383d2880f1aec37b425d847e09746bd4403880e100c4a1844108971a2456e44418002288c6a48ad90c52065452582b3048a1c1c56382cd0c0d0d9e18b8366880f1a34201400d801a0eaa201ca8106b22a0c54089d50806260c1438920880b129c35a440385b610060f083ff832a00c41fec2cd07f709046f943e787ce027c04e88ec87cf264c04d893087c302741ce43d78cc21c4a10dc18f1a91008e011821a8757008c3b4400d8046003210bc023042d082673a86d10d76027411a86f682bf13342f68cd2814b08cc0de815e80b30c9c2d1830d038208f40cd805905020154052818307f608221cecde519f10e461d8855b1d0d0d9e18a89c486b338dc16d4173862e1dd43bf86f90d4e05cc1084341846a0c5c0de8e591c8d0cee21583550bb2171474341af850206ba19cc28713410cde4fc8949050e268a19ac42709ed0b7611b8ea085b71a1c3468a8685b31a2c571427f8b460dea0aac18705b504ae2fd8e5681f7156c07d406b81623ada015c4ed086e136432e866b1c3e181417080c506b238f2011c06b10fe04ac035802306ce132409d833b066e0ce4346868b11be2384271802b09ea05542d785c7081220b43a48751062e1afc38082dd04fe1164058823504210b1e26c81110cd509fe6a485bf0b86008c27a806b066e0eac07d84d902222f2c2e6866a82ab008c035868b015e2382015c02300d604ac34588e109c60d9c264827f02aa16bc71e867f09da185401588c084ff01ac011812b0d16238434688df06ce0cec20c841d1152226c64882ad0b3e0b9418785eb02fe211407388b7053a044425a85c31c7904ae035802302561a2c19588e0825721fc035c2c705b20d9c01184c902760cec19c888b0cb213943438717110a1b2c13f886f025621ac1ce806b06821864426412b86ce1364773811310c63654400406b86ce008c2648339067604ec38b87530d960cd409585f308a203c441a85eb00d509fe1b3802309920ce419d813b0e2e1b2c1c88367004613242a4827f106a03c4771439190d617cc1f8883480570d9c01184c906760cdc0158586858f008c27182d9058d0db620e84f6858f))) (q (ReplayFast.packedGroup 6 0xc2e4d6868b130d03262e285d88013002406442fb924e1a1c49441c5838a24a20cbc42709c6065a177c4191dd10bb609d86d31a790b4e21180fc859f15ec0ea4275846e09d20f5c4e103d509fe120827e831b08fc0c6416d848205b2023c311008d0b2600180228533188c19e429383820a4a121c2fb0485074e18381d283d7130c0f541e3860e078a14bc4c909ed07a61e8830f03d2053c256866d0b3205c40f88ea884071a3456041e9861e053c33741cb94d21a1c53341c59b2a262a006c34b069200320cbc4f703ca05e20abc15713b505e604f82330ded055e34389dc82ab29fc3438a7c82870a1c4c3413d9dae2772090c3c7039503260e080c8821f304c08b41079c3e19b426c8d528193065c17a825303320552033ccaf1afe032460e403d826a00f201bc07100ce06da01ac357076100b625584b507ed009e3d58034802f0f3432840038006005c2d580c7005a009c271842109da31ac0bb85a31a920e140f88021002200dc49f82ed09ee1ddc3668a8f124a0c2c0a38065812e0cba016c003002e16ac0138a0f018e05dc1ec84ed18d63524018838503e20084008803706ce28e44928a7b048a00b41354037870a13b432f843709ae12fc1e28029024201cc360402d85620fea013c0170b56000c34689510992031c2768c6b14020f6452c8027145e02ec2718421061a08d40bb85a3015e35241c285af03e205e463a8069006e2b4c01684f702e60ac4179402d8b4612540838aaa804f0c5c11a82f905660914199871f0e4a02bc6a48e230e161aec2d7861505320a5c21084e30176007420882e701ba00b46ef40178006009c03280170b42045c08986790a9217dc26080b5003e0b24213892514f62a444ec84e517f20ef43a486a31aca1b343bc8143088e13da00bc00300ca29c41de80c709da31ac4ec80bb09c6108432f8027015e35241af85af002e04f411782d3059e3042032c02700061a2c03281170cf217dc21080b5003e254c73a809d0da21aec1018471140502d61e881f101de170c0f440658d1a031c560895109da31ac73a809d14021b4411a8406804f000c05a8311022e044c25684d900ca07041778027008e0124638829302ad019605a800300ca168408b811309b2043c6a985cb0181019600180b5022e044c26c810f095a1684188806482af305c64c40659a920e140f8853918ea01cc03240b58006031c2768c6b07b202d450789d90176055c740813c82af0c141818926827b138c538803f1249049e0c380c0816b1a3452c8ac1145e280418a82b305f208d4199871f015e388c2d784e30279000e00185ab0892108405a84e5022612bc25584ad04e2169c2d0811b1932049c2428615079a0ce41b481c50af216bc33d87c50d46104420480bb077a274205ac0030b4e045c2f784b30d1e09c405c85ab125e199422481cf14ea3afc348847b14fe27743e386cb0da21e5c711874300b6138c675845b07aa16cc1a4858a8007000c25b8003066e11240b284bb016a1a1c21084e50006168c53e892701fa39c453340b5816a12dc00140b580060cdc22481650842000c2d180b506f6042411e835881fb132424a803a816b2a4c25d892909aa11ec53f8ed30d9a17b40738777093e13da001c003067e0b2c07e8bf6800724dc2248165097a109c0e784bb089a196434384e5124e0ef409d830305e2027436586d10d9a388c38b87430eee2fe4217845b07aa13dc2948445024e28ec18e82450e2a15c42c587950f36055c3618003016a0d4c1c0837e889b24dc25e84271526113475f89290cae138c1de86cb0da21b3436a813b0952388c3a1877708b613dc2228a7f02360c241b4840b01623adc02d44bd94e61a1c53a435984820d6225dca130d0e2842241c3a507323082224c4490b4e045c2f784b3022612bc25584ad0bd61a3c13885a10b5602e4345811b1932049c24283cd06d207142bc85af09760be427184bd09ba08ac522848313991376559848313e112f617c8d25120224e448c823501760acc19984dd081512ee50e89bb1222138c05d82fd007d12ce02983d101dd112634581650d1a112425984b780b20cfc3be44b389c61084259833789ae10dc277833702360b6a259c9550992168c56b84730d9a1ddc27b84951ce22aba224c68d02ca1a2c56284c5084e112431c89551cea027436886bb0e86080c1ea8a050af6066c16444498d16059434684e3158a13142138a3305f2255415d809d0da21b3435d87430eee080c1ea845b09ee28142bd834508922b5c259862102f605bc2ff853c896710dc64c4449889208ac0848a5c896324a45498ebf19f10bb602c85a3020e3a7a07ec23d01fa0bb408d8d7285db13bc08d82ec85df13b4635417f8482176a0bbc1c502fd041e215830d02f20d5c63a80690771005e1868385065618c431a801102ee31cc1778179002d00de26b843709de0cdc21b8107023632642308d07006e0c22205c4e3077a106420544a78162116224bc437024d123626384c9124d122e26484c3123d0b6e748862b05b511ee53f8a130be624a2238c311064e11dc013804708e21162239ca3315ae17cc4aa434f823613bc64c834f09090a9e0e082a688e30124638444d94ea284c178892888970acc148427b84f60f9e0518028812715d404943d3836a34541da4367941e2a3c2f68a7a86bf0cac2c9859d0189) (q (ReplayFast.packedGroup 6 0x2f40824111886e13bc08d8485198a156c32e85b1078604440918eeb069e0f6c1ef82e1055d0b6e26b84ef023610dc2428cc505b6198c1e184788687109c4cc4339884e24e2082c10511ad03a61de80e8865f0c5c18c8900861f24e415f892c83f707ec3bb42fb933a123c4d142d19302123c4c142198432266214bca6d091e29aa144c493091e2a6a071c23f01c503fe05e80bf01fe3ad2123c4c7099225420e2c1c514e905562e9866c81170554346808a842b10a403241cb83961a343458aae80cb019414b40ab86721a2c17d408b8d162b5a037ced9042a022c055806e84230e2c6e641ff88ca1942064c42b019205ac1bd41bf860e13240a241af8466321a0b9c31f0b7601e20accad5092a2ab20abc49506d9053e0b989d8829b06bc0ab4103829e2762006c00d020626c44ec82cb029a2774343828913b505361f689d880cb1d346a3400d801a040c507800d020601940018401142612ec5058a0f1aae02e42d58a09140e24142478427052e04b623e877480cb00340818969050e2412021c36b1b8d0036081800d029a008c096804307da01940df8063124a2a3c05d846314e2168c0ac41bf808613844928a8f084202ec231829714e21dd42d18e230eb60564532836b040a091c2d784a5037d01961f6814d004617c4245804309c2249454784210176118c27b8a710eee168c366806519f106fe1a18e7e825b040c00683ed025905360b28143800604b60a1892481e70c6c03cc233037a138c05d8421190e304437f849b0e9e017a031ca8309262992006c103025a2a440ff84c902761964272831f029a000c18682c900f2031c08b8c910c1221ec2f5801f14f617c42138431052e07ac3ba877701e61efc3ad87170d9a068c33d8d1b0b0e0f041df8e2108a216dc03182d1037e003203cc61500f20d220a6c1ff050e0c2a096c10303fe04b40a682c907ca29fc247868f1526132402f87770d9a33e425880970b460cba0a6c1ff050e262a096c10303fe0c7c27286870422008c187812d0d1e0f9451d81550c3216ec210848f0cf6053414b430f8d0e0b2c14382891311084600183f1050e0cfa0ffc92505960a2417d41e3891e124c52f41cd884202ec0ff805e838708cc0f141af8d161a3450241738d16280a0a7c68d140102560e180948207053c0b989b7029e05cc345868d14062804021830f1922040a0a7c173029e06bc3458a31015e24342d784e301760bf4143803f12de16ac50d41af829e05cc3468a2e829f08441878173029e000c16484e10d1632442a4804312a6007c3648421089e0a5a0a7c211061e05cc3458c910832040e6a480af065602b418783d10206170c0d7814f039a19b471d83cf0b9a030a20cc30b050e254a1e5c4c9098624f2108c235062e05cc063868d041e02bc6a4832b09920bf42d785c30842138c05d8287007e26ac10182c900060c342d181af0376084437f874f0e8a13dc102848f15560564569420f8d1a25420b9c3cb041e05cc347836f083105ce164868f08461a2c0b944238992138405c85ab06de1a2c5108a1d091e109c209cee91ce90bbe1778d948797083c1e58e6f12ae104c47a44198d1626ea209c20f0992351c36687770d1626ec0b281d7004626cc247805e8797083c737868b0796104c0118173922207840eb80af1a920b1c48189070b5e185449781728827059448843cb841e39bc3458413004613241e581e103ae02bc6a485af0c2a0a1c4b5896702e7123c0b9441382ca0f2e143897283c706f40f1424b92aa351c4d7420f841e0f2c34689b8825b0c341658323049604b474e8ea502e90f2e165868b0d1a0f2c502420f8826083c200828d8d161a34519420f8832104a0b9c0bb084208d402f877502e61be423a828d041d1066346868b059213841f6833909920bf41f28ad7091e106456282ef0575106626485a300be1ddc36680651d99104e209868d12e20a1c487441387da104a20bc05f0e8e0812209c68b067e0a1c19c44078b5e0d021fbce37018d0f56162813887370f1c1cd43cf8b9e02ba1e3c3c7090608a21e3c393073e0e8461243b1985e3aec1c68c268737308c616437f9d3214da175c99f0922266a075c7a301d507ee3a082be83f307e40fd853905d6190a163c4db0b3e19ac2f78c9105c216941e881890e1e03ba128c59f07a20b1c2e185d482030944080843a86cf14c4005435f8eb20fcc0ad868086af0f446a480af0aaa0b1a0f4c58f0b3205c41e6833c823f0f4408f81e884bf1b345648141093a097a1a9c17102f508e61de835283cf0ef432c84d3027603dc21883530d7e1b2c3a987c30e92079c33d840f08260f3c235845283d30f4416381110b320d5c0b84103847207a207fc0ff020600a21accbfb14590d5e0c7875486a7139c67342bf89960ef420b844083b72fe40ed807481cf17b407341d983b20dca13cc3bd0176106c2738c10846308c4159824504f1042e08587251bf63052114cdbd1ba60e6c61741d983b208a210aced901160852114c557198e08a2101c20314e1047e28185c3001503862fe8e29057e16642c781750c95010e08b83d11a9202bc2aa814e802b0b0c11f818b00860054070811f18050d2e1268e5a86933b0451c4273986609cc2cc858f02e90cfe19f898b0d1a26ba19fc68b0d0e262219ec43d1bb90ce617d868d12a90cde11f85c50c15) (ReplayFast.packedGroup 6 0x51c1568ee70bd626741158223003a25ea003c025027a0c040038017125224e4197809f098a06f405d8179032e1adc35c86bb0df2388c37987410e4a082c20581df08b6265c0be838102c20ac4739892c802f001c05681bd060205c43328025027a051c12c84c91a7a026c0e186d10d9a15ec37a87211866077c0b08017062e265c1588263029209845988b11025204cc027801b162a2bbc0da865116522c8402b8c790066123c00ec1090045005e04d81bd0602132469e86d10dea077c0b181530d76009453a869114fe109c3e387cb00a6037c35980b3016e01fc10b8347092a10cc0264007850e0094494832f02e2051c77389410fe20ab42f58c9105ca169409e80bb000e008c084891905660d042d782cd0b2a005a003c0bb09c6108426181bd03d6123c07c80f509ee007403c81cd0eea1dfc04c85b9000e1be435382170416265c37282b318ed05c6012833f050e02aa0adca750d1a2b120a3c025029e00941858287027324943458952823f194c32882d705be0a2c23f8d630271041e16f8650803b00740f2805e8207091402140ed8926017a061c2c502ea1942049c25701d900ee264803a80d3123c03240539bca100a021c1bd05d900ae32886530a720622012c2590086009471b805313b2096402180250056008c1c282c91c6e02c40298421130e24941198ece805738dc02980af1a92119c015811f09b204142838113015a024a015ce3700a6276424584671c6e014c2f884e1015e16bc6a4855507a201a4015859f055a056c2f08641189602c40088421190613dc70987750776388c207402b88ce1084015406988ce38dc0298d4907a216ac18881170b42041c10d8c4b0a7200441208c7280a7014c1b781d7058e008c27184210056274c47c895b06ce2742015c48b09c600ac27b848f05a20a1c48f402b8eee1de436686bb037e23a40bc891c804b0be402183d103ba38dc05785af00560f6408f821b09c603ec62580b1004a23fc4f7842101fa00fc4f1803513d1009671b80430056312c00880b107a2086c2cc81dd023e0f2c1ec80fb004602bc2d78d490aaa0cac18b8235004a040c64182ad06be00d429c80510512362c0e68d4d196a3662012ce370022166405785af1a92155427883d104b216ac1888117084231c40ad853903f207f463a8051037601a4012827907662a5a015c0af1a9215540218e3703ba030c01182c90c620e140b880b100560f2c0a388ff12c2108411b8786828f077402180c3004602bc6a485550c6205c401583cb070a0b2471b8011190602c41e885af06560c5c11a8103055a0d7c0ad842b1d720d3a081c421126a036c35b86b90df21b340d7840311e1030e05785af1a92155430a80431c6e077423386410bc20ab408b8421028e27244b082370205024e2aa84f107a2197c26c8357043a0f3c2e680930185041e08b85a10bc2041c32041dd8086014c01184e1058e0d8c0eb836f03ba06546a480af0062166430a85af028e1084100810312b2270c4e0836711ed080607d822f0bb608b4216410384b6234c081414789c20be418b8235084202ec0818147050e06f413c8914828f25d401f88e68207138415981030169050e05d81bd04661014251410384b61c7c0a382e68087010c71b8d49015e040c30a85af017608040a1820305b20efc031836b040a1d2c35186a10ef2161c24c805e8407010c10080891c6e040c05d84e3015e16bc07d8a8f060a0edc107842b007e080a100c0431c6e040c05d84e3015e16fc2d78d490c2a1a3417c820114b20f6410d82d901f6083c123803f040600d41df82158926105a01ac42b0069080611a831705f202ec27184210566096c19983410e3e0b9c4d58e23059211b420841c7847a381a0b5c23f0316089c0e3825c8087096402180f3859a0af42378e170b8e0804036818d047e187c0b58e311d3610b404483b50f2606e2021c2cd057a0b640f080fb006208b402180f307d2078a079c043059a0af407d81e1006208b40ca83fb05b2138407989cf12b6085447c40f38086096416681e1006202bc2d7819507f603cc263819507f6194c29c82d7036a08bc03d81cc81e728ec079898880870b3415e80fb03c200c4116819507f60b6434682e900860fa454e42e993ca272c4b1842106d60acc11b8da700a235f2021c68d059a0af40f0803105b20c5c16682bd01f608b405785af032a0fec174819507f6096432982d700a2010a174c079131d08b60ca82cd011207a41f483d283d3140c2158eae828f11b435440b585f2236a050c307098a02840a386d10e861b5409d80b4834316941e6848906e2068407782e3067902d6177834d1c69014e029822d05d20b8419e81e90bce02d21b3c48f05df1324177403b94fa3b6c01d43258bda088e24782b8809b03dc0268222851b0a3425d40e78862039a005c32507a238f41b3800b0956166433540fb81f635221dfca650d1a2aaa1c5c59f06f50d36222845a86370d344ee831b14790db622e83d486930b346d440438926010a0abc4c302ad099e1818266841f083c492413d9daa04f219ec62106790abe00689b4812b028c04a411d899213144754115823a0b62080c1150201010e20e8042837f06fc4c085f312d106fe6ca81bf14d603dc50340c39c76030a091ceb908c104162cf835680e710dc277811b090a0c9c22c834f00e6)))) (q (q (ReplayFast.packedGroup 6 0x1b443a186bb0d96388c2728065013604ec3458659004601a41de81d508b6219c38b857b0b0a160421a8469081216bc2da85d7075608bc3618cfd01bd02d66a386cf0e121394032809b0cb20c04535829701ee042451a8245063a0c9c17684590162014c0e883f904d901ae02684e5014e1084032809b0d1602cc49780070006078c01183270236116405880bf017a0d3c029843f045e35cc014404d814e02cc49780250842001c00b800304e202b402d8237016a250449c84e3013e0ef402680b70046042448c807900d61c9205bc48f0862017c5938b2919810136271830f125a1d0402640b5804a001c001801704e2029c21080b300b608dc49780ad0136351c366872100f2138c05a80230212292452282dd014102d611b8d470d9a1c8403c877700d203b45248843153d016e4978a751252071453f84e300b63afc36880691da6008c035c06b01b102ce001812b002d029e00380170006018e2cf82ad0b4a17bc0bd405b9252138c0324003802e0094031830b00060b2408b81130bd6136409c805b04461a2c56a4099898a1dac0b4805e80c700940038063003e131403984f30272351c3668721002e026405386590d16028453d40a782b22a44421823700f2296a04cc01f059e136433580838c0a17d40bd40738272351c366877700bd018e0e78025002e001c12c82ad027213246a386cd0eee08fc039805f01061a2c031811109de046c60b8e9f090e10f40644063847e018c19d85f08107009400b81391a8e1b34003823f04b2073c15680730e42296c6448a9080e70b040c582d680bb19640504017804a031c00b800704b201cc11f82cd0112395c02e802680e7009400b808b0396009421480ab09c603f202ec539037101363bb8156807712f4345815a802f001c012801705f200ec16484e1047a070400180ab0992031c346868b00ba056c15d809d0da21b343a1877701da072c06c876b08b602c42bd8345064e175c11285c10b8a0f740d4804c80bb08f400180c70b460dec0e581d909260dac6c58331069100ee00b868b004a1a3419f823704961b34390807914ba1ddc05584c9018e00ec0e580ed022900ee00b868b004a1a3419f823704961b34390807914ba210c0034017804a005c055848d004a031c16484e1000e08f40e0803b097a109c178809d0d961b443668e230e861ddc07681cb077a1dac22d80d90af60d1405885d70b5e17042e28327081206a41128369009b0174329403b804a001c11e82c90006168c1bd81cb08420764249836b01da362c3bb87790d9a1cf42018ee3012e033c07883a7068a048a00bc02501560cfc6a386d101361234003801705b210dc271803b097a0c9c22c80b101b20d3a01dc007002e01cc16c4017804a02ac19f8d470d9a1ddc36887430d96388c36a813b091a001c27080ed0396007425e842700ca08fc26881d5077a2a4c2bd86590bae005c254401d81120eb200bc46902cd001e01280070592005c0a7814d0172045c2f5801d0d1627c41118900803b23e411189d2802f001c16484e1004a007434582f9062e08d400b8117022616ac2f584ab0982136401d8941067224e4247843103d613dc07887770efe068c353845100f20ccc1a38919056224b4191811901123ad40a8403b846a088c0268ab2802f007411a868d0d16001c164802504b202ac264803b002e11cc366827f0eee03b40e5403b804a02ac26482350d1601340ad40178992009400382c90b46108405d8016803b001c16484e1004a007408b81130b5617ac26084d90076020c2478223123a04b419a4083923e29ac03fc48105e1016e2f88925057229ea01dc929044629fa00ec025000e0b2427080030156123400e84bd084e0bc436586cd1c461ddc07684f70396123c0458bf9018e2a4c01d822f059a022472b8d3f0ca21eac23f84650aba061c1b68191018232b41da403b813a016c1ce401d891a009405580c7000e0b242708003003a1a1c18f807f011600ec2f9822308521b2c2f581cb0f7e1f9c725864880ff001c2d18025059202ec2dd821503960eb414e80a701060cb200ec0070b46123401282c900b6108400e822f06f6072c6038214803b009400382c901562a4c192808b0b46123402d801780a6025c38681cb042a16bc0604007804a001c00b868b1202001c00b868b004a3b5415a84c91a7a1b343908079139a05340a3801d04e604244f589f10046109c0344079856602d2034c4e100d1007600b868b004a001c0a68147055a3b9c2f589f10456088c00e89cc802f009400382b511f227742728659029a051c00b89d100ae02844e94057859e30ca00bc025000e0ad42648d3d0d9a1ddc36886bb01362774272814d028e167c10f82ad1dce0b842f589d30446055c01189cf071608bc21084a701b5001e00384e50d16051c0128259002e0cfc47484c900ae25fc21382f10d9a1ddc27b8079045e0b3408f8c3502120b4203cc4c9009b109c0264057800e1a2c00b88e9004a0cfc27281470b3e087c15684db1dce0b842f589810be6088c36680230eee055c4be811b08b210ac0d0804f8022320c3af4017800e1a2c14380171196247200bc025050e02ac1808007063e1a2c32c81471dce247c21081730b76123c0a18023048a04244894007804a04f40b8800711e6132400b89990686013604e80338176014a00bc0251316) (q (ReplayFast.packedGroup 6 0x195c09e423d855e05342f981cc8477051426781d48467059c73a8142828b0bf473a8145034603dc0ea422d8376068c15981f68197032c0c1421984320802022c04519e108a61148da11b460e7c6d24229845236b41ca8db084530e641c98dae844f1a2408e4211841e0e24618420f83be08241cf8387185508261d183a10421077e1d88ebb074a0e3c6e441d38566091413384cf051e074c03c40958506390c1b98095001e0eba0d0c3c5199505061208016817b1efc274831f0b761c4202ec1c30862066c2d581bf0bda110c22a849100ba06ba004c0010011029e366823505fa04ec04d8e6b04be0662004c0a70d6e002405e800d02a6016c034820903fe08d417e80bb028205c4120827f02ee022c20f80db012e02a410d41418de21b2c35b809b037a39ac72281df0282036c1308415034209440cc40a7801202f41ec8023001a054c02d8069041207fc7118c4b1a9202bc07d80b10b5e16fc0c78035040a022a004c0bd001204e40a982fd056200fc03480a7018e16ac0ff84811c41029e00482b1000200fc05580a702a604ec01d8171037a026c12f82248013002405ec001041d00261588009007f08fc08c8c03017a0972004c1470002066c0b4814b0012051c0cd8303017613ac2dd803f037616ac063400982960c7c0b4813b0cb2060c055809b037a0024112c6fb0f75088e101821f8d12050a10ec379036d08660b4868902cd000e0018358842f000c175421580060a920d8c0030361084e0018c8e841f000c653420d80063a52105c00313f9080e0018abc8403000c4a641ff80062aea0fec003138d07ee001891683ef000c52141eb800629020f2c003146d078e0018a5283bb000c52a41d98006295a0ebc003153107560018ab083a3000c52341cf800629e20e6c00313d9072e0018acc8393000c56741c780062b420e2c0031541070e0018a80837f000c54541bb800629ba0d7c00314c506a6001896c8347000c50c41a18006287a0cdc003141906660018a2a832f000c5164191800625da0c5c003134d062600189948307000c4c241738006266a0b8c003134905ae00188ee82d3000c49141678006253a0b1c0031255056e001893282b3000c4854157800624ea0a9c0031295053e00189e6829b000c47e414b8006275a0a4c003154d051e0018a8c8287000c55f413d80062ba209cc00315cd04b600189fe8253000c4d4411d80062aa208ac003152903fe0018a1481fb000c4f040f980062632002c2c11a4208ec00280a90306094c31940a98b3a383a002c00505c638aa002c293011e08ec0e0800503ee012405440058b3a0012025c3610096011460440f58482168c66b40ed80062ba44a78a57145a112c56840d1859a37c2066c003157a2ba446589fc8197000c41440c9800601ac34483588183000c4c28a8b14de1c744eb40b987360f1c05c8229072e36fa05cc3a31da102de60c8d7f01a2311a059c0cb194102ae001827c814f000c74540a180ce033406a8c0c8133000c531823513c1022e0018aa480e7317c632839918cd01ae0018c1a80d3000c4fd4065847e0b3472b82d700bf1eac0ff405d83d2009a02dc5c7065205aa02cc58f0185015e0018ae4809b000401dc003145100060018000805f000c55f82ff135100962368d92803f000c10640178102064469f400d80062a22004c6f30695001e0de814a800b070419083d7030608f40e0832107ae071c0cc8009030e07da001c017004a39bc01280050d16005c001800d064e1524003801f15aa04e4185842700d2016413a4005802e00947378017004a000c0068007000a0c2a006c1170b420a9c11e826e800b001c00f8139002e00942a48a7b000a3b1403984f300ba2a42001c0030019009601d868b000e000c0178017001a09c40128327009a016c50e842704ea02c422c802300d2015c510405b800e000c0178017001a09c4012803b046e1a2c1938ee7144210840348ecf00b3129c011403b800e000c0068017005e09c401d804d140e284c2728659004a02840ea83e3141100ee0018007005e005c031800c802f001c0638003051a01641f2808b0076109c02d868b03920b2c271805f067e0b2400b84130155017e2138003001a0c9c055827500d202c422c82d880b7001c02c803b00060a3406382cb001a0c9c02d830d059207040cd8017050202ac0c1809d00be39ea02dc00709c6031c001828d00b20f94045803b084e003419f80ab00ba016a02cc003000e0a3406382cb001a0c9c02c833f0156138c6a3809b08421b4403286bb002e0b6422c80b1042603fa02fc57b0131007e00180c7005e001400f402580060092026c003120a1a2c488402f941e1a2c518402592e61a2c4b4401780060a34063848f005e022a003c0031c6e0032001c007002e000c1388025009a138c053811d00d602cc34588f3133239d436886cd0e861ddc3b5805f0af60c9c619899d05f60b4c22c8991016b02c406c40b3823a138c4c5897f11d21964178813b077a1b2c36886cd0e2e1d0c3bb876b08b6017c2bd844518662602035c06b0d160862035ceab12fd01360038017000609c405380ad016624bc026868b09ca01ac48e891f077a027c05a891b016e030401140b583f6055a035c04d0d16029c059892f0842000c00b800700d60df405a80b901830b3472b87230f5617e41a940b99a8e) (ReplayFast.packedGroup 6 0x1b2a003c665000600e402b80070036169464882e305c20b942de804501dd006e00d80630bf2030a022c175058a064c154401b800e1754025801b02aa19ac17282648037001c02284ad024214342ea8c3301c2006a022c007024214342ea8c3301c2387c17285790972006e216801b026604642b48086803710b4022801b02320f5200dc01b021238c2022c3b50a6e0b1408c804480af17bc14c84ad0cd5012e2eb80078cca000c00380398b320162003c06f0cca000c13980e106c601842d785db045e00e408482c50ca619442fc80570c2a0ddc0ba80070aea027c03d8241035602140758cbd07de08a405682610096068a01cc0610bb608bc0378665000609cc07083630b5e042416286530ca2015c30a8377000e027c099803904b9001e07f811d03ae058c0e280fd000e13ac18f80bb03ce16ac08a406f80c218dc332800300c2155c03785ab0b3e169415684db0bde03bc2ba82c307ea194476f862f195901be2ab8665000609cc030806f00fa18bc1bf839080c3199400183630ba201bc02b85cd186616bc03085ab07160b1405586510c2a18bc1bb8023000e01dc05d836b039a12446c54077804602ac1b5820517362e646c587490ea2085c2488701039a090c0e7400781fa03e408e80bb000d018603785f9085a0df42e885cd00ae0b1408480c30ca215dc03b811900c101de32e831101120a7c69f4061804602ac03980ad189e31446238c3d189a147c030846d188a0f74624406f8cca000c031c2c50ca5015e2fc8350808f000c33280010272059c0a380c9042603b415b8129008e04b416683270002000c332814701da04e4027ce571a9e1eac2ff804d830e05ea023c167028e0adc094813b060a091432b823500f21c7c39087251c461c2c38a86cd0d7633e432d8233012e03c416d85a300461c3401280bb083e081406e820700f6034414a402d8be638140af4025844e06ba00fc665018d004e009819b05fa0562009c2f9060605a2007c1db028d000e02b80130002003c23b823f1c6e000c2cf81710076054c156809b0bd6007c01680830c7e05c46a980230012003411b8d8118a604c476f8d9b1a3e38c4012402d8006003c71b832708ee05c401d8153055a17ac00f8c9105ca026c11f80090222116460b80bf001a08dc6c08c53005a04dc64181251c81007e004801f0222072c722826b001a1b3416a80e4805b046c0888c170911003e00185ab001202ac000800f020a02bc6a48c91055a00346a985af0bc20bdc2f5820d0666190439083850d9a02c411e8341032206a40b5822b02e5003e00080ab0012095c01d815302760c0c00783330e4200b4019c12d042204a2016c1e302e208c4034400f84ae02ac0f281470296098c0c182450b7619641504003859a018c019842b055a17ac2d58c9105c201dc001800f010a00b40da87651c6500b6007801108b239240b0879300de0262001c2cd00c600cc15685ef0b56324417285a500ee167c67b80470b7a03bc00187650369000e64882e50b3e01dc16685ab00c60ab4095803319ee011c2de85a508561b8c20a82c704ae02ac17b82e100f6020409786510c2a0f34011802d012e320c06f81510d6e1ae435d84df0f7e1b34392823d000602f40a340038666000c2dd867a805b384c01681a0808f174416b8277037100ce64882e1058e16942d5859f09b617543288cd508b2013c1e6401380ae004c1668c35006606ec0b48209039e027410784d30da21d0c62182bf0af606bc32980d90f5617e40bd82628067004c0198001059a30d402381f702b608b40ea823b062a08ac36685eb0e42045c7238188808f004c01982cd008e07ec159804d0e3e1c9471186bb021602b4125816b046e05e4623823f0299042e138836f029a2fe40b3404d85660c5403c8e47046a05ac138814c808f004c01982cd186a0bc43668721008e074418a82b300f2391c11a817304e20732023c0130066027417886d10e86310c2bd86cb1c460b3432987ab0bd617e4115819502f607645fc81fc8067000416681a30336056404e8e750d961b4471187430ca6310c3d585f90af606540bd819717f20aba009c04d001a0964004810b042600cc0a981ff05e21b343908e4702e2011c1538117002634e2019c1ff0836054c034809d09a600ca085c1ff015e170c71b84f107a20964085809704960c442d08117048206b40fc410b821607ec0fe84d3083600ce11a80328217352430a815d0836042a0aec23500d1042e03c810b04b5015e02b806b8002066416681dd037e01ac17c820102760694105823500f21c7c39087bf0e161b340538e750be6062c10181c904820b6c5c983e903020a6c09e861902ba18020d2c001037e080403581dd062a06640798247034a062c11b8e5103a6080c0e482db00c9069619382cd03ba353c1b282cd1cae19443d585eb034a08ac0bd85ff0391098e05d814a80e7092c03981888127024c17a425f8276026c0de8c0a842304ec17c809b04bd083e00082f10335082627384eb038605940a341df877a0dd204fc1df041e08241088c2880e7027c04d815a80971094125804b00e5097612e8cd919c60e64670425d84ba33941c08cdc84bb0e341c18cda84af095c0a5831f028d095e18c83170259026607f81af03d602641344253855e08d40cd4251837608d40a7424b813a027c0b542478cb2))) (q (ReplayFast.packedGroup 6 0x3524018850500320ac41fe8037012238ec01581b4803300040058003001e00640e781e50522066a00cc0010046005c00580030042065471b80770cca004c007820d06661c843668145047a39ac67c81e9012e0064016808b02e50086332800f001200341fb81cb008a00ea00cc5a3004200641f94021810603d413f86e2803302bc6a48555065600040bb85ab000a174404a8083032a02a40f8800d042a0b6411a80571b21004602e81e48017008400781e1001600640128001002e312c05881ff09a602741f080530331002e0058c4b00420044638800f00320f44012821b01060102005c021004e171c00540219c6e0084020802507b202bc07d803500f9010600b81e10012003c02082fd009a0ccc18b8068809b078439286bb02e2005c007809b0792036a010ce3718960044010824102ee35240c782c10b5205bc35783e6808b0bf42f980690d9a027a020c1e10019003e007804103f607840a94041808205ac142815308de0ffa020c045029a01040fd800f02d202ec0f080af0012101a022c04103f6016c0074041850a000c3328169062a08dc000815900f21c7c37c8219015e38dc2d78e6d029900f66c886671b1d00de1898092805f08443904027800a10b200cc01901120214368874309a6027400281df068a018200cc1bb0032018c12881ff000e11bc1114019800200640dd80270012001c10181e1043d009e0dd80010032210c0a783170112068c17e800506661c843668211047606240ff83b7048234fc24b83dc8033068c0dd8005000608b40fb82b7089607fc0c481d50482022416683b707720114033400f8432001c0a940058856001400080190cca000c1428007001201cc056801710860b046238c570ba2174c028811918b6316412b8c3f0ade15040a9851f06b61e2c3c487970e5216242c58ca51ca2003a00cc027000a10ac03980ad002e105472b85eb003200bc0c180e9037500be1668689005e08fc00a80f30192311a017c2cd005e0784028811e805f00bc0964027800a10ac00483f7018205c403489970e421c9437986bb004e02940ff402782f2080a00cc0070006062c00a81e10199001600280030cca006401380371c6e031c0b681c1064e06746a78255024e061c0c240378112009c00880210482006400280030cca00f400b8241004e02c40028003085610540188036807b031c69f824100e238940148135011e07d40cf8650801f06ec007814a804f022400280030cca0904000803d00820bcc0db86e10062031c3d58651004e11fc1848464807b001400186651c6e0cdc06382cd0f560bcc0264019800a090421582e1007a022400c80830006199400b8459008206dc0468009032a017a020c2cd02623054063401985ca000c332824103da07cc00c81b30372175c2ac8e33059a038c063403d800a000c3328241007a175c05781ef018e022416681b8807b02c400285130112005c1208005000610ac20a8037836e0b340a983e103fd0016120842b000a00f401b808302de02ac1108041036500de21580370622001401e830d05c601f428780c7058604341248cad1cae1844044811906da0ed201bc2410856001401b803d015601f428780550002001c087811280ab00f4120842b000a00dc055807d00aa0b0c06340ab8a0614140b7813f0b95015601e85cd048201f402a80c70ca205d42bb829f0b3500f6120803c806f10ac0028241006e00f62eb80af0b2616742d080c3018d00de00880210482173401e82c1006d01f62df821a80bb1a240ec404b828e08dc094404587520d741aa8c71009500b60d481730316039c0b54017808a00b405582cd002e07840ca803107f5005e022802d04ae02ac0008253059a05b411780b3046a051c05a85a304c616ec27580b702320c8c00b805d05b600740808023004a09ec02b803d00fa0b8c3518439055501760b48007037e13540e780f70be61b3c084869f00b902de1178045005a02ac1318007037e05a40008253059a079405b802305b6009c0b78106816f18043e187c50d9a1a8c2f98cf9039e034c00e805700f902d6016823502d209442408084816700b402280070296082c035c689025901160168069046a0032016c02d007e0112016c02d1c6e001c000803f00d6011e34481d9008e065a036c68901d900e6193811b08b2069c6b9834f087e0672016c2cd1c6e001c000822f02d2051c0cd81bf007e06340f2831d003613ac01c81cf005a17cc2bd86cb00da0dec3df85af0e6a180433d80230c2a18b201cc001059a006c01f8e37064e0b6c02780648037000471b8147000e06fc0b48013064e06ec71086d10e8613ac268801b009e060a00dc1bb000e06fc0b484d5013a00040098e210da21d0c0ef813b039e006c01c80b508b102a62f080010c1d028634481ce813f0c5c6f04099989a30f42368c48804b107c012408b89220092043c3a50049021673a820e8107090405440819a4a0c6a03ec4110942103203bc4cd09aa055a037c2050049006e0b481bf0376070c0e786571d46006c67c40678142019c0598c18809702dc0258c0480c706ec11b818880c302e41dc802480b331bc10e405786d60092025c0d5019e3152022c0030cca0fda01fc2c1007d00e61a38025835e00940a48007011500960b1808b007207ac0f08024807306c4045844b03ae0fac113401b8472) (q (ReplayFast.packedGroup 5 0x90404b801d1c4e168c04180c71a9205dc64080c501f600f402b8022802b002c19983f7041900467358170800f001472b8603002617ac003857b0016000c00784d50cd21ef435387b50f7e0b343288607032a185400b824f00220c9c11f804f00ca00e403940118016000c04080110032051c00a82090cf5006603c8030800f001472b86030026003c16686510f56181c003817b0032002c0ca800305be02041238241008e000c26a819b03ca052c08181828033001416687ab02f6065400582cd0f56194472b8019048205fc2eb802705b63ab200cc603059a358c08f879319ee06ac02480610246009a00ac1470b76052a005c00b00320054063800509b2044c2a4803b001200340b88017007e0c640078069005e391a00cc015018e001426c81130a9200240a381290096003c01f82570032039200ac015003e001424b800f002e008c08c80070042025c04e801b027a082c10185a30e1a00942dd80bb00de1d4435e870101ba01d403d817d048234fa00dc00f0046006c10f85a30e1a01ac00b82c50176009402b802901ba1adc711806f0b5e0a8c04180c28053090402c8d8d010e362a00dc017028e052c0dd82630b4616ec386802500de1d243a886cd0d7a196c00d80dc8043007c0028497001e005c011802119f21b2c3688e230d7600a40a3814b04c616ec37b80d700de117c0dd4029801e33e436886bb002e1a2409680290dee050a010c01f0002003c0038199041600841018029800a005c24b80230232040413f824102da05040148e4901460262010c00700fe04f200fc0150002004c0078007048e008400f809b0195008600a800f002e0004003813d031606fc10581bd014e089200fc01719f21b2c37c801f0d12052c4088182803f33e436687210da21bd426a8257032e051c096812906660934021401b81e201ec1ea40198066065a002c0010032003c0028003003e00b401081cf001a07941228707056200ac11f80230072006a016c0310005007e002800300020064018801900020014001801f04ae195c009800f0042073c0a581e50be603dc2f682450d9e1c1c12f87090562060c136824102c2041a010c00500061994000801900d90016002800d0032000400b8013007e001401d800904ae003c19987210d9a0082002c0010032001c0168005033200c60cb8689033500b60e380a103910016007810900460fe421885f30d9e1a7c07b84cf000a0ae2015c4310be61b3c34f80f7099e17b4073800588ae022c1a280051d1100862f981ca8033000400c800f00160594001800d03c6072c225803a80330004278832b0cbe005c00580030cca008471b8195015e) (ReplayFast.packedGroup 1 0x8007001a004c0078017000e0024002800b0006199400a87210d9a39d40088cf903fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24581 : (runProg 6 (evenMask 217) (s24581,get4 s24581 0) p24581).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 57] [60] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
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
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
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
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [12] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h20 h39 h60 h64 h72 h76 h79 h80 h84 h103 h108 h116 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u80 (R u79 (R u76 Z804 76) 79) 80)
  have u96 := (R u80 (R u79 (R u76 Z809 76) 79) 80)
  have u112 := (R u80 (R u79 (R u76 Z810 76) 79) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s24581 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4327 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1148,(R Z5584 u60 60),Z1148,Z1148⟩,⟨(R u39 Z1987 39),Z6713,(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z2987⟩,⟨⟨(R u84 (R u76 Z175 76) 84),(R (R Z4544 u60 60) u96 96),(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1357,(R (R Z5738 u96 96) u112 112),Z1357,Z1357⟩,⟨Z2235,Z7060,Z2235,Z2235⟩,(R Z3260 u128 128)⟩,⟨⟨(R u76 Z489 76),(R Z5114 u78 78),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1505 29),Z6000,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2505 49),Z7324,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3543⟩,⟨⟨Z954,(R Z5457 u96 96),Z954,Z954⟩,⟨Z1820,Z6412,Z1820,Z1820⟩,⟨Z2744,Z7641,Z2744,Z2744⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4395,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1193,Z5637,Z1193,Z1193⟩,⟨(R u39 (R u8 Z2039 8) 39),Z6840,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,Z3028⟩,⟨⟨Z267,Z4595,Z267,Z267⟩,⟨Z1402,(R Z5774 u112 112),Z1402,Z1402⟩,⟨(R u45 Z2303 45),Z7107,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3333⟩,⟨⟨(R u79 Z551 79),(R (R Z5142 u78 78) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 Z1590 93),Z6063,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2524 49),Z7343,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3615⟩,⟨⟨(R u84 Z1018 84),(R Z5496 u60 60),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1836,(R Z6468 u108 108),Z1836,Z1836⟩,⟨(R u120 Z2775 120),Z7689,(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4451 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u120 (R u84 Z1240 84) 120),(R Z5667 u112 112),(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨Z2133,Z6922,Z2133,Z2133⟩,Z3049⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4683 u60 60),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u84 (R u76 Z1447 76) 84),(R Z5814 u60 60),(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨Z2329,Z7141,Z2329,Z2329⟩,Z3413⟩,⟨⟨(R Z692 u16 16),(R Z5177 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6132,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2576 49),Z7373,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3672⟩,⟨⟨(R u93 Z1070 93),Z5523,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z1880 45),(R Z6548 u116 116),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u120 Z2817 120),(R Z7749 u108 108),(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4518 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1321,(R Z5711 u96 96),Z1321,Z1321⟩,⟨(R Z2184 u108 108),(R Z6994 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z406,(R Z4727 u60 60),Z406,Z406⟩,⟨(R u93 Z1484 93),(R Z5861 u60 60),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2383 45),(R Z7258 u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3496⟩,⟨⟨Z883,(R Z5428 u60 60),Z883,Z883⟩,⟨Z1760,Z6228,Z1760,Z1760⟩,⟨(R Z2626 u116 116),Z7541,(R Z2626 u116 116),(R Z2626 u116 116)⟩,Z3725⟩,⟨⟨Z1118,(R Z5546 u112 112),Z1118,Z1118⟩,⟨Z1962,Z6616,Z1962,Z1962⟩,⟨(R u113 Z2921 113),Z7846,(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4167 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4343,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1167,(R Z5601 u96 96),Z1167,Z1167⟩,⟨(R u39 Z1998 39),Z6723,(R u39 Z1998 39),(R u39 Z1998 39)⟩,Z2991⟩,⟨⟨(R u84 (R u76 Z187 76) 84),(R Z4550 u96 96),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1363,(R (R (R Z5744 u60 60) u96 96) u112 112),Z1363,Z1363⟩,⟨(R Z2239 u108 108),Z7085,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u64 Z3268 64)⟩,⟨⟨(R Z510 u78 78),(R Z5121 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1509 29),Z6016,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2509 113),Z7328,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3566⟩,⟨⟨(R Z960 u20 20),(R Z5462 u96 96),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1824,(R Z6428 u116 116),Z1824,Z1824⟩,⟨(R Z2755 u56 56),Z7652,(R Z2755 u56 56),(R Z2755 u56 56)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4404 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1197,(R (R Z5644 u60 60) u112 112),Z1197,Z1197⟩,⟨(R u8 Z2048 8),(R Z6849 u108 108),(R u8 Z2048 8),(R u8 Z2048 8)⟩,Z3032⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4611 u60 60),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1408,(R Z5782 u112 112),Z1408,Z1408⟩,⟨(R u45 Z2312 45),(R Z7111 u108 108),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3341⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5147 u78 78) u96 96),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1594 93),(R Z6075 u108 108),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2528 49),Z7354,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3619⟩,⟨⟨(R u84 Z1026 84),(R Z5502 u112 112),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1845,Z6488,Z1845,Z1845⟩,⟨Z2779,(R Z7698 u108 108),Z2779,Z2779⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4466,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1267 29),Z5692,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2150,Z6973,Z2150,Z2150⟩,(R (R (R Z3099 u108 108) u116 116) u128 128)⟩,⟨⟨(R u8 Z359 8),(R (R Z4699 u60 60) u112 112),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u84 Z1454 84),Z5841,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u45 Z2333 45),(R (R Z7152 u108 108) u116 116),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3430⟩,⟨⟨Z696,(R Z5182 u78 78),Z696,Z696⟩,⟨Z1729,Z6156,Z1729,Z1729⟩,⟨(R u49 Z2586 49),Z7493,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3682⟩,⟨⟨(R u93 Z1083 93),(R Z5529 u60 60),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1920 u103 103),Z6564,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2831,(R Z7770 u116 116),Z2831,Z2831⟩,Z3889⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4526 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1329,(R Z5716 u96 96),Z1329,Z1329⟩,⟨Z2191,(R (R Z7016 u108 108) u116 116),Z2191,Z2191⟩,Z3183⟩,⟨⟨(R u65 Z440 65),(R (R Z5091 u78 78) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1489 93),(R Z5868 u112 112),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2394 45),Z7307,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3503⟩,⟨⟨(R Z907 u20 20),(R Z5432 u96 96),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1765,Z6256,Z1765,Z1765⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z7546 u108 108) u116 116),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,Z3733⟩,⟨⟨Z1133,(R Z5556 u60 60),Z1133,Z1133⟩,⟨Z1967,(R Z6640 u108 108),Z1967,Z1967⟩,Z2942,(R (R Z4178 u60 60) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4352 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1172,(R Z5606 u96 96),Z1172,Z1172⟩,⟨(R u39 Z2002 39),Z6766,(R u39 Z2002 39),(R u39 Z2002 39)⟩,Z2997⟩,⟨⟨(R u65 Z232 65),Z4556,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1370,(R (R Z5751 u60 60) u96 96),Z1370,Z1370⟩,⟨Z2244,Z7097,Z2244,Z2244⟩,(R u64 (R (R Z3286 u56 56) u60 60) 64)⟩,⟨⟨(R Z536 u12 12),(R Z5126 u78 78),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1535 93),Z6035,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2513 113),Z7334,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3582⟩,⟨⟨(R u84 Z970 84),Z5472,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1828,Z6444,Z1828,Z1828⟩,⟨(R u120 Z2763 120),Z7657,(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4418,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1203,(R Z5651 u60 60),Z1203,Z1203⟩,⟨(R u45 Z2084 45),(R (R Z6863 u108 108) u116 116),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3037⟩,⟨⟨Z300,Z4652,Z300,Z300⟩,⟨Z1413,(R Z5797 u112 112),Z1413,Z1413⟩,⟨(R u109 Z2316 109),(R Z7130 u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3357⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z5159 u78 78),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u64 Z1624 64),Z6091,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2553 113),Z7359,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3637⟩,⟨⟨(R (R u84 Z1037 84) u116 116),(R Z5510 u96 96),(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z6508 u108 108),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2802,(R (R Z7712 u108 108) u116 116),Z2802,Z2802⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4494 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1292 93),Z5697,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2157,Z6977,Z2157,Z2157⟩,(R (R (R Z3103 u108 108) u116 116) u128 128)⟩,⟨⟨(R u8 Z366 8),(R Z4703 u112 112),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u29 Z1469 29),(R Z5846 u112 112),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2337 45),Z7180,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3455⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R (R Z5190 u60 60) u78 78),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨Z1735,Z6188,Z1735,Z1735⟩,⟨(R u49 Z2590 49),Z7522,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3688⟩,⟨⟨Z1096,(R Z5533 u96 96),Z1096,Z1096⟩,⟨Z1943,(R Z6579 u116 116),Z1943,Z1943⟩,⟨(R u120 Z2876 120),Z7789,(R u120 Z2876 120),(R u120 Z2876 120)⟩,(R Z4142 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4532 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1347,(R (R Z5722 u60 60) u96 96),Z1347,Z1347⟩,⟨Z2209,Z7043,Z2209,Z2209⟩,(R Z3208 u128 128)⟩,⟨⟨Z459,(R (R Z5099 u60 60) u78 78),Z459,Z459⟩,⟨(R u93 Z1495 93),Z5956,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z7311,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,Z3527⟩,⟨⟨(R u84 Z923 84),Z5441,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1799,(R Z6272 u116 116),Z1799,Z1799⟩,⟨(R u49 Z2688 49),(R Z7591 u116 116),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3741⟩,⟨⟨Z1140,Z5571,Z1140,Z1140⟩,⟨Z1972,(R Z6664 u116 116),Z1972,Z1972⟩,Z2975,(R Z4185 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4367,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1184,(R Z5620 u112 112),Z1184,Z1184⟩,⟨(R u39 Z2032 39),Z6818,(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z3018⟩,⟨⟨(R u8 Z250 8),(R Z4572 u112 112),(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1383,(R Z5769 u112 112),Z1383,Z1383⟩,⟨(R u45 Z2298 45),(R Z7101 u116 116),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3324⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5137 u78 78),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u29 Z1557 29),Z6052,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2519 113),Z7338,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3594⟩,⟨⟨Z980,Z5480,Z980,Z980⟩,⟨Z1832,Z6457,Z1832,Z1832⟩,⟨(R u120 Z2771 120),(R (R Z7667 u108 108) u116 116),(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4435,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1223 u20 20) u56 56),(R (R Z5660 u60 60) u96 96),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u109 Z2115 109),Z6907,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3044⟩,⟨⟨(R u39 (R u8 Z307 8) 39),Z4667,(R u39 (R u8 Z307 8) 39),(R u39 (R u8 Z307 8) 39)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),Z5806,(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2322 109),Z7137,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3393⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z5164 u78 78),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6108,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2557 113),Z7365,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3649⟩,⟨⟨(R (R u84 Z1041 84) u116 116),Z5519,(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨(R (R Z1870 u108 108) u116 116),Z6524,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u39 Z2806 39),(R Z7735 u116 116),(R u39 Z2806 39),(R u39 Z2806 39)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4510,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1307,(R Z5705 u60 60),Z1307,Z1307⟩,⟨Z2180,Z6987,Z2180,Z2180⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4707 u112 112),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u29 Z1476 29),(R (R Z5854 u60 60) u112 112),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2361 109),Z7248,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3489⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5419,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1751,Z6204,Z1751,Z1751⟩,⟨(R u113 Z2614 113),(R Z7532 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3715⟩,⟨⟨Z1111,(R (R Z5539 u60 60) u96 96),Z1111,Z1111⟩,⟨Z1951,Z6592,Z1951,Z1951⟩,⟨(R (R u120 (R Z2891 u116 116) 120) u128 128),(R (R Z7819 u108 108) u116 116),(R (R u120 (R Z2891 u116 116) 120) u128 128),(R (R u120 (R Z2891 u116 116) 120) u128 128)⟩,(R Z4154 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4536 u96 96) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1353,(R (R Z5733 u96 96) u112 112),Z1353,Z1353⟩,⟨Z2229,Z7055,Z2229,Z2229⟩,(R u64 Z3219 64)⟩,⟨⟨Z479,(R (R Z5104 u78 78) u96 96),Z479,Z479⟩,⟨(R u29 Z1501 29),Z5984,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2490 49),Z7316,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3536⟩,⟨⟨Z927,(R Z5451 u60 60),Z927,Z927⟩,⟨Z1815,Z6288,Z1815,Z1815⟩,⟨Z2731,(R (R Z7612 u108 108) u116 116),Z2731,Z2731⟩,Z3761⟩,⟨⟨Z1144,Z5576,Z1144,Z1144⟩,⟨Z1976,Z6683,Z1976,Z1976⟩,Z2983,Z4318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4328 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1154,(R Z5585 u60 60),Z1154,Z1154⟩,⟨(R u39 Z1989 39),Z6719,(R u39 Z1989 39),(R u39 Z1989 39)⟩,Z2988⟩,⟨⟨(R u76 Z176 76),(R Z4546 u96 96),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1359,(R (R Z5740 u60 60) u96 96),Z1359,Z1359⟩,⟨(R Z2236 u108 108),(R Z7062 u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u76 Z499 76),(R Z5115 u78 78),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1506 29),(R Z6004 u108 108),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2506 113),(R Z7325 u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3545⟩,⟨⟨(R Z957 u20 20),(R Z5458 u96 96),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1821,Z6416,Z1821,Z1821⟩,⟨Z2752,Z7643,Z2752,Z2752⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4398,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1194,(R Z5638 u112 112),Z1194,Z1194⟩,⟨Z2041,(R Z6841 u108 108),Z2041,Z2041⟩,Z3029⟩,⟨⟨Z283,(R Z4602 u112 112),Z283,Z283⟩,⟨Z1404,Z5777,Z1404,Z1404⟩,⟨(R u45 Z2305 45),Z7108,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3335⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5143 u78 78) u96 96) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z6064,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u49 Z2525 49),Z7345,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3616⟩,⟨⟨(R u84 Z1020 84),Z5498,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1837,(R Z6472 u116 116),Z1837,Z1837⟩,⟨(R u120 Z2776 120),(R Z7690 u108 108),(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4452 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1254,(R Z5675 u112 112),Z1254,Z1254⟩,⟨Z2136,Z6951,Z2136,Z2136⟩,Z3050⟩,⟨⟨(R u8 Z354 8),Z4687,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u84 Z1448 84),(R Z5815 u60 60),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u45 Z2330 45),Z7143,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3417⟩,⟨⟨(R Z693 u16 16),(R (R Z5178 u78 78) u112 112),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6136,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2577 49),Z7374,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3675⟩,⟨⟨(R u93 Z1076 93),Z5525,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1905 109),Z6552,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2818 120),(R Z7750 u108 108),(R u120 Z2818 120),(R u120 Z2818 120)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4519 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1322,(R (R Z5712 u96 96) u112 112),Z1322,Z1322⟩,⟨(R Z2185 u108 108),(R Z7002 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u1 Z408 1),Z4730,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1485 93),Z5862,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z7259 u116 116),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3498⟩,⟨⟨Z900,Z5429,Z900,Z900⟩,⟨Z1761,Z6244,Z1761,Z1761⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z7542,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,Z3726⟩,⟨⟨Z1119,(R Z5548 u60 60),Z1119,Z1119⟩,⟨Z1963,Z6624,Z1963,Z1963⟩,(R u113 Z2928 113),(R (R Z4170 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4347,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1169,(R Z5602 u96 96),Z1169,Z1169⟩,⟨(R u39 Z1999 39),Z6736,(R u39 Z1999 39),(R u39 Z1999 39)⟩,Z2992⟩,⟨⟨Z194,(R Z4551 u96 96),Z194,Z194⟩,⟨Z1364,(R (R Z5745 u96 96) u112 112),Z1364,Z1364⟩,⟨(R Z2240 u108 108),Z7086,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u64 Z3274 64)⟩,⟨⟨Z512,(R (R Z5122 u78 78) u112 112),Z512,Z512⟩,⟨(R u29 Z1510 29),Z6020,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2510 113),Z7329,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3572⟩,⟨⟨(R u84 Z967 84),(R Z5463 u96 96),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1825,Z6432,Z1825,Z1825⟩,⟨(R Z2756 u56 56),(R Z7653 u108 108),(R Z2756 u56 56),(R Z2756 u56 56)⟩,Z3794⟩⟩,⟨⟨⟨Z35,(R Z4410 u60 60),Z35,Z35⟩,⟨Z1198,(R Z5645 u112 112),Z1198,Z1198⟩,⟨(R u120 Z2068 120),(R Z6850 u116 116),(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3033⟩,⟨⟨(R Z296 u72 72),Z4618,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1409,(R Z5786 u60 60),Z1409,Z1409⟩,⟨(R u109 Z2313 109),Z7118,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3351⟩,⟨⟨(R u76 Z593 76),(R (R Z5152 u78 78) u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z6076 u108 108),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u49 Z2529 49),(R Z7355 u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3620⟩,⟨⟨(R u84 Z1027 84),(R Z5506 u60 60),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1848,Z6496,Z1848,Z1848⟩,⟨Z2780,(R Z7699 u116 116),Z2780,Z2780⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4467,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1281 93),(R Z5693 u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2151,Z6974,Z2151,Z2151⟩,(R (R Z3100 u116 116) u128 128)⟩,⟨⟨(R u8 Z360 8),(R (R Z4700 u60 60) u112 112),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u76 Z1455 76),Z5842,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u45 Z2334 45),Z7165,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3451⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R (R (R Z5184 u60 60) u78 78) u112 112),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1730,Z6160,Z1730,Z1730⟩,⟨(R u49 Z2587 49),Z7504,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3683⟩,⟨⟨(R u93 Z1088 93),Z5530,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1924,Z6571,Z1924,Z1924⟩,⟨(R Z2839 u103 103),Z7772,(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3892⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4527 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1330,(R Z5718 u96 96),Z1330,Z1330⟩,⟨Z2197,Z7029,Z2197,Z2197⟩,(R Z3205 u128 128)⟩,⟨⟨(R u65 Z441 65),(R Z5093 u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1490 93),(R Z5872 u60 60),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7308,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3505⟩,⟨⟨(R u84 Z920 84),Z5436,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u39 Z1770 39),Z6260,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z7559,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,Z3735⟩,⟨⟨Z1134,Z5558,Z1134,Z1134⟩,⟨Z1968,(R Z6648 u108 108),Z1968,Z1968⟩,Z2946,(R (R Z4179 u60 60) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4358 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1173,(R Z5607 u96 96),Z1173,Z1173⟩,⟨(R u39 Z2003 39),Z6770,(R u39 Z2003 39),(R u39 Z2003 39)⟩,Z2998⟩,⟨⟨(R u65 Z233 65),Z4564,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1380,(R Z5752 u96 96),Z1380,Z1380⟩,⟨Z2247,Z7098,Z2247,Z2247⟩,Z3318⟩,⟨⟨(R (R Z537 u12 12) u15 15),(R (R Z5127 u78 78) u96 96),(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6036,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u113 Z2515 113),Z7335,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3585⟩,⟨⟨(R u84 Z971 84),Z5475,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1829,Z6451,Z1829,Z1829⟩,⟨(R u120 Z2764 120),Z7658,(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4426 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u8 Z1204 8),Z5652,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u45 Z2090 45),Z6876,(R u45 Z2090 45),(R u45 Z2090 45)⟩,Z3038⟩,⟨⟨(R u8 Z303 8),(R Z4654 u112 112),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1414,Z5801,Z1414,Z1414⟩,⟨(R u109 Z2318 109),(R Z7131 u116 116),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3359⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5160 u78 78) u112 112),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R Z1627 u16 16),Z6092,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2554 113),Z7362,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3639⟩,⟨⟨(R (R u84 Z1038 84) u116 116),Z5514,(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨(R Z1867 u116 116),(R Z6512 u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u39 Z2803 39),Z7725,(R u39 Z2803 39),(R u39 Z2803 39)⟩,Z3868⟩⟩,⟨⟨⟨Z88,(R Z4495 u112 112),Z88,Z88⟩,⟨(R u93 Z1293 93),(R (R Z5699 u60 60) u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2158,Z6980,Z2158,Z2158⟩,(R (R (R Z3104 u108 108) u116 116) u128 128)⟩,⟨⟨(R u8 Z369 8),(R Z4704 u112 112),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u29 Z1470 29),(R Z5850 u60 60),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2338 45),(R Z7182 u116 116),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3456⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5191 u60 60) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1736,Z6192,Z1736,Z1736⟩,⟨(R u49 Z2591 49),Z7523,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3707⟩,⟨⟨Z1101,(R Z5535 u96 96),Z1101,Z1101⟩,⟨Z1946,(R Z6580 u116 116),Z1946,Z1946⟩,⟨(R u120 Z2882 120),(R (R Z7797 u108 108) u116 116),(R u120 Z2882 120),(R u120 Z2882 120)⟩,(R (R Z4146 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4533 u96 96) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1348,(R Z5723 u96 96),Z1348,Z1348⟩,⟨Z2210,Z7044,Z2210,Z2210⟩,Z3209⟩,⟨⟨Z466,(R Z5101 u78 78),Z466,Z466⟩,⟨(R u93 Z1497 93),Z5960,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u64 Z2441 64),Z7312,(R u64 Z2441 64),(R u64 Z2441 64)⟩,Z3528⟩,⟨⟨(R u84 Z924 84),Z5442,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1812 u103 103),Z6276,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2708 113),Z7597,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3756⟩,⟨⟨Z1141,(R Z5572 u112 112),Z1141,Z1141⟩,⟨Z1973,(R Z6668 u116 116),Z1973,Z1973⟩,Z2976,(R Z4186 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4375,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1186,(R Z5622 u60 60),Z1186,Z1186⟩,⟨(R u39 (R u8 Z2034 8) 39),Z6821,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,(R Z3021 u60 60)⟩,⟨⟨(R u8 Z261 8),(R Z4579 u60 60),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1395,(R Z5771 u60 60),Z1395,Z1395⟩,⟨(R u45 Z2299 45),Z7102,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3325⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z5138 u78 78) u96 96),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u29 Z1564 29),Z6055,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2521 113),Z7339,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3595⟩,⟨⟨Z988,(R Z5489 u112 112),Z988,Z988⟩,⟨Z1833,Z6459,Z1833,Z1833⟩,⟨(R u120 Z2772 120),(R Z7671 u108 108),(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4443,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1228 84),(R Z5661 u96 96),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u109 Z2116 109),Z6909,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3046⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z4671,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R Z5808 u60 60) u112 112),(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2323 109),(R Z7138 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3395⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5173 u78 78) u112 112),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6120,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2558 113),Z7366,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3651⟩,⟨⟨Z1042,Z5520,Z1042,Z1042⟩,⟨Z1871,Z6528,Z1871,Z1871⟩,⟨(R u39 Z2807 39),(R Z7741 u108 108),(R u39 Z2807 39),(R u39 Z2807 39)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4511,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1309,(R Z5706 u60 60),Z1309,Z1309⟩,⟨Z2181,Z6988,Z2181,Z2181⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z4708 u112 112),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u29 Z1477 29),(R Z5855 u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2363 109),(R Z7250 u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3491⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5420 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1752,(R Z6208 u108 108),Z1752,Z1752⟩,⟨(R u113 Z2615 113),(R Z7533 u116 116),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3716⟩,⟨⟨Z1112,(R Z5540 u96 96),Z1112,Z1112⟩,⟨Z1956,Z6596,Z1956,Z1956⟩,⟨(R (R u120 (R Z2892 u116 116) 120) u128 128),(R Z7825 u108 108),(R (R u120 (R Z2892 u116 116) 120) u128 128),(R (R u120 (R Z2892 u116 116) 120) u128 128)⟩,(R Z4155 u78 78)⟩⟩,⟨⟨⟨Z141,(R (R Z4541 u60 60) u96 96),Z141,Z141⟩,⟨Z1354,(R (R Z5735 u60 60) u96 96),Z1354,Z1354⟩,⟨Z2230,Z7056,Z2230,Z2230⟩,Z3237⟩,⟨⟨(R Z481 u12 12),(R Z5109 u78 78),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u29 Z1502 29),Z5988,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2492 49),Z7320,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3538⟩,⟨⟨Z934,Z5453,Z934,Z934⟩,⟨(R Z1817 u103 103),Z6372,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2734,Z7625,Z2734,Z2734⟩,Z3762⟩,⟨⟨Z1145,(R (R Z5578 u60 60) u112 112),Z1145,Z1145⟩,⟨(R u39 Z1980 39),Z6684,(R u39 Z1980 39),(R u39 Z1980 39)⟩,Z2984,Z4319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4332,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1155,Z5586,Z1155,Z1155⟩,⟨(R u39 Z1994 39),Z6720,(R u39 Z1994 39),(R u39 Z1994 39)⟩,Z2989⟩,⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4547 u96 96),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1360,(R Z5741 u96 96),Z1360,Z1360⟩,⟨(R Z2237 u108 108),Z7063,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3263⟩,⟨⟨(R u76 Z500 76),(R (R Z5116 u78 78) u96 96),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1507 29),(R Z6008 u116 116),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2507 113),(R Z7326 u116 116),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3547⟩,⟨⟨(R Z958 u20 20),(R (R Z5459 u96 96) u112 112),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1822,Z6420,Z1822,Z1822⟩,⟨Z2753,(R Z7645 u108 108),Z2753,Z2753⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4402 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1195,Z5641,Z1195,Z1195⟩,⟨(R u8 Z2043 8),(R Z6842 u116 116),(R u8 Z2043 8),(R u8 Z2043 8)⟩,Z3030⟩,⟨⟨Z292,(R Z4603 u112 112),Z292,Z292⟩,⟨Z1406,(R (R Z5780 u60 60) u112 112),Z1406,Z1406⟩,⟨(R u45 Z2306 45),Z7109,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3337⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5145 u60 60) u78 78) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u93 Z1592 93),Z6068,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2526 49),(R Z7347 u116 116),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3617⟩,⟨⟨(R u84 Z1021 84),(R (R Z5500 u60 60) u112 112),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1838,Z6480,Z1838,Z1838⟩,⟨Z2777,(R Z7691 u116 116),Z2777,Z2777⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4459 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1255 29),Z5679,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2138,Z6959,Z2138,Z2138⟩,Z3051⟩,⟨⟨(R u8 Z356 8),Z4691,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u76 Z1449 76),Z5816,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u45 Z2331 45),(R Z7146 u116 116),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3422⟩,⟨⟨(R Z694 u16 16),(R (R Z5180 u60 60) u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1712,(R Z6144 u108 108),Z1712,Z1712⟩,⟨(R u49 Z2578 49),(R (R Z7377 u108 108) u116 116),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3677⟩,⟨⟨(R u93 Z1077 93),Z5526,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1906 109),Z6556,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2820 120),Z7761,(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4520 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1323,(R (R Z5714 u60 60) u96 96),Z1323,Z1323⟩,⟨Z2187,(R Z7009 u108 108),Z2187,Z2187⟩,Z3158⟩,⟨⟨Z429,Z4731,Z429,Z429⟩,⟨(R u93 Z1486 93),(R (R Z5866 u60 60) u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2385 45),(R (R Z7272 u108 108) u116 116),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3500⟩,⟨⟨(R Z904 u20 20),Z5430,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1762,Z6248,Z1762,Z1762⟩,⟨(R (R Z2651 u20 20) u56 56),Z7543,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z3729⟩,⟨⟨Z1121,Z5549,Z1121,Z1121⟩,⟨Z1964,(R (R Z6632 u108 108) u116 116),Z1964,Z1964⟩,(R u113 Z2933 113),(R (R Z4171 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4350 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1170,(R (R Z5603 u96 96) u112 112),Z1170,Z1170⟩,⟨(R u39 Z2000 39),Z6737,(R u39 Z2000 39),(R u39 Z2000 39)⟩,Z2994⟩,⟨⟨Z218,(R Z4552 u96 96),Z218,Z218⟩,⟨Z1368,(R (R Z5746 u96 96) u112 112),Z1368,Z1368⟩,⟨Z2241,Z7087,Z2241,Z2241⟩,(R u64 Z3280 64)⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R (R Z5124 u60 60) u78 78),(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨(R u93 Z1531 93),Z6024,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2511 113),Z7330,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3575⟩,⟨⟨(R u84 Z968 84),(R Z5468 u112 112),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1826,Z6436,Z1826,Z1826⟩,⟨(R Z2757 u56 56),(R Z7654 u116 116),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4411 u60 60),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1199,(R Z5646 u112 112),Z1199,Z1199⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),(R Z6856 u108 108),(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,Z3034⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4619,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1410,(R Z5787 u60 60),Z1410,Z1410⟩,⟨(R u109 Z2314 109),Z7119,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3352⟩,⟨⟨(R u76 Z594 76),(R Z5156 u78 78),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u64 Z1615 64),(R Z6080 u116 116),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u49 Z2530 49),(R Z7356 u116 116),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3632⟩,⟨⟨(R u84 Z1029 84),(R Z5507 u60 60),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1851,Z6500,Z1851,Z1851⟩,⟨Z2785,(R Z7705 u108 108),Z2785,Z2785⟩,Z3857⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4471 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1286 93),(R Z5695 u60 60),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2152,(R Z6975 u108 108),Z2152,Z2152⟩,(R (R Z3101 u108 108) u128 128)⟩,⟨⟨(R u8 Z363 8),(R Z4701 u112 112),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u84 (R u76 Z1459 76) 84),(R (R Z5844 u60 60) u112 112),(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R u45 Z2335 45),Z7175,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3452⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R (R Z5185 u78 78) u112 112),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨Z1733,Z6164,Z1733,Z1733⟩,⟨(R u49 Z2588 49),(R Z7505 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3684⟩,⟨⟨Z1091,Z5531,Z1091,Z1091⟩,⟨Z1936,Z6572,Z1936,Z1936⟩,⟨(R u120 Z2869 120),(R (R Z7776 u108 108) u116 116),(R u120 Z2869 120),(R u120 Z2869 120)⟩,(R Z4130 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4528 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1332,(R Z5719 u96 96),Z1332,Z1332⟩,⟨Z2198,Z7040,Z2198,Z2198⟩,(R Z3206 u128 128)⟩,⟨⟨(R u65 Z446 65),(R Z5096 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1492 93),Z5874,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2420 109),Z7309,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3506⟩,⟨⟨(R u84 Z921 84),(R Z5438 u112 112),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u39 Z1772 39),Z6264,(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨Z2681,Z7588,Z2681,Z2681⟩,Z3737⟩,⟨⟨Z1138,(R Z5567 u112 112),Z1138,Z1138⟩,⟨Z1969,(R Z6656 u116 116),Z1969,Z1969⟩,Z2965,(R Z4182 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4362,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1180,(R Z5612 u112 112),Z1180,Z1180⟩,⟨Z2030,Z6798,Z2030,Z2030⟩,Z2999⟩,⟨⟨(R Z244 u77 77),Z4568,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1381,(R Z5756 u112 112),Z1381,Z1381⟩,⟨Z2253,Z7099,Z2253,Z2253⟩,Z3319⟩,⟨⟨(R u76 Z541 76),(R Z5129 u78 78),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1554 29),Z6039,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2516 113),(R Z7336 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3589⟩,⟨⟨(R u84 Z972 84),(R Z5476 u112 112),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1830,Z6452,Z1830,Z1830⟩,⟨Z2768,Z7663,Z2768,Z2768⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4427 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u8 Z1209 8),(R Z5654 u96 96),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u45 Z2095 45),Z6889,(R u45 Z2095 45),(R u45 Z2095 45)⟩,Z3042⟩,⟨⟨(R u39 (R u8 Z304 8) 39),(R Z4655 u112 112),(R u39 (R u8 Z304 8) 39),(R u39 (R u8 Z304 8) 39)⟩,⟨(R (R Z1434 u12 12) u20 20),(R Z5802 u112 112),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u109 Z2319 109),Z7133,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3361⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z5162 u60 60) u78 78),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6096,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2555 113),(R Z7363 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3642⟩,⟨⟨(R (R u84 Z1039 84) u116 116),(R Z5516 u112 112),(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6516,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u39 Z2804 39),Z7733,(R u39 Z2804 39),(R u39 Z2804 39)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4502 u60 60),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1299 93),(R Z5700 u112 112),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2159,Z6984,Z2159,Z2159⟩,Z3105⟩,⟨⟨(R u8 Z372 8),(R Z4705 u112 112),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u29 Z1473 29),(R Z5851 u60 60),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2339 45),Z7206,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3458⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5192 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1749,Z6196,Z1749,Z1749⟩,⟨(R u113 Z2612 113),(R Z7524 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3708⟩,⟨⟨Z1107,(R Z5536 u96 96),Z1107,Z1107⟩,⟨Z1948,Z6584,Z1948,Z1948⟩,⟨(R (R u120 (R Z2887 u116 116) 120) u128 128),Z7810,(R (R u120 (R Z2887 u116 116) 120) u128 128),(R (R u120 (R Z2887 u116 116) 120) u128 128)⟩,(R (R Z4147 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4534 u96 96) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1350,(R Z5724 u96 96),Z1350,Z1350⟩,⟨Z2212,Z7045,Z2212,Z2212⟩,Z3211⟩,⟨⟨Z469,(R Z5102 u78 78),Z469,Z469⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5968,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u64 Z2452 64),(R Z7314 u116 116),(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3531⟩,⟨⟨(R u84 Z925 84),Z5445,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1813 u103 103),Z6280,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2719 113),(R Z7598 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3758⟩,⟨⟨Z1142,(R Z5574 u60 60),Z1142,Z1142⟩,⟨Z1974,Z6680,Z1974,Z1974⟩,Z2978,(R Z4187 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4378 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1190,Z5624,Z1190,Z1190⟩,⟨(R u39 Z2035 39),Z6831,(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R Z3023 u60 60)⟩,⟨⟨(R u8 Z262 8),Z4584,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1396,Z5772,Z1396,Z1396⟩,⟨(R u45 Z2300 45),Z7103,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3326⟩,⟨⟨(R u76 Z548 76),(R (R Z5139 u78 78) u96 96),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1566 29),Z6056,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2522,Z7340,Z2522,Z2522⟩,Z3613⟩,⟨⟨(R u84 Z1016 84),Z5493,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1834,Z6460,Z1834,Z1834⟩,⟨(R u120 Z2773 120),Z7680,(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4447,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u120 Z1231 120),(R Z5662 u96 96),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u109 Z2121 109),Z6920,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3047⟩,⟨⟨(R u79 Z340 79),(R Z4673 u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u76 Z1442 76),(R Z5809 u112 112),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2325 109),(R Z7139 u116 116),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3399⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5175 u60 60) u78 78),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6124,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2574 u116 116),(R Z7371 u116 116),(R Z2574 u116 116),(R Z2574 u116 116)⟩,Z3656⟩,⟨⟨(R u29 Z1044 29),(R Z5521 u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6536,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2809 u56 56),(R Z7742 u116 116),(R Z2809 u56 56),(R Z2809 u56 56)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4514 u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1310,Z5707,Z1310,Z1310⟩,⟨Z2182,Z6992,Z2182,Z2182⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4722 u60 60),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u29 Z1481 29),(R Z5856 u112 112),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z7251 u116 116),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3493⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5425,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1753,(R Z6212 u116 116),Z1753,Z1753⟩,⟨(R u113 Z2616 113),(R Z7539 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3718⟩,⟨⟨Z1114,(R Z5541 u96 96),Z1114,Z1114⟩,⟨Z1957,(R Z6604 u108 108),Z1957,Z1957⟩,⟨(R u49 Z2895 49),(R Z7835 u116 116),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z4156 u78 78)⟩⟩,⟨⟨⟨(R u8 Z148 8),(R (R Z4542 u60 60) u96 96),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1355,(R Z5736 u96 96),Z1355,Z1355⟩,⟨Z2232,Z7058,Z2232,Z2232⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z483 u12 12),(R (R Z5110 u78 78) u112 112),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1503 29),Z5992,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2493 49),Z7322,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3540⟩,⟨⟨Z936,(R Z5454 u96 96),Z936,Z936⟩,⟨Z1818,Z6404,Z1818,Z1818⟩,⟨Z2742,Z7634,Z2742,Z2742⟩,Z3763⟩,⟨⟨Z1146,(R Z5579 u112 112),Z1146,Z1146⟩,⟨(R u39 Z1983 39),Z6696,(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z2985,Z4322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4334,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1161,(R Z5599 u96 96),Z1161,Z1161⟩,⟨(R u39 Z1996 39),Z6721,(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z2990⟩,⟨⟨(R u76 Z182 76),(R Z4548 u96 96),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1362,(R Z5742 u96 96),Z1362,Z1362⟩,⟨(R Z2238 u108 108),Z7064,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u64 Z3267 64)⟩,⟨⟨(R u76 Z501 76),(R Z5120 u78 78),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1508 29),Z6012,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2508 113),Z7327,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3564⟩,⟨⟨(R Z959 u20 20),(R (R Z5461 u60 60) u96 96),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1823,(R Z6424 u108 108),Z1823,Z1823⟩,⟨Z2754,(R Z7646 u116 116),Z2754,Z2754⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4403 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1196,Z5642,Z1196,Z1196⟩,⟨(R u8 Z2045 8),Z6848,(R u8 Z2045 8),(R u8 Z2045 8)⟩,Z3031⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4604 u112 112),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1407,(R Z5781 u112 112),Z1407,Z1407⟩,⟨(R u45 Z2310 45),Z7110,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3339⟩,⟨⟨(R u79 Z557 79),(R (R Z5146 u78 78) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z6073 u108 108),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2527 49),Z7353,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3618⟩,⟨⟨(R u84 Z1023 84),(R Z5501 u112 112),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1840,Z6484,Z1840,Z1840⟩,⟨Z2778,Z7697,Z2778,Z2778⟩,Z3850⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4463,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1266 29),(R Z5688 u112 112),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2140,Z6971,Z2140,Z2140⟩,Z3082⟩,⟨⟨(R u8 Z357 8),(R (R Z4698 u60 60) u112 112),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u84 (R u76 Z1453 76) 84),(R Z5838 u112 112),(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u45 Z2332 45),Z7148,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3427⟩,⟨⟨(R Z695 u16 16),(R Z5181 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1723,(R Z6148 u116 116),Z1723,Z1723⟩,⟨(R u49 Z2579 49),Z7390,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3680⟩,⟨⟨(R u93 Z1082 93),(R Z5527 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1917 109),Z6560,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2822 120),(R Z7769 u108 108),(R u120 Z2822 120),(R u120 Z2822 120)⟩,Z3888⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4525 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1328,(R Z5715 u96 96),Z1328,Z1328⟩,⟨Z2189,(R Z7010 u116 116),Z2189,Z2189⟩,(R u64 Z3169 64)⟩,⟨⟨(R u65 Z434 65),(R Z5090 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1488 93),(R (R Z5867 u60 60) u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7285,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3501⟩,⟨⟨(R Z906 u20 20),Z5431,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1763,Z6252,Z1763,Z1763⟩,⟨(R (R Z2652 u20 20) u60 60),Z7544,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3732⟩,⟨⟨Z1127,(R Z5554 u112 112),Z1127,Z1127⟩,⟨Z1966,(R Z6636 u108 108),Z1966,Z1966⟩,(R u113 Z2934 113),(R (R Z4172 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4351 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1171,(R (R Z5605 u60 60) u96 96),Z1171,Z1171⟩,⟨(R u39 Z2001 39),Z6740,(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z2996⟩,⟨⟨(R u65 Z221 65),Z4554,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1369,(R (R Z5750 u60 60) u96 96),Z1369,Z1369⟩,⟨Z2243,Z7095,Z2243,Z2243⟩,(R u64 (R (R Z3285 u56 56) u60 60) 64)⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R Z5125 u78 78),(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R u93 Z1533 93),Z6032,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2512 113),Z7333,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3581⟩,⟨⟨(R u84 Z969 84),Z5471,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1827,Z6440,Z1827,Z1827⟩,⟨(R u120 Z2762 120),Z7655,(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4414,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1201,(R Z5650 u60 60),Z1201,Z1201⟩,⟨Z2083,(R Z6857 u116 116),Z2083,Z2083⟩,Z3035⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4651,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1411,Z5788,Z1411,Z1411⟩,⟨(R u109 Z2315 109),Z7120,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3355⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z5158 u78 78),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u64 Z1619 64),Z6088,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u49 Z2532 49),Z7358,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3633⟩,⟨⟨(R u84 Z1032 84),Z5508,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1857,Z6504,Z1857,Z1857⟩,⟨Z2787,(R Z7706 u116 116),Z2787,Z2787⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4487,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1287 93),Z5696,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2156,(R Z6976 u116 116),Z2156,Z2156⟩,(R (R Z3102 u108 108) u116 116)⟩,⟨⟨(R u8 Z365 8),(R Z4702 u112 112),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u29 Z1468 29),(R Z5845 u112 112),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2336 45),Z7176,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3454⟩,⟨⟨(R u80 (R u79 Z759 79) 80),(R (R Z5186 u78 78) u112 112),(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨Z1734,Z6184,Z1734,Z1734⟩,⟨(R u49 Z2589 49),Z7514,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3686⟩,⟨⟨Z1095,(R Z5532 u96 96),Z1095,Z1095⟩,⟨Z1937,(R Z6576 u108 108),Z1937,Z1937⟩,⟨(R u120 Z2870 120),(R Z7782 u116 116),(R u120 Z2870 120),(R u120 Z2870 120)⟩,(R Z4138 u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4531 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1342,(R (R Z5720 u96 96) u112 112),Z1342,Z1342⟩,⟨Z2199,Z7041,Z2199,Z2199⟩,(R Z3207 u128 128)⟩,⟨⟨(R Z455 u77 77),(R (R Z5097 u78 78) u112 112),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1493 93),Z5955,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z7310,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,Z3517⟩,⟨⟨(R u84 Z922 84),(R Z5440 u60 60),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1789,(R Z6268 u108 108),Z1789,Z1789⟩,⟨(R u49 Z2682 49),(R Z7590 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3738⟩,⟨⟨Z1139,(R Z5569 u60 60),Z1139,Z1139⟩,⟨Z1971,(R Z6660 u116 116),Z1971,Z1971⟩,Z2973,(R Z4183 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4366,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1181,Z5618,Z1181,Z1181⟩,⟨(R u39 Z2031 39),Z6809,(R u39 Z2031 39),(R u39 Z2031 39)⟩,Z3012⟩,⟨⟨Z247,(R Z4570 u112 112),Z247,Z247⟩,⟨Z1382,(R Z5758 u60 60),Z1382,Z1382⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z7100 u108 108),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,Z3320⟩,⟨⟨(R u76 Z542 76),(R (R Z5133 u78 78) u112 112),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1555 29),Z6040,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2518 113),(R Z7337 u116 116),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3591⟩,⟨⟨Z979,(R Z5478 u60 60),Z979,Z979⟩,⟨Z1831,Z6456,Z1831,Z1831⟩,⟨Z2770,Z7665,Z2770,Z2770⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4432,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u8 Z1215 8),(R (R Z5658 u96 96) u112 112),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u109 Z2110 109),Z6893,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3043⟩,⟨⟨(R u8 Z306 8),(R Z4663 u60 60),(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R Z5804 u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2320 109),Z7135,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3392⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z5163 u78 78),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6104,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2556 113),(R Z7364 u116 116),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3647⟩,⟨⟨(R (R u84 Z1040 84) u116 116),(R Z5518 u60 60),(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨(R (R Z1869 u108 108) u116 116),Z6520,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2805,(R Z7734 u108 108),Z2805,Z2805⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4507,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1304,(R Z5701 u112 112),Z1304,Z1304⟩,⟨Z2161,(R Z6986 u116 116),Z2161,Z2161⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R Z4706 u112 112),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u29 Z1474 29),Z5852,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2360 109),Z7207,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3488⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5418,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1750,Z6200,Z1750,Z1750⟩,⟨(R u113 Z2613 113),Z7531,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3710⟩,⟨⟨Z1108,(R (R Z5537 u96 96) u112 112),Z1108,Z1108⟩,⟨Z1949,Z6588,Z1949,Z1949⟩,⟨(R (R u120 (R Z2888 u116 116) 120) u128 128),(R (R Z7818 u108 108) u116 116),(R (R u120 (R Z2888 u116 116) 120) u128 128),(R (R u120 (R Z2888 u116 116) 120) u128 128)⟩,(R Z4152 u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4535 u96 96) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1351,(R Z5732 u96 96),Z1351,Z1351⟩,⟨Z2215,Z7054,Z2215,Z2215⟩,(R u64 Z3216 64)⟩,⟨⟨Z478,(R Z5103 u78 78),Z478,Z478⟩,⟨Z1500,Z5980,Z1500,Z1500⟩,⟨(R Z2457 u16 16),Z7315,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3533⟩,⟨⟨Z926,(R Z5449 u112 112),Z926,Z926⟩,⟨(R Z1814 u103 103),Z6284,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2720 113),(R Z7599 u116 116),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3759⟩,⟨⟨Z1143,Z5575,Z1143,Z1143⟩,⟨Z1975,Z6681,Z1975,Z1975⟩,Z2979,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4394,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1191,(R Z5633 u112 112),Z1191,Z1191⟩,⟨(R u39 (R u8 Z2037 8) 39),Z6839,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,Z3026⟩,⟨⟨(R u8 Z263 8),Z4588,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1401,Z5773,Z1401,Z1401⟩,⟨(R u45 Z2302 45),Z7105,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3328⟩,⟨⟨(R u79 Z550 79),(R (R Z5141 u78 78) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1568 29),Z6060,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2523 49),Z7341,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3614⟩,⟨⟨(R u84 Z1017 84),(R Z5494 u112 112),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1835,Z6464,Z1835,Z1835⟩,⟨(R u120 Z2774 120),Z7688,(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4450 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u120 (R u84 Z1234 84) 120),Z5666,(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,⟨(R u109 Z2122 109),Z6921,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3048⟩,⟨⟨(R u79 Z343 79),(R Z4675 u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1443,(R Z5810 u112 112),Z1443,Z1443⟩,⟨(R u109 (R Z2328 u77 77) 109),Z7140,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3410⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z5176 u78 78),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6128,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2575,Z7372,Z2575,Z2575⟩,Z3671⟩,⟨⟨Z1065,Z5522,Z1065,Z1065⟩,⟨(R u45 Z1879 45),(R Z6544 u108 108),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u120 Z2815 120),(R (R Z7748 u108 108) u116 116),(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4516 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1315,(R Z5710 u96 96),Z1315,Z1315⟩,⟨(R Z2183 u108 108),Z6993,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z4723 u60 60),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u29 Z1483 29),(R Z5860 u60 60),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2382,Z7257,Z2382,Z2382⟩,Z3495⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5426 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1755,Z6220,Z1755,Z1755⟩,⟨(R u113 Z2617 113),(R Z7540 u116 116),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3719⟩,⟨⟨Z1116,Z5544,Z1116,Z1116⟩,⟨Z1961,(R Z6608 u116 116),Z1961,Z1961⟩,⟨Z2916,Z7844,Z2916,Z2916⟩,(R Z4163 u78 78)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4543 u60 60) u96 96),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1356,(R Z5737 u96 96),Z1356,Z1356⟩,⟨Z2233,Z7059,Z2233,Z2233⟩,(R Z3259 u128 128)⟩,⟨⟨(R u76 Z488 76),(R (R Z5112 u60 60) u78 78),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1504 29),Z5996,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2497 49),Z7323,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3542⟩,⟨⟨Z953,(R Z5455 u96 96),Z953,Z953⟩,⟨Z1819,Z6408,Z1819,Z1819⟩,⟨Z2743,Z7635,Z2743,Z2743⟩,Z3764⟩,⟨⟨Z1147,(R Z5580 u112 112),Z1147,Z1147⟩,⟨(R u39 Z1984 39),Z6704,(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z2986,(R Z4326 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24581 ok24581)
