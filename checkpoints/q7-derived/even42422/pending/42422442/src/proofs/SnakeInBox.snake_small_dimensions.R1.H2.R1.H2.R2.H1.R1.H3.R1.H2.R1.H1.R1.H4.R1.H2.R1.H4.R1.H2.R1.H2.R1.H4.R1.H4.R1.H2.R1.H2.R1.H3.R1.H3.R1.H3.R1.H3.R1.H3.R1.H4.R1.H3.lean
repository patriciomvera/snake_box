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
private def s24189 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139651063988296) (lf 57349) (lf 57349)) (node (lf 90671650296583557193433100) (lf 139650191573046) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707854109071898132676) (lf 6493929531958414721038) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8523800687)) (node (node (lf 1188989884648439812) (lf 8265006121918684200988) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 64325255864341) (lf 747682759421771784) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553853078) (lf 9002902903167637831702) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3260709)) (node (node (lf 29139004465157) (lf 116558836432926) (lf 29139004465157) (lf 29139004465157)) (node (lf 1564827) (lf 1130512369261789222) (lf 1564827) (lf 1564827)) (node (lf 17114603743) (lf 1098975073886994480) (lf 17114603743) (lf 17114603743)) (lf 3391829)) (node (node (lf 8191210140077751713934) (lf 7084369475098456277038) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630403) (lf 882780299661443080) (lf 1630403) (lf 1630403)) (lf 16040960209) (lf 1008895937198424092))) (node (node (node (lf 1204363) (lf 1135030262339436640) (lf 1204363) (lf 1204363)) (node (lf 61026184060943) (lf 117660629778496) (lf 61026184060943) (lf 61026184060943)) (node (lf 663625) (lf 792711605648752654) (lf 663625) (lf 663625)) (lf 3195139)) (node (node (lf 42334217805837) (lf 8265096193911231774748) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339772698647) (lf 698136016963354636) (lf 31339772698647) (lf 31339772698647)) (node (lf 104576584825608356753915930) (lf 7305793448880598712356) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3457327)) (node (node (lf 7822230220957683957892) (lf 9297942734051098345516) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094009373) (lf 1130512370469748792) (lf 4094009373) (lf 4094009373)) (node (lf 827427) (lf 1098979471933505592) (lf 827427) (lf 827427)) (lf 3514795)) (node (node (lf 1351843) (lf 7822338317239982850094) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 7674485122781442850828) (lf 1630279) (lf 1630279)) (lf 16577880275) (lf 810742495423397932))) (node (node (node (lf 9463472261) (lf 7526983236581629083676) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959233624260750) (lf 1144037459110920264) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972369429) (lf 9002947934765865107470) (lf 48933972369429) (lf 48933972369429)) (lf 3211529)) (node (node (lf 253967) (lf 7822194193255813709854) (lf 253967) (lf 253967)) (node (lf 9076653869361651826838) (lf 1107970729880502284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321749) (lf 792724799788285990) (lf 6510321749) (lf 6510321749)) (lf 3391803)) (node (node (lf 118209782210711) (lf 7822284272944942678060) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592287) (lf 1062963871671484496) (lf 4362592287) (lf 4362592287)) (node (lf 7986798631) (lf 1071965570348023878) (lf 7986798631) (lf 7986798631)) (lf 3162487)) (node (node (lf 12282355879) (lf 9372080992216517935150) (lf 12282355879) (lf 12282355879)) (node (lf 1663051) (lf 738667310608580620) (lf 1663051) (lf 1663051)) (lf 2023543) (lf 1008913530592428078))) (node (node (node (lf 2617434119) (lf 7895990175650529263644) (lf 2617434119) (lf 2617434119)) (node (lf 1581233) (lf 9371954912317672259668) (lf 1581233) (lf 1581233)) (node (lf 65426915254343) (lf 7674737328758622568468) (lf 65426915254343) (lf 65426915254343)) (lf 3277079)) (node (node (lf 5436219407) (lf 7527136360068471586846) (lf 5436219407) (lf 5436219407)) (node (lf 499763) (lf 1130534357884059662) (lf 499763) (lf 499763)) (node (lf 14832803997) (lf 9002839867066505691184) (lf 14832803997) (lf 14832803997)) (lf 3162439)) (node (node (lf 10478020865789331144716) (lf 9371864818334892130348) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 17114325167) (lf 639585919782993928) (lf 17114325167) (lf 17114325167)) (lf 15906726093) (lf 3383707)) (node (node (lf 828759099600830600) (lf 139650057355316) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 100344827885064449117683724) (lf 7305793435686459179020) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1040507) (lf 1144014371850010678)))) (node (node (node (node (lf 286727) (lf 13690830915) (lf 286727) (lf 286727)) (node (lf 90673421238059478307602444) (lf 1144019866924679232) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7449747527) (lf 9076473702282449567758) (lf 7449747527) (lf 7449747527)) (lf 1148555360443547838)) (node (node (lf 9597722763) (lf 954848888547246108) (lf 9597722763) (lf 9597722763)) (node (lf 134702322573477) (lf 1130504670667014152) (lf 134702322573477) (lf 134702322573477)) (node (lf 53332287348809) (lf 9076897045045469675542) (lf 53332287348809) (lf 53332287348809)) (lf 3211559)) (node (node (lf 10182981059645083369476) (lf 123155906297886) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 2056371) (lf 828759098861748272) (lf 2056371) (lf 2056371)) (node (lf 17114587295) (lf 7674728341350577111096) (lf 17114587295) (lf 17114587295)) (lf 3424599)) (node (node (lf 1581215) (lf 100067235512366) (lf 1581215) (lf 1581215)) (node (lf 46734412161093) (lf 891787498916200456) (lf 46734412161093) (lf 46734412161093)) (lf 16040730801) (lf 1144003926019784732))) (node (node (node (lf 7158066364012550996100) (lf 16912769148) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91277957943850287122169870) (lf 9298167925027583557696) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6510223433) (lf 9002839848374808018958) (lf 6510223433) (lf 6510223433)) (lf 3285391)) (node (node (lf 95118293049477) (lf 117658213859356) (lf 95118293049477) (lf 95118293049477)) (node (lf 65424633159703) (lf 747682759690207244) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056413) (lf 891802892078989348) (lf 2056413) (lf 2056413)) (lf 3244337)) (node (node (lf 10256777031044682629126) (lf 7896017206044386557996) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953559213) (lf 1130512371275055172) (lf 12953559213) (lf 12953559213)) (node (lf 1990851) (lf 9002902928456405270596) (lf 1990851) (lf 1990851)) (lf 3309923)) (node (node (lf 1351717) (lf 9298077843139431333934) (lf 1351717) (lf 1351717)) (node (lf 13356253318) (lf 7231790286609372577804) (lf 13356253318) (lf 13356253318)) (lf 68727329415221) (lf 918828892922937388))) (node (node (node (lf 10000375941) (lf 9371657643955939688476) (lf 10000375941) (lf 10000375941)) (node (lf 4362477615) (lf 8265096220299510841420) (lf 4362477615) (lf 4362477615)) (node (lf 102762974726248130400632900) (lf 1098956382189322254) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3178765)) (node (node (lf 96217938911367) (lf 9371720695450234617886) (lf 96217938911367) (lf 96217938911367)) (node (lf 1405158271937331252) (lf 747682759824424974) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 6241820749) (lf 828753596807315494) (lf 6241820749) (lf 6241820749)) (lf 3375425)) (node (node (lf 1515671) (lf 9371810775139363586092) (lf 1515671) (lf 1515671)) (node (lf 8523341879) (lf 6493884492663606050824) (lf 8523341879) (lf 8523341879)) (node (lf 15906726091) (lf 1071971067906162768) (lf 15906726091) (lf 15906726091)) (lf 3309943)) (node (node (lf 819750800901554310) (lf 105565196386356) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 876619) (lf 7674593209172499939340) (lf 876619) (lf 876619)) (lf 13798732086116386390102) (lf 1135014320159031342))) (node (node (node (lf 10134560903) (lf 7527082315773431414812) (lf 10134560903) (lf 10134560903)) (node (lf 12148170899) (lf 9298167937122211463254) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151174) (lf 7674584207470803320854) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3473693)) (node (node (lf 5436219401) (lf 105563719991326) (lf 5436219401) (lf 5436219401)) (node (lf 516123) (lf 85222083985428) (lf 516123) (lf 516123)) (node (lf 1826911) (lf 882802289893998640) (lf 1826911) (lf 1826911)) (lf 3342663)) (node (node (lf 85837127663780156267462668) (lf 8265105209906579554348) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575921) (lf 747672310840082440) (lf 4362575921) (lf 4362575921)) (lf 16980484269) (lf 3244417)) (node (node (lf 11611234443) (lf 8265006136212335362102) (lf 11611234443) (lf 11611234443)) (node (lf 114912724082829) (lf 7674737324360576057356) (lf 114912724082829) (lf 114912724082829)) (lf 2056435) (lf 12885426211)))) (node (node (node (node (lf 1138821) (lf 14227767363) (lf 1138821) (lf 1138821)) (node (lf 8707709976289488486564) (lf 112163071557696) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12322920488879407054918) (lf 7231871352502177021966) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 8523849793)) (node (node (lf 13624270987) (lf 1134992876326420508) (lf 13624270987) (lf 13624270987)) (node (lf 9002857885867424759972) (lf 1130512367248523272) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1549291054346960968) (lf 7674638258362913259556) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 3326247)) (node (node (lf 10537312389) (lf 139648580960286) (lf 10537312389) (lf 10537312389)) (node (lf 1548349) (lf 936845489918836784) (lf 1548349) (lf 1548349)) (node (lf 12986944728738600517712) (lf 9002893914660080746552) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391835)) (node (node (lf 1843357) (lf 7896071250339426730030) (lf 1843357) (lf 1843357)) (node (lf 97926681079912863791333380) (lf 8707800026287440527368) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1712305) (lf 819744752982736926))) (node (node (node (lf 2483101701) (lf 17046683715) (lf 2483101701) (lf 2483101701)) (node (lf 96218744414351) (lf 9372081002112122585152) (lf 96218744414351) (lf 96218744414351)) (node (lf 5839167571) (lf 8707745986390446866446) (lf 5839167571) (lf 5839167571)) (lf 3350935)) (node (node (lf 918820095354028164) (lf 9371954881531346681884) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93696104730988573316399126) (lf 1130500272888872972) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2056415) (lf 8781587017975575740452) (lf 2056415) (lf 2056415)) (lf 3359031)) (node (node (lf 12282159251) (lf 9371756731943835041836) (lf 12282159251) (lf 12282159251)) (node (lf 12685058205) (lf 1062957274601717828) (lf 12685058205) (lf 12685058205)) (node (lf 7315693605) (lf 1062957271447437380) (lf 7315693605) (lf 7315693605)) (lf 3309933)) (node (node (lf 12148121765) (lf 8265105211006091182126) (lf 12148121765) (lf 12148121765)) (node (lf 40136939708425) (lf 7231799293808627335180) (lf 40136939708425) (lf 40136939708425)) (lf 139104664576181) (lf 11543273516))) (node (node (node (lf 13221666949) (lf 7895981168451274506268) (lf 13221666949) (lf 13221666949)) (node (lf 106114751783085) (lf 9371909871923351961676) (lf 106114751783085) (lf 106114751783085)) (node (lf 134705007206597) (lf 7674521155976508391444) (lf 134705007206597) (lf 134705007206597)) (lf 3408145)) (node (node (lf 95668115988618) (lf 8264925058224903012382) (lf 95668115988618) (lf 95668115988618)) (node (lf 12953526455) (lf 828747553117241358) (lf 12953526455) (lf 12953526455)) (node (lf 6241755165) (lf 891803991590617126) (lf 6241755165) (lf 6241755165)) (lf 3506497)) (node (node (lf 101165137297544) (lf 11543314476) (lf 101165137297544) (lf 101165137297544)) (node (lf 12953575607) (lf 7674476113383164837896) (lf 12953575607) (lf 12953575607)) (node (lf 9224444023324234301610) (lf 1108019656671527000) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3219847)) (node (node (lf 1515687) (lf 9371864822732938641460) (lf 1515687) (lf 1515687)) (node (lf 1053954476615417994) (lf 7674638245168773726220) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 135805995245751) (lf 12080930868))) (node (node (node (lf 11208351879) (lf 7527091322972686172188) (lf 11208351879) (lf 11208351879)) (node (lf 8929043885775664726162) (lf 138553498501216) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116164807) (lf 7231916392896497319958) (lf 135804116164807) (lf 135804116164807)) (lf 3408159)) (node (node (lf 1225023082331226120) (lf 10603790366) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 94905178124558540946620442) (lf 1130538756467507222) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510338079) (lf 8707755012281399296048) (lf 6510338079) (lf 6510338079)) (lf 3490125)) (node (node (lf 8117414155484147122316) (lf 9298167914032467279916) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575601) (lf 7674638242969750470664) (lf 12953575601) (lf 12953575601)) (lf 69826438291503) (lf 783715955829489692)) (node (node (lf 15771984011) (lf 7896125297933001785398) (lf 15771984011) (lf 15771984011)) (node (lf 121510062301381) (lf 936825694213242892) (lf 121510062301381) (lf 121510062301381)) (lf 8389566525) (lf 1135012670153392192)))) (node (node (node (node (lf 1138823) (lf 14362894422) (lf 1138823) (lf 1138823)) (node (lf 8707709976289488437388) (lf 116561118134336) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712209) (lf 6789194530728616263694) (lf 1712209) (lf 1712209)) (lf 211114689265728)) (node (node (lf 1946263557) (lf 8265060165114212745244) (lf 1946263557) (lf 1946263557)) (node (lf 9002857885867424645268) (lf 1062934733338279944) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1007709) (lf 7305739405685070168100) (lf 1007709) (lf 1007709)) (lf 3457325)) (node (node (lf 14295408773) (lf 7527055302971760164908) (lf 14295408773) (lf 14295408773)) (node (lf 8389140541) (lf 1098975073886666779) (lf 8389140541) (lf 8389140541)) (node (lf 843877) (lf 936849883469054008) (lf 843877) (lf 843877)) (lf 3375457)) (node (node (lf 303139) (lf 963865983540854830) (lf 303139) (lf 303139)) (node (lf 116561924366530) (lf 1098953083654438920) (lf 116561924366530) (lf 116561924366530)) (lf 111830139851395719213236274) (lf 1134993975838007326))) (node (node (node (lf 4630618117) (lf 6420178592157042720796) (lf 4630618117) (lf 4630618117)) (node (lf 8781505959783715651750) (lf 1008923970718318664) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16309215443) (lf 9002902898769591320590) (lf 16309215443) (lf 16309215443)) (lf 3514795)) (node (node (lf 918828892453707908) (lf 6641602572536254922782) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7010591510958326464662) (lf 936833944040112140) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728667) (lf 1071946878650351652) (lf 1728667) (lf 1728667)) (lf 3211577)) (node (node (lf 14429708439) (lf 8264961094718503436332) (lf 14429708439) (lf 14429708439)) (node (lf 16980091037) (lf 108862053744710) (lf 16980091037) (lf 16980091037)) (node (lf 7986864231) (lf 936857580050448454) (lf 7986864231) (lf 7986864231)) (lf 3285391)) (node (node (lf 810742502000967812) (lf 9298167915131978907694) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933703852101) (lf 8707538819708075819020) (lf 48933703852101) (lf 48933703852101)) (lf 138554908754100) (lf 864786796906020910))) (node (node (node (lf 1543577607) (lf 6715398554930970476572) (lf 1543577607) (lf 1543577607)) (node (lf 12953460911) (lf 138552156323916) (lf 12953460911) (lf 12953460911)) (node (lf 990909030104334484) (lf 792714904183635988) (lf 990909030104334484) (lf 990909030104334484)) (lf 3195157)) (node (node (lf 3288457229) (lf 8264961087021922041886) (lf 3288457229) (lf 3288457229)) (node (lf 12953526453) (lf 936833944174329870) (lf 12953526453) (lf 12953526453)) (node (lf 16980386013) (lf 7231952435987167510576) (lf 16980386013) (lf 16980386013)) (lf 3227973)) (node (node (lf 1302683) (lf 7896125292435443646508) (lf 1302683) (lf 1302683)) (node (lf 12819292335) (lf 6789041405042750504968) (lf 12819292335) (lf 12819292335)) (lf 13429788191944845590604) (lf 3473789)) (node (node (lf 1351817) (lf 123157382692916) (lf 1351817) (lf 1351817)) (node (lf 44535388872717) (lf 9076590794773249785868) (lf 44535388872717) (lf 44535388872717)) (lf 135805928128694) (lf 1008906383028650038))) (node (node (node (lf 13356032135) (lf 864776895194464284) (lf 13356032135) (lf 13356032135)) (node (lf 64325255864371) (lf 698134917183275016) (lf 64325255864371) (lf 64325255864371)) (node (lf 1108007568553951430) (lf 9076590800270807924758) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3522847)) (node (node (lf 7748434236364146507923) (lf 8265060166213724373022) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548443) (lf 1062939682415673380) (lf 1548443) (lf 1548443)) (node (lf 1040479) (lf 8707800048277673082928) (lf 1040479) (lf 1040479)) (lf 3457359)) (node (node (lf 10551960982613777399830) (lf 9372080991117006307372) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 581699) (lf 7674674271766769500168) (lf 581699) (lf 581699)) (lf 16040943791) (lf 864780749122306076)) (node (node (lf 26941055082509) (lf 123157516910646) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 6493920524759159963662) (lf 130306155323533) (lf 130306155323533)) (lf 1139548161054572732) (lf 123156241842248))))) (node (node (node (node (node (lf 155653) (lf 1008918477656555596) (lf 155653) (lf 155653)) (node (lf 90673421238059478307651620) (lf 963875879145504832) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8117504253868195217548) (lf 7305586271203111387150) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 115457101795695841518534718)) (node (node (lf 1122439) (lf 105563585773596) (lf 1122439) (lf 1122439)) (node (lf 93091568025198314593337380) (lf 1130494775062216712) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798001593970114710) (lf 936831191771381782) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3309861)) (node (node (lf 46732801187861) (lf 117658348077086) (lf 46732801187861) (lf 46732801187861)) (node (lf 2056383) (lf 1062940781927301158) (lf 2056383) (lf 2056383)) (node (lf 15101321375) (lf 1107982273275953200) (lf 15101321375) (lf 15101321375)) (lf 3539285)) (node (node (lf 1302685) (lf 7527091332868290822190) (lf 1302685) (lf 1302685)) (node (lf 1663171) (lf 8707745983091911983112) (lf 1663171) (lf 1663171)) (lf 16040960177) (lf 10940022812))) (node (node (node (lf 1335435) (lf 1135030264486920288) (lf 1335435) (lf 1335435)) (node (lf 61026049810471) (lf 9298122889031309770816) (lf 61026049810471) (lf 61026049810471)) (node (lf 794705) (lf 8707655914397899292686) (lf 794705) (lf 794705)) (lf 3219847)) (node (node (lf 81000834017453136196747268) (lf 116558702215196) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 65424767508519) (lf 698139315498287116) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827037) (lf 7674728330355460833316) (lf 1827037) (lf 1827037)) (lf 3506479)) (node (node (lf 1237015) (lf 7084360466799689891884) (lf 1237015) (lf 1237015)) (node (lf 8389107757) (lf 1062950677531951160) (lf 8389107757) (lf 8389107757)) (node (lf 942183) (lf 7674737355146901635140) (lf 942183) (lf 942183)) (lf 3539297)) (node (node (lf 1368227) (lf 7896125293534955274286) (lf 1368227) (lf 1368227)) (node (lf 5839069255) (lf 639588118806249484) (lf 5839069255) (lf 5839069255)) (lf 16577880243) (lf 819749701120606252))) (node (node (node (lf 10000343173) (lf 7895918118056491204636) (lf 10000343173) (lf 10000343173)) (node (lf 1450033) (lf 16912449608) (lf 1450033) (lf 1450033)) (node (lf 64327403610181) (lf 9076734911060837531662) (lf 64327403610181) (lf 64327403610181)) (lf 3260681)) (node (node (lf 385039) (lf 7895981169550786134046) (lf 385039) (lf 385039)) (node (lf 1515577) (lf 698139315632504846) (lf 1515577) (lf 1515577)) (node (lf 6510321741) (lf 9002803832771928522790) (lf 6510321741) (lf 6510321741)) (lf 3473723)) (node (node (lf 7896026205551422750854) (lf 7896071249239915102252) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8523358271) (lf 129752774836312) (lf 8523358271) (lf 8523358271)) (node (lf 6912794663) (lf 1098987168514900038) (lf 6912794663) (lf 6912794663)) (lf 3211639)) (node (node (lf 11745419399) (lf 100067638165556) (lf 11745419399) (lf 11745419399)) (node (lf 630859) (lf 8707601870102859120652) (lf 630859) (lf 630859)) (lf 65428660084791) (lf 11678277678))) (node (node (node (lf 4764917767) (lf 8264925057125391384604) (lf 4764917767) (lf 4764917767)) (node (lf 1466419) (lf 138552693194836) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 891794095985967124) (lf 48934106488855) (lf 48934106488855)) (lf 3375389)) (node (node (lf 3288440841) (lf 7822284265248361283614) (lf 3288440841) (lf 3288440841)) (node (lf 499755) (lf 747682760227078164) (lf 499755) (lf 499755)) (node (lf 16980353229) (lf 9076626843361478115376) (lf 16980353229) (lf 16980353229)) (lf 3211591)) (node (node (lf 10478164980977407000588) (lf 7896161321232462676012) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17114325151) (lf 8707502788712033533960) (lf 17114325151) (lf 17114325151)) (lf 15906726061) (lf 3506559)) (node (node (lf 1400875) (lf 9372080995515052818484) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947084) (lf 7674728317161321299980) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1007731) (lf 918839888039215168)))) (node (node (node (node (lf 548871) (lf 1144026466477916236) (lf 548871) (lf 548871)) (node (lf 97318390243469) (lf 7822338327135587500096) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436399631) (lf 6493992582353198022670) (lf 5436399631) (lf 5436399631)) (lf 1148555359906676926)) (node (node (lf 11476770955) (lf 963856087936204828) (lf 11476770955) (lf 11476770955)) (node (lf 134702591025301) (lf 882790748243132424) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287332425) (lf 7674593222366639472676) (lf 53332287332425) (lf 53332287332425)) (lf 3227943)) (node (node (lf 10537312403) (lf 9298167906335885885470) (lf 10537312403) (lf 10537312403)) (node (lf 1400987) (lf 882802294390292528) (lf 1400987) (lf 1400987)) (node (lf 1843297) (lf 882806687940509752) (lf 1843297) (lf 1843297)) (lf 3490135)) (node (node (lf 1843359) (lf 864786790799114286) (lf 1843359) (lf 1843359)) (node (lf 55531042086981) (lf 8707754990291166740488) (lf 55531042086981) (lf 55531042086981)) (lf 1941713) (lf 774708756708950046))) (node (node (node (lf 1089541) (lf 16912449603) (lf 1089541) (lf 1089541)) (node (lf 97318524477583) (lf 9371954901322555981888) (lf 97318524477583) (lf 97318524477583)) (node (lf 15101206733) (lf 7305793436785970806798) (lf 15101206733) (lf 15101206733)) (lf 3293443)) (node (node (lf 112711552835717) (lf 9371909845535072895004) (lf 112711552835717) (lf 112711552835717)) (node (lf 93696104730989123407855654) (lf 792710503452598284) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810587) (lf 8707755005684329529380) (lf 1810587) (lf 1810587)) (lf 3375413)) (node (node (lf 10256777044238822162438) (lf 8264952087519248678956) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953559197) (lf 936856485035114564) (lf 12953559197) (lf 12953559197)) (node (lf 1990819) (lf 936856480538820676) (lf 1990819) (lf 1990819)) (lf 3178861)) (node (node (lf 10773348923200854310916) (lf 9371864819434403758126) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117661100425350) (lf 7674512144379207122956) (lf 117661100425350) (lf 117661100425350)) (lf 68727329169461) (lf 918841537910636588))) (node (node (node (lf 11074117765) (lf 6715389547731715719196) (lf 11074117765) (lf 11074117765)) (node (lf 4362477613) (lf 116561923440716) (lf 4362477613) (lf 4362477613)) (node (lf 102762974726248130400632852) (lf 1107963581578280974) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3195149)) (node (node (lf 783713206178758790) (lf 7084333437505344225310) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 171527639580724) (lf 792711602964226062) (lf 171527639580724) (lf 171527639580724)) (node (lf 8389369941) (lf 9002839861568947552294) (lf 8389369941) (lf 8389369941)) (lf 3408193)) (node (node (lf 1220745) (lf 918828887084433452) (lf 1220745) (lf 1220745)) (node (lf 4228243487) (lf 6789032397843495747592) (lf 4228243487) (lf 4228243487)) (node (lf 15906726059) (lf 1098992666073038928) (lf 15906726059) (lf 15906726059)) (lf 3342711)) (node (node (lf 11208532105) (lf 1008905279020531764) (lf 11208532105) (lf 11208532105)) (node (lf 15772262603) (lf 8707610877302113878028) (lf 15772262603) (lf 15772262603)) (lf 13798700558169410289718) (lf 1144009973803499566))) (node (node (node (lf 11208302727) (lf 8264952078723155656732) (lf 11208302727) (lf 11208302727)) (node (lf 16308936883) (lf 9371954913417183887446) (lf 16308936883) (lf 16308936883)) (node (lf 103366625961301253300994070) (lf 6494001593950499291158) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3490077)) (node (node (lf 1225005487863463944) (lf 9298023791147809767454) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 1007679) (lf 1062934734143586324) (lf 1007679) (lf 1007679)) (node (lf 6510338135) (lf 9002893910262034235440) (lf 6510338135) (lf 6510338135)) (lf 3375437)) (node (node (lf 10537312397) (lf 117659287601196) (lf 10537312397) (lf 10537312397)) (node (lf 4362543153) (lf 6789194527430081380360) (lf 4362543153) (lf 4362543153)) (lf 15906480301) (lf 734173611149213724)) (node (node (lf 15772000427) (lf 105565330604086) (lf 15772000427) (lf 15772000427)) (node (lf 130305886871749) (lf 891789697939456012) (lf 130305886871749) (lf 130305886871749)) (lf 2056427) (lf 12886237248)))) (node (node (node (node (lf 1204357) (lf 14228676692) (lf 1204357) (lf 1204357)) (node (lf 8707655931444491223180) (lf 9298077853035035983936) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12322848423588385046542) (lf 7305658328797149446158) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 8523620417)) (node (node (lf 7453250302387237781643) (lf 1144000075715379228) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857885867424759956) (lf 936833943771676680) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778333) (lf 792723700276658212) (lf 778333) (lf 778333)) (lf 3375405)) (node (node (lf 12147990677) (lf 9372080983420424912926) (lf 12147990677) (lf 12147990677)) (node (lf 4362575925) (lf 96767425839152) (lf 4362575925) (lf 4362575925)) (node (lf 15101321425) (lf 7674737348549831868472) (lf 15101321425) (lf 15101321425)) (lf 3473755)) (node (node (lf 15101075613) (lf 8265006131814288850990) (lf 15101075613) (lf 15101075613)) (node (lf 97926681115941660810297348) (lf 9002947931467330224136) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 130857723101360) (lf 864780749256523806))) (node (node (node (lf 4630585349) (lf 17047249022) (lf 4630585349) (lf 4630585349)) (node (lf 105015105872015) (lf 963882476215304264) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430150867) (lf 8781532962685419290638) (lf 14430150867) (lf 14430150867)) (lf 3416479)) (node (node (lf 918828891447050372) (lf 138548935098396) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101717107957927) (lf 828747552983023628) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826971) (lf 9002947946860493013028) (lf 1826971) (lf 1826971)) (lf 3424567)) (node (node (lf 14429642899) (lf 7084369473998944649260) (lf 14429642899) (lf 14429642899)) (node (lf 16980091061) (lf 1130538759554515012) (lf 16980091061) (lf 16980091061)) (node (lf 7852564549) (lf 1071964470836396100) (lf 7852564549) (lf 7852564549)) (lf 3342701)) (node (node (lf 11611185285) (lf 117659421818926) (lf 11611185285) (lf 11611185285)) (node (lf 48933703852103) (lf 7305586270103599759372) (lf 48933703852103) (lf 48933703852103)) (lf 134706483601589) (lf 13087637548))) (node (node (node (lf 13221798021) (lf 8264916049926136627228) (lf 13221798021) (lf 13221798021)) (node (lf 11879702701) (lf 123158993305676) (lf 11879702701) (lf 11879702701)) (node (lf 134705007206549) (lf 7674584206371291693076) (lf 134705007206549) (lf 134705007206549)) (lf 3457297)) (node (node (lf 95668115988614) (lf 95668115193886) (lf 95668115988614) (lf 95668115988614)) (node (lf 12953526455) (lf 882790748645785614) (lf 12953526455) (lf 12953526455)) (node (lf 8389369885) (lf 936839987864404006) (lf 8389369885) (lf 8389369885)) (lf 3547567)) (node (node (lf 237595) (lf 1135001672419442732) (lf 237595) (lf 237595)) (node (lf 12953575599) (lf 630578720528236552) (lf 12953575599) (lf 12953575599)) (lf 1941613) (lf 3375485)) (node (node (lf 1368201) (lf 8265096207105371308084) (lf 1368201) (lf 1368201)) (node (lf 1679437) (lf 792710506137124876) (lf 1679437) (lf 1679437)) (lf 140204310192311) (lf 12080144436))) (node (node (node (lf 13355835527) (lf 7896026204447548293148) (lf 13355835527) (lf 13355835527)) (node (lf 1482805) (lf 139653010145376) (lf 1482805) (lf 1482805)) (node (lf 135804116164759) (lf 7305703369191469744150) (lf 135804116164759) (lf 135804116164759)) (lf 3440927)) (node (node (lf 1225023082331209736) (lf 1144001175227007006) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 1564861) (lf 792723704772952100) (lf 1564861) (lf 1564861)) (node (lf 778327) (lf 9002902917461288992816) (lf 778327) (lf 778327)) (lf 3359055)) (node (node (lf 1302559) (lf 9371954890327439704108) (lf 1302559) (lf 1302559)) (node (lf 12953559225) (lf 792708307113869320) (lf 12953559225) (lf 12953559225)) (lf 8523735087) (lf 878297595318222876)) (node (node (lf 8633859947400709554314) (lf 112162400469046) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306155323589) (lf 8707800028486463782924) (lf 130306155323589) (lf 130306155323589)) (lf 114852565098911132447113276) (lf 1144019869408149568)))) (node (node (node (node (lf 1204359) (lf 15033720928) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 9298113881832055013440) (lf 1433647) (lf 1433647)) (node (lf 6510223437) (lf 7231916388498450808846) (lf 6510223437) (lf 6510223437)) (lf 1729451534465105984)) (node (node (lf 3020136461) (lf 112160655638556) (lf 3020136461) (lf 3020136461)) (node (lf 1499191) (lf 1130533257969762312) (lf 1499191) (lf 1499191)) (node (lf 778315) (lf 7674674287159932289060) (lf 778315) (lf 778315)) (lf 3506477)) (node (node (lf 14295670933) (lf 7895990184446622285868) (lf 14295670933) (lf 14295670933)) (node (lf 4094074925) (lf 1098975074356985904) (lf 4094074925) (lf 4094074925)) (node (lf 876645) (lf 9002947957855609290808) (lf 876645) (lf 876645)) (lf 3408225)) (node (node (lf 319523) (lf 1008901980485648430) (lf 319523) (lf 319523)) (node (lf 112163408068740) (lf 6493893502061884063756) (lf 112163408068740) (lf 112163408068740)) (lf 16577896691) (lf 783720904101576748))) (node (node (node (lf 2483200005) (lf 6641539521041959993372) (lf 2483200005) (lf 2483200005)) (node (lf 8781442908838841073806) (lf 14362001480) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134419) (lf 9076689875064563744782) (lf 14430134419) (lf 14430134419)) (lf 3547567)) (node (node (lf 1171471) (lf 7084324430306089467934) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925158) (lf 85221547114508) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1663131) (lf 6789194543922755797030) (lf 1663131) (lf 1663131)) (lf 3227961)) (node (node (lf 12282159239) (lf 100067101294636) (lf 12282159239) (lf 12282159239)) (node (lf 1564735) (lf 138001997561926) (lf 1564735) (lf 1564735)) (node (lf 7449927751) (lf 8707800060372300988486) (lf 7449927751) (lf 7449927751)) (lf 3482023)) (node (node (lf 1368103) (lf 9371954891426951331886) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 6493992581253686394892) (lf 44535120437257) (lf 44535120437257)) (lf 134706416484532) (lf 107214061240366))) (node (node (node (lf 2617319431) (lf 7084333436405832597532) (lf 2617319431) (lf 2617319431)) (node (lf 12953460909) (lf 139651667968076) (lf 12953460909) (lf 12953460909)) (node (lf 1098999269653364884) (lf 9002803822876323872788) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3227925)) (node (node (lf 5435940877) (lf 100066161770526) (lf 5435940877) (lf 5435940877)) (node (lf 1515701) (lf 85221681332238) (lf 1515701) (lf 1515701)) (node (lf 15101304989) (lf 7305739412282139934768) (lf 15101304989) (lf 15101304989)) (lf 3260741)) (node (node (lf 1269907) (lf 8265060173910305767468) (lf 1269907) (lf 1269907)) (node (lf 12819292319) (lf 7231763262812585050120) (lf 12819292319) (lf 12819292319)) (lf 13429788191944845590572) (lf 3506557)) (node (node (lf 1515697) (lf 9298167918430513791028) (lf 1515697) (lf 1515697)) (node (lf 59928820162573) (lf 7674674273965792755724) (lf 59928820162573) (lf 59928820162573)) (lf 139654554370230) (lf 12215148598))) (node (node (node (lf 1122313) (lf 7527136358968959959068) (lf 1122313) (lf 1122313)) (node (lf 29140480991253) (lf 698136016694919176) (lf 29140480991253) (lf 29140480991253)) (node (lf 999917328870719638) (lf 882787996242837526) (lf 999917328870719638) (lf 999917328870719638)) (lf 3178789)) (node (node (lf 1220629) (lf 112160789856286) (lf 1220629) (lf 1220629)) (node (lf 2056381) (lf 1071946881670430756) (lf 2056381) (lf 2056381)) (node (lf 778271) (lf 9002947953457562779696) (lf 778271) (lf 778271)) (lf 3490127)) (node (node (lf 10551960982613777399822) (lf 7084360467899201519662) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 614467) (lf 9002839845076273135624) (lf 614467) (lf 614467)) (lf 17114718383) (lf 878307490923020316)) (node (node (lf 59926672416805) (lf 9298167919530025418806) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306960629957) (lf 7305577264003856629774) (lf 130306960629957) (lf 130306960629957)) (lf 1139548160517701820) (lf 1335368))))) (node (node (node (node (node (lf 90119) (lf 1008918479804039244) (lf 90119) (lf 90119)) (node (lf 90673421184014633310388236) (lf 1008911876090298432) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8707854109071898132620) (lf 7674521152677973508110) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1148555360443678942)) (node (node (lf 1122437) (lf 9298023790048298139676) (lf 1122437) (lf 1122437)) (node (lf 93091568025198314593337364) (lf 792718755695558664) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287348821) (lf 9076734915458884042774) (lf 53332287348821) (lf 53332287348821)) (lf 3326245)) (node (node (lf 10182836931262867980292) (lf 9298122870339612098590) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1466539) (lf 1071947981182058534) (lf 1466539) (lf 1466539)) (node (lf 17114587351) (lf 9003083061446384140336) (lf 17114587351) (lf 17114587351)) (lf 3359063)) (node (node (lf 12953313437) (lf 7896026214343152943150) (lf 12953313437) (lf 12953313437)) (node (lf 1728707) (lf 9002893888271801679880) (lf 1728707) (lf 1728707)) (lf 1958097) (lf 10469531676))) (node (node (node (lf 1597579) (lf 1144037461594194016) (lf 1597579) (lf 1597579)) (node (lf 61026049777679) (lf 9371909865326282195008) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436448841) (lf 9002803819577788989454) (lf 5436448841) (lf 5436448841)) (lf 3252619)) (node (node (lf 95118293049483) (lf 9298113862040845713436) (lf 95118293049483) (lf 95118293049483)) (node (lf 65424767508503) (lf 698140415009931276) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810643) (lf 882795692824231972) (lf 1810643) (lf 1810643)) (lf 3522863)) (node (node (lf 47832447049751) (lf 810742495758942252) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107741) (lf 1130538758749208632) (lf 8389107741) (lf 8389107741)) (node (lf 106994141370981130044981282) (lf 891820484265033796) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162467)) (node (node (lf 1400995) (lf 8265060175009817395246) (lf 1400995) (lf 1400995)) (node (lf 98531217821732469624815622) (lf 9002650696090946486284) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 9224480056519836713138) (lf 864785697394393132))) (node (node (node (lf 11074084997) (lf 8264852999531353325596) (lf 11074084997) (lf 11074084997)) (node (lf 35737416622125) (lf 17046683720) (lf 35737416622125) (lf 35737416622125)) (node (lf 48933972254741) (lf 1062927584633487374) (lf 48933972254741) (lf 48933972254741)) (lf 3293449)) (node (node (lf 3154370575) (lf 8264916051025648255006) (lf 3154370575) (lf 3154370575)) (node (lf 35737953558581) (lf 698140415144149006) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389402717) (lf 9076590809066900946982) (lf 8389402717) (lf 8389402717)) (lf 3506491)) (node (node (lf 1237141) (lf 8265006130714777223212) (lf 1237141) (lf 1237141)) (node (lf 4228309039) (lf 1071986464089030764) (lf 4228309039) (lf 4228309039)) (node (lf 7449976939) (lf 9076897071433748742214) (lf 7449976939) (lf 7449976939)) (lf 3228023)) (node (node (lf 12282290311) (lf 7527136372163099492404) (lf 12282290311) (lf 12282290311)) (node (lf 7181279307) (lf 9002749775282748817420) (lf 7181279307) (lf 7181279307)) (lf 69826975031351) (lf 11677491246))) (node (node (node (lf 4765048839) (lf 95667980976156) (lf 4765048839) (lf 4765048839)) (node (lf 3691421747) (lf 139652204838996) (lf 3691421747) (lf 3691421747)) (node (lf 65426915254295) (lf 936830092259754004) (lf 65426915254295) (lf 65426915254295)) (lf 3391773)) (node (node (lf 5435924489) (lf 7896071241543333707806) (lf 5435924489) (lf 5435924489)) (node (lf 516147) (lf 792718756500865044) (lf 516147) (lf 516147)) (node (lf 14832738461) (lf 7305793455477668479024) (lf 14832738461) (lf 14832738461)) (lf 3260743)) (node (node (lf 10478164998020038606868) (lf 8265096202707324796972) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1581121) (lf 7674584199774221926408) (lf 1581121) (lf 1581121)) (lf 130307900154029) (lf 3178881)) (node (node (lf 3154485291) (lf 7527136373262611120182) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114897932) (lf 882782498684698636) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 2072827) (lf 1008911880586788928)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144026463994478659) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739076749) (lf 7896125303430559924288) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449698375) (lf 7674584203072756809742) (lf 7449698375) (lf 7449698375)) (lf 9408965512754617893054)) (node (node (lf 13624254603) (lf 1008892084880998428) (lf 13624254603) (lf 13624254603)) (node (lf 134702322458773) (lf 1130511267736879112) (lf 134702322458773) (lf 134702322458773)) (node (lf 1549287205854937160) (lf 747687704002871332) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3260711)) (node (node (lf 12147925139) (lf 9371954882630858309662) (lf 12147925139) (lf 12147925139)) (node (lf 2056363) (lf 891809493645049904) (lf 2056363) (lf 2056363)) (node (lf 6510338137) (lf 8707746009480191049784) (lf 6510338137) (lf 6510338137)) (lf 3211609)) (node (node (lf 15101075615) (lf 7527136368864564609070) (lf 15101075615) (lf 15101075615)) (node (lf 46734412128261) (lf 9002902895471056437256) (lf 46734412128261) (lf 46734412128261)) (lf 1941681) (lf 878296495940796446))) (node (node (node (lf 872488965) (lf 16913031292) (lf 872488965) (lf 872488965)) (node (lf 131403519221927) (lf 138551351017536) (lf 131403519221927) (lf 131403519221927)) (node (lf 15034097868) (lf 7674728318260832927758) (lf 15034097868) (lf 15034097868)) (lf 3318163)) (node (node (lf 112711552966797) (lf 123155772080156) (lf 112711552966797) (lf 112711552966797)) (node (lf 93696104730989123407855638) (lf 792718755963994124) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827027) (lf 936838888352776228) (lf 1827027) (lf 1827027)) (lf 3424565)) (node (node (lf 10256777044239291965446) (lf 98967589650476) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16980123837) (lf 107762542116932) (lf 16980123837) (lf 16980123837)) (node (lf 133056612024482) (lf 8707800059272789360708) (lf 133056612024482) (lf 133056612024482)) (lf 3195245)) (node (node (lf 10773348927598900822020) (lf 8265096203806836424750) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535120453701) (lf 8707529812508821061644) (lf 44535120453701) (lf 44535120453701)) (lf 13724936101522781798484) (lf 1008900885470511148))) (node (node (node (lf 13221601413) (lf 7084324429206577840156) (lf 13221601413) (lf 13221601413)) (node (lf 1369129474381430828) (lf 9371900864724097204300) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 102762974726246480931749908) (lf 6124994653782087483412) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3244301)) (node (node (lf 86871016292486) (lf 7527055295275178770462) (lf 86871016292486) (lf 86871016292486)) (node (lf 171528109367348) (lf 792718756098211854) (lf 171528109367348) (lf 171528109367348)) (node (lf 6241820701) (lf 882796792335859750) (lf 6241820701) (lf 6241820701)) (lf 3440961)) (node (node (lf 1515669) (lf 963864884029227052) (lf 1515669) (lf 1515669)) (node (lf 8523341871) (lf 7231754255613330292744) (lf 8523341871) (lf 8523341871)) (node (lf 16040943819) (lf 1107999865461997648) (lf 16040943819) (lf 16040943819)) (lf 3449251)) (node (node (lf 1368229) (lf 12080185396) (lf 1368229) (lf 1368229)) (node (lf 13758980235) (lf 6789194529629104635916) (lf 13758980235) (lf 13758980235)) (lf 140204310421719) (lf 819754099167117364))) (node (node (node (lf 13355786375) (lf 98966515908636) (lf 13355786375) (lf 13355786375)) (node (lf 12282388627) (lf 138552827412566) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 7305658333195195957270) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3522845)) (node (node (lf 1225023080049508360) (lf 9371810767442782191646) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 417835) (lf 792718756635082774) (lf 417835) (lf 417835)) (node (lf 794719) (lf 7674737344151785357360) (lf 794719) (lf 794719)) (lf 3391821)) (node (node (lf 12684861581) (lf 9371909854331165917228) (lf 12684861581) (lf 12684861581)) (node (lf 11806208975238779568176) (lf 7231916385199915925512) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 139104127393965) (lf 774708756574732316)) (node (node (lf 11745452171) (lf 9298023804341949300790) (lf 11745452171) (lf 11745452171)) (node (lf 112713566560397) (lf 8707754992490189996044) (lf 112713566560397) (lf 112713566560397)) (lf 2072701) (lf 12885450816)))) (node (node (node (node (lf 1335429) (lf 1144030862041055299) (lf 1335429) (lf 1335429)) (node (lf 8707709976289488486540) (lf 9371864829330008408128) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12322920488879407054862) (lf 7674593210272011567118) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 8389402689)) (node (node (lf 1155085) (lf 7822338307344378200092) (lf 1155085) (lf 1155085)) (node (lf 9002839869819446395028) (lf 85221278679048) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 761939) (lf 9002803831672416895012) (lf 761939) (lf 761939)) (lf 3391789)) (node (node (lf 14295474325) (lf 6641611587432091074604) (lf 14295474325) (lf 14295474325)) (node (lf 4362575917) (lf 1062946279485440048) (lf 4362575917) (lf 4362575917)) (node (lf 15101305041) (lf 891813887195267128) (lf 15101305041) (lf 15101305041)) (lf 3539291)) (node (node (lf 1843393) (lf 105564793733166) (lf 1843393) (lf 1843393)) (node (lf 97926681115943859833552900) (lf 1062924286098604040) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1990771) (lf 10940039198))) (node (node (node (lf 1409392645) (lf 1144052854756982908) (lf 1409392645) (lf 1409392645)) (node (lf 131403384938639) (lf 13690830920) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309199059) (lf 7674737325460087685134) (lf 16309199059) (lf 16309199059)) (lf 3449251)) (node (node (lf 918828892453707914) (lf 139648446742556) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 135802505322663) (lf 882790748511567884) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728715) (lf 9076734923155465437220) (lf 1728715) (lf 1728715)) (lf 3506487)) (node (node (lf 10671546503) (lf 7527091331768779194412) (lf 10671546503) (lf 10671546503)) (node (lf 12684992669) (lf 936857584546742342) (lf 12684992669) (lf 12684992669)) (node (lf 7852564517) (lf 1098986069003272260) (lf 7852564517) (lf 7852564517)) (lf 3162479)) (node (node (lf 12148056197) (lf 9371909855430677545006) (lf 12148056197) (lf 12148056197)) (node (lf 44535120453641) (lf 7674521151578461880332) (lf 44535120453641) (lf 44535120453641)) (lf 139104664330421) (lf 1144008874291871788))) (node (node (node (lf 1105927) (lf 94568469331996) (lf 1105927) (lf 1105927)) (node (lf 12953460911) (lf 9298167931624653324364) (lf 12953460911) (lf 12953460911)) (node (lf 134704470204565) (lf 7231916391796985692180) (lf 134704470204565) (lf 134704470204565)) (lf 3490065)) (node (node (lf 783713206178758790) (lf 98966650126366) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1515703) (lf 891797947900542990) (lf 1515703) (lf 1515703)) (node (lf 15101305045) (lf 1062940778773020710) (lf 15101305045) (lf 15101305045)) (lf 3178821)) (node (node (lf 253979) (lf 1144008871808401452) (lf 253979) (lf 253979)) (node (lf 12953575583) (lf 8707493781512778776584) (lf 12953575583) (lf 12953575583)) (lf 59930162339885) (lf 3391869)) (node (node (lf 1450149) (lf 116560312827956) (lf 1450149) (lf 1450149)) (node (lf 42336231399437) (lf 8707655913298387664908) (lf 42336231399437) (lf 42336231399437)) (lf 139654554599638) (lf 1144013272338382900))) (node (node (node (lf 11208417415) (lf 8264961085922410414108) (lf 11208417415) (lf 11208417415)) (node (lf 31339638579237) (lf 9372081019704308629600) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804653068487) (lf 792716003695263766) (lf 135804653068487) (lf 135804653068487)) (lf 3473695)) (node (node (lf 1543675923) (lf 7822338308443889827870) (lf 1543675923) (lf 1543675923)) (node (lf 1548467) (lf 936838892849070116) (lf 1548467) (lf 1548467)) (node (lf 8523604055) (lf 9076689893756261417008) (lf 8523604055) (lf 8523604055)) (lf 3408207)) (node (node (lf 10551816850382935736334) (lf 138550008840236) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 869299194305118384) (lf 8707655911099364409352) (lf 869299194305118384) (lf 869299194305118384)) (lf 13503584176538450182190) (lf 810737553593761820)) (node (node (lf 1417261) (lf 116560447045686) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 1062926485121859596) (lf 114912724033677) (lf 114912724033677)) (lf 1139548161054703836) (lf 112161125400648)))) (node (node (node (node (lf 1335431) (lf 15033172035) (lf 1335431) (lf 1335431)) (node (lf 26941189316623) (lf 9371900858127027437632) (lf 26941189316623) (lf 26941189316623)) (node (lf 663629) (lf 7305703364793423233038) (lf 663629) (lf 663629)) (lf 211114689036352)) (node (node (lf 5167620109) (lf 9298077833243826683932) (lf 5167620109) (lf 5167620109)) (node (lf 31339772796967) (lf 1071941932593037320) (lf 31339772796967) (lf 31339772796967)) (node (lf 1007711) (lf 828752497295687716) (lf 1007711) (lf 1007711)) (lf 3359023)) (node (node (lf 99516339626117) (lf 8264925065921484406828) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094074909) (lf 1130511270958104632) (lf 4094074909) (lf 4094074909)) (node (lf 942181) (lf 1062950674377670712) (lf 942181) (lf 942181)) (lf 3473761)) (node (node (lf 352291) (lf 11677532206) (lf 352291) (lf 352291)) (node (lf 116561454579844) (lf 7231763265011608305676) (lf 116561454579844) (lf 116561454579844)) (lf 16443662547) (lf 878297596391964716))) (node (node (node (lf 4630683653) (lf 7084261378811794538524) (lf 4630683653) (lf 4630683653)) (node (lf 8781505959783715651726) (lf 15033172040) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1744981) (lf 936826793724870670) (lf 1744981) (lf 1744981)) (lf 3383707)) (node (node (lf 2080497675) (lf 774706002158518302) (lf 2080497675) (lf 2080497675)) (node (lf 9076653869361651925142) (lf 1062934733606715404) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956932425629850) (lf 7231916401692590342182) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3277113)) (node (node (lf 14429642887) (lf 864785691287486508) (lf 14429642887) (lf 14429642887)) (node (lf 4362592311) (lf 1062958374113345606) (lf 4362592311) (lf 4362592311)) (node (lf 7449927719) (lf 9076734941847163109446) (lf 7449927719) (lf 7449927719)) (lf 3359091)) (node (node (lf 10847144907794593103878) (lf 138550143057966) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166948361) (lf 7305649320498383061004) (lf 48933166948361) (lf 48933166948361)) (lf 1135041812513849524) (lf 918841538044854318))) (node (node (node (lf 4764803079) (lf 7527055294175667142684) (lf 4764803079) (lf 4764803079)) (node (lf 1450157) (lf 117661971955796) (lf 1450157) (lf 1450157)) (node (lf 1761367) (lf 7231952420594004721684) (lf 1761367) (lf 1761367)) (lf 3277077)) (node (node (lf 3288457225) (lf 9297978755151535980574) (lf 3288457225) (lf 3288457225)) (node (lf 1581241) (lf 1062934733740933134) (lf 1581241) (lf 1581241)) (node (lf 14832804045) (lf 7674674293757002055728) (lf 14832804045) (lf 14832804045)) (lf 3293509)) (node (node (lf 1269899) (lf 112161729380396) (lf 1269899) (lf 1269899)) (node (lf 17114325175) (lf 7305550239107557474312) (lf 17114325175) (lf 17114325175)) (lf 13429720636300764741676) (lf 3539325)) (node (node (lf 1450121) (lf 9371954894725486215220) (lf 1450121) (lf 1450121)) (node (lf 59928551661581) (lf 8707691942095406694412) (lf 59928551661581) (lf 59928551661581)) (lf 1144050111280234678) (lf 12214362166))) (node (node (node (lf 4899020807) (lf 7822284264148849655836) (lf 4899020807) (lf 4899020807)) (node (lf 31339638464533) (lf 698139315229851656) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553951382) (lf 7674737329858134196246) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3195173)) (node (node (lf 29139004465171) (lf 9371864810638310735902) (lf 29139004465171) (lf 29139004465171)) (node (lf 1564851) (lf 792724804284579878) (lf 1564851) (lf 1564851)) (node (lf 8523603999) (lf 1062946276331159600) (lf 8523603999) (lf 8523603999)) (lf 3539279)) (node (node (lf 10671546511) (lf 8264952088618760306734) (lf 10671546511) (lf 10671546511)) (node (lf 680003) (lf 7305793433487435923464) (lf 680003) (lf 680003)) (lf 139654017663150) (lf 918823944650850332)) (node (node (lf 59926672416781) (lf 9371954895824997842998) (lf 59926672416781) (lf 59926672416781)) (node (lf 121509793800333) (lf 7674512145478718750734) (lf 121509793800333) (lf 121509793800333)) (lf 9335178535360133824700) (lf 589891))))) (node (node (node (node (node (lf 155655) (lf 13691543628) (lf 155655) (lf 155655)) (node (lf 90673421238059478307651596) (lf 12885491776) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854107422429315212) (lf 675618015336906766) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1148555360443678910)) (node (node (lf 1006739467) (lf 9371810766343270563868) (lf 1006739467) (lf 1006739467)) (node (lf 93091568025196665124454420) (lf 828747552714588168) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106603593) (lf 1098960780235833366) (lf 48934106603593) (lf 48934106603593)) (lf 3162407)) (node (node (lf 10182981046450943836164) (lf 9371909846634584522782) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1466523) (lf 1130538757541249062) (lf 1466523) (lf 1466523)) (node (lf 14967038111) (lf 7305793459875714990136) (lf 14967038111) (lf 14967038111)) (lf 3408215)) (node (node (lf 15100797085) (lf 8264961095818015064110) (lf 15100797085) (lf 15100797085)) (node (lf 1613893) (lf 7674737322161552801800) (lf 1613893) (lf 1613893)) (lf 1958065) (lf 13087506460))) (node (node (node (lf 1335443) (lf 1144037463741677664) (lf 1335443) (lf 1335443)) (node (lf 91276186993368266130636814) (lf 123158187999296) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 6510223437) (lf 7674674275065304383502) (lf 6510223437) (lf 6510223437)) (lf 3260675)) (node (node (lf 112711552835723) (lf 9371900838335818137628) (lf 112711552835723) (lf 112711552835723)) (node (lf 30239992635415) (lf 738675560435449868) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810635) (lf 7674737337554715590692) (lf 1810635) (lf 1810635)) (lf 3178801)) (node (node (lf 10256632915856606773254) (lf 7527082324569524437036) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953559221) (lf 891820488761327684) (lf 12953559221) (lf 12953559221)) (node (lf 1990891) (lf 8707755023276515573828) (lf 1990891) (lf 1990891)) (lf 3195235)) (node (node (lf 1466531) (lf 112161863598126) (lf 1466531) (lf 1466531)) (node (lf 14362927298) (lf 6493920523659648335884) (lf 14362927298) (lf 14362927298)) (lf 2007157) (lf 878307491996762156))) (node (node (node (lf 13221568645) (lf 86871887822876) (lf 13221568645) (lf 13221568645)) (node (lf 3288719405) (lf 1144052852273938504) (lf 3288719405) (lf 3288719405)) (node (lf 64327135043605) (lf 1071934784022446094) (lf 64327135043605) (lf 64327135043605)) (lf 3326217)) (node (node (lf 96217938911371) (lf 94568603549726) (lf 96217938911371) (lf 96217938911371)) (node (lf 1405158271937331252) (lf 738675560569667598) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 6510321693) (lf 7231952430489609371686) (lf 6510321693) (lf 6510321693)) (lf 3350935)) (node (node (lf 1237129) (lf 105564659515436) (lf 1237129) (lf 1237129)) (node (lf 4228309023) (lf 5239505895649074839560) (lf 4228309023) (lf 4228309023)) (node (lf 16040960235) (lf 1062963868517204048) (lf 16040960235) (lf 16040960235)) (lf 3252619)) (node (node (lf 100617059360903) (lf 8265006135112823734324) (lf 100617059360903) (lf 100617059360903)) (node (lf 5167996939) (lf 6494001588452941152268) (lf 5167996939) (lf 5167996939)) (lf 65427854778423) (lf 13087653934))) (node (node (node (lf 9597689991) (lf 9297942725255005323292) (lf 9597689991) (lf 9597689991)) (node (lf 12282405043) (lf 123159664394326) (lf 12282405043) (lf 12282405043)) (node (lf 65426780905495) (lf 6493992586751244533782) (lf 65426780905495) (lf 65426780905495)) (lf 3440925)) (node (node (lf 5436219405) (lf 8265006123018195828766) (lf 5436219405) (lf 5436219405)) (node (lf 516139) (lf 891797948303196180) (lf 516139) (lf 516139)) (node (lf 16980353181) (lf 7674728336952530599984) (lf 16980353181) (lf 16980353181)) (lf 3293511)) (node (node (lf 10478164998020038606860) (lf 116559775957036) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575929) (lf 738665111585325064) (lf 4362575929) (lf 4362575929)) (lf 16980484301) (lf 3211649)) (node (node (lf 11745468587) (lf 7896071254737473241142) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082885) (lf 8707745985290935238668) (lf 114912724082885) (lf 114912724082885)) (lf 2089211) (lf 1008913531800387648)))) (node (node (node (node (lf 1106053) (lf 14228414548) (lf 1106053) (lf 1106053)) (node (lf 6936768500368374268044) (lf 8265060184905422045248) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449665551) (lf 738668410120208398) (lf 7449665551) (lf 7449665551)) (lf 8523849825)) (node (node (lf 11476787339) (lf 10469572636) (lf 11476787339) (lf 11476787339)) (node (lf 6936804533563976614036) (lf 891797947497889800) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1549291054346977352) (lf 7305703376888051138596) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 3309863)) (node (node (lf 14295408787) (lf 138549069316126) (lf 14295408787) (lf 14295408787)) (node (lf 9224227824150015983770) (lf 1130512369932877872) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510288977) (lf 8781532985775163473976) (lf 6510288977) (lf 6510288977)) (lf 3359067)) (node (node (lf 1581213) (lf 7822284274044454305838) (lf 1581213) (lf 1581213)) (node (lf 97926090784102505085681668) (lf 936823495189987336) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15906513073) (lf 783715955963707422))) (node (node (node (lf 1409359877) (lf 17046986878) (lf 1409359877) (lf 1409359877)) (node (lf 131403519221903) (lf 139650862661696) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728595) (lf 882783598196326414) (lf 1728595) (lf 1728595)) (lf 3326211)) (node (node (lf 774704907278172292) (lf 9298167905236374257692) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93696104703966975552176150) (lf 792710508485935116) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827019) (lf 8707800041680603316260) (lf 1827019) (lf 1827019)) (lf 3522869)) (node (node (lf 10671546515) (lf 9297969755648862617644) (lf 10671546515) (lf 10671546515)) (node (lf 12685058221) (lf 138001863344196) (lf 12685058221) (lf 12685058221)) (node (lf 7315693637) (lf 9002947964452679057476) (lf 7315693637) (lf 7315693637)) (lf 3244397)) (node (node (lf 88255274414894044026257412) (lf 116559910174766) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933166964805) (lf 6493929530858903093260) (lf 48933166964805) (lf 48933166964805)) (lf 139104664576213) (lf 11544059948))) (node (node (node (lf 11074183301) (lf 7527046286976412385308) (lf 11074183301) (lf 11074183301)) (node (lf 11879702701) (lf 117661435084876) (lf 11879702701) (lf 11879702701)) (node (lf 134704470319301) (lf 6493929535256949604372) (lf 134704470319301) (lf 134704470319301)) (lf 3375377)) (node (node (lf 95667109314694) (lf 7895990176750040891422) (lf 95667109314694) (lf 95667109314694)) (node (lf 12416639157) (lf 792711607997562894) (lf 12416639157) (lf 12416639157)) (node (lf 8389369933) (lf 7674737338654227218470) (lf 8389369933) (lf 8389369933)) (lf 3473729)) (node (node (lf 1515657) (lf 1008900880974020652) (lf 1515657) (lf 1515657)) (node (lf 8523341855) (lf 7305541231908302716936) (lf 8523341855) (lf 8523341855)) (node (lf 16040943787) (lf 1071986461069115480) (lf 16040943787) (lf 16040943787)) (lf 3187075)) (node (node (lf 1450151) (lf 112162266251316) (lf 1450151) (lf 1450151)) (node (lf 15772246155) (lf 7305703363693911605260) (lf 15772246155) (lf 15772246155)) (lf 140204310421687) (lf 1008905283517022260))) (node (node (node (lf 10134610055) (lf 7084369465202851627036) (lf 10134610055) (lf 10134610055)) (node (lf 16308953267) (lf 139652339056726) (lf 16308953267) (lf 16308953267)) (node (lf 103367511432038389123694614) (lf 6789194535126662774806) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3359007)) (node (node (lf 1225023082331226124) (lf 963857187447832606) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 1007659) (lf 1062934734277804054) (lf 1007659) (lf 1007659)) (node (lf 8523620447) (lf 891809489148756016) (lf 8523620447) (lf 8523620447)) (lf 3457357)) (node (node (lf 14832345229) (lf 123156845821996) (lf 14832345229) (lf 14832345229)) (node (lf 12953575609) (lf 7305703361494888349704) (lf 12953575609) (lf 12953575609)) (lf 1957999) (lf 878296495806578716)) (node (node (lf 15772016811) (lf 12214403126) (lf 15772016811) (lf 15772016811)) (node (lf 130305886871693) (lf 9076689873965052117004) (lf 130305886871693) (lf 130305886871693)) (lf 8389566573) (lf 13087801408)))) (node (node (node (node (lf 1597573) (lf 14362001475) (lf 1597573) (lf 1597573)) (node (lf 8707709974640019669132) (lf 8265096213702441074752) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322920488879407022094) (lf 747675609374965774) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 211114689265760)) (node (node (lf 1946263563) (lf 7896125283639350624284) (lf 1946263563) (lf 1946263563)) (node (lf 9002857884217955877012) (lf 137997836812296) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 761931) (lf 7231952429390097743908) (lf 761931) (lf 761931)) (lf 3440941)) (node (node (lf 12147925125) (lf 7084333445201925619756) (lf 12147925125) (lf 12147925125)) (node (lf 4362575901) (lf 1071953478740197424) (lf 4362575901) (lf 4362575901)) (node (lf 123709958095056) (lf 9002902921859335503928) (lf 123709958095056) (lf 123709958095056)) (lf 3318163)) (node (node (lf 123158188507292) (lf 9298023799943902789678) (lf 123158188507292) (lf 123158188507292)) (node (lf 117111747289221) (lf 1071931485487562760) (lf 117111747289221) (lf 117111747289221)) (lf 7986913395) (lf 10603749406))) (node (node (node (lf 2483134469) (lf 6346391615862070296604) (lf 2483134469) (lf 2483134469)) (node (lf 7010555477762724118670) (lf 14227767368) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14295916691) (lf 891790797451083790) (lf 14295916691) (lf 14295916691)) (lf 3482023)) (node (node (lf 7527046286980775231620) (lf 6420241643651337650206) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135801968320663) (lf 891797947766325260) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056403) (lf 1062939679261392932) (lf 2056403) (lf 2056403)) (lf 3178809)) (node (node (lf 12282224791) (lf 7896026213243641315372) (lf 12282224791) (lf 12282224791)) (node (lf 16980091053) (lf 936857582399258694) (lf 16980091053) (lf 16980091053)) (node (lf 6778560549) (lf 1107993268392230980) (lf 6778560549) (lf 6778560549)) (lf 3244399)) (node (node (lf 99517413499013) (lf 123156980039726) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964745) (lf 675616915825278988) (lf 48933166964745) (lf 48933166964745)) (lf 138554908754132) (lf 1144008871808360492))) (node (node (node (lf 1006706695) (lf 9371720694350722990108) (lf 1006706695) (lf 1006706695)) (node (lf 1450159) (lf 9371954907919625748556) (lf 1450159) (lf 1450159)) (node (lf 1098999269653364932) (lf 7305703368091958116372) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3522833)) (node (node (lf 1006739465) (lf 7896026205547059920926) (lf 1006739465) (lf 1006739465)) (node (lf 12953526453) (lf 891790799799894030) (lf 12953526453) (lf 12953526453)) (node (lf 15101305037) (lf 1071947978161979430) (lf 15101305037) (lf 15101305037)) (lf 3195205)) (node (node (lf 1286299) (lf 7822338316140471222316) (lf 1286299) (lf 1286299)) (node (lf 17114341567) (lf 6493893499862860808200) (lf 17114341567) (lf 17114341567)) (lf 68726792233005) (lf 3416479)) (node (node (lf 1515685) (lf 117659824472116) (lf 1515685) (lf 1515685)) (node (lf 59928820162629) (lf 9002803818478277361676) (lf 59928820162629) (lf 59928820162629)) (lf 139654554599606) (lf 107214598111286))) (node (node (node (lf 13355901063) (lf 100066027552796) (lf 13355901063) (lf 13355901063)) (node (lf 31339638579221) (lf 139654889193596) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116066455) (lf 9002803823975835500566) (lf 135804116066455) (lf 135804116066455)) (lf 3490079)) (node (node (lf 14161191059) (lf 7896125284738862252062) (lf 14161191059) (lf 14161191059)) (node (lf 1548459) (lf 1130517866685792292) (lf 1548459) (lf 1548459)) (node (lf 6376054815) (lf 936845485422542896) (lf 6376054815) (lf 6376054815)) (lf 3440975)) (node (node (lf 10551960965571011592206) (lf 139649520484396) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 565315) (lf 9002803816279254106120) (lf 565315) (lf 565315)) (lf 17114718443) (lf 819744752848519196)) (node (node (lf 59926403964965) (lf 117659958689846) (lf 59926403964965) (lf 59926403964965)) (node (lf 121510062301325) (lf 1107962482066653196) (lf 121510062301325) (lf 121510062301325)) (lf 1139548161054703804) (lf 117660831105096)))) (node (node (node (node (lf 1597575) (lf 15033983072) (lf 1597575) (lf 1597575)) (node (lf 61026184060967) (lf 8265105220901695832128) (lf 61026184060967) (lf 61026184060967)) (node (lf 6510223433) (lf 7674638246268285353998) (lf 6510223433) (lf 6510223433)) (lf 3187075)) (node (node (lf 5167751181) (lf 9371864809538799108124) (lf 5167751181) (lf 5167751181)) (node (lf 65425170178103) (lf 1130538755527983112) (lf 65425170178103) (lf 65425170178103)) (node (lf 680011) (lf 9002839860469435924516) (lf 680011) (lf 680011)) (lf 3408175)) (node (node (lf 117110136348821) (lf 95669054717996) (lf 117110136348821) (lf 117110136348821)) (node (lf 8389107765) (lf 891813891691561016) (lf 8389107765) (lf 8389107765)) (node (lf 827459) (lf 1071957873766629432) (lf 827459) (lf 827459)) (lf 3490145)) (node (node (lf 417827) (lf 1144009971320029230) (lf 417827) (lf 417827)) (node (lf 954875284410613892) (lf 7305550241306580729868) (lf 954875284410613892) (lf 954875284410613892)) (lf 16443662515) (lf 810742501865848876))) (node (node (node (lf 4630814725) (lf 711654507863588892) (lf 4630814725) (lf 4630814725)) (node (lf 8781505959783715618958) (lf 1135030259721961544) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48933972369477) (lf 8781587005880947834894) (lf 48933972369477) (lf 48933972369477)) (lf 3178761)) (node (node (lf 3154370575) (lf 7527046288075924013086) (lf 3154370575) (lf 3154370575)) (node (lf 9076626847213796245654) (lf 1071941932861472780) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810525) (lf 7305703377987562766374) (lf 1810525) (lf 1810525)) (lf 3359035)) (node (node (lf 14429905047) (lf 7527136367765052981292) (lf 14429905047) (lf 14429905047)) (node (lf 4362592303) (lf 1130538759688732742) (lf 4362592303) (lf 4362592303)) (node (lf 7986798663) (lf 1062958370959065158) (lf 7986798663) (lf 7986798663)) (lf 3277173)) (node (node (lf 10847144912192639614982) (lf 139649654702126) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933703852041) (lf 7674584201973245181964) (lf 48933703852041) (lf 48933703852041)) (lf 138554908508340) (lf 1008901984982138926))) (node (node (node (lf 2617368583) (lf 7822203199355556839452) (lf 2617368583) (lf 2617368583)) (node (lf 12953460909) (lf 123159530176596) (lf 12953460909) (lf 12953460909)) (node (lf 48934106587159) (lf 882786896731209748) (lf 48934106587159) (lf 48934106587159)) (lf 3162391)) (node (node (lf 5435940873) (lf 864777994706092062) (lf 5435940873) (lf 5435940873)) (node (lf 516157) (lf 1071941932995690510) (lf 516157) (lf 516157)) (node (lf 16980353237) (lf 828759094365454384) (lf 16980353237) (lf 16980353237)) (lf 3342661)) (node (node (lf 1286173) (lf 9298077842039919706156) (lf 1286173) (lf 1286173)) (node (lf 12819226783) (lf 7674485120582419595272) (lf 12819226783) (lf 12819226783)) (lf 16980484331) (lf 3359103)) (node (node (lf 1515657) (lf 138550545711156) (lf 1515657) (lf 1515657)) (node (lf 100344237589254090412032012) (lf 9002839847275296391180) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1024123) (lf 13087719478))) (node (node (node (lf 4899020805) (lf 7896071240443822080028) (lf 4899020805) (lf 4899020805)) (node (lf 64325255864357) (lf 698140414741495816) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108003719927611542) (lf 891795195497594902) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3227941)) (node (node (lf 46731190509587) (lf 8265096195010743402526) (lf 46731190509587) (lf 46731190509587)) (node (lf 1564843) (lf 1130511269750145062) (lf 1564843) (lf 1564843)) (node (lf 15101321431) (lf 1071953475720118320) (lf 15101321431) (lf 15101321431)) (lf 3375445)) (node (node (lf 14966579343) (lf 98967723868206) (lf 14966579343) (lf 14966579343)) (node (lf 1614019) (lf 7674728314962298044424) (lf 1614019) (lf 1614019)) (lf 1958125) (lf 918841536836894748)) (node (node (lf 59926403915789) (lf 138550679928886) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886822541) (lf 9002677718788222386190) (lf 130305886822541) (lf 130305886822541)) (lf 2089087) (lf 1597512))))))
set_option maxRecDepth 524288 in
private def p24189 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17402b80091b320594331863d0d621bcc15784170b8215bc30389131b4516a626c83330a4717942fd4491801600042488d61071d123e3a886d6850701f402c805b00ba002c00083910dae188c3868283091d0026143833d0692002414fc6230ece186a141c2830b8e170c4e84009888a110c1e483d5093e126c24b83c106760b9c17282df01c6039403e809500b2016c02e805700160014000864b0dae028c1c885190a5e14dc10189e30d2e1a6431e86350c6e1ac437986ad0cd20abc20b80090b8216b2143c52307920f5424f849b092e0f0416f80e301ca01f404a805d00ae0a1c6cc829f0d5e186417482df0b521d040b246af80160004297855d07221aae39787470db10a7e02b82df00ba3664174807d00160004357863d0cc61aac0b28445071e002436c85a90c4a14bc397855c850f36ac14f83d5093e126c1a3833d06920cec17282df01ca01f4005800500021cfc30c86bb0a5e0e4436b86d90db6188c31286290d72193432e82cd014607fc2f782869b2f1c64246c7610e090a1e02c805d00ae001c0008d9d091a041c23782871b2e1c126cec5e7088a121414386ab0c7a1bcc20b856f0e17367430546198792126c1a2833d06920b9416f807d0e1618626d6c6b10de61c14482856f082d36ae29183d509360f041c38347067a0d24072807d012a016402d805d00ae36b439f4d9d8a0a14246ce4da99b061c6a3b4c4170ecb18dc37c46958eae1a523a2c63d0de6105a291c55307920f5424f849b092e0ba416f80e500fa148c3a085a902ca1aea2d4c2eb05be016402e800b000e0004222838f091a1b6c314865d021216a414f828108de17cc38287610ea516a617582e505be016402d805d0d5e18f43a985f30a6616a23a0c2eb05be016402e86630cd618f431c87050d5e1d6c14f87408d770f5424f849b092e0d1c19e834906760bac17382df01c6039403e805900ba015c005800500021aec14f873f0bce1d1420b856f0c1614142848d9d090a11bc1c787050dae1b6431e86230c4a1a4c3a986b90c9a17cc16680a304fe080a3a2c2eb05be01f402c805d0de61bdc31e86350ea61c243a0c5f308de110c246473f9412062447946bb87920f5424f849b092e0bac17382e505be038c072807d00b2016c02e800b000a0004357863d0d261d4c2f984430a660e3c24686d90c4a193405182031b4e16a62d489d10b8e0a0e157828308dd1abe1a2834905ca016402d805d00ae1ac437982af082e002c00085390aea1cd439b861f0c4a1b543a28391071e147424285c88a47039424d83d507921c2c1a2833d06920b9416f807d0a46186630c863b80ba015c00580010eca1d9c3b4861f0c46189439a86d70d760e441c782cd0a3214dc22282870aea1abc31d84168e170cf41a4807d00160004221838f0dae188c3b386188d6b18d438445238aa60f5419e834900fa002c00086190ece148c31184450dae0e3a2d6c56f0c0e36a2291c3d506920b94071807d00b2016c00580010eca1d9c30f86230e82192c36b89e307220e3c31e85190a3a121435885c9055d0026172807d00b2016c00580010012110c299838f091a1b6c314873f0b5a148c2e18dab055e0a0e38587210d6900261c382e505be01f402c805b00ba015c0058009000e00041418347067a0d2417482df02ca18b46d6cdaf094614242038dac9b5f179c19d82e50c12182c2e0856f055e105c359874d0ded36b6420818f11c13676472818f1085278e35586930cc60f5424b82e905ce0b9416f80050002059414280a31b4e080a424c1891b3918b64f188ed031e2122141c445071e1b6c36e86290c5a19743418109020e0a0c6cc8537035536ae03e805900ba110c299848d13a2170c2374905893e126c1a38345067a0cec17285e70c0e182c2e085050a1211bc15788e5120a233c161832d04aa0dd26d4c347068a0cf41a482e905ca0b7c03e805900b6017402b800b000e000415788f31b5211141c7848d0db6170c31489d10cba14dc14181089b53244c4f14da7801600240008537072206b46d2c6dd0e2e1a0a6d1c9c11462368650a818911f928c62718406938328c44e089791b3f09541948d90891b002c000838f091a358636b87510e19278e0c489aa8ccf1ab43a6866693a3002c0048001072214946b086d49357060c443491382ca366433386350d5a0a144f189ab12c2285448989d093c7278c6ceca310ada25224f1c9e30ada25da4f1c9c112f2278c489c25503ce35fa303c5e70c0d2326489856d1191366e0ac815d0199366604d8d5d01de124c24b86570c76104a6cbc7610d5536560f382389b2706940d3830e8c7718ec37e4d9183ce08526c7c3cd0979363617b82389b17179419b856d0bf935ce19e8d729b1302ec6c3c6370ca603ba6c2c6cb1b071d5c3324d818da203bc32ac6390ca935fe0d8832f041d35f61c18385097935ee19184d31ab935e6218846c9aef079c197830e9aeb054c26981649ae709941564d718cf635be3a7868681a3034400c80d28d4b18ec35247258c3e1c9429246a18e761a8234ec7610d3935b6219845a9ad71d5c3aa4d6980ce03326b3c6c91acb1d8433746778e4219da3afc7610ebd358e19782109ac31d3c3924d5f8c7219aa6aec1530136059c6adc0ef1ab319943ab86509aaf026c04e895c9aab0554278834102f1354e2a8830b0979) (q (ReplayFast.packedGroup 6 0x62412a833b020a0d1c45e40c7983605f46384009868e0cf403e818d0012062c46f4009818e06340048347067a039404a805d00ae043c47381971176080c0ab833511c6138408a8170821f06340048387068a0cf417582e905be039402e8057021e264c27682030306104c4c7885b0de61bd404e84c70c7a18cc4c686630e2213741ea410f818e06340048347067a0d2419d80e301ca016402d805d00ae01ec02a810f013a046424d85c30fce1864600861b983a04e41d546198a12179c0be8c6b046a182a2e1c50905d20b7c27684c708261bcc6d7863d0586198c0b280fb02a216b60be8139050e307224dc38705d60ba416f86ad142a13b410184c70826287437986f509ba18f431986630e220f560b284a101f610bc22c411987aa0462235c7610e310f5628485e702b2182c117822d0302304c09c82868233093c4a4410f831a0d1c19e83490e5e14242f3833b0af6182a063c18d00120d1c1a2833d0692038c072807d012a026c04f805700ba043c063872e821f0e1c17582e911ce238441e84ed040613940ab841311c61bd408a863302e211643888339085e23ac26284a0818f031c0c1885a818f046402c805d00ae015400580070002060c440877b0ef2080c43e838f0db618a432e8107018e30040a28bf8818f05f4063810f189d046628481590676016402d805d00ae015400580070002060c440877b0ef2080c43e838f0db618a432e81070232060409c814507562fea08cc17d018e08ac626810f821e0464014418d832a06321e4c1e70479063602b805d00fa0394004818c84070bac17484ed0982104c37986f50c7a18cc38c87110a2210fc250418d853e0d1c1a2818d013a062410188d1116e096c1e44203868e0cec12a820307930e1c1a3833b05d60ba416f84ed098e104c37986f50c7a18cc33187190e22059428884a101f6111421782dd06ea0ca445f88c105cf137422c42af85ba0dd20c6c347068a0cec0c4818d04aa063c0828836853f026c0c48347031e20fa143c3810755041616e81048503068c0e4418d831e062441c4009868a0cf41a4833b05be038c072807d00ba015c14080091b32063414385010bce0d1419e833b0c1606542bd898a850f0cf450283470676080e16e820306520a0e12d837484070624462418d9412267c4aa82dd04aa0416194837480130a041ea8347068a0cf41a4833b00120a1c2f385ad0a02182c2bd898d031a2332004c29f05020f5424d8497068e0cf41a4833b05d60b7c072807d00ba015c005800500021aec2f380090146193431286d9072214bc29985f30ea618f437984170ade0aba004c09500fa0d2419e8347070e0f0435d85e7053e002424d833b01c6039402c805b00ba015c101850109ae182c6d784070ade154c20b86ab0209080e04a807d06920cf41a3838707820a0435d85e7053e002424d833b01c6039402c805b00ba015c141860b1b5e15bc20b86f30c7a04142a9870c820b1d4c349849705d60b9c16f8105040609fc2f9429f85020f5416f80e301ca01f404a805d00ae0a7c6cc83c1070e0d1419e834906760f242f3846b0b861404305861b09b218642fd832d066e24fa30dc57b1351186628084d90c75170e52a8a0f134a256c196825503ce15a410a45ad941e062447c446b86760d2419e838707820f242f3861d0a02135c30584070b02100a1e4c61b079229d44b9856d14610f2626b8407148e15b44aa429f80fa0f541e4809501ca038c1e082810c960e1c19e834900b2016c02e80570c3216b431e8693053e170a082c6ff0d260f5424f849705ce0b7c0058007000a00046d3820301461934312865b0db204141c8838f0a66112a157c60b0a020a0e28488e7031e2112140c00907920f5424d8497068a0d2417582e905ca0b7c07180e500fa016402d805d00ae002c00380010a221c6438d863d0c661ac437986650eaa105c141846b1b32059435785f30a66111c1c886d50db6187c31487350cba15d4084853905020aba235c49b00ae039402e84970012144438c863d0de6105c2b78059093e1c142358347067a0cec31685e70e1518b61a3833d069201f439f42838936015c072805d092e002428887190c7a1bcc20b87050d620f5407180950ade0b7c02e80570c5a36641e08347067a0d2402c805b00ba24146d08387068a0cf41a48283068e0cf41a48849119118b602c805b00ba0d1c19e8349120a18b2397c9ab11d91c3620384e511191aee5048893030a23ca356c90d031228aa30ec61d146228fa355c7610de51a5e36d866b8e721972325c00b000214bc1c886ab0ab118ee2c085168c73166c2db461d8ace15ac4b846198c32186e52b81951429186630d8a750c3228c230dc4d70856100a30cc56714e9171e26b8402850f295c47e8187113d002614383c907aa126c1a2833d06920b9416f80e500fa124400484430c7618722e1c2e705be002c00280010c961b5c05183910a6e080a2d6c49b1b590a0e51889c080130b9424d849f07aa0f2414382830a6614bc03e8491088a125c1a3833d06920cec17582e905be039402c805b00ba015c00485f30ea61d6c31e86390d621bcc33582af082e05942e0856f0c0e23cc0c48887032228aa004c2e50936127c1ea83c9050e0a0c299807d0922111424b83c1070e0d1c1a2833d06920cec17482df01c6039404a805900b6) (ReplayFast.packedGroup 6 0x1a3c1d288cd08ba118c2218c8a8e971b1c3a549058112033a476c19b00b61a162a086848887176415b8c6885170ddc0198393088611144768cb30516314a47ec14d18a523ce6c1867091db00cc1c98443087a1b6465948eb8336150c0df47278a86066c1bc86410c8e19143a886c70e2e161c39386e90d1e32c446685450b2a149246fc21d037923361bc819b0a8606fc1d2829b08ba1762464c21b01a923062c38cb08a7f0de429f8461074922f602881508e13066c38448918e2e1a3a445c4af08012226293857c8eb300bc3ac4879843e06f2221c3770a66110c1c94759828a314a240cc9101ba1202321c1730c860204060875909031a9c606447f88fe12b4240484980f20f5241fc43308f920f60a58c528ef70dfc1ce476980b204ac00180808eb705ac3574759806200b45df412986f20e9409487350dc91d5629f846707491d4e04082c18e2e191215fc2bf05fa0b023a6c19b0ccb06f433280808e87166c2ec474187020e9a39fc19b01ea0a840df812b0d1a1cd639c8660853301cc1d4429585320bd414a472f822a138422d45c98a4a172439387510e851c3618c8313062a24ba254c4a909460d74304460b85f60bcc305470b8eb21a6639d86988e131a1c06181bc8e0b079411446f9811202ba379c59b0b7106ae1ac82b8806f066401b81ff03551b7604480ca8db7022405946d98b3616ea36ac0cf03d2022410b46b38e9a1aca35ec211043207a405846bb8bae175415b847a8d5f022405846ad82ba055c05846a9886a1692353c08901991a5e0d281e900511a1615181be8cfb0074296466f84ce0c3a332cd6f0c7d197617c84bc8cb71d1c35446598e9e1a9a326c6e10e9e18fa314c01b0c5106be0cc8da5035d192e1bb83908c9312ac25d84028c7b06640d5463b8bd2167425e46378b6a17e231ac3c309860f7a319c1390a0e060205cc50906c6182a05ac0b5002202e2318c42701dd174e2f385050ba61822316c155069603140bd46238b5e14b22fdc5e706ae1404304832d09b217ec2a3845087cb140431043e187c2125c1f246218bce0d5c305446d88da1ad4339447789c617ea228c5e50bf2113e2cd852c87e300343118620875705bc1fb80b8801701dc1c084770755001600280590016017402d8c6d01c6073c639423186ba181a0a1c6010ae9028e19c819680af113c22884bc800b028c02a805700ba016c0058005182605f406940a38016016c02e800501c6095c65f40058016038c02e805707e2001402a817d0146033401081c1028501f6047823101950016002807d027e27ba314c02101991896137830e8c3f1374202461d84061ae230dc333066e06e2306cd571136170e04f88548b5b179c306422b8e721af2002c29b01c6016402d805d00ae0154002800b180631cc1158c6c800b0a6c07180e500b6017402b80550016001461a8ced199e08ae1158280800b038c02d805d001600142c88cbe8a370dfc0d080530051126e21984bc800b0a6c02a81a30392002c071805d00ae00141f8c1cf1839001611582350462017400580e30292336c0a28c57000a33941bf8b0f02fa068c14d807d012a01540668007002200840a183f107360e741f9843308b607346788551191e084c296827d03fe16cc49243f18a2a0fc421644918ea21962235cae115be12f21c7c0530735041638b86dc800b001414d805900b6017402a810500160a0463641058016028c08242038ea219f2082c05b00ba015c02a82811825028e0be80d0812718c4342400982ba024a002c005014600240c5842c8147038c072805b00ba015c051800b186a08ac66740a380ba015424d400984ae001414d80e300fa016402e805700aa170c216846b0a16064428a8513028a002c60e8b0f18ae33bc00480cd000e12f4222809d004222242198142801701541ea400781220332002c00501c6016402e805700aa095c2d6846a800b038c002809b00fa095c1e9805900ba0154235814507aa002c003800118ae080c677400581ca025400284d7070e017402b80550856100c1c183cd019a0ea461a400998ae33bc2228490800b0f4c00480e301ca01f404a800b000a00040cb815702be139405186490c9a187c31287350db20e4428c851b0a6e041419a8171028a094c02c805d00aa11aa082c19709ca086c02c805d00ae095c082893d129e22f46aa84ed0cea15d43b4410582ae016402d810502e2051463581cd18cd041619c861a8013062403e80e3001209641c78353020a065416e8619065a186e4a7860f12a5186612c82e88b87366c566438f84b20d4c082838e89370f54676438f80aa017402c825906920bdc17d838f08d731cc1eac38107510e3e02a829b06a625542bd823d0c160334282802102850d2612c82dd05d30d4c1ba42af88d619ba14fc41302331d9433a400983120024072807d0136046412c8353032a063c44682dd0c1e0dd41968890840711140838697071d04661a9805900ba015c0ca818f112620fc446815502ea13c433986750c6a18dc38486f90bce104c20b849f0ade182c30385050b8211bc445410f8a0a031e2f3860a8013038c03e805900b6017402b80550012043c1a38345067a0d2419d88df0406262c08c80c706fe0a7c1d48c72853f05f430d42038136060c43c410f853e0d1c1a2833b0312043c45b818d8652096c157410f853e))) (q (ReplayFast.packedGroup 6 0x59a0b4c15302d105860a9816082c7054c0b1439586ee0e52369c2c51ae505e60aa817882ef05540bb43a586f20e920dec19b0379180e2f086028cf31b4c33c466d8da619b232bc6d30cad1b9e390871e8dcb1c8437d46c78e421bc2317c6c70c5d191e36386468c571c5c31546e18e2e1b9a36bc73b0ddd194e39d86528d7f1d5c35f46278eae189a362c7570dd916663b085988d831d8436046b18ec21ac22ccc73d0b311496394852489431c5425046c38e261282360c70f09411afe38884a085e31b1417846a98d860bc2313c6c105e10036313800c8c5718ac006462f8c5e0032348c06511d50a661c082988d0f17a435440378a6200da305c5010c1518ce0ac863288ef179423b468589f618b230dc1a10c3501f6038807c81f3056c07c45a58bd216920f9c1a503e518162f386048c13179c30443d187060f420b8c15702e106e60d081b8873f0dfc1cf45518bd615422fcc5e50bf117de2f285f68beb17942fa4271834e09c20c0c159030117f62f285fc87370dfc1cd439986fe0e622e9c35d0ba502e62f380b88ccb01e4140438f86fe0e3a330c4e31b1508661fa839a8427084c17b82188cbf01b41ea46598d8e1a42322c3cd0809190e38d85418eae1c0223ac173032d0ea66c2836c87270de41d440f781ee12f215bc377072506fe0cd81be839301d40d182b703910ea623183a4825b066c43c405980b20e0409683a916c911c623a8470825b04b40ed8c9100b2191403980dd18190186030873e825b01641c0812d075301b41d443a78e5e065a096cc9b16ca0164322807718d2190c64582a100e6303402d819b070207842c38cb10a7a06fc34687390cc20e9c22e80c10259148602d85410a4119161ea80588c87212402c439d8ea21cb202ccca700b2190c6538c9b00b232b41db8b6503a60e746454643995a0edc0ef8b648abb1d1c39b451d83fa14bc1ee855c873b0e742a1806508c61cfc41e417f8ec21afc178405980b205fc28e8073181a01b45b280dd03b6324228ec07700da01e46458b65193601540398c0d18d2007c28e80dd1292324228ec2a1033606fc343868d0e9e1ce431f86610ed211741d3417f80b205fc0a7851c8213111401e81088a3b147402c45cb8336237a2cbc59b0ba914760bf81490a3a322c0bf805518d22d94653854306f232b423183a50dc21d3c31f893c8a3b01c46068b65194e03746488587081e32c20bfcca702fe01ac6458543193601a463482a106f2015428e451988c614620bfcb65194e01540bf807500de322c60681450a86314c017874d043a08944608c908a330de428c453f86660a3a0bfcca718d22d9464d837900aa32b4231817f191614662a1851907f905fe038817e87fb0a84475405987aa01645b2814f194e0e7464d806307f9148632185970b961d2c348451d995a118c1d286e50e72198409580f51079146624083a4888712d4257847887fb0de40e98c8b0336150c15083fd037d0e760a38c6887231964343417d8e9e197a02cc3d500b1034e1bf88fc80b3329c1ce80590a4214640e781db1916326c1c8805d01021d34322863f04361c5c3a7868f0e1206fc60682a102fa034a1cecca700b232441ce8c9b08860744645444381c62efc06e8c0d0112017428c86d712790e7602c8ca71922037460680e3177e32b428e8519088632d4332839d1915110e02e853f08c21b9c37087170e9e1d2431f85cb01020a94482439d995a017457b8af5073a328c019853308860202321c19b0d0905f60be8c688abb15142ae43fd8d221b1c37483a508c632b20bfcc0d01ba073c6484059925e017402c8cb502fe322c3218c690eb20ff236bc19b0c8a1c5c347892487fb016402e83fd0101190e1bc82a90eaa23ac240c8910dcd0ff665a86470d8e1ba44668cac82ff016465a81cf0346017457b8af5192203740718c0d177e022432186e10e9e18fc36b802b006600bc6518c5306fe1d6c01483fd07da03dc25e817f09011b5e02e80808c870de43aa8c6902fa1a9a02cc7270b1a01621c8c0030eb2190c656428b80b6020202cc7271922038c5df89550722329c65680591916244c02d898b19460a2c36b87510c8202024c5c38111fb01341ff839a80b30e446538cad0e4e25540718bbf01ba303457b8af5073a016465143918e4e25541c888fc92ab038c5df8033005e328c62983ff0eb523f664588fd19590e4602e80e3177e03746068af715ea32b404086410ea21b5c1c8839d1945254e1fe83ed0979252629e88c088e311c425e47278e4e24be1ea8ca6922701ec0f047279226322c02d8caf195a23f4648872700b624bc64d893d829a02040178c52925f016c49e48fd81ba038c6068bbf0cca23f464d466581c62efc06e8c0d125e1992321c64318d124f6040892f8006190c482c75918d1190e2a1805b0542118c09581290cc21ce432148fd8cca00bc47e46658a86016c0cd890504361992492c1bd0436033a02cc3910dae1d44320808100b2002c634439180660ddc0718bbf07220e4c1e9844518a61d6e02480dd0eb63032489c1cf192203740718c0d12262efa21bc16b009202c21cec08903460dfc026839b073a00a41fe83ed086e2492489c1cf0346164c11a89130391249625e817f0199244e04481c1019d233602e853e8a3f167c18744439966166c28f85190c8e191436387170dd2) (q (ReplayFast.packedGroup 6 0x11ae01c804508d62afc0718a9c88d712ac25d815d02b6146c203803905f20c2c10a804f008a05740ad851b005606d4657846b01c62a2a235c1fd02ae0f74297851d1232213c4938731043e04141ca8103039a2b8a06ac0dd154100e617c830b042a12ec0ad83010956057401c846b034206a428d877f0052101c1c080d50ede07f46598abf156a2adc5548239043e076453c83b10f751dbe25584bb080e0c2c0ab8301157a2d1466d82391606087c3de80a10ee5035617c830b042a11ac0ae815b034200a425584bb0a36101c0ab8d530ede1e3417c830b042a12ac25d815d02b611ac28d8407034200a43bf81a900720c04659823901a911ae01c82f9061608540ad830102ba1e2c3e488c908d608e40d187b300511e3604e8abc88d723240ae81590f3a03545a2822101962b7206ac79d02ba056406a815b02ba11ac0d1802906fe1e32464c8c919622af23e4c78b00720be418582150976056c18084ab02ba101c1bf8029034608e43d5846b0f3a23243e48abc919307e40fe8af888d711ac110821d160911ae25d84b3095612e4564821f08d51eae0ae815901a91e2e01c82f90616085425d815b060212ac0ae8159162a2ab458b8af30f5607fc203837f0052068c11c8afd0f3a089406a8acc80730be418582150976056c255815d02b200e458a8aad0efe2bcc0ff87ab080e0dfc01481a30f162bf41ea8037161a19ec2a180651ade06f410d80d5018a2b323d5caf303fe354c1ee839b16151dfe5568b1505f20c2c10a84bb02b6055c255815d0342146c014840716160f743d5809b0efd1f265548aa1154e08740fd879c807300e417c830b042a32d40ad815d119207ec0fe8aa7034200a40fe815d02b607ec553851b095612ec2038aa906160c046cd823715421f2410e85570f791f26554830b05f20c0425582371542087429187c891930be41858215196a00e446484ab0976101c6cd8cbe9aa7056c0ae87a90f5600a2667cccf07b60f5c55a4ccf95720f745954cbf8616056c180815d02b208dc3ce878d00521e2c65f87a88f1b05643d5878d197f031456983dd1541232625d84ab197d00e625d815b0956057401c802911922cc465fc39b0b0a1012464c2f9061608540d08af9157a07e40ab876d097612ac1c384070b9702743d4403985f20c2c10a8cb516062af40ae815906fe0e045988b3d0072150c03288c915f207e429b863d0b9619ea464c1d9199d172e6b785cb037a232456e4cb58976056c255815d034600a41bf8407196a2af465f8af919b7072c667c0e3153132fe0ab81f9197d32d625584bb06fe101c65984ab09760dfc20381fb0f5632d455a83d70b0a2ae265ac15703f632d2659c157196607f465fc7ab196b02743b74cb3839a2a9a3cec15b02ba1e743cd8028996307ec5534caf808a29e4656c15d02b203740668aa08c6f137c1998636994f02840b34ca38ac214b2650c385070211ea460c41b098602840b388c118d11b3635986cc993717ac648c54d0979322e0d281a3046d31b627785e102a6131c35f4c6989860f8a633c55f0a59314e2d8852c8e47131c62746578cae1c8a104c4b5095e11f2102c20905c60812626c2571899313e190809b02cd31360e0823a98270ce42fc49c189ce270211fc315048a304a11dc23f05fe08ea609c1e5040d303621886c09803070415f4bfb8af62efa5fcc11508b12efe1b080c696cb15cc1144b0f8dae19d257bc5ab050903e621d80f895eb0cb42914ae1894a11f2523c5050c4128fe04a8200919b08a44668414942b08a433b86a29413070411c49e38d3a08a24e8c557099e17ca4e0c3390a450f8e1e183e29357071c0d549a98ac614b249ec3371279267e0d8828e92ab12bc20249498d6619ca49ec4d911f924be2bd8361047201c411e49258cda1c0a489c11305252416219847a91fb15a4291411982321052475c43308ad237e17f8210919b1a9437e48c18dae19a2448c3d1097921e60e08236907b1d942094631813e02fc123817b0c621da632986748c9b016c1db8543010219341d2423580e208d23b0c68305821d6e00280808d5308a435086a88eb30d8c28486088eaf140430441bf88ba0a6c0df4755805e0ef43354751861e1d3e2cf82708e0f1c1c234474d809a0e7a3a5c053073d1d2629385ba8e8f014c3bd470f80a21c3a10cc04d04311cfe36b86c2825b14f4096473d82d61be229ac27f0a691cee03b83d48e7314dc32545358a6a06b239bc3cb0aa11cd613382bc8e5b00f413e81ac8d0304cc07c466b888a0ada166c61d059904ae17f8214801b03d4006812a8a9719ac3404235846a0a021c9c0630725022e2a5808a8e530d441ba454f8d321aa222ac26f0d0d07be0f7852c825311541cf40bd8a9e022e04581f280bf150c1bc805f033603d401e83f1017a04a2393c35d061d1c8626c85f48e3f135422c471786ea0bd415c41bf837e12041d24715808e0e6a389c4ad0a2d1c462a180608e1f11543bd47098a120602380c5010a2d1bee1e68008801b1cd400646598cb206f2378c6f119520eb465246f187720ecc650412980c604a2377c3211ab9146603285188ddb17ac6a9421986fe0862290c2a30a41113e1bf844e87fb01941fe46378bca18da2fdc5fb07c918d620d863482cb054c0b2417582aa05d20bdc15502f517ce2ef85f2835b06640d6416782a6) (ReplayFast.packedGroup 6 0x2a640368b3d06f201ac581819b00be2cc402a820b16821dcc55e8087029e052c5a18b2315d6118c150800c80d70664205807900d60e4e59e876f15310666205819900e20e4c56e419983322a6402f8b310816082c5a08b0307262b74039806f0ee62cf45778abd005a01145a1439383322a6415bc05f1662082c5a0877301ae2af20ccc1590816015425984b900ce01ac036806915ba2c0c59e8aef168611ec2a18463072623bc37480bf0cb1017e205819900d62a6402f8b1500e21d6a0ccc05f0816066454c80330dc62c545818a99167a0adc5a146e380be2c540cc8a99081601cc3ad42b7808a2bbc037875a83332c0c02f8b150332102c18584b3060212e4033806d00d22b7411b8b3d15de2d0c23d821d08c6266202fc19908160adc54c806700d601b40348add16062cf45778b430a86118c1c986e300be19ae0a58aea856f07540cc840b15f214dc0198055001e056c0ab8b43010219042478203056e19ac0d6843d15d609cc090419983322a641de8b428333102c036819916791dfe6b8863c8ee701341fa86ac8eab012c108440b8eaa102a3b7c3b71685102e2058a99162a366c3adc0dd15b91d5610585911681102e18582f902ae05740ec81dd0072084402080ae8417082c56e875508162cf23aac65f1532082c3b7422f82b605740d180790051082e3aa820b162a05643ad822f01a11d6e59e840916891d563aa8abd0832082c58a875b02ba056403982530195082e1058755157a106418582f9048608443adc4bb02ae12ac0ae80b5015e0134200420b8eaa2af420c84bb02b612ac0ae804b0eb61d5455e877315ba082c0708b148417012c0ab815d04151dce3aa8abd0096055c0ae8773162a082e10580ae8ee7019c0748a988edf037c56e475b8a36100435647558eaa039454c475581b61c4456e472589fa05ea388c0671b351b862598301018d14ee588840916191466365836c8923124428c80d701b62a4a28cca7901be2ae2248ca7b1542039456c43f182ae05640cb43a585b20dd2083c7550a76041c06c80dd14f1041e29d8039020e29e4550807300e201bc55b8aa9154a0e945598abb076e14621d2c3a5008a2aea1d2c02f029a2a8a083c53b0eaa038c53d853b0eaa038c54a875501c614ec01c8073151e01c4540854303360de40378a7f00aa003c25984b908c611ec388814d14fa03d401a87250d121a3c24883f10dc2025c1d28107075e10f43bd8a8a8e4b05640de821b01a11c463aa80e30a7629fc2318a810a86039c549803900aa0c2c17c815706020c1c54382b905420ff4439868f01360274370893713e20e9410a83af07e62a2a29dc755007201a4035806d00ce1d6c29d872508c6053c0a5876f01b22b44564871115851dbe5598aa90e222a8a392c725156d1d6e55280d9158914ee29d8aba8eab00e418584b3060212e45568755159a035c542806900d601b45768237161a2c4c23d8463029e1d6a3b0c0c3119d1d6e57e8aed06020c1c0ac8b0905720a8446b80bf13091d56033807300e201bc5428b0d15fa2bb40168b13008b118c32640398072162c022472581b22b52022c755008a366c39280e115411c9639287548c930c2c18086488eab2ae402280d91b362b62398c2db03c11c9607380448ddb04fc0a8464984721eaa323c64707620ef459c4647964e0edc596453b81b22b6a235c05d074903561f9839a808b2ab425d815b0956057402280d500520dfc58586471622100c1ec8b13162212cc25585170a1e201206acb130072162c58884b30956145c287881a808b00e42c5846b007203545898b0b008a010c57282f90616083c5568157095612e422284590b162c4432483d90a76026c44a46478b1600e206ac03901aa2ab2235cb11150a039455641058afe2c5a06ac047150a162c0728b10807300e406a8b15155a04145858047150a2c4c23583b70dd911ae0238a8500a62bcc0158761006d041606a8aad162a00e4015852f020a07fc5798045009e2a145728b13077a1d5436f86470eb5041625584bb070e101c06a8aad162a0f7401c82f906160854082804f15ca0e1c25584b908d62c4a325c3bd1625041625584bb070e101c06a8aad162a0f7401c802b05f20c2c10a853b150a2bcc1ee852f006e1a0c082864b07621bb61ea8b0c8a772bcc0218ae50a7609f40a78b088a770be4183876e83330ebc5a140d581aa2af406c8d9b15b9035601c82f90616085406a81990e4a12e425580470086116425d8407008a14ec0fe86ed07ba255c3b98ae90e620f54573477382ae213c17c830702061dbe493814f051d1bb602385850dd91cc625d84ab070e0ebc203894a8e4b00e406a819905f20c2c10a853b1b36036453d46ed81ce2caa29dc4bb095629e402380450086101c4648585199e2a8c55a84ab09722aec235c459088a255a0ccc0e319590356185830101aa366c11e40d581aa1dbc0ae815901b206640658a7a8333038c06ac76f05f20c2c10a803908d61cc446484ab096612ec25c86ed00562a9c53c85310c7a19ec6b780d51552016c09640d58a8a2a9c298802b0c7a19ec0cc8015002e07441408773156a0ddc06a87250b2a14b206ac53b156e0a6406a477395662a9c0cc8015002e0be4183805115460a3c296827d0b2a1e8448a87250a7215c456085cf12611dbe04280388e632afc07180851539)))) (q (q (ReplayFast.packedGroup 6 0x18cc50a8135025e24dc197830f051e06dc34b407586c60cbc2f381591b26142403a82350c661d642e6832f103e09740d881e113521b5211ac24906c60cbc2f38159030627c42b78759046a176249bc26b0bb21d62082c10515920d7413380b91502044c198828f0352055c2f3830f03c62a0451c8319018e25bc49b84a30ce205c434a8a3e95ab10843774ac9820a2a941978267157104160828ac895a705ec568c4210d37361c33a465581de195434d4ac981722ad2563c09515092b16462877310892b0e48e877310c52ab65568938958310841d18412957f10b42c94105820a09244db410581720cbc4f883190bbe28f44db89f91212252c0aa8a7d126e19d46b286770ca61a84364810505e2078c12e81b1041e025405680ef084a294a397c4330e5d088e176822305552af633886950c4e080413181a9051d1ef605f834b0f792aee0cb8ab986ba179c0ac840b026e0c3c08381e900e2033a55bc6990cd12ad64a583190bbe25bc4db89f9121224dc0aa86751aca19dc35086c901a929e66b28a78956702ec0834aad8ee621d2554c1b70d5d01b62ec806d0c6508d618c826b0b360c3c14981e301f608a434f8d8304691b7636e800f0db52a9e20e80ee954b065c4cfc32f04ce044c4cf4a81926e25bc4568a810ce12a8e2db82928d8f28e44db896f115a0cfc0f286c70ee529e646c84fb11b229e40bd4879899e155c43c492f8af618fc0f389d1125e1a9c6bf4aa1867e0d0446842359aea22b203ac235050201d40c04a9d812a0fea0f7c30505ee0c2c0f74a99860a0bdc1484a9384d61692543c269005104d628481350301285628481450301278e342834b14291b1e4f18662854f091c0f28323099e155c04f88730d361b1c1f14175844e0a9c0ba4a8589ca05c2540cd830ee529fe04a817094fb02e40cb4a7b86c2179c2e781ef9b2607bc1874a7981822362524c341067a236251cc249049624724f8c33f067a261a036c06d0a5a009406749d186c20f224ccc26b061d262e05f817a914322841178a48930b0c3c6c981eb0a59252e06180c111a124de4db868512111f0606187c09263359c1b646d580ce1b522d0c5a10a59023e04781f2922b030427d817a922714241b185ac91df047c0b848c98b9e14b2460c0c3083a03c243cc09f07c710741f148738aae1dba3e4c1eb0e6d1ef627b817a8f5713943d547bb866a02b410a47ab866a02b40a681708f4303040bd479d818608a23c6c12509ee05e214bc32f036209742048296880312d4200478b845e295a3b9c4d3189d08160d482048edf027c103475b822605c23a9c2290e731a74364472d83ce08422bcc5790a5918c61a5863087e7138c1f941c384ae070a29dc3530a751c2619088c0897313ac25c46e988662fe2371c41b18d1178e19889128b33178c2cc468386421a0a1fdc32507f51ab619189d08cbb139c609405380a606e21f9c5e507e60f9c32e85228d071344653467d89a20ea4653466b871e034c10741ab838206aa32cc4d70856145a325c31504960db2324c4cd189d08be268822e8387070c0f0857f00ce08ea320c52d0bd209ac6bb463f8af602e2236c46d02f115b60bd876901e114ee12c8d8d06e912e62428d7889670d6443c448f87861324250440b826e0d6c15c4409860a0bd40d8821087f7134c0b343f985fe0bcc12e856b04290fae2308c06872715b423b42b7822a05c2117c09d02cd06661b0857b0c0d04a627d86090c0a0cec2b7811902f5041e1b18708820b0bb419e808706d9035619e824503ca0db41788087853a089a040c3eb07f612f203cc5450ae901ae27d829f02ed017e028812880ab056c0ae8198806b017c01a806b15262a1402a80e114f50156083800d0812003c02a805f006a10240398a8f152a01bc53f8463096612e423d84ab15260ecc28b850f147101de16e81e0806b041c0068035001e010401c4069807e14dc31e405f80d20034083805507f2041c02f807900ee056403fc0710d4d01e6185830102b208e4068807781d201fa036c01f0cf9017e006810500d6017c29d406b8b16003202fc069001a017c58983bf077a2c4406a8b0a80bf01b40398acd00be035c556405f80da0e04034822f00e62bf402d800d00d6020431f8d6f00be0412036c38100d208bc57e805b001a056c0ab815d007200a4035898b03422c2c57985370c960204320848f04061ce431e83d300d901a6034800f007200342c58b1101be01dc5664069801e00e4025804d005600340de839307f20adc20581d10c9201743358079010e19640344079801e00e402480788cd70374568465984161d4c341464981ba2b52205c00f081301dc01c43f98afe00321c9c393001a15fc007864901ba2b221c9c00d0b1606f4006857f0376003c32480dd15aa2b642048ade856f003c01c804d0b160adc1d883bb16690ade59383b51655082e29b872c837b003c1ea41998342012c014408781ba2b4a03fc0dd15b101e657280dd158501de0ac86a680d7055c0ae806a806b055c0ae8035016101b60fa80b680d700ac019803116162bcc1ff820d016d01a6563840f15f5017e29e812d037a0894566405587f21ab201ac56b015d00362058199001a2b740398067072500360cc840b001a2bbc034807707250036006819900be2cc41058b4100fe1dcc54c8abd006a19aa006c40b056e) (q (ReplayFast.packedGroup 6 0xa261828289042124de2f287590a12209a477c56911bf237c1ba46b986a609441ba428386ae0a0a0b1c09d02c510de35c843706a6102451347c1864a08ba21bc409086e289a3c5c3251ae910de35c836f0d720d443e0878b05fe0bf419781b11afe0844147856b086e006414047c18f161ae417e832f0f81208e3318d65036d1f060d881e102960a3a3c5c3710d711dbe197811302091d7613382b88d730b6c35c47398eba17ca35cc4090d72289a39bc14703c11ae612e832f06e91ade5ab8b9b01ca307a06dcb571692036c5b8459787f6356407542b192920ac22aacbd316e6035c610440986ca00021b3c4e111dd0b2e09a890a80030004204865d138216c42af881f103614b211ac36d02fb08d436441278d3219d2015c8c5026a2472000c3670f820d9c39b802b06860004161878b0d96360c2cb80030811017e0f2876e800322b420483670002000c31b87390cd21b5c40f881b14a6355c268805f00db154c1f1405f84ae0ccc2fb85b10af22afa001c3330c8100061b3873708120ccc015834304e618dc32080b5115a1ce403688230cd219c4365829b0d321e2c16586b90d6e080c0be8267053618dc19985e5068609cc4db8a5312de297c6ab813503ca08fc48482010aa615540ac813706b617dc0d68a5500be0004001838d024e2ec2411c3330c8218dc39b873900da357c34f86cb02a617844db896f13f2030c06a406d9b061cdc07d806c8e6f0c5c18a885286cf0b6c1b384088ac3158439b46bd8b8215bc301408b8362097410940758cd21b5c1f1402b80ea1af401581570662044c49b8267059e0a3c0d0808b06b20c3c0f6882309ce05c402581ab027604c440f80289047099c0ab833106b20b3c53a88230c2f29ec0e082ba811724dc133802b059e044c198828f02ae01d435e861709ce05c44e0820d01160c3c1ae8a728c2f0b3c13381130662055c35e8a7513720d744cf8249061e25c40f183150c2e242c4a5868513c619c42b78695018e29542518a7e926f00ac03a8a15126d2956147830f0352078c1004a41922a28fe060869a942b29c432e85b114e615ec4cdc199177e262e28285d8926f00ac089833100ea29c42738171030624dc4e08553147202544f8898b136e25bc484831503ca08fc0ba8692931727c44c38939047e29e4349493794e212762b489c082eb359405f8175093a05ea497c8f3045d209e6be84508ecf23cc48a46d5836a0a3a102c1b5052901b66c18205062e08bc34a83330e72256c2da809b00d903ee07d811b02ca0584266809b12c9081627184df0e7101b62fe82950aa60812015c02b04ce0b3c0368197026e06aa015c2db00551af62f385e514e901b6015826700da10242f2833314e6065c30bc35d02b204dc05c830f020e15dc047440980ea29c2036c32f00da0cbc03a802b04ce2aec53a42359aca2452015c23500550ea631f8196805701d40158249147226e41b3c32f00db19041d4402b80ea09cc0368367115a26dc30b8a710ece0ccc31b86410406297c2cb8a530cd2027434c83a912de02d40f2823f040215540d6802b00760e34018839f169a052c5d443a9866609740d885690d7a102408b828e80db27c403a806d0f161b2c6c183a914ea22c419986370c821ce21d4c1970f1602e42b783a9066618dc32086d48f170db4325831710a51b5636486cb0d3a360c39c88630daa214a39cc317114208bc324895a8c83159c23b43a992e21e2c39c864a80db27c403a832f00da22c43208317075101b603a81970bce0cbc4f8815906c602e43ac8d930ade15dc41385690bee16c40364827865e22bc4dc831701860db436486cb0d3a360c114822f03c609740d88a550ad608423cec317045d1e2e4dc89710dab07943ce464194ea22c42b48477062e1e2a2cbc8ad045e294a03ac2db00e9155e6b283e18682245203ac61100e9029609f859680eb190405280750aae060c08983310daa29044b9890d08420d0406089150ce219d4362865307c205c404a824b01dd1b561ac82670662055c2f3857b061e07b40d58c4d027603322abc075014a19040c181130da90f8627284e114ae29842ab809f084a0e241f046d594921b543e0c24b12dd1b5619886d5148225cc48684210182245433886750d8a194c43c80ef158e295a36ac3310af62efc2518171012a242406089150cea194c07786c7884228f2320c0750c2208d60cb863f14e5070e25284b5080d02a60a38107032d0296308807503ce0cbc1298235022619040d88d7f0422070c14780a50152069c543464184a624bc413423580ea18440cb825303ce0cbc0d882110aa600d42b1835f0c7e2094413864083e7128c4aa417582aa359434e817502fd06de4a58724826b13f44c5412f92e61dcc458407580ea18445394105815a2a1205ec845017e218a03ac1050ade01d4097813504ce0d742bb85e7032e055c1988113061e364c05e81f302e2009446484a8826b04dc0c1810701761b1a097c075156a01d4082856f0a120d8c0c1812f017606043198123018624744cd8863136210843b983a309e6198c355848d0822127c23785c10eb104be082818300ea15bc3634075865e01d41338ab9154901d60828075136e0924068894b065e15bc4848a3d13c610840f1825d0362307c2c0821080eb04140978075136d04be1b185e702b2142405d87c10302) (ReplayFast.packedGroup 6 0x2ba4a4c2f700fd24de09b81069217154c57a48ff85ba2a1a47cc32d0bf123661a888a185a20dd23b1c00f019d05061ad81408a9f09f413b854f040105fe18d817e8d7b166c2eb427b84f6080212ac34f09fa09541a981c105a2228433b876306ea0bd417b82bb0d7a08e2462c6c90c9522861688255069e13f41d281790176048c25983050355223613681aa8d330cfc325462f867a192a0bfc6630cd205fc34c810185da09d410040fd81fa040431748539aca0e92366c6cd0da520960818af68d9b1b341b64823863a133408181648f1b0d1c3c642ad824a13dc156894902f10a1633382848e73134c192873907f51f9e0118015016110de1c2837f08ad0ba64fc8a730b8a299a015c8f30d05000621b802b00021f943f382e9138219742d88c66886f00ac21b8001128a220404d82e9066618dc3208a171142133433486d7066619045078637142e0f0c20e83df07122812402cc3d17e2035c5c7475b978e0a845d747258032003c059470b804a005c05746b7866616d426f85fc874b0d3c392402b80560d4c174833304b20e9230bc33d06d90ba6174825700550ba616d82e88bc708e411d81ed1ad10ba635b82e90e1600ac00087e706b2099c0e082bb03560cc40ab85e30c2e0292385c80504d61c2c015875b0af62efc4c58606900b1adc385875b0056178c2bd8bbf0c0e14143a1475b85d20a72394c7e50c222092385c2e900560d8414e42e98d6e0cc4174802a80ff08f403f82388dab0334645406780ce1a9a30bc2670c2d1ade35b8197005618fc14e46b780560c9c1744547868e2452264c5e91331126e26e849a853b0a7453843e39b260f8a06dc0db0d6e035c06f8bd087c7139c0ab89c1126e151c05c42a782462aca14ec20714e500ae16d802a823b0cc408e86d4836f06ec15c408790062014014402b810e000414e802b1382157c19886410aa618dc27381b7010e055c21b87e51326251450b8a0f126e132404f88e70d0a2c3c1f1429d810e00040438a29086e25144c9802b01860a9c5028a0f0306139421b807506621d6c4738993012a2b4434241b7810e1c2c0db80870002021c21b802b00ea264c4a281e50662190414e8a0e8e17000451541b7836e060c015429d869a030c2b984f9083a0f0c46642078c22289a0dbc437010e00ac14e8a85040e06dc385800111cd1c2e0aa81e50002178c5148a2b04c6177c19182f181f604d214ec087111901d651c8075132506de04385a7036d081e4a289710c2225ca0dbc02b066210dc00081131452264c4a28a2b0bbe0c8c03a81e5069a0a7450784e5030605c4473809502aa2af409a40fb8cee0bc205ecc2303fe302a043c18f005700ac39481b7010e0ccc2fc84a30bee081c1308087036e0ccc2fc84e30c6e00ac431843710a60dd41aa80bc80eb09241238944805701d40158087066606dc31b85f70bf2154c27180fb118900ae0438333036e18dc2fb85f90c82154c251807501f600ac103ca870b06188207dc3210136091c0f288a1156e081a015c075036e021c19985f9097e17dc2a98641086e25cc1a680fb0ce2062401540fb886e256c04e86c507c501d60db8087066617e425f85f70aa6190431b8437123a269404d80751141021e07d80870e5110260dd82ba840b045c10242cb8cea1a8435640fb881203ea0d4c04d0df105d6283818081f7289c19380fb025f098454340fb864e1c2c0c481b7086e2a1452b8321048e079407d826304ce04bc0f2832102a617840bf86270cc619c43b982ca81f7026c190843705220a4c0d48aad01f504be53a812f121a05d4331470b886e062441141b7836e1c2c394c00111011c2e38585b5066606dc320888d118a0c8404d824703ca22843348699040e154c00083330a4612fc1238641141e030c39448c5886e00044a2488d8002264a385c1b7086e00045148993128a134c1238a0501862b52356c34d01862d9214ec3230d5a1c2c43941418a0e05040c041b78312021c2da832714ae06dc123864112960a7442288ff11f21334394c41d0ddd0a76123829d11321a1420e809f0d350a7645086631aca1a1205eca85048e0a744588845017a226409a809f0cea194c077842511190a761a880b5150a079412381530642026c394894b1142198c34e822702ea243446c85e1053a05fa0bacd6502ea04d44fe48a18642192445041b794ae16d41938863135a026c32486690ca606dc1ab8375048619044a58aa7134906de43186490cc6359446889bb069e06da394c3711799021e0c4832704c22a1c394826114fe0c9c1ba80d1064e098417e894b14ae091c04381a9051e052c0f08b571842199460e83b71479021e21b8a79150a231452b824703ca2b2c60c8acf150222bc53a890b0642021c09a4a8183ca091c5428323010e2a945408ac5155b2adc1004aa5864607941238175026a198c09740878ce219d431386a1010d295e21b896e918b02fc52b8247118929fe193843706ea0d4453f47398cda1ce2543c35706e92a161a5834d12192a06462809b108915862bb856094ff26e44c388d115860d1c3b34a7b89461162411c9bb11a20d3c4114a7993f62ab44fe88d914c3198c1a68d650269295e05e80bf12162b1446283250cd2026c0f286990401208e4dc89bb11a2208c5614a55883a285606180ee88db13dc236499f868e15b209dc13b1355))) (q (ReplayFast.packedGroup 6 0x15140498b67039a186c5b486410bba1cac28e80b116a5024e297803f03f6156c39980930c79047e545881f035e2a2c08f842c851b20b430a860f0fde20cc16b8327150d06be47c8a94823f0f4c00b83830a520dfc1c28025086e2e042c58a8f04e620042db843d09ba0b9c08f8407051a02bc5b381f5007e06ba547c5290b722006595882c886f14a41bf83850916204c400843695170dfc1c08a8d152223e454783af076e2a2c5444a8f952223e41bf8381151a2a5c5478a88952f2a4447c837f07022a343238a8895230dfc1c08a8d15222a54544c383070a2a2254ac38106fe2a545c08b89075a2e3a54ac38106fe2a541da83bb1a492a561c0837f1a560ec469c4a9187020dfc3238a949513145428984bc91f323e41c0837f15062df41d98b7e95070ee41d78b8691f30ef447c419f859e2baa0cec19d033e189a53dc0c1074910de26e843691f30e041bf83bf076e348a476c5290b721ffc1c083bd168220b2400c5b902360b9a3fbc5010cb1111e22383948faf340c2338c748d1f00f429b8ab3072917766b780650259120e2198a7b120912061cd845888d714c431e430989b223e2160ca450c1e290a14dcd970a2100ce0e68032851728942b98990837f17a42f385d68067075c0d084b1037e177424181d90bd617a45a4852d05362ca40198a8d0bd2179c1848b01167e23b434782c105150a6e14d83b10ffd0c262ea813f0bad0a6e2f485e715fe150c1848b330baa175c22e829b151a1a44240846a86130c2457f41bf8bba07640d08b4909622a4454185eb0bd214b43eb8a9f151a150c03285e90bce17540df85d68faf2a0c184c3030612170415182bb0fbd12c62f585e9096117762ee8b49163917760ec8a890bba2c841d881a10bd617a43ff852c8bbb17ac2f481a109630e04296448383420c2418182b903b217742f585e9169214b41c08a8d096212dc1c0848306120c0c15c85e70fae1fdc40085c5164a2c1c1508af0951b2a3454b8b3b07622cba546cb4b151a0edc5944b4b875e0ef454845dd8bd617a425885e70bba32842964b498bd617a40d0837f0a592d166b880688c7b07ec31e455983f62f02103c3d30856081c2ac41af8a6e06ba183c30706020ae23e6c2a10f990e46032821f025a0e441264b439a260ebc6844b419a7e17bc6a14b3d992e0ebc64c4b3996da0ebc5b74b3587623292598c4ff12092cb626e8456835f06bc1ca48df8652237a595cb950bde2e62593cda90a21222e26b888b0a2d2c8e19685f6828714e40a14b1789aa35b258ac32d0c812c4e06281189623142c23a4b0f863a05920b1c4d102c5081e307820682630b54098420585b6081206ac6a301a919f6190867c958b087460b8c47043e308210ec21d158a3302586c32102cd2c2e17982bc92671a0c4994269821a09a2584c4ef09e213ac4834b0581b6037406c80e116a12c0e07480e7168d2bf600c800f015d2be657c8cf68aab155457bcaf716c2038c5d14afb87fe1d320f8c1f10aa12b1e5638af901d22d8257ccac718792bde06c80dd16a52bbe17e82f305212aa60d08aee8b670cbc1088aa904290d9e198836684d709ac2d946b78ad21ada579c4c70ddd2bbe0d2821095db130c2608a0a9343130c26089a084d310ec134491984922462575c13f0eb92ba60fd81f917e5286e26284c114352b9e2e28a20912b131c26184c111292b96480848512052b8e5a58b6b01ce2de2144c32f05112b7e537848514c92b565a88b9107ba2dfa41bc1a115a91e6e04e88368d03092c124879a84d309a43404687898a131c261889c8b6716cc3434add85fa1a1a4c2c32f1309229626284c70982229256dca11128e1a0c4414ad98ff6122c4074ad583460782568c35d0b9e00820bcc2af02f122de04f809b10811c9e2f382670e4d088645b822095732ae4510475b8eb62f32565c09d10992b261238990958f03740708b8e844322ec12388ca843b088410e8cd6958b089467f473183621cc245bc24b049222da561cbd303fe324a55eca190916281a155c33d05552aee66082a118e92ae62428a1895470a4c2cd8aa2956f13ac234401b8036003c090490d86860d044864ab589be188c2fc48c5858a23142a342b3861e0acc11b48a182ae2ad2314c32b114109c63148270956b139c4134ab39b4a082a374c4e10dd11aa60f286a887c70d8c0ab85e706720f8a366c33d0d991d8e0088762911b004400780cc8b4335f42d084bc8db31b6430442718b4609c22a7c5c1055b0994113c347055905fe27c80c3044d04c6098888c82d3054c0bf854f02d1041619a81048adb02fc2b64135869a04d24fec26505091eee1898315125510261a3834f13f90c6e0f2831b0c4d098e2b587ba844f15cc52b40fb84ca03ea0d9c6710cea189c35082630812089a055c1b3015524be4978914955b0b1449846d58046007436a4aa7866e0c3a552c1c105aa102a542cd5914a91b3616286cc850b0c741424a81817624da142c28510450bb6011801d0195024604883d0836f0bb413181b7044d2096379845a815702ac1074667863a208c3338824934b289c4d289f8804309bc15d40138042004c0584a7f812a0fe21c9c337072529e6394882094af0f0c20e8414850b040c1424181819e060251cc5670be9269616289d893330cf41a189fc918b3594462498b858a18ba4a5c023002a) (q (ReplayFast.packedGroup 6 0x1812152cb130d09082e266810304150a8615282a119890a8e63c82a318d5186e0758d5902cd01ae06083c3083a01aa0bcc4f102f214422fdc5d90e4e1752046c549011a0f4200bc017130916f600b8ab483df005c0f74579802e23222bac017135115b600b85788abb005c633454b802e328a2a1c01718a514de00b86968a6b005c3114531802e17ea228c01708a114b600b852c8053005c014452980921cf21f6c017106e14b21eec17108b201341f6839a87b70c1417b828e80ab005c02a803887b3296c3098a1087af0f641ed8bf107ae2f921edc3db07ba34aa1eccd4717ea0f64698435b86b604dc16787348a3b0d74063439186ae0e42241c26111b10bc60aa85e1069e0bc2235c3570c0d00ae01583a4886f07fc0fc8cf8881f0cb41a443fd878604621d5c7430c110e76276851087230cb41ba43858d3605ea1c1cb2710450e0636b871c823f0d8408f437f8eca1c7428842c985921a120c0c50906c618fc0c042e78e6e0ae2166c0c314ad0b261578510858f1a141e180c50836046213fc34b0ad909366b2862c847b159c4e0422b866e15a42fb421d866e23f2105c823124a112a103c6cb0c95080e12281af83ca06b606289e28287137c096c56915e9047e2bd823c821315a439640f5867205c2067c467190d01e626f845880d302ec0bb406594ae1aac331405d8ece208a00bc0170ffd016e26c870080771f5c677401f89fe11ea00bc017032a007a00bc017103e00ec24488188077117402d81470296019201bccf1191e07fc5e7401f8fde016c0a7801f002e016c1c0837f006e07640e98b3d00762c7c59081471512052c0328489103d00ee2c8837f075e3364663814b18ba00ec02e867b0b1611ac6864065802e0e041bf881f1032122c241881280bb01941bf8d6f025a1614687403786d60dfc2c881d903a600dc1d78cbd0a86051c63884630296018462a403787020dfc6728c8f028e31cc0a58c5701ea082c13e854b0211007e00b805b0702007c1d783b903ba077c676836b1a25007e00b805b07020dfc0ee81df003e0dac67283b319cd007e1c0837f16860ecc683401780b60dfc0d7801f03ba077c0a1803706d6005c3f7403f89b2009627f8516802f016c1bf81af003e07740e981df006e005c66681d9023e050c012837f00b606bc00f81d3002e33340ef80370542051c63d40258d221f7c346835111b208ac3148329065a0b243c387b3105a09fc0fd81f90e71005e0d783ad003e01a46a3805b06fe074c669806503b2047c01f853703be00dc0ee8143002e14a4012857f00ba0dac09683910d1207d40fc820317e214d40d680b31a9609cc2b385b880d306bc00f805b06fe074c1d68cd303be00dc0ec811f03ba050c163867b1ade0ff40a38c82806f342c1d68d18803f06bc02d837f0b1607640e981df006e007c6858cc91a3a327416380650cf635bc09685851a3d007e01b805b03b2162c0d7801f002e0dfc012806900ca150c0678cb7194a14bc1b585851972087c096854507221a2434581f503fa0e742ae840f178201e460780b30e16081c06640cf806e016c0ef81d903ba162c1b580cf03f61fbc46f87b2819f00dc1b5806900b6077c0e9858b0fde161429d8d4f043e1f1a034c03700b6074c0ec81dd0b16007c1bf8025199a323466a81fb058e0dac33f865b049a086c2c2821d019e305a01bc05b03be074c0ee81af19be330401b867b1ade1a440a38aba806f0dfc02d81dd19d20764649803f0b1633f429781df19be14a4034820b006e14d40d681f518b22f4c68082730e16270408a85bc858f07ec034428d97ee119c5db41af80b60e040d781d319a106be1c0805b035e053c68a41af870206bc02d828d070232a41bf8d2506d6051c0a58c7f18c60a84105827d0c3a0b1a146c1dd19dd06be0ec805a828733dc1d68ce8823f0e041bf86f100b1024e0fc8bf480bb35241d68d3280b70b9c1bf8381023e191c0d78a8d003e005c1c18529070a162c2c885850c36024c31e81d7039a14741b5805b076201746668d311a66150c10f812d0a8a1a2c07180dd0cb615745f28c2f049a15d40a181f50bfe34dc1d585d50d4e141c25e405b8702007c00b837f004a34946688d3f1a82016c297821f0a7a04b42a286890d16038c06e839d0cb615745f58c37049a15d40fa86db015e1a9c103c185040d024e0d78381023e164430d85850b160b9c54582cd076234fc6a08545012617b4476828d00010b361bf811f086e074428e872b035e164430d836b0062162c1738d310a620b340d64437823e00c40d7837f0b22186c2c2858b05ce1ccc1d8805d199a34c421b8d328e670e041bf8d2519a234fc6a0805b03f62d14096472b84e606bc1c0811f0b22186c2c2858b05ce0dac13f827d0e560ec44768d3f1a8217b42a280928e5714a41bf8d3518be34c42dd84530b7207ec57a8523066e1e9a31ec2e7023e0e041bf8b351951186e173811f07020dfc2eecce9076233ba28ec2e7023e0e041bf8d150762342a21bc53103f61dfc09642e785ce06bc545881f086e10b2173c37f070206bc2c58a8b151a147208fc1af15160dfc1c08a8d023e0b9c2c5851c8ab7141425e451d87060e1440f84890916206440984df0a462bd417c87ef097a184c282883285cf047c2f6838106fe06bc00b802517022e242c585910b0a27045ca8b73172e) (ReplayFast.packedGroup 6 0x16b21f7c4d511d507be17f81ee811b0fbc04645658aca1f220b4c32102d116962f2882681ab1b4406a453f8bca2282159c359056506de17281b689230c4c366410185c20402205c33711dd0dc62798ac0868b0c8c4394223868a088a0f7c30d03dd0bc628286290c110bb613785a484c7079c13142a1848e0e7211bc1150209042619b8108834f06940d385e706ae0c3a10bc5e5154d06861b0830e83030d04556878c82db170415641098ad22aa2079c337021102de04e839c8167108c50a4015802a021e19b81a5034215a410b89c10e59009e124839c802b00540118027015e02cc0b68640804f0a8440d80870846009a043c2430071009e0438237004e03cc11e876d062e007401186130f6a02dc3ac83330b821e7c0c08123026e1b343d14237846e009c11e8782846f021c07982370e4619a4329809b0c7a1f0a11bc24b15e602ec0d181a506be095c11b4087810e1faa148c2470a7d03ce1508087032e0ce43208026810f2c54013c5e5007203cc013832d0b8a0dc46c984ab15ea163c12c82ed0921009e04380270a120d8c01c8587018d021e01c82a10daa065a013c183004e00e40d381a105e2102c19982db052216d40438591084e2b645f8440b8486095c04384270d02102c3bc87b90a7f030c579440b8346069c34886130f121f5433e82c308161c9a043c53f0fc5009e01c82430542005400e8027004600043d680870f9e098434b86d58b1a270234bc7e50346069c0cb87810d2e19f416182c508161f6234bc1a7067a0cfc3ec8aa50f7d03ce0a580f28d031e9430987b48a7f184c40540f38072053c03d8243054214fc07a82f10d0203cc34b880308521fd234bc427084a1fe2340c2f1054219446c186970d021f3c3cf87230ee91a5e401877d0f52131c58646818ca61b3c3288d830542172c3b686970d021e0234bc1a3034e065c3bc840b13161dda340c32d0b8a18643b587710c6313c431845cb863a08ba29fc1a7034214fa2c4c18b0f250a8615081950fd50bc617887328a57027c11f42a18346069c2e582f306660a84161858905760ae4295813f0baa1404063858500b516263ed82c50fa10a862e58311127a0bcc34b868103160a841b686c91aca1b5412b87010a02031c2c4805a8e0320bc3e181350f291b5649e80388d2f092c3d746818b960bcc49e868100711a461a1833f0f951a060d1852b034e0b5415d82b9027e17542c38501018d172e49e803909b2163429145c582b217942e2439d8c3a02fc34d4373855220821aacae10a2d0cae26a839b11d5083e10b858f041d0bc604d85ca85530aa42808783062e1bc4178818b0f2a1964497880685e30d0419f818b0f1d082e218820a85cf093433142a9905e184441440b782b202da151c4e314710a861a0833d0f210a3e30787f083ef18543098834816f179c1b18d92807302dc16d80390fd6005401182a1015e02dc147814d02921cf416181a30a5606843d787db0fa21a5c3c1831504960cf4317826515562ac45dd8bc7174e2abc5d7867d0d960aa40818627100e360c5ec880f03ee137439185d908662f5440d84ff01021162150c0b70322053401c82a10cba032a150c0150a56008c2dc833909ce1cd40b8428f85aa02da13ac4230739032e348881a816f068c00e81a70342008c41b814b028e0a8405b840b05ce06ac179835d0d02032c14787af062a1e543e1882f0fa2079417880bf181609d460c40b78f5e051c03d81a30a56092c3fd87db016e175c15181910306206c3ca842909e2267c05f86d50f850a8e0d1894b0d2e1d6a150c0390fd503d627380f4816f02dc15082a318dd0a8615482a1197502de67182a118f100e605b803905e6069c0d082d7051e052c41b40b78f5e00e41ab835106a60d5419d87d1105e1e543ed87c30bc20554132831b0ce204d203bc81b00ee20a201cc1950072179c05b8077103502de01c85e5105101de307882e807300540d2801d034e008c03b832d0e020c3c01a80390aa611dc05b40778f5e0dcc195832700ee252c29581a10b7207fc2f7882883ff1d9c0ff81fd19291d9e5e281fb17ad0dce0d281a70e7a0c3a03bc0351b260dcc0d181a100ed0dce1b9832b064e1a5c00a8023015e077c0d181a703420b9c0ca814702961d9c40d84290ff51d9e0d181a100b22f245ed8bb50ece2eaa1b9c32b002a008c05783270346069c0d0858b06e6051c0a582e70d2e2f0c5e58bdd17722eb43b3c27d0f991cf600a801d0046055c05780388b8b0d541968d92880b15ac20242278b8a089a39cc1910f111cde26b856b0cb210ac4aa46d586c21b52333c2650ccd1cd632080b28e671db404f877c8e5b005401180af07261f9a0bec34102f91cae26c86590856159c4aa47278fe60b143f0470b8c4e1462084c25302111c060ab85e50672364a378c50117f51b6e17982b88d2f1e0c04d87ae8d231fac30a8828855b0b14156468d8abe1a3406384a3095e148c17b85508d1b0bcc17f8523094e1542345c57904611a2616289fc8b5b15ec2d640db81b62c145818b5f01c62e8233fc09f013a215a058c019001e02c233dc2671355196e13382cf0525132e2ef84cb0d7d0196032822e8c8f13cc21083a3082d042e273810b02e1190e48a8423147d18f61248a148c531734296462381a22e6a30ec4f10c59112e24284310a22190c22544cd8a0a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c0e4ac809b112d1bfe20e80c10ad91b9e04e85a08d87240c1a0891512051ae648a89068c4b17a431246a586860d04483437f86820dfa34dc2a90eb10446308896c81fb044407e452582221492315c1110c55172608885c88d2324bc467468d8f3a19a4329809d04922952303c341067e233a2fec61114a117ee17a81aa8b7b13ec06080648b43356c1fd43a5874a15e63b480ec8adb1a6c1d2426384a6098a2a1c33f13690de631f83788993092419f81e50ea6192a250c5bf1a01113626485fa883f0a444b544118c1e29ba1bfc33d11ad0df6213851086f7092c56443798c1e1854512426d835a09b21bbc4e702590466277841b07861a140628573023101fe0f383610af6094c0cc807f0b4606b422342ef86c2063214fc50505e60be40638c9b00290a6e282843309be179429182f305f2005464880c6822304442de84c706f60df4177883109de054c2f086c10dfe1c0c336829b053e2c5440483770d061ec4096822b09be169c40884490a1e15e2177c2ef0ade0a6c14f832d022216f426383570c8215dc404837f002a1b9c35c42ef853e0a6c2de8111162a0bbc31084a3025a2bd42a988090e121ec2177c8310e0619b414d829f162a20241bc81110d061ec4096822b09be0bbc40843798a4e0a7c14d85bd162a06943468b2315ea169c25384df0aa207ac20f837909de104220fc1110b7a131c286850f106220242f08578882304442de84c702a60ddc1be837b06f2178436085a110210de608885bd098e0ddc1be880d102a1edc22489250d050a7e20885bd09da0a6c08884c702a60de42bb862108d614142e0841f1056177c40b85fd0a1e0a7a20fc4110536188428280b90f3210442de84ed0bbe205c2a1879686f316f42118379082320ac2de860f10610de62de84ed05360444263815306fa0de41bd8357002a20ac2ef86c30942205c3b286790a8610443cb856f0f1a147c3ee437f865a0dca177c1110b7a131c2d38181089a1f4a14dc7ed0d2216f408884c702a60df41bc837b0c2a184c415883109da0a6c287837f0ade15ec20887c50dea1bf419f856d0d7e1a943cb82ef083e18cc05d82490451162626f81090be9107e3ac85770b7a143c1bc86e700e6137c0848b370b0217d21bfc5bd0536143c30988310172162214dc5bd0d22184c41884ed0222131c20f837f0ade031c30385050b820a6c40b441f8b7a107c3fe46918b7a0bcc3f686150c2620ac418864106c60d8440487970d221f12381c1110b7a131c0a9837d06f6178427784a0853704442de84c706fa0de414d8ab68d2f107c28845438222054c2de84c70a861bd405c856f0eb217042fe850f0d2d01ce143800b00e6041a226c44d0e0619b441145498a92148a366c5770d191136088837706fa040c2264111822216f20f4c1eb03d22242088c6cd0f09042e19c80f502160444014470196fe30b406e8ce68d9b1b340c7882b03061fb411e8809084e1622373c817090a2042368c9c10cba157c08446cd8c2a063c3f646b989da106c1bf469786f20dec27684108d23106c2b6468b86c618ca2dec5bd103918a6125801c86ff0de41bd837f082117f61be83790bf916f60ca86290fd915b61a585bc853f0df41bc837b053e030427d82eb0ad915e61bb837d06f6054c04e85788cef0f2c043465589fe20fa314c7fd031610842c4c5890f2d0a7e060829e88d3170423445fd8a861c1a2dec0c5053d16966c18a9c8b431bfc224458981820d0414fc37906f613ec14f89148af31cfc1ef4575862e24ba2b6c83d0d85157627686c90da21aac3738415092e144214ec29d0aba18543098a768abb0a74516860f145d152e1a185e103ca0c54385426d83ce0bd41368211088e012c014454386f60df435f453f9476122c52e453595de1d7221bcae9086d14c64ec8a5f0b5629c2127c24f096514b62b58d9e868b027c0f282470caa0d12178c4d10ddd005600a82f08a3f005434544b1802a18a2228c0150961113e00a85a086e700542de42cb802a14fa154c0150af107de00a85a4835b00542ba41a7802a15b20d2c0150ab9068e00a854a830300542a1415f802a113a084c0150a69035600a8530819700542284087802a14b2014c015005101de28f85f880730f0c1b840358ae606ba00ac0cb032a005401c83291552154c01a81a7010e01da065c0150072042406581ad0fd5008e19985ba803b0c4c0c040158346007401180d504b2005416586110552057c39c41a3803a008c06a825304b21e943f981a30fca17f43b986631aca29ec2c441a381aa096400e801503ed007600e80d4804703541b9801d834a068c2bd836104820074011863f01990dce06a801504b21fc40fb83730595035612e80d486e706441b942cb83ee29e206ac261002a03543f881ad0195035600a824301aa07dc3948677035a1e943f9818b03ca1e4c16581348cef1ee430887ca81ab005406a87b90c2a06b43df40d5802a090c06a87950b0e02e20d6c19105510356065834b122a19c46c18677017e055428087af03ca1dcc0d6856f018e0d7406a85fd83221de206ac3230bbe03543ed428f86be085a0fbc1f7051e1fca271c4e30bf91a0626783c3094118260ab85050866254c374444784a6364221bc43717a10a462118290807b00f422345c5877a2a0a205c25f0815009626a80248b6b0ca435c45ad86c2) (q (ReplayFast.packedGroup 6 0xc7c18e88848ebb13b4508806511051d6e285829d0a0a2fec2e982cd0846179c0ab81830ea223a43ad843309c212f41e081290de61cba3adc50b053a174c2828bfb059a060c0688751084616fc361842d18810b3630a89ff14b2277c4de833d058a0c4c124875306da243c36480b90d5615bc27682cc8707131c24583828ea70d041248752818b0f0c06281288ea724c430e45b3834e16ca3a8c0c10186232a330c50517f516ce12981e7065e08442d986608803129420043f183d6158200bc3f1032e1a2c1b185cd0b660c1400b4549896213320fbc54903ed1cfe05d86328e7b131c260887c8e730cdc1af821701e6042c33386328e6f2784532882311691cd609c8507053211ea147c1e7051d1cce508809d1105199e02586ae8a9b167423c4447858a199a053c447014e00a20d0c5e703ce0682048c54d0121182e30589008e570bf4551470b8c3a151c4c046ff836209746b146fb97be30a406b8b7a8d87272451685ab14311a961b18563002914de2bb85508a4f0e6c3744447888e00a2131c26301a1111e29b86fa8087010c07a4133827a04ca085c569088d0026004810a87a30f4429385d68c57130426188f48c1716ac46a4133826600a22c7c9110c1e243a29fc25f11b1107e088802b025a137c12f856908220e4c1bc832d031a0bfc1ab8211036222a4527853f084e107c28884ef14dd13f618e892e883f1c6c6c185cb13ad10460c7802a86ff034406d436f86de0b5c3a8437b8552066202dc581183d00860e082d5004100ae088837f09b200ac2b385f5085624f4395888b009a1dec2d7805b04860dec0d3859280b704441bf802b0e56196427480950fee107c02d84111476108439e80ee88231b0c327405b91ca289450180c1069e2b4a015c11106fe24f4208805b083e13f4015824b0d4a25644288575118500ae47280c1005513f620f805b02220dfc49e84110e06163c352862b0c1623dc27e80c1070a1084519460b927a1c0c305879d0d86198a305c6ff1085163e50688e50dfe2892015ca0d128621fc472802b1449016e088837f127a104438180b50de20dec20f873301a22e6c02d84d90b0a163c30585228d873594361462b94a2241c4b6809f083a290220fc18b06fd10460c8837f86fe299a093c12702690dfe088837f0726190411e82f305ee104420f870b0c551c9e12586428e171b0c4b58729115118ae43f894311ca131c39184230182198c3778d65048629ec2a38a2513ce15ec5044411882218fc510861314dd104611e8393083d0dfe1bf81971442184c315841106fe107e454841f13651046510861306fe044420881968cc3073411d441184561044315c63f14dd10463158a51115610444da809d150a1e72315c7590172166c2bb80868bfb198c202c6ab02fd0dfe08884e7138208742af84050c2617f4315896b04960dfc52886a50cc2241a1bfc24b03320aa41bf8a4f1206198604f86428c57139c10e870a8bfb04441f18a6e880b04444e0855f0aa6139c10e8a0d1286027c0c188e509e21b8c06086eb1aca1aac53d854714ae28944f3856f0a3d085e33081e702b20d7c10b859f034e1594043427b8d2a0c4c19f81e504f60c6a1bcc4c70986225a088ca6d080a0de42fe819506f61bc4510824b02210dee1bd87388bfb0de40ca83790bfa18ac37887668c570de42fe86f1144a062c472834f14f60644338887f1b060c9449783fb141a025439b45fd880a288412489b28823289412489b486f3299c20283790bfa18ac0c78411031215ec454890312d61c8c3318d6505ba151c29d81c113ed18ae3158969048e26c2315c18f0c56062439a89b28c57214412388608bfb299c1bc862b080a0de419485fd0312183c12182dd031a2a1c4da88ab120e18743388d830f820fec53f8a508bfb063c1bcc379032e10142fe8a21049618544b445fd8e4e055c1bc81e7066a28843a9861114d6179c1b085fc8e4f1c9c2024379880a1c9c3ad863f06f21cfa3adc379143d1ce648d824912851c9e51082490c2a26c235cc09d0cd2194c31e4691863a059a05bc427016d181e12f832911fd17f603f830e8a8736a43ce440594da0a2e39c81950e720a2c37884050a8618440c5865908561a940c886911155150e3088a51032222ac3ce86631aca062c35286b8880b28942a184d70316239432c842b069e12bc0c8891510fe19c46c1877307f6250c04a84048a87062c472834f141a0644393887e85171ce4145875b0c0e150c0c585fd0856196430886918d7219c46c183fb0ee602544b6856b03e517f6399875d0bf9181e18c818b0c0e1fdc348868d149d1a4634889a28ecf1844537475b8e720644454428b8ece1ce43ad887f064a28944c8828b018613e40328a0d0cb210ac0c588e5026a00d433889431b0615ac1fd809503e51d9e39c87f70eb621fc4c88a0d0f82027454247618ca629523aec41d0dcd1d6e0c887388ea7185451047398e72299a39fc61114d5150e1a185428e73185439c8a2114ce18ac0c78423082222a44b5863f15e61cf606089028c570bbc20845258c56149239cca210312299c16e873913661cd40c788a88e6b240c39a896a8e730ca412f8a8708211cd6394861c81f70c8c0f280fa8e6703043b0472d8c5a1ca647987228e4f0c94497470b936625ac4818631149d1c1e53087c08e071c0c04f809d10a1) (ReplayFast.packedGroup 6 0x92419f836502b2142c14e86150cde02e43ac83630ade030c14889750602005c197844d03c608a435186e50c8e290a337c61511650f3e1e786828cd72bcc433466781762bca29dc57b0a75195e31f829c8c87068c321423986b215ec56881ef0471190e33b861e8c7b160c05c460980a20e6a182c14d10490ae617f830505aa0ae2300c21505fe1b62099c133041117e62b385c48b27137c2fa85930b5e069a2e4c2f50db51716366858885c710cc17142b1824a0ac43c644999b062c340b0849904f5165619c85398d9a06645fd84a3019513ce1e184f287071b341c18015096216bc56e44558d9a16240848455034912a629c8684822f1b340f882a909510436086811700511156154845489e713cc60644ab89aa116a113c265044d0dbe0d2852285670f0c061841d09e62332079c1e704be0ca42f28377025a15a4085822b0c3212ac079801305660dba2a5c245058a09942a54035848a00d2083c1230d9e36240834579909208ea106c20d14211596211802c83e31b340f8454594962574324889a8a7b313c4af45399ace1a62163c56f058d0a0e19482828a67109c01642c988360b22292c8f315b51486459860f116913a6366837a80ff01fc0d042df85be08ba225c22b0d9a0602034c1ed00d10a4e18282f705250406080831a883f2b9c4f543f789be242c38443f592ee184c4a343ed92ee183c4ba406986b219ba02ac12300d100ce019805481f3109c27680f887d318c442b43dd87f61a0c4bc43cf88362c9a163c4f1058d0e762a98708871b027c3cd41c9839211e2178c24b05e10e2e2ef86808607179c30442fd89d60bf2176c4b505d900861ac802082170cdc0854301802e107a01ec53300790bf6260844a85db129c1ee42cb898e1442140c3390595096e35b886884a30cfc1a088d2843f1b3419981f1030212942fb81a509622a4a106c61514b107c619981810bf107ae1c6838b0a4906e61c48c2c833724cc43740f98a22195c078c09f048e2952055c291128d018648b809f1319013e1e781f0809706e4027804b01e9010e020804280ab079c02a4017802e0ca41a48060814f308406f8b7280c3005c194825b11b201841c9845d03120b740c780d106ea0bf417f830106060cec1ab80ab014e15ac1fc88df0dfe025421180f10aca08341f483f707ea0fb40e68595087212f4274858f01820e140bd86751aca194c38c80ed01f22cb437981eb188e31146178c4b182e151429785390c02066c2e441eb843e156a07cc8a504a21442078c3570312108c04a833b05ba117417688890b72163c27880c102f619d432980ed0b0a0b346218c41039a148460a40a7828e052c04180f9014d01860f58017148e03c40c4832911b2063c16e850b031a0cec17f842301a210b42c985690cd61a1c2c784f1018205ec61f8c2d1aca0b04030871916be0ef4288406188ba051c0a580830502301460a853d00c109462ad80bf073a094410fc21f077a0b022adc55b137d087e619821f182108362c9820d01b5156e30789bc85570aac23f44418186030446941eb83d6005c0c480d083d7005c19480f1031215fc220857d0b0a07ac10a8211031e02c40ec8423071e0f543808af90b8a291451a899d023223c2220c017065203c447f430f86ae0052176c8890bad09b63078a5884a3187405f8578838f2dbc06b8bce80ab071c1368055061d03ce12881e7065203ca136c26f04d90b8e2f3855a80f310cc03c42cd984e337406e8b78855710e42eb424f860a07ac15e85d1010d058e21c81628393072423d417f894a128c32f847a82c7174417640f39b3e199c10840f184be005a059c73b08f101866138bfd00c23052016c4f10591005e2858017005a1dbc059402d8a1602cc00b83930a160a742828bfb005a2654061818301a208dc2df86c3157a3122016c50b005a02ce0cb80170726142c14e83f10eb500b6285801707260a742828bfb0c2a26f42e989ff005a1dbc4ef402d867e092418982c504ca1d4c1b6890f0d921b3c05c87590d561ac4329856f0b821b4c155842309da030c05984170aba03c40168044802f03cc12780170ad208ac10e8637138216c425f838307b216cc2138883143228bc4ca84ef02fe0f0c37a876518da360c38e81630882144200bc50b059a065c1278a110786142c14e850517f6265406184ed08460b342f380f301721d64352856f002e1d7412182e305be2332166c24f0a160a742828bfb132a174c0798423030623a438586750eca030c27685051422295c1e1856f0252031c2e681ad05fe1bfa127c0f30c26093c166822b0b62108c1c183d9116a1e7404e86630cd2359432983e10c7a244439c89be87071b3404342cd849e1854285829d14b222cc2828bfb0f3a02744de866904921d82127c49d0c2a142c14e8a590a0a2fec21389bd04920cfc06183c30306243c3218129012a17340d6808a81e703cc1668423070615a44e0821d09be093a1c1c2cd0456087426f87490ad227042858766849f27244418a19145e281c277838281e70b3410e84df0456169c2b489c1066e184c35c81e70cc203cc08588b514ca278402586af0d12093c50046b98846184c166822b043a137c3a485691382142c3b383d9116a1cdc35c89be8ecf065c3adc4b10eb10b36285829d0a0a2fec2e982cd139226543ad80c30ece1d742b78a7c8ecf))) (q (ReplayFast.packedGroup 6 0x4c607f8111080a108c4f5834702620aba1e7c2531b290f1e33081110332170430a82ad13fe0dc612b823983820b5411c4133880a13c4139808f0c5a359438c837109c60f1c50c83cf002e251c1488631072e04cc10643cf89c613c431686750eca03041e7811086e313c431686750eca0304211861506261d4c16289ff0ba60444271848906e2125c01643cf8a7a125c1b84131892a1314098846c8643118c3a242eb88460b220bdc4eb0a221c646b281550ea200b40bd898f131a0bac27941678626185a050c321098602840b386690dae19b40a983cf087e123a2b8c84d104625021e7c4c7079d1566242820a8a9f0bd4585436386c62722133c45509be27ac10e82668a8b1b3428f407380e61d6229ec4e301fe10a2164c4eb0a221c646b2878d13ca0b244c041098e321c6c6b28d830f1a0422283c4eb13e626244fa84850591138e503861514850b2626182c887570b0c2a7412d86ae04b411584a3075510fe21f8634886f0d1c1a089ea879b0cdc29c425b89861a1c12d8894878f13041e343978cde220a152c4fb054907de25781f686c30cb430c411988ba0462079cb1501e50a3e0ac828e84f7045c4be40ab84e602aa122c24504f507de25381f6849f0bfc12740778bd201da120c4c70986213a116c43700b1024e0498ac303fa1562049ccb7012633f201cc0c10071066e50c8389140d05d60a680f48267141411e85e702ae1cbc374849b072e1bcc1e6813282cb0bcc4a441218af60d8432082a308aa048417b85af045a09020adc4c709862102081c1031282208c49141038d06059450581031389048608f82f70a7103de090815b01ed04260cd89e4815302a406d40818866141c09c81590bca126c1e58109165a1cd4040817505e6138a292c427113d143e6428d4d08c634f2277c2d5180107be0f78550897301340f9448d92ea18544a342678a4a1e3209dc7290f7904c6511812513d9047619e88dc80d30b6c1988267026201a409d811d0051122e4a084851285112e33b88a888370c9c16c861887d328342428a0a87bb25ac2428966871b0e3445b88be80d30574034422d845a266a1adc35b0595029e56380a715f10de664184671a71059619084c702c9071e0e380d901ba2d3a155c2ab08f502ae18081190156045c0318111031e2c5431b8379025e2c24481862d0ce235946c1871907ba1c8c4b183c712990f764288631112d0466055844b00c6045c20d848b058e063c00b84f10c5a19c46c181190cfe0f741f442c78a0a0b1c310448b8836087c08c80170c6225da225c44b09e202ac08b8017025e122c25c818f0d0e1234307889d0c5a23cc29e448d891a227a25cc01709e2063c31b82e70a891236278872d12c1122e00b818f162a13c4290872d07d911a6500860f13fd11361238704889702ac08b80630837005c0c78303918e0a44423412f864e04ba055c02b0156045c181844d08361854180844b0c6225d2225c21f0895072633281c8889b0c0c05581170836005c3188946889718c41fa441b841a087c1ec430380c60c0c3098405043e2442181c06311d102ae015841b022e0c0c001830101561854337829112e910a6214802c86070cc4001850b053a141418083030d0a3594364844b0c2a25d41228699035e0b0c2b78113018e1cac302444b89ca000c4a38a1b0aca0cc4287811302e20254150441f94ca122c522430386060d9a20dc063000610164748615121d045e08b897e878f122c34b42af868e04940bc4117822e0abc03188d305b217b41e382830ab50f1e16c83270bda247c0c788650136156c54382430182108c2d042af80c6045c46982af05b20c9c2ad8a870506063c12189210182108c33542af831e0abc31b8b1510ca26bc4d3848513660c0410f891f137e0c841a7892e855f063c27883270c6e2c5415789a7084e144438c871b1aca360c1e2853f06021e344c44117822e023c1e38637089a26ca08bc063080a234c0478637000626844ca89b3134e0d0430989bf022e2624092841b02f1101604783c7843e0b5e2258994855f131c260885e83c70abc13a412f85ae04ba047c1e31329018e031808f031226521e2c8650e46247a1adcda90e45018e031808f0312272217ec4050e3107ae4f0860f13bd018e0c4808f00c607ac015818301fe13ac441842301860b2c38c86ab091a281c1d1864706e215bc24f846912250b860c180aa83d7060c0c48017015702ac44140ff944212245034063811e062451785f7098e054c28585e109de0d343408017065e0c041ad829d0456190435b87e90b4e0f6450c8ab9084e10c416582fd0e321c6c07f875f091a1b046c185410c0612e455b83c7078a08bc224857100c60b842cc81ea86b717041ad841e8d0317dc14883f48bef06242fb4677890a228a2fbc1831105150e24289d48897184c4df41e38c2a26f2047c1e312fe078c1b2850b0c2618544df89bd08960f8c1998641011d113624289ae83c7078c226861313c20f8c05c886d0ade13b40618317052201944968393139d11360f183638c2a277a0f1c1e306660d941b18017060213ac30986410c6e060c22588b507b22b7c211854305950d8e0f1833306ca142c0c186130c8219dc047c75901720d8c05a833302b21b3410f844d0302023c2fb80a90c7a160406d467787ea0a4445a4229898e130445141e38306) (q (ReplayFast.packedGroup 6 0x63c0c48121003a163c290861d0ce2360c2e5826d14b504860c78120825b122413a4121962a0074290855b024206242c74121898e007430e86711b06313c1f68301098e007416084890851042627082b681f312141ad405b868e049402d40bd9ab61a42048cc43187a118461a405b88da12540bc401d80b6062400e405b803a063c07c884701f2042402d88d30cc2240a02dc0f9003a016c05e810f0121042607c801d00b602f4087818f162a0c0c084840f107104261c6815b0d22360c38d845d04ea2b9446383f711f503e600e818f00b602f409080f909e2007458a832d0212108c0968661148e216442e856f01820ff42a3412d86922182084c12101f200740878b15063a04243318d65025a198452389a70ade16f2096c54713ed048607c801d0242219443b819907560d82090c0f9003a043c58a832d098e355c34886631aca1e3429c898881f300740c7801d01f2043e00b812c81f313c431686750d4219c46c1834b017e007458a80f90212108c0878a470ade113442a410f8e060a844284109898e1a442e5872310461c0c1c1895681f303e4081c4230c1a0a8442a40f989e218b43388d830276172c4ae40bd80b60074030c32d0905016e00e806100b602a616981c10a7501b62bd85610a3d016e00e805b00c2023c05485d309da044413980bd084601b448f835b09122672036c423098e01b401640bd811e02a4068886510aa108c06082470c620a840d7889b012a15bc310846b094612bc2e781a3080e014c13080bc8153211c46980918522231a047c3290a7d018603084f100b6007404781990cc20bbc2e0811105ba14ec0dd809110ee24ec211835b091227ba048c265068e0ac2047c06109e2055402d801d06ae034413082dd031a2a1c047831105ee18b41a580bf0ce235946c187190846024411782cb00da0a444ae81110ac20c3a036c13b00d9024643b885504ca091c567831a811f26242a386711b060f12036c48912a1018600e84ed0846016c42380610506231c1ad829111a61984088848911e1018616e801c80b7063c00ec01d00c218fc4ca8273011e0074030805b00560f8c34583010176108c4a38883048e2bca02dc3e301721d64285805b09be17e410e80b500d9016e31f899507c61cf422e863f157213ac05c856f0eb21b3402d80910ace0a8c0af859b0bb224dc05d876308461be42888a310e320f04355841481231174211809080b711743ac86cd0d36016a048c73d09da0244288848509160a4443e40918e361c746c1865302062134078887a80c3018404786cd06f601842e9801d011e115455c80910e7a23a42b28994812301842e9801d011e115455c802b047a108c576817b11d10186048801d011e02a401583010cc2245c46589810a8e19c46c186c50e46216c4e0823d0aa60184371898c815313b4047850b054e023c00e8091132a108c47480a904ce007404780910b2a2652054c3cd08ba2ae457685110b2a0422048c21b003a1d44276808f012200ac18080a9047a19042b382f30536043c474856f0c5a0d2c33886751b061a84226857081530244180801d11d2251c3188a108123023c28582a7003a117410d84ed011e142c21180a9012223a431686710d8a065c4e081150aa603d404a82a10dc624fa054c45d003a023c3668569043a162425f8ab905d623a2048caed01220b24245863107d1024657688e311c203e445d401d811e1b3400e869b003a1d6404783e30c7e024401583010b9a1a2c0d280bb053608a40548865123e108c12586ee8153023c00e83e3012200ac05c87590b9a069414d82290d160c0431f87630df202ec366856f067e092405482a302be070c39a40a988461834077864f0ca21a746c1844d0d222152048c01d017215bc3ac85c1011e0f8c31f845d0bb2166c151822b084608e44c4891f049604ca036c50902b21b342f384df0b8a113c31e8581012202a202dc7430455007600e802b060219842e9825100b6262448f88c511a5016e00e802b0cc2034404782490186108c28581970a0a1b344e0828100b6133200ec08f0a16007422a806d0242028c29c412191a609444d78915098212140f1406d811e0074285821b0492030c0688423032e1b3427383391382032c118805b8b06016a00ec08f003a108c03688db13120d0448a80c1079a19d449d865304962bcc0778877013e08f44f9406d8846023c139806d047a0a8c1c982b3033217042cd82ad0b76231c42381210496199a036c2c5067a0c4c04782af056606642e082ad11f6231c261824b013e19f431788470d962704362806c8567234c314891e855f0f3424e88d310ca24bc4d3401d811e142c00e82a7847a065a00ec21b011e007446d89f30a0e18c426f821d12750076124808f058a059c00e86cb0d9e23ec6c186530f3a03c4423849d118d04ce24882a7026508e62758313067e092421180c3026608e414881e5056621c211cc93500ca212a099c4eb058a04cc0b340f9890a03e2099c4910d920c842ae408f826618fc3ac80b9011e17042b780c304720abc08884e301fe0e8c32386f70eca1ad438e8ab7092a09d2157c01705c108e6099863f011e02e42bb856f0eb2170430a82390d3627fa11cc249067e0c4c06184ed08460b14248836d09921b242ae89750d560c0423184168267101409981990cc217041e382570472) (ReplayFast.packedGroup 6 0x7400b807f06be18dc016808f004e299409083f5084e03e403482f0814b060c00b406380b6017c00e801700fe00b4047806307e901fe1158569051e094c1444063805a009c047812100b6017c31b8a1900062bb407f850d02d228ba00bc02d002e02a403f401d805a005c00e8063014a02a63098910814b0074031807f802e023c47440698e7e00aa02fc02d0151016e02d802d802e0074052802d00be2fec33084a311aa087400183330c6e231c47d852315ca027c2a9810280bf01a400e8017014a00b408b824900fe000c10f8637015623ec3158ae509d6109c28881590e361e7434a8847093a27044638553062a017a03fc01d002e029446a4069811e029400b88e8805b029400b808f0809005e2118016804f023c00e850b053a01fc00183d8802f01a405b80030c6e009c047801d07b2130c07983f5002e08ac2b481bb0b62270401685b3022d03ce013808f00d202dc00183d9013e03cc1a0872681e701a407989c10aa602dc0018027011e0f6404f80c10dc61bac4298a2e816f009c054c08f003a01fe4e4861313c101a6013805b811e05ea013c08f003a016c3668027002e087411583930056128c25f84df17f6045c0c0801d00d2150c2994027804e2fec251805b03e2023c013805b003a043c03f8069013e13a44e484370e4d01fe211805b047a02a4087808f004e198401584f1003a01fc2a1835a81530074436407f8bf2016a013c05b011e007408b861d0ce21a5403f80030c6e087c05580b70226270407a8553012a009c2138a11047e257203fc01d022e18743388d8300b6043c318872300d208f44364069803a273a02dc173011e00741b1805b065e01a42bd86e100fd01a602d801d022e023c30e8d650e320c0400e836301520e5c3b7820d098601a2054cd650e320c0404784c700d304b4271405b815219840cc85c10bce023c21180f3003a0d8c015817309c6122402d8069011e04c430a89fe81e7023c58840a98846023c00e81170c3a359438c8363023213c4054839702260cc4079809506ce05c425f84e50a22083431883dc81e7023c013c2a1004e251a054c08f003a045c1b180ab02761232047c08f162a02a40918637003a106c03182d9031e02ac275811915ca23ec213884706b603cc4634123815200740c488d48153023c58a80a90c6e106c0c782d9003a045c08c80ab016e03ce0d8840a816f225405b824712ba0f7429940a9811e2c5400e80a903ea03cc10e8301035e045c25f802d084e273a054c18f021e023c196801d10da1c8c3318d650c3a048a047c08f003a02a4097841b00c6163a097c01d01520c9c16c8619022e18746b287190156023c0c78521098e04ca054c08f003a07aa047c18f025e02a4052801d02ee070c04788b8838705dc054832d003a048c0548b15003a108c0e181af060224a41638926838718746b2871909e200b4165825b048106be2a18143125905de05280a9065a00740bb883b052206ba0bbc0a9162a0074211832d02ee06be29c811682ef091c05f863115e621a2091c349022d02a60978357003a21b4054818d021f007449640a9803a029446a87230cc6359430e81170cc204443c680a91385023e047810e814b007431f806281432b2c49f401d82ee048c00e80a107ea005c180822b0ad208742d389c109be04840f185590c262992050c01d02ee02941ec809f024602840c189c10aa61b4408186e30dd6359420f861314f623a2081c4c30dc60e0413a40a1803a040c0bb80a507b2130c07f850d0242048c0d7841f0bc2184c0508a18835f0f64285839d035d06ee55c861315bd06be12b842d0b2503fe09087231b061c6c13a40a582ee0074091823d0242131c39186631b06359438d8275014a184c53d88e901fe020455e40a582ee0074091823d02421c8c6c181030546159c23b82f505e602943658a01131628ba052c2d5038206ac05282ba82ef040c207812282d3178405041238a16007414e818f024606bc08185b505860ca41298301003a062446c858f0a4211a426382270f1a29dc3388d830f821a4452d80950a59048e00e817b003a14840c4810304b200741f6858f098e313c3318d6509e203042a3817708d2048c46c82d30bf504ce09682c08207007408182d702660c04275801d0386184c0dd822b0ad208741c985a7138212fc26f8169114e149444f84850862144438d854108920e244494169849215640b48a4c838704cc18084eb020600740dd822b0ad208741c985a7138212fc26f81c3041612142ac887b05fa0df2105c87d141617f42e541e39572220c1058a188387221c2ac8a1c8377040c0d7c01d02f7142c14e4179858a059a07cc4eb01f105a6213809d02b7030c05e41338206007416b801d02060fd4285829d026608f41ec863102b6184c0c188e882b700740c189108267007408183f50522048644186131169040e0c7810310ca040c130818911a613c4099832d05ba0dd419d8121134e172c3318d650f41040e099812102b6050c1bb822b0b4e0c042758895002e040c0c4842702b2172c225802d108d056e0998121031e0cb413082dd03120dd419d80b502b6226c42a8631108d056e263815b12ba172c3318d650c3a231a0adc24703ca026c5e68aaf02d105663318d831aca1c6c30e8ae50a21040e44d8559149502de081813b016e2572099c01d0ab6)))) (q (q (ReplayFast.packedGroup 6 0xb3c37641bb861607a20dcc04d073506be0d78b3916e506be2ee83bd076e339209dc47307a212f202dc0710199002605281b900b606bc031800902060dc407e868d02fa092418b813b023a05861f8869b032d04ee3498663013607943b986490402058413e813b0bf204c20dcc05b035e174c015837101fa35943de80390eb202e42bb82a8821f00240cb405b835e016c052807d0012040c18b8197026e03f4087829d072605f42fe822e821f016c0528009032e04dc03a810f0206054c054811d03ca026c24c81ba80b7016c0d7c0a5035d016e02d815980ca04de1ac81c104ae04dc55282b904de069c50440658372065a02dc0e503720294099811701ea016c0728133063a030c27c857300ca05641c9829c80b703d41a6811702a6178409180750136079402d81bb8d3e1ab20dcc0a5004106de023877a802f005c29841b3802e10220d8c017133106be00b89a4835b005c4f841a1802e24720cec01711a1066600b89b88303005c457417d802e294a0bdc017130d05de00b887482eb005c4f44171802e27e20b6c017135905ae00b8a5e82d3005c5344167802e21120acc017141d055e00b892a8277005c4e94133802e271a098c01713b504be00b89dc825b005c49c412b802e25c2093c01712b5048e00b89448243005c4b2411d802e25ba08bc0171101045600b88b08213005c44c4105802e21aa081c0171159040600b886281eb005c4c940e5802e28aa06fc01714e901f600b8a7280ef005c4dd404b802e25ca022c885013a284a021ca070067290c3088a44806317a42f58086805f0bcc095402183220026018829d002e02b40c18009058600c40a78149029a000420885d300421984397807503b607442988c5b16362c646808c7719862ddc017804519e6018c3868a4901fa0db4365803319f60efc072894f048a272a019c585053234141128c24806300240a481751382197419c84e7015a000420880d30dd21d24065823d08fe1c941ea4009802e00042088009020a002414e80ad001200c400084110cc200cc010872e8067005c03a85bf0a6207746704031802e00240008411020a002414e8017015a00042088661004201d439785311a422dec67081d50b22073c64f8d1b199600c406f864d18520a6468b40218a0a179c0ab85bf09c2045421986e900ae0a7c1764009802e0004208865d0066269409f823d001205440218527022d002600b89c10066157c0008411134a04fc32e833909ce060c0b581150b76032c2cf802104120afc15e81c505fe034400440338cba270400084110066051c0a580f5022e034c37440338cba2704056804b0672139c0c180010822055c11e811d028a03d406980330dd216ec2c586d50206078407f8109020201f41198076823b27042af80ad00960ce427380010822032c23f88490daa078208ccb6b19ba03945e640338a0a00ca08bc5bb0b36197c23f4075802e01d2089c2990af1043e00b87ba82132dac66c83bb19b9040e00b8553012a1b740814105934a174c14e4103820625bc48489b714e6049c11f4103802e285c4c988e7140a283c05f84250371040616680e101d22d6207fc017147902b60c78191015903ce305890e815b127414e80ad03060cd4000841102ae068428285d304a615ec2d6827113a102b600b80010822060c24e80f30f5602b411b810504c614c42df814b053a174c4d286fa81e7005c24e81830002104414e85d3134a03cc550803901fa092407f8319046903fe00b89db13f605f40b340fd802e26da079c0170ba626942828993138e28a450788e713d202fc2ef831f02aa0d2c13283c3083a245409482a50ce219cc2e086270d66088a01cc0171211000600b80390322000201cc191007102362d185d48073005c4ec818f00c600e4005808d002e17b414e8657033227e40b68908811b00e42f6800b06e20a7201cc18301e603e400b849d067213d42ff85e100722434484896f04960234084809501821b1c1c2408d802e055452f843107c219e4247823d14a500e600b803911cd00ce27381570cba270404680328073005c1a789150cea1d9411e8a0f0072281207cc01714e103ce00b8a73002e29c42ca800b8322002a05bc61113c1002e00580ab814a02a600b89d8814b005c000400b8306002a03fc61114c9017e2318cf4806718ec0d2400b8322002c01985ed00fe0d9414e400b8322005c4848017006601fc5508365063e17b42ef827302aa002c08a80d1136e0304124805f0f7a0b0c4d286710cea0d7432980a512de079418d81b304f209dc2e785b917fd029600b8115066a04140848a53012a2952005c0170bda09cc29885bf14be005c27b815515420d9418f85df04e610c44db80bf0492017c3de82c3134a19c433a835d09961a840688c2504ba25bc0f2844d063606cc20681b7001630e203fc19100fd023e123893e80ff063c0314069802e0ba2031c017144d00ce0c88017136e0644019405f84920cfc49887bc8067005c5388033002e242419c84e70f7a19c432089c1043a1a542a9801714a614ac4b7405b8d2a0402019c18f002e016c11e818f002e00cc02dc191145100ce00b819111ce283c4c986850cea127432980f1128900b60f383590c4a069c12981e706b218941e78033035a0842013cd83063a2c3c0ce80fc803b0d0408e401780be0294031861300b6) (q (ReplayFast.packedGroup 6 0x24e67985ef19e100de0498175006d08a60e786ca844f0b9c627422596e6056c674422382ea054c5b6409f813e02d413080430312042c311421b81ca092c025420d841a30f210ac21501c2085e287837908ca118463e4215842a085c2328467186d085e1f58c02842b30ec62584631811083661a84631809082e14c80da81c7038c06e820b0006083414c8b9c8417038c57b8be50532082a106c0e3000605d45f0420b82b62faa0e2c1c501ba090c2aa81c502ea038c5cf41c5848615540c780d916ba054c5ad418f969a2d3c0a98b5282cf030447441158432015602a800302ea0f546154055985e056c1ea8c368087080c03a811d0406063c08181670086004c2f680fd04161dcc3318d6500aa1984088878d02e101563318d6503662452021c1670416080c03a80430486063c03e80fd04aa0dc408a80df00961dcc33188d91aca0bd417b81c5096613ec02a420b808600e20b3c247040601d408e411582ce095408a408d86e20232000c0010821082644680da8407010c03241ed83da079c057408d89de02340d540438316010c07e81890492018a021c18b031204dc0214201840205e40918b6c84032dc40018ce683fb07f45b8817519d907f60af817916dd07ee27f849a83ef02e400f41818102044208cc84903c1033e067811881d7026c0838180817f02fc075861b0c9e124c12641f182462e520f5c325064621520d7c33f0a310426129802f0211033e0d780cf1aa107a6252865f003d03b604e80c1083a03b432786511aca360c16f891483cb3194628846318c1078e5f48bf108c62ed20edcbef08ca2eca0e8c4d5090106ee116809302be00da0d8c32f0429015e27f8057120906be2318461191106966908d1102a6345a001c3bd0005064e2128002831b1084001417b8776000a0bcc3bf000505de243800282eb0edc001416f876a000a0afc3b30005056e1d8800282a70ebc0014143875a000a09cc30d037504d625d81f68017086c005413394b6184452c412d825a26fc30889bc825b04b43088573121e080c4ba412d92ee12a4488405789aa13fc32a8433162e11641ea800f00ad049e0018399035d048e1dc8002816720fc21980b28047148c01185f4824300ac57a8110807700ec231846118f104666a28d43190211fc232802b0612044208bcc730076119467a41058c8e000a03cc11900f22b8a080c16f016903fe4ae824b142103d6125891881d310cc22184bc81ab136405240818746000a01bc03701022ef40fd8bec810307e40fe8caa80f303a40718bda8087004c2f68656806b13fc219802507e601e2019c347125d000e01a8a450066000c5034035808602044478035146a23c406a80fe810300d447880ff0326020450340d58102281c1f280d50ade290c19285bc806b1fdc07f4033832a03fa001c033133a095c0014033808623c407f85ff006624f401a8950800703fc001818b11e1010e0c580fe800717fc2ab8663006603fc0408003047a10ac2b3888f0b26208c51b400386ca02044e68003008503261cc877b0972196205cc4a50e2502de27f8354815b06943904081868228d40408575111d02060c880fe80ff0f0c15240578ef6057c02b83cb073501f619688d880eb01d4194834901f901d60c4832904be23643038075002601f401c81350e0e0634338817d0b4a0fe203ac0a5015a040a02ec0b900ea1b0c1a0807f0b56008402e88b280ff005c03f818b01e501fe00b80b90d86298c0408a4b0fee01fa040c0b90d860d0401088a300ea298c18f892e80eb005c07a80c910da277c2f88017016e140403a808101e624bc32c89ce8193005c06480f5832a1b0a064c365004102e60ca80168103062c00b407586860cfc4f08bfb12fd01a62f6829c80bf017c09983170209017e189831d022d004e07c80130286029403a821704ae18fc0c18b15023a02a408182a30136169c03480810bb60474015800900c6092c6718bd902922bf46818c79050e017a040c0750c7e0d7c151863301920f5405c4069801201a4040816b0c920a140318d8305ca081a05cc1390d7a11fa03ac18307262c540048075014a03d42fc80b90eb2190415180630ade166c18885a7035a0db42ec86cb0d16360c05d8101099204b40ab88550d12048207ac0a500ea00240e180a90206054c18e80f506da1b2c091807780ee073c025412382e204742a580fc81eb070c03a817501ca03d4093812304ca15cc2f086a8828703e40098b1500c9042e06080c30339004e0528013020f063c010401381f2004c052819705ba09841b08391020e050c2b4822b0e9215f455f4107832e098405a809f01a2041c5cd80c301f9041e07e8247023902ae0158001032d004e07c8189015609cc010806304e6002408381b102b6040c0be85cb1b061b2c325811d02160a3c11580130e9d056e0be841d020603f404e84d102b5041e0be863f0a121b341398107012a05b419b8569045609741b98600820f041c0bb817b09a210740adc24902b5041e3ac85c102f210740834179849203f2083c179020e1242093c0c301e9027e0b6809f024d073e0a98313013612620e2c2d10355042612983c8813f027c04d810880a3014419540a182da028404d887a80a30fbc0288b168387070c07a834d01c9070e1a1833f00ed05b604e85c2820309ec080882302d9011e02388bc8383) (ReplayFast.packedGroup 6 0xb4c1a880a500c2098402180170e2e2ddc67d884902de33ca02ec65f014a01841308043002e042c679815f19f501560bc815f02462df2022c05d01e500d60bc8123170900ce019804b006a0b3c169810e806b00cc01a806904c2029403e85be806b00cc025813f006a212423f89050ba2128c022836f065a028a01ac033027e172415f85d1006a2414251836f008b174405285b8806b04fc15f85d1060e172432f81510236114c2dc85e5026a11c2019c13f09fe0154022883f120a174442483d5001e00d40a8811b0b9200cc2dc4035886613fc09f883f09aa0b3c182814d006a0742022c2d500aa04fc0a8819100d601142c581f6808b21241ea82bf00361744022863880d713fc035884907aa0afc00d85a90c7101ae23f847b0ba218e4252802280ab13fc09f81e90a2e197c23f8b310ba201542c5802280ab04fc32f847f166218e2022c3330065009e167814b0cb60a5417981cb033d002e20c8005085a2c54052800b00ea010c0608239004e040a005c0750086037c09580c101d615b2002c0050de2029400580130bda02ac21684dd0af605cc20c81070206065c12c80750c4211ac256803d05ee0c14543403d8de2010c009811f0176009e6bd811c80170014378842d014a041c05e825911b20bdc0364005800a0644005817301a2055420c80270e8200ac27b80c101022b5c61b803d008a0f0c035841308be1bd437e86bf0cf21344342885a808b00f400580050856284201ec00b004e00ac04080c109ee00143a0817301a21404215841907c219d433987650d6a0414209856f092e127c1e186050a3a17042378125130621c41248227183a097449a4027800a1404215841909f603040138341008a269c1248385113600f43ab80c70aee12c201ec0950856026c01e895c808b001401383e10cea1d9433886c51b0619e406084fb02e60344280842b02aa10641e1879d14ae104c2b783a1018e0bcc17f804510f20e2c42a842f08f604f443283e10cea194c1a080c109f6106412483851182025402a838f041d01160028501018210641e181290b9a0f8433a876509f6295c2b780c705e600cc3388d830f3a194c1a08867049203c41c28855012a00f612e803c806713641b74027800a174c005842b0066009c4c6885b1302265c1a3821f09fa25ea013c0c109f6002c002842b08320d2c0138a13127a023c0508384804f1a1433a87650ce21b1406084fb00160014280842b08320f0c03f80c5082615bc06382f3008a136401340458786221402284d101da056c1ef4033818213ec00285d3001605cc06885010856055420c85df0066216c43d86850786133c1a2807f0ce219d435f88550ade1b143b2842f04ba031c20981c9007a2b1404a815307bd00ce00285d3001610ac1928077131a00cc4c04077800a002c215834b125e284201ec501005e158c2c084b10c09009e36680ca80170654002c043014a041c00280ab02e611d403a809f04c20304068800b09ba306c56683e705c60a2c0408741183900160558173070e001403a8077032d00160558419085a0f4c00585df01820e1c21e8155008601dc08181eb09a635ec05285a10342055c27d8099012e0d2c342827f0ce200146c18d6b004e1e2c36f803d072a14bc2f940778dd20002005c0c10156106400984550ba604ac0cc816909f6091c1a5800b0456040a025c0f50312012c14e80f909be087431b80a90012018c08e8043030604dc1a1810301fa08a4325404b853a03e426f821d0c6e0024072804b0436060c08181370386081c03b812e81f30624034c0ab01f201a400940f980c602ac05280430042017c0ac80a90012070c081836d0d96360c411816a815702ac07c85ed02ee0984085c043014a005c25040ab8216045c055417781f217b4085811102ee05aa07cc01301f215142c3857f138201f405e410b8216174c009410b814a17b40c2850517f609842df8017022e0344021810b184906162e98107030a040a07ac18901ea02f20c2c06302e205ac22380a8822f06240528043004202f400985ed02060024031865702d606bc05440f5830e029407a403b8076045a07ac1850041023e07a808e847306440528106846f000c5f1422d845a34ba11acd0119e6054c6754233846608d45c28153171908d60ba80031a5108ce69a8d4302b62e62118cc211836054c60e422f845e34ac5bf81751a4508be117800302b634e2117cb8702a62e3a112c22519dd08b65c980031a9508065b180031889073e5ca816f1a7d06760ce8b8b172a054c5c1419d833a34c40ba8d26833b000c0ad8d3e828305ec0bc8d308187030c25284d509c203bc0cb40c38186128c2528021027e11ec1ea801b02630b540a840ef8e6a050206ac1d90529030e05284d5094a04fc251847d01aa145426b80ef0c7211ec0618131033a21240cf419d83160d6415a8731016a0dfa0b0c20119d233dc0bd8b72826304fc167884903aa14d2077c0a5027e07a2061c4db014902f6061810301de06340528203032e24dc05d817d09a2027437380bd026103be0cb86cd0d35030e1d48161031a040c03180a50012080c077815704f6026c0618d810d3103be10180090206018c18b80ef06da0cfc07e40ef80c61b2436586cf1aca194c1f0811d0406018c081809b039e03bc540819c835f0c5c41180fd1b0606ba115c09b0709))) (q (q (ReplayFast.packedGroup 6 0x2745d240278b16169c03f80f30d8600140964021808600fc004806100be00842df8026808702dc08d80690866115c00b806b01661bcc2cd83830bad00de21a859b012d0036322805b01b5000e0068037000605bc0ba8d46800700dc001800d1a7605e40e74037801a000c5c58b9102be073a006c003033a000c0068043043201741c78591006e084c03a895c808708645f6817517e90036001805f033a08645aa805d073616444468b7501b22d8a001c74100d60a641ea800d0402010c04d85910aaa000c5aa80d916e9026e1ea809b047202c204dc00d05320f543a0806b00ba010e055804b0086026a055c387028207c204dcb9100062012021c043007202c2006c0ab015a1144006874107aa003c3bd809b07ce0092055c0ad00ba02bc05540ad815602a41ea8299015a30c2057c1411a5902b611c80b101ae2f9a055cb83015200e454d800d0e820f54035800f0ef6026c1f3804a815306f41cd403d822200f4090409f8026002a04cc1f300e5021e03480390e9901d611c816c80c7063402781d900b2077c01a800900c2051c0a5802b03ca02046918d39088a1a3a00fc0ab003d0156027809503a600e4025807500c601ac2c6857f00ce021c02a823b0102026469c8cef01c230da04cc123088230d204ac039080612bc0254055810e020402a408780ea159c0884085812a052c04f40559a4600e4027804b00ea12bc031858d0132019c67280e11855013e1178055045e013c5c081431711013e117816f02f63492014c087034e07ba004c0ad002e020c042814700d6162c2c283d500120aac014804f0a9102961b5808f817223a2010c0a5004a00840de877a804302f416d803f004a02a411c806b015e161c12e81d5009601cc2538101011e15442a480330042064c0b6823707ad023e1ed8a99028a18e404740af817a029400b80a9015e1bfc39881e70cc902be05e80a508a202a411c806b017e06d406180b5015e100405d40c3814a02f410540bf85b6046205ec65f014b02fc01280a900d600fc05e804b012a02942538479029218e425882930a6d02f601f80bf017a09a401280a900d603140df86390bae0aac21c8149028e04f41028297052a030c01481d5045e005405d819301fd0316035809508f1030e03584730c720a543a580bb0a3502fe0a280a4817b04fc05240bb807205746c740b9942203b444140b78866027a054c0a9015b051c035817f009502a6054805f00d616340398025015902a60358073004a15fc2c6803f0152018411c80b70ac615240198193045e1cec42483d502a21cc400d40b780d601cc012858d016a01e4306816101fe0dac0c9819b17c502b657d8209073d02a601f8149029e017c0358025011e01cc1cc863905b6009e022822d004e2e640bd8d34806b02a4056815f006902b668481531a2502ae055815f02463392055cced02a6339a054cd151a32050c685401f99de33dc0a18ce88013007c00440a78b520022052c1f70011028e067800881430744004409f8e3e002204dc1fb0011015e02b80088133171c00440978956002204ac0b90011024e064800880a30144004408f816e002201fc03f001101fe390800880fb1bc400440778fee002203ac88b001101ce32c800880db24f4004406b89fe0022034c4d500110196280800880c7140c0044061832a002202fc18b0011017621580088097145c00440498a2a0022023c5130011010e26d8008807b1364004403989ae002201ac1231a0d009601280088043064c56a4015844a00541118ce4802b0894111800316dd004e0fe8b7302de33ba005ccf70e8207f2004c009002a002c0094015809200e2009c0430026011c0048261031a005c3a0818119d9004e02480390026005401081b3122a19c46c18239006a040a010c009002617b40108353002a029413080ab0af611ac31084ad094608e4081830506ea0bdc0c6803c8093062400440218012062401c802101fa0d2c00985df02aa0054052817109f6047405480fb0c59008611c8049012a0024130800b02e6011c06880c10206010c46c8c1f062200840048261008605e4610404980120984005817301a2030406d865f0086307c60e815f1841011e03080088043165c05f8198802b01d4004c0a500c6008402f810304060024087804b002617b402386cb1b061e7401a83fb02fa097404a83f90ad60a743ac83f10de600540398093010200aa023c04b06da195c0d640358ee6047200fc43b003d00ce0998a10804f00d41164017804e00cc2198017008e03bc02483a6808f00cc27f865900a1009e019801700ba011c013819509fe062c11c85d302c6196438a80ad008a053c32f80170066069403285910469019603d841906d61ccc0b388e9074a28ba02ec2390096065c024c00b0071011e02e80170a2a08e403282d5027e054427f818b002e0f5400f84b5096e03dc32c8591008e012444681c5024d019602e80170066058c0e0810d0b0a162c027808680bb005c27f818b047204fc02e814d003619ec0688659073202c422085910b161554032860d173a000c5a34065849e06c202ec13f0261005e09f801700ba13fc0fb85170cbe030a02ec0170096019200bc5d30066058c09f835105a6065403a80170866098402183750e2e153c42486bb094612bc22b845b0c12052c0d1861f03fa14a4053401780ba) (ReplayFast.packedGroup 5 0x18401580090732063400d4009800a000c030802b001201cc0f9858d029e027c011804f00be036c073888d00361dea002c061000a007c001802b0012002c2c682570126017c03480d1009601940f98609031a006400e400b803e0024001800d0e8e0e3c03b8643001607d4029811b003209aa005c009003e00341c78025000602642b5818d004e002a006c0250042000c000800903c2004c0dd821302da017c4ae80390019004e004801f0042009400980590006017c00581f9004e15ac104839a804f01e41b589468027039c00940258042007c001802b03ba1c540db8077028e052c00c821701ce00ea010c009004607640e981dd0041008e011802517d205d45a8402582f2057c5a7402397e22fac0b78b528043007c001802b0012078438a81b700ee051c0a581e3003200841468bea8043057c0ed401f80061d04027803503ba007c027807b00120254001800100be029200ec441012100260048041000a00743bd80550012010400e877b000a000c00081dd003e077c01a8061016a01b4088818d00c60204691836b03350076004801d0e2a021200ec009000601dc010801d02960062010c00507fe015200ec009028e001400481dd00c2000c03481210076000c002800900be019c10a802a801306340018005009e021c0698121001201dc026877b00be006c00e8021003202442208257013e020406e8b868043006c0a2820d042e176c2ea85a30356110200ec07700be000c000808903521a9c03782170bb601c418385c9005a034200dc14d0292085c00cc0370ba9005e11d816503da073410840098372013a002c741000701ac039823900120014001801700a201ac2198069027200941c7870f01420864008820f05f20bec14f80a901d204ec02b400580120184012841900be161402880190c6e006c03e80050882243c11088470dce23ea00dc0170d7a01ac0594019802e01ac00c86bd016500661c186f3099900261cc8003801200842c5804300d6006402480030bea008c2ce859b08f1000e00c804300d6000c31c854d0b6d000e01080610032162c00182330bde28b4021802100ba162c2c88019000608cc2f7805f024e08e400b801d06d2243c459892f14b10066010823900ba0f54058858b00c2017c00c80a7011601741ea80b10b0a164408982990036088400283d501620a64019816d0182038c5a3401b80ba009c002838d0035009e019816d003711045cd40198042012402f8061047201741ea80b1003216142c881130e760a642c58003008601ac00d81510586075c1098451004e00fc2fa80230a461d242ce82f9112100fe02f82390b7e07fc4ae88550882)) (q (ReplayFast.packedGroup 3 0x2400180050e821644000805d011e001c0688441001a0924118400780be00142c885850b16000c000805d0016001c3068213005e07341e74007800a017400180010b1616142c887410012017c005801300fa00c40248047031e077c0a3814b0106074c388808d000e178c2ed84bd00520bcc21a859d01aa148c02280a28027042411d860d03a6063a005c0b501621a9c005400d90ca234c07689a68017005c0f381650ea9002600180050e821644000805d00f6005400480b100be1a9c06e8114801301ec002859100061d040718014800b000c3a08005029e013c004806500ee012c0348398801300140a7804f0006) (ReplayFast.packedGroup 1 0x14001858b007a001402e80070736004402f800f019a16441c7858b0432084c38a80030e8200043068081038e2e7a003c05f00c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24189 : (runProg 6 (evenMask 217) (s24189,get4 s24189 0) p24189).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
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
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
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
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [12] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 57] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h8 h20 h39 h60 h64 h72 h76 h80 h84 h103 h108 h116 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u120 (R u116 (R u84 Z2661 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2667 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2672 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2673 84) 116) 120)
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s24189 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4588 u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1116,(R (R Z5706 u60 60) u124 124),Z1116,Z1116⟩,⟨Z1971,Z7056,Z1971,Z1971⟩,(R u64 Z3216 64)⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z5143,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1323,Z5978,Z1323,Z1323⟩,⟨(R Z2240 u108 108),Z7367,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3493⟩,⟨⟨Z476,(R (R Z5295 u60 60) u124 124),Z476,Z476⟩,⟨(R u93 Z1491 93),Z6416,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2411 109),(R Z7670 u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3708⟩,⟨⟨Z776,Z5521,Z776,Z776⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6841 u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u120 Z2869 120),Z4170⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4702,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1158,(R (R Z5740 u60 60) u124 124),Z1158,Z1158⟩,⟨(R u39 (R u8 Z2037 8) 39),(R Z7111 u108 108),(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,Z3319⟩,⟨⟨Z267,Z5173,Z267,Z267⟩,⟨Z1368,Z6030,Z1368,Z1368⟩,⟨(R u45 Z2312 45),Z7522,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3540⟩,⟨⟨Z510,Z5429,Z510,Z510⟩,⟨(R u29 Z1508 29),Z6500,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2494 49),(R Z7715 u108 108),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3763⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5552,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1765,Z6893,Z1765,Z1765⟩,(R u113 Z2933 113),Z4319⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5064,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1200,(R Z5782 u100 100),Z1200,Z1200⟩,⟨Z2140,Z7149,Z2140,Z2140⟩,Z3352⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z5215,(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1411,Z6094,Z1411,Z1411⟩,⟨(R u45 Z2330 45),(R Z7571 u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3591⟩,⟨⟨Z557,Z5457,Z557,Z557⟩,⟨(R u29 Z1556 29),Z6610,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2590 49),(R Z7778 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3850⟩,⟨⟨(R u84 Z967 84),Z5586,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1871,(R Z6952 u108 108),Z1871,Z1871⟩,Z2999,Z4404⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5109,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u120 (R u84 Z1245 84) 120),Z5846,(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,⟨Z2197,Z7257,Z2197,Z2197⟩,Z3427⟩,⟨⟨(R u8 Z363 8),Z5259,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u29 Z1469 29),Z6156,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2362 109),Z7640,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3642⟩,⟨⟨(R Z692 u16 16),Z5480,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1594 93),(R Z6741 u108 108),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u120 Z2763 120),Z3881⟩,⟨⟨(R u84 Z1036 84),(R (R Z5651 u60 60) u124 124),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1947,Z6992,Z1947,Z1947⟩,(R u45 (R u29 Z3121 29) 45),Z4510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4611 u60 60) u124 124),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1121,(R Z5716 u100 100),Z1121,Z1121⟩,⟨(R u39 Z1983 39),Z7066,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u65 Z221 65),(R Z5150 u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1342,Z5988,Z1342,Z1342⟩,⟨Z2247,Z7395,Z2247,Z2247⟩,Z3500⟩,⟨⟨(R Z483 u12 12),(R (R Z5304 u60 60) u124 124),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1495 93),Z6450,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2424 109),Z7689,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3719⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z5529 u60 60) u124 124),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1723,(R Z6849 u108 108),Z1723,Z1723⟩,(R u120 Z2876 120),Z4186⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4722 u60 60) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1172,Z5745,Z1172,Z1172⟩,⟨(R u8 Z2048 8),Z7125,(R u8 Z2048 8),(R u8 Z2048 8)⟩,Z3324⟩,⟨⟨Z290,(R (R Z5180 u60 60) u124 124),Z290,Z290⟩,⟨Z1380,Z6050,Z1380,Z1380⟩,⟨(R u109 Z2316 109),(R Z7532 u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3547⟩,⟨⟨(R Z534 u12 12),Z5437,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1528 93),Z6536,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2518 113),Z7738,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3773⟩,⟨⟨Z883,Z5557,Z883,Z883⟩,⟨(R (R (R Z1814 u100 100) u103 103) u115 115),Z6907,(R (R (R Z1814 u100 100) u103 103) u115 115),(R (R (R Z1814 u100 100) u103 103) u115 115)⟩,Z2953,Z4334⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5072,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u8 Z1209 8),Z5797,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2157,(R Z7155 u108 108),Z2157,Z2157⟩,Z3372⟩,⟨⟨Z343,Z5221,Z343,Z343⟩,⟨(R (R Z1435 u20 20) u60 60),Z6118,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u45 Z2334 45),(R Z7581 u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3614⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z5463,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1566 29),Z6719,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2713 113),(R Z7799 u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3856⟩,⟨⟨(R Z988 u115 115),(R (R Z5605 u60 60) u124 124),(R Z988 u115 115),(R Z988 u115 115)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6963,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,(R Z3020 u60 60),Z4416⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5118,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1286 93),Z5855,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2210,Z7312,Z2210,Z2210⟩,Z3455⟩,⟨⟨(R u8 Z372 8),(R (R Z5265 u60 60) u124 124),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u29 Z1475 29),(R Z6206 u108 108),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2382,(R Z7645 u108 108),Z2382,Z2382⟩,Z3651⟩,⟨⟨Z696,Z5494,Z696,Z696⟩,⟨(R u64 Z1621 64),(R Z6811 u108 108),(R u64 Z1621 64),(R u64 Z1621 64)⟩,(R u120 Z2775 120),Z3889⟩,⟨⟨(R u93 Z1076 93),Z5658,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1954,Z7001,Z1954,Z1954⟩,(R u109 (R u93 Z3150 93) 109),(R (R Z4541 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4663 u60 60) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1143,(R (R Z5722 u60 60) u124 124),Z1143,Z1143⟩,⟨(R u39 Z1998 39),Z7097,(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R u64 Z3268 64)⟩,⟨⟨(R u65 Z233 65),(R Z5155 u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1355,Z5996,Z1355,Z1355⟩,⟨(R (R Z2268 u12 12) u60 60),Z7504,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,Z3506⟩,⟨⟨(R u76 Z496 76),(R (R Z5311 u60 60) u124 124),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1500,Z6462,Z1500,Z1500⟩,⟨(R Z2457 u16 16),Z7694,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3735⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z5536,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1735,Z6858,Z1735,Z1735⟩,(R u120 (R u116 Z2885 116) 120),Z4206⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4727 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1186,Z5752,Z1186,Z1186⟩,⟨(R u45 Z2084 45),Z7132,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3328⟩,⟨⟨(R Z295 u72 72),Z5186,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1386,Z6056,Z1386,Z1386⟩,⟨(R u109 Z2320 109),Z7542,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3572⟩,⟨⟨(R u76 Z541 76),Z5442,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1532 93),Z6550,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2529 49),(R Z7749 u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3816⟩,⟨⟨(R u84 Z920 84),Z5572,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1822,Z6922,Z1822,Z1822⟩,Z2979,(R (R Z4359 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5096,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1229,Z5806,Z1229,Z1229⟩,⟨Z2179,Z7180,Z2179,Z2179⟩,Z3393⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z5230,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u84 Z1444 84),Z6126,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2338 45),(R Z7598 u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3618⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R (R Z5470 u60 60) u100 100) u124 124),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1580 93),Z6723,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2731,(R Z7830 u108 108),Z2731,Z2731⟩,Z3868⟩,⟨⟨(R u116 (R u84 Z1024 84) 116),Z5624,(R u116 (R u84 Z1024 84) 116),(R u116 (R u84 Z1024 84) 116)⟩,⟨(R Z1920 u103 103),Z6974,(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z3041,(R (R Z4458 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5129,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1304,(R (R Z5866 u60 60) u124 124),Z1304,Z1304⟩,⟨Z2229,Z7333,Z2229,Z2229⟩,Z3462⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R (R Z5274 u60 60) u100 100) u124 124),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u29 Z1483 29),Z6288,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2386 45),Z7655,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3677⟩,⟨⟨Z722,Z5501,Z722,Z722⟩,⟨(R u80 Z1640 80),Z6821,(R u80 Z1640 80),(R u80 Z1640 80)⟩,Z2805,Z4134⟩,⟨⟨(R u93 Z1088 93),Z5674,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1961,(R Z7009 u108 108),Z1961,Z1961⟩,(R u64 Z3171 64),Z4546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4684 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1147,(R (R Z5735 u60 60) u124 124),Z1147,Z1147⟩,⟨Z2030,Z7107,Z2030,Z2030⟩,(R u64 (R (R Z3286 u56 56) u60 60) 64)⟩,⟨⟨(R u8 Z258 8),Z5160,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1359,Z6010,Z1359,Z1359⟩,⟨(R u45 Z2300 45),Z7513,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3531⟩,⟨⟨(R u76 Z500 76),Z5422,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1504 29),Z6481,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2490 49),(R Z7705 u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3758⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5545 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z6866 u108 108),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,Z2916,Z4247⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5059,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1196,(R Z5774 u100 100),Z1196,Z1196⟩,⟨(R u109 Z2121 109),Z7142,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3337⟩,⟨⟨(R Z299 u72 72),Z5209,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1407,Z6070,Z1407,Z1407⟩,⟨(R u109 Z2324 109),(R Z7548 u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3582⟩,⟨⟨(R u76 Z545 76),Z5449,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1536 93),(R Z6574 u108 108),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2586 49),(R Z7769 u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3823⟩,⟨⟨(R Z934 u114 114),Z5579,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨Z1829,Z6927,Z1829,Z1829⟩,(R (R Z2994 u114 114) u124 124),Z4378⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5103,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u120 Z1236 120),(R (R Z5814 u60 60) u124 124),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R Z2184 u108 108),(R Z7231 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3413⟩,⟨⟨(R u8 Z356 8),Z5253,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u76 Z1451 76),Z6138,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2358 109),Z7633,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3635⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5475,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1590 93),Z6737,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R Z2755 u56 56),Z3877⟩,⟨⟨(R u116 (R u84 Z1031 84) 116),(R (R Z5644 u60 60) u124 124),(R u116 (R u84 Z1031 84) 116),(R u116 (R u84 Z1031 84) 116)⟩,⟨Z1937,Z6980,Z1937,Z1937⟩,(R (R Z3049 u115 115) u124 124),Z4494⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5138 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1311,Z5954,Z1311,Z1311⟩,⟨(R Z2236 u108 108),Z7341,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3467⟩,⟨⟨Z455,Z5280,Z455,Z455⟩,⟨(R u93 Z1487 93),Z6382,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7662,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3684⟩,⟨⟨(R Z747 u16 16),Z5508,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6831,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u120 Z2817 120),Z4146⟩,⟨⟨Z1107,(R (R Z5699 u60 60) u124 124),Z1107,Z1107⟩,⟨Z1966,Z7041,Z1966,Z1966⟩,(R Z3207 u128 128),(R Z4570 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4602,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1117,(R Z5711 u100 100),Z1117,Z1117⟩,⟨Z1972,Z7059,Z1972,Z1972⟩,Z3237⟩,⟨⟨(R u84 (R u76 Z175 76) 84),(R (R Z5145 u60 60) u124 124),(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1329,Z5980,Z1329,Z1329⟩,⟨Z2241,(R Z7370 u108 108),Z2241,Z2241⟩,Z3495⟩,⟨⟨Z478,(R (R Z5300 u60 60) u124 124),Z478,Z478⟩,⟨(R u93 Z1492 93),Z6430,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2412 109),(R Z7671 u108 108),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3715⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z5523,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6843,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u120 Z2870 120),(R (R Z4178 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4704,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1161,Z5741,Z1161,Z1161⟩,⟨(R u39 (R u8 Z2039 8) 39),Z7113,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,Z3320⟩,⟨⟨Z272,(R (R Z5175 u60 60) u124 124),Z272,Z272⟩,⟨Z1369,Z6034,Z1369,Z1369⟩,⟨(R u109 Z2313 109),Z7523,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3542⟩,⟨⟨Z512,Z5432,Z512,Z512⟩,⟨(R u29 Z1509 29),Z6514,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2496 49),Z7733,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3764⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5553,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u39 Z1770 39),(R Z6894 u108 108),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u113 Z2934 113),Z4322⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5067,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1201,(R (R (R Z5786 u60 60) u100 100) u124 124),Z1201,Z1201⟩,⟨Z2150,Z7150,Z2150,Z2150⟩,Z3355⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z5216,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1413,Z6102,Z1413,Z1413⟩,⟨(R u45 Z2331 45),Z7575,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3594⟩,⟨⟨Z564,Z5458,Z564,Z564⟩,⟨(R u29 Z1557 29),(R Z6634 u108 108),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2591 49),(R Z7779 u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3852⟩,⟨⟨(R u84 Z968 84),(R (R Z5595 u60 60) u124 124),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6954,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z3015,(R (R Z4410 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5110,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1254,(R (R Z5850 u60 60) u124 124),Z1254,Z1254⟩,⟨Z2198,(R Z7258 u108 108),Z2198,Z2198⟩,Z3451⟩,⟨⟨(R u8 Z365 8),Z5261,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u29 Z1470 29),Z6182,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2363 109),Z7641,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3644⟩,⟨⟨(R Z693 u16 16),Z5488,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1595 93),Z6743,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u120 Z2764 120),Z3885⟩,⟨⟨Z1042,Z5652,Z1042,Z1042⟩,⟨Z1948,Z6993,Z1948,Z1948⟩,(R u45 (R u29 Z3124 29) 45),Z4518⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4618,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1133,Z5718,Z1133,Z1133⟩,⟨(R u39 Z1984 39),Z7083,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u65 Z226 65),(R Z5151 u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1349,Z5990,Z1349,Z1349⟩,⟨Z2253,Z7493,Z2253,Z2253⟩,Z3501⟩,⟨⟨(R u76 Z486 76),Z5305,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1496 93),Z6454,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2435,(R Z7690 u108 108),Z2435,Z2435⟩,Z3722⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z5532 u100 100),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1729,Z6851,Z1729,Z1729⟩,(R u120 (R u116 Z2878 116) 120),Z4194⟩⟩,⟨⟨⟨Z35,(R (R Z4723 u60 60) u124 124),Z35,Z35⟩,⟨Z1180,Z5746,Z1180,Z1180⟩,⟨(R u120 Z2070 120),Z7128,(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3325⟩,⟨⟨Z292,Z5182,Z292,Z292⟩,⟨Z1382,Z6053,Z1382,Z1382⟩,⟨(R u109 Z2317 109),Z7534,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3563⟩,⟨⟨(R Z536 u12 12),Z5438,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1529 93),Z6538,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2519 113),(R Z7741 u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3810⟩,⟨⟨(R Z906 u20 20),Z5558,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1817 u103 103) u115 115),Z6909,(R (R Z1817 u103 103) u115 115),(R (R Z1817 u103 103) u115 115)⟩,Z2965,Z4336⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5090,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u8 Z1215 8),(R (R Z5799 u60 60) u124 124),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2159,(R Z7156 u108 108),Z2159,Z2159⟩,Z3373⟩,⟨⟨(R Z347 u72 72),Z5224,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z6121,(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u45 Z2335 45),Z7585,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3615⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z5464 u100 100),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1567 29),Z6720,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2714 113),(R Z7800 u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3857⟩,⟨⟨(R u84 Z1018 84),(R Z5612 u100 100),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u109 Z1905 109),Z6966,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z3023 u60 60),Z4418⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5122,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1287 93),Z5856,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2211,Z7320,Z2211,Z2211⟩,Z3456⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z5266,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u29 Z1476 29),Z6214,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2383 45),Z7649,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3671⟩,⟨⟨(R u80 Z708 80),(R (R Z5496 u60 60) u124 124),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u64 Z1624 64),Z6818,(R u64 Z1624 64),(R u64 Z1624 64)⟩,(R u120 Z2776 120),Z4122⟩,⟨⟨(R u93 Z1077 93),(R (R Z5660 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1956,(R Z7002 u108 108),Z1956,Z1956⟩,(R u109 (R u93 Z3151 93) 109),(R (R Z4542 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4664 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1144,Z5723,Z1144,Z1144⟩,⟨(R u39 Z1999 39),Z7098,(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R u64 Z3274 64)⟩,⟨⟨Z244,(R Z5156 u100 100),Z244,Z244⟩,⟨Z1356,Z5998,Z1356,Z1356⟩,⟨(R u45 Z2297 45),(R Z7505 u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3527⟩,⟨⟨(R u76 Z497 76),Z5312,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u29 Z1501 29),(R Z6466 u108 108),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2470 80),Z7697,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3738⟩,⟨⟨(R u80 Z819 80),Z5537,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1736,Z6860,Z1736,Z1736⟩,(R (R u120 Z2890 120) u128 128),Z4210⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4728 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1191,(R Z5755 u100 100),Z1191,Z1191⟩,⟨(R u109 Z2110 109),Z7133,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3331⟩,⟨⟨(R Z296 u72 72),(R (R Z5190 u60 60) u124 124),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1388,Z6058,Z1388,Z1388⟩,⟨(R u109 Z2321 109),Z7543,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3575⟩,⟨⟨(R u76 Z542 76),Z5443,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1533 93),Z6564,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2530 49),(R Z7750 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3817⟩,⟨⟨(R u84 Z921 84),(R (R Z5574 u60 60) u124 124),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1823,Z6923,Z1823,Z1823⟩,Z2982,(R (R Z4360 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5097,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u120 Z1231 120),(R (R Z5808 u60 60) u124 124),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2181,Z7207,Z2181,Z2181⟩,Z3395⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z5232 u60 60) u124 124),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u76 Z1445 76),Z6130,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2339 45),(R Z7605 u108 108),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3620⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5471 u100 100),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1581 93),(R Z6724 u108 108),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2734,Z3873⟩,⟨⟨(R u116 (R u84 Z1025 84) 116),Z5633,(R u116 (R u84 Z1025 84) 116),(R u116 (R u84 Z1025 84) 116)⟩,⟨Z1924,(R Z6975 u108 108),Z1924,Z1924⟩,Z3044,(R (R Z4459 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5132,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1307,(R (R Z5867 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2231,Z7334,Z2231,Z2231⟩,Z3463⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z5276 u100 100),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u93 Z1484 93),Z6354,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7657,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3680⟩,⟨⟨Z724,Z5502,Z724,Z724⟩,⟨(R u80 Z1644 80),(R Z6822 u108 108),(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u39 Z2807 39),Z4136⟩,⟨⟨Z1091,(R (R Z5677 u60 60) u124 124),Z1091,Z1091⟩,⟨Z1962,Z7011,Z1962,Z1962⟩,Z3183,Z4550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4698 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1148,Z5736,Z1148,Z1148⟩,⟨(R u39 Z2032 39),Z7108,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u64 (R Z3287 u60 60) 64)⟩,⟨⟨(R u8 Z261 8),(R (R Z5162 u60 60) u124 124),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1360,Z6012,Z1360,Z1360⟩,⟨(R u45 Z2303 45),Z7514,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3533⟩,⟨⟨(R u76 Z501 76),Z5425,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1505 29),Z6483,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2491 49),Z7709,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3759⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5546 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6889,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R u113 Z2921 113),Z4314⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5060,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1197,(R (R (R Z5776 u60 60) u100 100) u124 124),Z1197,Z1197⟩,⟨(R u109 Z2122 109),Z7143,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3339⟩,⟨⟨Z300,Z5211,Z300,Z300⟩,⟨Z1408,(R Z6074 u108 108),Z1408,Z1408⟩,⟨(R u109 Z2326 109),Z7567,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3583⟩,⟨⟨(R u76 Z546 76),(R (R Z5451 u60 60) u124 124),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1553,(R Z6576 u108 108),Z1553,Z1553⟩,⟨(R u49 Z2587 49),Z7771,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3830⟩,⟨⟨Z936,Z5580,Z936,Z936⟩,⟨Z1831,Z6947,Z1831,Z1831⟩,(R (R Z2996 u114 114) u124 124),(R Z4384 u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5104,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1238 84),(R (R Z5815 u60 60) u124 124),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R Z2185 u108 108),Z7235,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3415⟩,⟨⟨(R u8 Z357 8),(R (R Z5255 u60 60) u124 124),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u84 (R u76 Z1453 76) 84),(R Z6142 u108 108),(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u109 Z2359 109),Z7634,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3637⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5476,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1591 93),Z6738,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R Z2756 u56 56),Z3878⟩,⟨⟨(R u116 (R u84 Z1033 84) 116),Z5645,(R u116 (R u84 Z1033 84) 116),(R u116 (R u84 Z1033 84) 116)⟩,⟨Z1940,Z6984,Z1940,Z1940⟩,(R (R Z3050 u115 115) u124 124),(R (R Z4502 u60 60) u124 124)⟩⟩,⟨⟨⟨Z141,Z5139,Z141,Z141⟩,⟨Z1315,Z5958,Z1315,Z1315⟩,⟨(R Z2237 u108 108),(R Z7355 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3488⟩,⟨⟨Z459,(R (R Z5282 u60 60) u124 124),Z459,Z459⟩,⟨(R u93 Z1488 93),Z6386,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7664,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3686⟩,⟨⟨(R Z748 u16 16),Z5510,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6836,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u120 Z2822 120),Z4148⟩,⟨⟨Z1108,Z5700,Z1108,Z1108⟩,⟨Z1967,Z7044,Z1967,Z1967⟩,(R Z3208 u128 128),(R (R (R Z4578 u60 60) u100 100) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4604,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1118,(R Z5712 u100 100),Z1118,Z1118⟩,⟨Z1974,Z7060,Z1974,Z1974⟩,(R Z3258 u128 128)⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z5146,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1330,Z5982,Z1330,Z1330⟩,⟨Z2243,Z7375,Z2243,Z2243⟩,Z3496⟩,⟨⟨(R Z480 u12 12),Z5301,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u93 Z1493 93),Z6434,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2420 109),Z7682,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3716⟩,⟨⟨(R u80 Z806 80),Z5526,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6845,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u120 (R u116 Z2872 116) 120),(R (R Z4179 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4706,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1167,Z5742,Z1167,Z1167⟩,⟨(R u8 Z2043 8),Z7115,(R u8 Z2043 8),(R u8 Z2043 8)⟩,Z3322⟩,⟨⟨Z281,Z5176,Z281,Z281⟩,⟨Z1370,Z6038,Z1370,Z1370⟩,⟨(R u109 Z2314 109),(R Z7524 u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3543⟩,⟨⟨Z531,(R Z5433 u100 100),Z531,Z531⟩,⟨(R u29 Z1510 29),Z6528,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2505 49),(R Z7734 u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3765⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5554,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1789,Z6898,Z1789,Z1789⟩,Z2942,Z4326⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5068,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1203,(R (R (R Z5787 u60 60) u100 100) u124 124),Z1203,Z1203⟩,⟨Z2151,(R Z7153 u108 108),Z2151,Z2151⟩,Z3357⟩,⟨⟨(R u39 Z320 39),Z5217,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1414,Z6106,Z1414,Z1414⟩,⟨(R u45 Z2332 45),Z7576,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3595⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5459,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1564 29),Z6674,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2682 49),Z7794,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3853⟩,⟨⟨(R u84 Z970 84),Z5599,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u45 Z1879 45),Z6956,(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z3018,(R (R Z4411 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5112 u60 60) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1255 29),(R (R Z5851 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2199,(R Z7265 u108 108),Z2199,Z2199⟩,Z3452⟩,⟨⟨(R u8 Z366 8),Z5262,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u29 Z1473 29),Z6186,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2364 109),Z7643,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3647⟩,⟨⟨(R Z694 u16 16),Z5489,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1606,Z6798,Z1606,Z1606⟩,Z2770,Z3887⟩,⟨⟨(R u29 Z1044 29),Z5654,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1950,(R Z6994 u108 108),Z1950,Z1950⟩,(R u109 (R u93 Z3141 93) 109),Z4534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4619,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1140,Z5719,Z1140,Z1140⟩,⟨(R u39 Z1989 39),Z7087,(R u39 Z1989 39),(R u39 Z1989 39)⟩,Z3263⟩,⟨⟨(R u65 Z227 65),(R Z5152 u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1353,Z5992,Z1353,Z1353⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z7494 u108 108),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,Z3503⟩,⟨⟨(R u76 Z488 76),Z5306,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1497 93),Z6458,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u64 Z2441 64),Z7692,(R u64 Z2441 64),(R u64 Z2441 64)⟩,Z3726⟩,⟨⟨(R u80 Z813 80),Z5533,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1730,Z6853,Z1730,Z1730⟩,(R u120 (R u116 Z2879 116) 120),Z4196⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4724 u60 60) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1181,(R (R Z5750 u60 60) u124 124),Z1181,Z1181⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z7129,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,Z3326⟩,⟨⟨Z293,(R (R Z5184 u60 60) u124 124),Z293,Z293⟩,⟨Z1383,Z6054,Z1383,Z1383⟩,⟨(R u109 Z2318 109),(R Z7539 u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3566⟩,⟨⟨(R Z537 u12 12),(R (R Z5440 u60 60) u124 124),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1530 93),(R Z6542 u108 108),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),Z7743,(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,Z3811⟩,⟨⟨(R Z907 u20 20),Z5567,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1819,Z6912,Z1819,Z1819⟩,(R Z2967 u60 60),Z4350⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5091,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1223 u20 20) u56 56),Z5801,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2161,Z7175,Z2161,Z2161⟩,Z3375⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5226,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),Z6122,(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R u45 Z2336 45),(R Z7590 u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3616⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z5467 u100 100),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1568 29),Z6721,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2719 113),(R Z7801 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3861⟩,⟨⟨(R u116 (R u84 Z1019 84) 116),(R (R (R Z5614 u60 60) u100 100) u124 124),(R u116 (R u84 Z1019 84) 116),(R u116 (R u84 Z1019 84) 116)⟩,⟨(R u109 Z1906 109),Z6971,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z3037,Z4422⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5124 u60 60) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1292 93),(R (R Z5860 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2212,Z7323,Z2212,Z2212⟩,Z3458⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z5267,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u29 Z1477 29),Z6246,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7652,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3672⟩,⟨⟨(R u80 Z711 80),Z5498,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R Z1627 u16 16),Z6819,(R Z1627 u16 16),(R Z1627 u16 16)⟩,Z2780,Z4130⟩,⟨⟨(R u93 Z1082 93),Z5661,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1957,Z7004,Z1957,Z1957⟩,Z3158,(R (R Z4543 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4671,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1145,Z5724,Z1145,Z1145⟩,⟨(R u39 Z2001 39),Z7099,(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u64 Z3280 64)⟩,⟨⟨Z247,Z5158,Z247,Z247⟩,⟨Z1357,(R Z6002 u108 108),Z1357,Z1357⟩,⟨(R u45 Z2298 45),Z7509,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3528⟩,⟨⟨(R u76 Z498 76),Z5418,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u29 Z1502 29),Z6474,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u80 Z2476 80),(R Z7698 u108 108),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3741⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z5539 u60 60) u124 124),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1737,(R Z6864 u108 108),Z1737,Z1737⟩,Z2893,(R (R Z4242 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4730,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1193,(R (R (R Z5758 u60 60) u100 100) u124 124),Z1193,Z1193⟩,⟨(R u109 Z2115 109),Z7137,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3333⟩,⟨⟨(R Z297 u72 72),(R (R Z5191 u60 60) u124 124),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1404,Z6062,Z1404,Z1404⟩,⟨(R u109 Z2322 109),Z7544,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3578⟩,⟨⟨(R u76 Z543 76),Z5445,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1534 93),Z6570,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2531 49),(R Z7751 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3818⟩,⟨⟨(R u84 Z923 84),Z5576,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1825,Z6924,Z1825,Z1825⟩,Z2991,Z4366⟩⟩,⟨⟨⟨Z88,(R (R Z5099 u60 60) u124 124),Z88,Z88⟩,⟨(R u84 Z1232 84),Z5809,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2182,Z7228,Z2182,Z2182⟩,Z3397⟩,⟨⟨(R Z352 u103 103),(R (R Z5244 u60 60) u124 124),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u84 (R u76 Z1447 76) 84),Z6134,(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u109 Z2356 109),(R Z7613 u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3632⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5472 u100 100),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1582 93),Z6726,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2753,Z3874⟩,⟨⟨(R u116 (R u84 Z1028 84) 116),(R (R Z5635 u60 60) u124 124),(R u116 (R u84 Z1028 84) 116),(R u116 (R u84 Z1028 84) 116)⟩,⟨Z1931,Z6977,Z1931,Z1931⟩,(R (R Z3046 u115 115) u124 124),Z4466⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5133,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1309,Z5868,Z1309,Z1309⟩,⟨Z2232,(R Z7336 u108 108),Z2232,Z2232⟩,Z3464⟩,⟨⟨(R u1 Z408 1),Z5278,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1485 93),Z6370,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2394 45),Z7658,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3682⟩,⟨⟨(R Z745 u16 16),(R (R Z5506 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1654 u128 128),Z6824,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R Z2809 u56 56),Z4138⟩,⟨⟨Z1095,(R (R Z5690 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1963,(R Z7017 u108 108),Z1963,Z1963⟩,(R Z3205 u128 128),(R Z4554 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4699 u60 60) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1154,Z5737,Z1154,Z1154⟩,⟨(R u39 (R u8 Z2034 8) 39),Z7109,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,(R u64 (R (R Z3289 u56 56) u60 60) 64)⟩,⟨⟨(R u8 Z262 8),Z5163,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1362,Z6014,Z1362,Z1362⟩,⟨(R u45 Z2304 45),(R Z7515 u108 108),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3536⟩,⟨⟨Z502,Z5426,Z502,Z502⟩,⟨(R u29 Z1506 29),Z6496,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2492 49),(R Z7713 u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3761⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5548 u60 60) u100 100) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6891,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u113 Z2927 113),Z4316⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5062,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1198,(R (R (R Z5780 u60 60) u100 100) u124 124),Z1198,Z1198⟩,⟨Z2136,(R Z7145 u108 108),Z2136,Z2136⟩,Z3341⟩,⟨⟨(R u8 Z302 8),(R Z5212 u100 100),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1409,Z6082,Z1409,Z1409⟩,⟨(R u109 Z2328 109),Z7568,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3585⟩,⟨⟨(R u76 Z547 76),(R Z5454 u100 100),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1554 29),Z6582,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2588 49),Z7774,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3833⟩,⟨⟨(R Z959 u20 20),(R (R Z5584 u60 60) u124 124),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1833,Z6950,Z1833,Z1833⟩,(R Z2997 u114 114),Z4388⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5106,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u120 (R u84 Z1240 84) 120),(R (R Z5840 u60 60) u124 124),(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨Z2189,Z7238,Z2189,Z2189⟩,Z3417⟩,⟨⟨(R u8 Z359 8),Z5256,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u84 (R u76 Z1456 76) 84),Z6150,(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R u109 Z2360 109),Z7635,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3639⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5478 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1592 93),Z6739,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R Z2757 u56 56),Z3879⟩,⟨⟨(R u116 (R u84 Z1034 84) 116),Z5646,(R u116 (R u84 Z1034 84) 116),(R u116 (R u84 Z1034 84) 116)⟩,⟨Z1943,Z6987,Z1943,Z1943⟩,(R Z3051 u115 115),(R (R Z4503 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u8 Z148 8),Z5141,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1321,Z5962,Z1321,Z1321⟩,⟨(R Z2238 u108 108),Z7362,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3489⟩,⟨⟨Z465,Z5284,Z465,Z465⟩,⟨(R u93 Z1489 93),Z6402,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2398 45),(R Z7668 u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3688⟩,⟨⟨(R u80 Z755 80),Z5516,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6839,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R Z2839 u103 103) u115 115),Z4154⟩,⟨⟨Z1111,Z5701,Z1111,Z1111⟩,⟨Z1968,Z7045,Z1968,Z1968⟩,Z3209,(R (R (R Z4579 u60 60) u100 100) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4610 u60 60) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1119,(R (R (R Z5714 u60 60) u100 100) u124 124),Z1119,Z1119⟩,⟨Z1975,(R Z7061 u108 108),Z1975,Z1975⟩,(R Z3259 u128 128)⟩,⟨⟨(R u1 Z195 1),Z5147,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1332,Z5986,Z1332,Z1332⟩,⟨Z2244,(R Z7380 u108 108),Z2244,Z2244⟩,Z3498⟩,⟨⟨(R Z481 u12 12),Z5302,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u93 Z1494 93),Z6444,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2421 109),Z7688,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3718⟩,⟨⟨(R u80 Z807 80),Z5527,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1712,Z6848,Z1712,Z1712⟩,(R u120 (R u116 Z2873 116) 120),(R (R Z4180 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4708,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1169,(R (R Z5744 u60 60) u124 124),Z1169,Z1169⟩,⟨(R u8 Z2045 8),Z7120,(R u8 Z2045 8),(R u8 Z2045 8)⟩,Z3323⟩,⟨⟨Z283,Z5177,Z283,Z283⟩,⟨Z1374,Z6046,Z1374,Z1374⟩,⟨(R u109 Z2315 109),Z7531,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3545⟩,⟨⟨(R Z533 u12 12),Z5434,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1527 93),Z6534,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2515 113),Z7736,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3767⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5556 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1812 u100 100) u103 103) u115 115),Z6905,(R (R (R Z1812 u100 100) u103 103) u115 115),(R (R (R Z1812 u100 100) u103 103) u115 115)⟩,Z2946,Z4328⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5070 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u8 Z1204 8),(R Z5788 u100 100),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2156,(R Z7154 u108 108),Z2156,Z2156⟩,Z3359⟩,⟨⟨Z340,(R (R Z5219 u60 60) u124 124),Z340,Z340⟩,⟨(R (R Z1434 u12 12) u20 20),Z6114,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u45 Z2333 45),Z7578,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3613⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z5461 u60 60) u124 124),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1565 29),Z6713,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2708 113),(R Z7798 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3854⟩,⟨⟨Z979,Z5603,Z979,Z979⟩,⟨(R u45 Z1880 45),Z6959,(R u45 Z1880 45),(R u45 Z1880 45)⟩,Z3019,(R (R Z4412 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5113,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1281 93),(R (R Z5854 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2209,Z7308,Z2209,Z2209⟩,Z3454⟩,⟨⟨(R u8 Z369 8),Z5263,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u29 Z1474 29),Z6198,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2365 109),Z7644,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3649⟩,⟨⟨(R Z695 u16 16),(R (R Z5491 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u64 Z1619 64),(R Z6799 u108 108),(R u64 Z1619 64),(R u64 Z1619 64)⟩,(R u120 Z2774 120),Z3888⟩,⟨⟨(R u93 Z1070 93),Z5657,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1951,Z6996,Z1951,Z1951⟩,(R u109 (R u93 Z3147 93) 109),Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4662 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1142,Z5720,Z1142,Z1142⟩,⟨(R u39 Z1996 39),(R Z7088 u108 108),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u64 Z3267 64)⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5154 u60 60) u100 100) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1354,Z5994,Z1354,Z1354⟩,⟨(R (R Z2267 u12 12) u60 60),Z7503,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,Z3505⟩,⟨⟨(R u76 Z489 76),(R (R Z5310 u60 60) u124 124),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1499 93),Z6460,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u64 Z2452 64),Z7693,(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3733⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z5535,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1734,(R Z6856 u108 108),Z1734,Z1734⟩,(R u120 Z2882 120),Z4198⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4726 u60 60) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1184,(R (R Z5751 u60 60) u124 124),Z1184,Z1184⟩,⟨Z2083,(R Z7130 u108 108),Z2083,Z2083⟩,Z3327⟩,⟨⟨(R Z294 u72 72),Z5185,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1384,Z6055,Z1384,Z1384⟩,⟨(R u109 Z2319 109),Z7541,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3570⟩,⟨⟨(R u76 Z539 76),Z5441,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1531 93),(R Z6544 u108 108),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2528 49),Z7745,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3813⟩,⟨⟨Z908,(R (R Z5569 u60 60) u124 124),Z908,Z908⟩,⟨Z1820,Z6920,Z1820,Z1820⟩,Z2978,(R (R Z4358 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5093,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1228 84),(R (R Z5804 u60 60) u124 124),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2170,Z7176,Z2170,Z2170⟩,Z3392⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5229,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u76 Z1442 76),Z6123,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2337 45),Z7597,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3617⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z5468 u100 100),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1569 29),Z6722,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2720 113),(R Z7823 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3866⟩,⟨⟨(R u116 (R u84 Z1022 84) 116),(R (R Z5622 u60 60) u124 124),(R u116 (R u84 Z1022 84) 116),(R u116 (R u84 Z1022 84) 116)⟩,⟨(R u109 Z1917 109),Z6973,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z3038,Z4450⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5127,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1293 93),(R (R Z5861 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2215,Z7332,Z2215,Z2215⟩,Z3460⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z5271 u100 100),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u29 Z1481 29),Z6274,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2385 45),(R Z7653 u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3675⟩,⟨⟨(R u80 Z712 80),(R (R Z5500 u60 60) u124 124),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u80 Z1638 80),Z6820,(R u80 Z1638 80),(R u80 Z1638 80)⟩,Z2787,Z4132⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z5669 u60 60) u100 100) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1960,Z7007,Z1960,Z1960⟩,(R u64 Z3169 64),(R (R Z4544 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4683 u60 60) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1146,Z5733,Z1146,Z1146⟩,⟨(R u39 Z2002 39),(R Z7100 u108 108),(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R u64 (R (R Z3285 u56 56) u60 60) 64)⟩,⟨⟨(R u8 Z249 8),Z5159,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1358,(R Z6004 u108 108),Z1358,Z1358⟩,⟨(R u45 Z2299 45),Z7512,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3530⟩,⟨⟨(R u76 Z499 76),Z5420,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1503 29),Z6478,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z7702,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3756⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z5540,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1756,(R Z6865 u108 108),Z1756,Z1756⟩,(R u49 Z2895 49),(R (R Z4243 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5058,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1195,(R (R (R Z5771 u60 60) u100 100) u124 124),Z1195,Z1195⟩,⟨(R u109 Z2116 109),(R Z7138 u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3335⟩,⟨⟨Z298,Z5208,Z298,Z298⟩,⟨Z1406,Z6066,Z1406,Z1406⟩,⟨(R u109 Z2323 109),(R Z7547 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3581⟩,⟨⟨(R u76 Z544 76),Z5448,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1535 93),Z6571,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2532 49),(R Z7752 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3821⟩,⟨⟨Z926,(R (R Z5578 u60 60) u124 124),Z926,Z926⟩,⟨Z1827,(R Z6925 u108 108),Z1827,Z1827⟩,(R (R Z2993 u114 114) u124 124),Z4367⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5101,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u120 (R u84 Z1234 84) 120),Z5810,(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,⟨(R Z2183 u108 108),Z7229,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3399⟩,⟨⟨(R u8 Z354 8),Z5252,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u84 Z1450 84),Z6135,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2357 109),(R Z7614 u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3633⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5474,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1583 93),Z6736,(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2754,Z3875⟩,⟨⟨(R u116 (R u84 Z1030 84) 116),(R (R Z5640 u60 60) u124 124),(R u116 (R u84 Z1030 84) 116),(R u116 (R u84 Z1030 84) 116)⟩,⟨Z1936,Z6979,Z1936,Z1936⟩,(R (R Z3047 u115 115) u124 124),(R Z4476 u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5135 u60 60) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1310,(R (R Z5872 u60 60) u124 124),Z1310,Z1310⟩,⟨Z2235,Z7340,Z2235,Z2235⟩,Z3465⟩,⟨⟨(R u65 Z441 65),Z5279,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1486 93),Z6372,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2395 45),(R Z7660 u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3683⟩,⟨⟨(R Z746 u16 16),(R (R Z5507 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6826,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u120 Z2815 120),Z4142⟩,⟨⟨Z1102,(R (R Z5695 u60 60) u124 124),Z1102,Z1102⟩,⟨Z1965,(R Z7020 u108 108),Z1965,Z1965⟩,(R Z3206 u128 128),(R Z4568 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4700 u60 60) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1155,Z5738,Z1155,Z1155⟩,⟨(R u39 Z2035 39),Z7110,(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z3318⟩,⟨⟨(R u8 Z263 8),Z5164,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1367,Z6024,Z1367,Z1367⟩,⟨(R u45 Z2306 45),Z7519,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3538⟩,⟨⟨Z504,(R (R Z5428 u60 60) u124 124),Z504,Z504⟩,⟨(R u29 Z1507 29),Z6498,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2493 49),(R Z7714 u108 108),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3762⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5550 u100 100),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1763 u114 114),Z6892,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u113 Z2928 113),Z4318⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5063 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1199,(R Z5781 u100 100),Z1199,Z1199⟩,⟨Z2138,Z7148,Z2138,Z2138⟩,Z3351⟩,⟨⟨(R u8 Z308 8),Z5213,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1410,Z6086,Z1410,Z1410⟩,⟨Z2329,Z7569,Z2329,Z2329⟩,Z3589⟩,⟨⟨(R u76 Z548 76),Z5455,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1555 29),Z6596,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2589 49),(R Z7777 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3847⟩,⟨⟨(R Z960 u20 20),(R (R Z5585 u60 60) u124 124),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1836,Z6951,Z1836,Z1836⟩,(R (R Z2998 u114 114) u124 124),Z4402⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5108,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u120 Z1242 120),(R (R Z5844 u60 60) u124 124),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2193,(R Z7250 u108 108),Z2193,Z2193⟩,Z3422⟩,⟨⟨(R u8 Z360 8),(R Z5258 u100 100),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u29 Z1468 29),Z6154,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2361 109),(R Z7636 u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3641⟩,⟨⟨Z671,Z5479,Z671,Z671⟩,⟨(R u93 Z1593 93),Z6740,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u120 Z2762 120),Z3880⟩,⟨⟨(R u116 (R u84 Z1035 84) 116),(R (R Z5650 u60 60) u124 124),(R u116 (R u84 Z1035 84) 116),(R u116 (R u84 Z1035 84) 116)⟩,⟨Z1946,Z6989,Z1946,Z1946⟩,(R u45 (R u29 Z3115 29) 45),(R (R Z4504 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u8 Z154 8),Z5142,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1322,Z5966,Z1322,Z1322⟩,⟨(R Z2239 u108 108),(R Z7363 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3491⟩,⟨⟨Z466,Z5293,Z466,Z466⟩,⟨(R u93 Z1490 93),Z6412,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2409 109),(R Z7669 u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3707⟩,⟨⟨(R u80 Z759 80),(R (R Z5518 u60 60) u124 124),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6840,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u120 (R u116 Z2867 116) 120),Z4156⟩,⟨⟨Z1114,(R (R Z5705 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1969,Z7050,Z1969,Z1969⟩,Z3211,(R (R (R Z4580 u60 60) u100 100) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24189 ok24189)
