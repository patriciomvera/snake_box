import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s37895 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 127553416003606) (lf 57349)) (node (lf 7895918115861830975622) (lf 963856087936163868) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 65424767508519) (lf 98966247473176) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116066455) (lf 12885524544) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 11208417415) (lf 3522861) (lf 135253218738246) (lf 11208417415)) (node (lf 10773348923200854310916) (lf 11543273516) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4228309039) (lf 7379562406379015110684) (lf 4228309039) (lf 4228309039)) (node (lf 12987084341976450695248) (lf 882790749048438804) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 774704907278172292) (lf 3391835) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 26941055131661) (lf 116561319460940) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259987013) (lf 810742502201393196) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 936856485035114564) (lf 16040927463) (lf 16040927463))) (node (node (lf 12013723795) (lf 783715955024183312) (lf 12013723795) (lf 12013723795)) (node (lf 26941189365777) (lf 7084333429808762830864) (lf 26941189365777) (lf 26941189365777)) (node (lf 13624729743) (lf 123156845821996) (lf 13624729743) (lf 13624729743)) (node (lf 1675403389523623988) (lf 9395699724) (lf 1675403389523623988) (lf 1675403389523623988)))) (node (node (node (lf 1335431) (lf 3211535) (lf 9445669796933746163734) (lf 1335431)) (node (lf 10268876937) (lf 878307491057238046) (lf 10268876937) (lf 10268876937)) (node (lf 9076653868811560468630) (lf 8265096191712208519192) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761939) (lf 8265105231896812109908) (lf 761939) (lf 761939))) (node (node (lf 92918464454791) (lf 3277113) (lf 140753461313646) (lf 92918464454791)) (node (lf 1368103) (lf 11677491246) (lf 1368103) (lf 1368103)) (node (lf 96718788228421268288241712) (lf 116558702215196) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 106994141370981130044981282) (lf 11812429872) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 96216999387271) (lf 3211625) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318390292621) (lf 15033172035) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107132035271) (lf 963869287578779700) (lf 128107132035271) (lf 128107132035271)) (node (lf 197919140266056) (lf 1071984265065775208) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 86321931657363) (lf 92369916723224) (lf 86321931657363) (lf 86321931657363)) (node (lf 7084346957107568115856) (lf 8265042144118633463824) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1513262256791027728) (lf 1008901980485681198) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 7986667575) (lf 9445615748240659480588) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 2483200005) (lf 3490073) (lf 108862791794726) (lf 2483200005)) (node (lf 103914386137229) (lf 95668787241006) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564861) (lf 954855490448949276) (lf 1564861) (lf 1564861)) (node (lf 1663131) (lf 698139315498287116) (lf 1663131) (lf 1663131))) (node (node (lf 7379454317793767399558) (lf 3227973) (lf 9445831940813982957616) (lf 7379454317793767399558)) (node (lf 8486285992611741450374) (lf 13087703092) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1614019) (lf 94568603549726) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 17181139072) (lf 7315726437) (lf 7315726437))) (node (node (lf 26939175854089) (lf 3539315) (lf 26939175854089) (lf 26939175854089)) (node (lf 26941189349391) (lf 6346382602065745772560) (lf 26941189349391) (lf 26941189349391)) (node (lf 1663051) (lf 14228455508) (lf 1663051) (lf 1663051)) (node (lf 59930564993069) (lf 7231799291609604079624) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 7822230220957885309074) (lf 83567984533528) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16308920467) (lf 85772107743256) (lf 16308920467) (lf 16308920467)) (node (lf 64327135043605) (lf 900818886621462580) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007273) (lf 114358739402766) (lf 2007273) (lf 2007273)))) (node (node (node (lf 1543577607) (lf 3227941) (lf 13288128568) (lf 1543577607)) (node (lf 8191210140077751713934) (lf 1376419) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094009373) (lf 7822203199355556839452) (lf 4094009373) (lf 4094009373)) (node (lf 6510338135) (lf 698140415144149006) (lf 6510338135) (lf 6510338135))) (node (node (lf 24740957888517) (lf 3490125) (lf 24740957888517) (lf 24740957888517)) (node (lf 1044928033423917192) (lf 954868679756505152) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8412670170696942895236) (lf 864777994974527518) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 1062940781927301158) (lf 15906676901) (lf 15906676901))) (node (node (lf 114910844559503) (lf 3408255) (lf 114910844559503) (lf 114910844559503)) (node (lf 105015240155279) (lf 774711504548495376) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827939109294114947140) (lf 7822239236948668891180) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7986913395) (lf 792708304966385672) (lf 7986913395) (lf 7986913395))) (node (node (lf 84023517546408279781031942) (lf 783712100156727324) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 93091568025196665124454420) (lf 7084324427007554584600) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1761367) (lf 7896107283534492270646) (lf 1761367) (lf 1761367)) (node (lf 2105473) (lf 127553281785876) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 286727) (lf 3514795) (lf 6494001593950499291158) (lf 286727)) (node (lf 7896026205551422750854) (lf 10940022812) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 65424633258007) (lf 7896026202248525037592) (lf 65424633258007) (lf 65424633258007)) (node (lf 1843415) (lf 8265105220901695832128) (lf 1843415) (lf 1843415))) (node (node (lf 1122313) (lf 3211569) (lf 130855843250256) (lf 1122313)) (node (lf 95119098552453) (lf 864786790262095907) (lf 95119098552453) (lf 95119098552453)) (node (lf 516143) (lf 105563585773596) (lf 516143) (lf 516143)) (node (lf 17248821471) (lf 1071941933398343700) (lf 17248821471) (lf 17248821471))) (node (node (lf 25839664226315) (lf 3318163) (lf 25839664226315) (lf 25839664226315)) (node (lf 59926672416805) (lf 622659) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259986953) (lf 954857690277511212) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 1098986071620747332) (lf 16577847527) (lf 16577847527))) (node (node (lf 15944596496403) (lf 878307490117713936) (lf 15944596496403) (lf 15944596496403)) (node (lf 1369121227842879504) (lf 95667175669776) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1071978771065159878) (lf 7084369475098456277038) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16443662549) (lf 127552744914956) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1597579) (lf 3440913) (lf 91270471270436) (lf 1597579)) (node (lf 253979) (lf 86866519416862) (lf 253979) (lf 253979)) (node (lf 35737953542169) (lf 123155503644696) (lf 35737953542169) (lf 35737953542169)) (node (lf 680011) (lf 698134917183275016) (lf 680011) (lf 680011))) (node (node (lf 92918464454789) (lf 3506491) (lf 792723698129174564) (lf 92918464454789)) (node (lf 10847144912192639614982) (lf 878301994975412276) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 11806492703664571351088) (lf 774711505488019486) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1876131) (lf 13154607172) (lf 1876131) (lf 1876131))) (node (node (lf 96217938911371) (lf 3342697) (lf 96217938911371) (lf 96217938911371)) (node (lf 103915728511117) (lf 756688309945827344) (lf 103915728511117) (lf 103915728511117)) (node (lf 128106595147913) (lf 900819992307105846) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638012073) (lf 1108016360619688046) (lf 15638012073) (lf 15638012073))) (node (node (lf 117108525670547) (lf 783715955561054232) (lf 117108525670547) (lf 117108525670547)) (node (lf 864788446778294416) (lf 116557896908816) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 123159329702032) (lf 8265105211006091182126) (lf 123159329702032) (lf 123159329702032)) (node (lf 16577781975) (lf 8707800028486463782924) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 9463472261) (lf 3440925) (lf 135251071254566) (lf 9463472261)) (node (lf 990895282651873428) (lf 107214598897718) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564851) (lf 6420241642551826022428) (lf 1564851) (lf 1564851)) (node (lf 6510321741) (lf 747682759690207244) (lf 6510321741) (lf 6510321741))) (node (node (lf 2885787659) (lf 3211591) (lf 1044942872669356088) (lf 2885787659)) (node (lf 92919941079177) (lf 900819985864613942) (lf 92919941079177) (lf 92919941079177)) (node (lf 1613893) (lf 95668115193886) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 882795697320525860) (lf 7852630117) (lf 7852630117))) (node (node (lf 44531361882121) (lf 3342709) (lf 44531361882121) (lf 44531361882121)) (node (lf 61026184060943) (lf 7084252365015470014480) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925323) (lf 783720898263105580) (lf 1925323) (lf 1925323)) (node (lf 13429720636300764741676) (lf 90169080578056) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1237015) (lf 963877532842246168) (lf 1237015) (lf 1237015)) (node (lf 31339638579221) (lf 7084261376612771282968) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544308434414017740820) (lf 12080218164) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17248985277) (lf 135249460641806) (lf 17248985277) (lf 17248985277)))) (node (node (node (lf 2617368583) (lf 3162407) (lf 16509747256) (lf 2617368583)) (node (lf 352291) (lf 783720897659125804) (lf 352291) (lf 352291)) (node (lf 1581245) (lf 6715425576528734748700) (lf 1581245) (lf 1581245)) (node (lf 6376054815) (lf 792718756098211854) (lf 6376054815) (lf 6376054815))) (node (node (lf 81000834017446539126980612) (lf 3244369) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154485291) (lf 12885426211) (lf 3154485291) (lf 3154485291)) (node (lf 12027664485213765386246) (lf 7896107270340352737310) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9003074085041038983332) (lf 96760781733915) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 114910844559497) (lf 3178881) (lf 114910844559497) (lf 114910844559497)) (node (lf 105015105872015) (lf 92368641032208) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939107644646129676) (lf 7822284272944942678060) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16443662547) (lf 1044909887320424456) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615985504407) (lf 819744752848519196) (lf 100615985504407) (lf 100615985504407)) (node (lf 103915996881045) (lf 94568200896536) (lf 103915996881045) (lf 103915996881045)) (node (lf 12617996332616565440534) (lf 1008906378532192310) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2105537) (lf 140747421515796) (lf 2105537) (lf 2105537))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227913) (lf 891795194289520662) (lf 77978150488493595035746308)) (node (lf 31337759301641) (lf 107213659291678) (lf 31337759301641) (lf 31337759301641)) (node (lf 100617327796375) (lf 8265006119719660945432) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101239449) (lf 116561655005256) (lf 15101239449) (lf 15101239449))) (node (node (lf 40133852274697) (lf 3391797) (lf 130857453863016) (lf 40133852274697)) (node (lf 99517413499013) (lf 95668450983982) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575583) (lf 8265042150715703230492) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564942032) (lf 882790749182656534) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 25840603750411) (lf 3473761) (lf 25840603750411) (lf 25840603750411)) (node (lf 59926403915789) (lf 963886881576763476) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874249) (lf 819750800967778350) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 1062958374113345606) (lf 16577781927) (lf 16577781927))) (node (node (lf 46731190542357) (lf 9663963152) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318524526737) (lf 98965710602256) (lf 97318524526737) (lf 97318524526737)) (node (lf 1071978771065127054) (lf 100067235512366) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2007221) (lf 135249326424076) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1089541) (lf 3277077) (lf 129753378816036) (lf 1089541)) (node (lf 1269907) (lf 963857187447791646) (lf 1269907) (lf 1269907)) (node (lf 516157) (lf 7379409283991684235292) (lf 516157) (lf 516157)) (node (lf 1810643) (lf 738675560167014408) (lf 1810643) (lf 1810643))) (node (node (lf 92919001391241) (lf 3408193) (lf 9445525690541763067942) (lf 92919001391241)) (node (lf 100616656707719) (lf 98961147322420) (lf 100616656707719) (lf 100616656707719)) (node (lf 140750441922748) (lf 954855490583167006) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892515) (lf 15570526312) (lf 1892515) (lf 1892515))) (node (node (lf 10671480967) (lf 3309933) (lf 10671480967) (lf 10671480967)) (node (lf 6936768500368374268044) (lf 6715299469142098378768) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15638012101) (lf 1008911880922333248) (lf 15638012101) (lf 15638012101)) (node (lf 7449960523) (lf 6051198663690790535176) (lf 7449960523) (lf 7449960523))) (node (node (lf 99516071190661) (lf 819744752580083736) (lf 99516071190661) (lf 99516071190661)) (node (lf 7717953587) (lf 6346382606463792283672) (lf 7717953587) (lf 7717953587)) (node (lf 14430150867) (lf 7896026217641687826484) (lf 14430150867) (lf 14430150867)) (node (lf 1112522164304265398) (lf 6124985643284297842702) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 10000375941) (lf 3359007) (lf 108863462883376) (lf 10000375941)) (node (lf 10551816850382935736334) (lf 11275624524) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1466523) (lf 774704902915325980) (lf 1466523) (lf 1466523)) (node (lf 6241755165) (lf 891797947766325260) (lf 6241755165) (lf 6241755165))) (node (node (lf 11476787339) (lf 3375433) (lf 8560226106682844512324) (lf 11476787339)) (node (lf 128104447402121) (lf 12214255651) (lf 128104447402121) (lf 128104447402121)) (node (lf 55530505150469) (lf 7822230222052832739358) (lf 55530505150469) (lf 55530505150469)) (node (lf 7852564517) (lf 1071946881670430756) (lf 7852564517) (lf 7852564517))) (node (node (lf 10035389073414974177288) (lf 3277175) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 34637770711055) (lf 756691608480759824) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928551710789) (lf 95669054717996) (lf 59928551710789) (lf 59928551710789)) (node (lf 1957999) (lf 107761266884616) (lf 1957999) (lf 1957999))) (node (node (lf 47830836387863) (lf 13087473688) (lf 47830836387863) (lf 47830836387863)) (node (lf 33538930286629) (lf 783718704340123672) (lf 33538930286629) (lf 33538930286629)) (node (lf 14295916693) (lf 117659824472116) (lf 14295916693) (lf 14295916693)) (node (lf 140753864720572) (lf 7674521155976508391444) (lf 140753864720572) (lf 140753864720572)))) (node (node (node (lf 4765048839) (lf 3309863) (lf 127556503011396) (lf 4765048839)) (node (lf 1400995) (lf 864785697394393132) (lf 1400995) (lf 1400995)) (node (lf 12684992669) (lf 7896017197248293535772) (lf 12684992669) (lf 12684992669)) (node (lf 1827031) (lf 1044920335231418382) (lf 1827031) (lf 1827031))) (node (node (lf 86321394720901) (lf 3473749) (lf 86321394720901) (lf 86321394720901)) (node (lf 11745468587) (lf 109964249628744) (lf 11745468587) (lf 11745468587)) (node (lf 15503794375) (lf 1008893184392658974) (lf 15503794375) (lf 15503794375)) (node (lf 7047274567) (lf 1044931880975925296) (lf 7047274567) (lf 7047274567))) (node (node (lf 936845489248256140) (lf 684626312694005776) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 7010555477762724118670) (lf 6641602564839673528336) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027415695) (lf 109962706092076) (lf 14027415695) (lf 14027415695)) (node (lf 16309182643) (lf 7674737322161552801800) (lf 16309182643) (lf 16309182643))) (node (node (lf 100615985488019) (lf 878307490923020316) (lf 100615985488019) (lf 100615985488019)) (node (lf 1098981675319574676) (lf 783709903146827800) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14430134471) (lf 116560447045686) (lf 14430134471) (lf 14430134471)) (node (lf 3187075) (lf 8560181044298291658772) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 3195149) (lf 8560172038198548529174) (lf 1335429)) (node (lf 1261038683667202056) (lf 810734798842003486) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1107989974220161190) (lf 954846689524023320) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1843353) (lf 14227767372) (lf 1843353) (lf 1843353))) (node (node (lf 9740205143286557491204) (lf 3424567) (lf 135255768875116) (lf 9740205143286557491204)) (node (lf 8412526040113757855906) (lf 1008901984982138926) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1581121) (lf 1008892084881031196) (lf 1581121) (lf 1581121)) (node (lf 827427) (lf 1071941933532561430) (lf 827427) (lf 827427))) (node (node (lf 87420906365067) (lf 3162467) (lf 87420906365067) (lf 87420906365067)) (node (lf 90673421238059478307651596) (lf 14362001475) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13490512069) (lf 11678318638) (lf 13490512069) (lf 13490512069)) (node (lf 1621353597059760200) (lf 1062963871671484496) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 46732801187861) (lf 734172511369134104) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751766697) (lf 100065222246416) (lf 106114751766697) (lf 106114751766697)) (node (lf 44535388905489) (lf 8265006131814288850990) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443416757) (lf 792710503989641228) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 4630585349) (lf 3326231) (lf 140748495257636) (lf 4630585349)) (node (lf 10478164980977407000588) (lf 10603749406) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 516147) (lf 86871887822876) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 936833943771676680) (lf 1827019) (lf 1827019))) (node (node (lf 6198790635083801870468) (lf 3522881) (lf 9445615768031868780592) (lf 6198790635083801870468)) (node (lf 127005875364007) (lf 963877534721294388) (lf 127005875364007) (lf 127005875364007)) (node (lf 565315) (lf 7379472335485979164702) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 16375832692) (lf 1990851) (lf 1990851))) (node (node (lf 1187857) (lf 3285391) (lf 1187857) (lf 1187857)) (node (lf 8707709974640019669132) (lf 7895891089861657165840) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027399305) (lf 1008916278968844360) (lf 14027399305) (lf 14027399305)) (node (lf 16040943819) (lf 7674512142180183867400) (lf 16040943819) (lf 16040943819))) (node (node (lf 117110136348821) (lf 878307490654584856) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148170899) (lf 7379400274593406222360) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 7822284277342989189172) (lf 14430134419) (lf 14430134419)) (node (lf 2105591) (lf 91268994875406) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13221666949) (lf 3490079) (lf 134152230699056) (lf 13221666949)) (node (lf 855771350710796430) (lf 117659019796566) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362575917) (lf 94568469331996) (lf 4362575917) (lf 4362575917)) (node (lf 1810645) (lf 1071941932861472780) (lf 1810645) (lf 1810645))) (node (node (lf 42332338626565) (lf 3375437) (lf 8707800060372300988486) (lf 42332338626565)) (node (lf 128104984289417) (lf 900827140743299136) (lf 128104984289417) (lf 128104984289417)) (node (lf 97926681115943859833552900) (lf 819741998700740638) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 882796796832153638) (lf 15638241477) (lf 15638241477))) (node (node (lf 97316511015053) (lf 3219847) (lf 97316511015053) (lf 97316511015053)) (node (lf 91277957943850287122169870) (lf 6715326490739862650896) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928820162629) (lf 7822230229749414133804) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943791) (lf 130851011411976) (lf 16040943791) (lf 16040943791))) (node (node (lf 47830836371463) (lf 92369916755996) (lf 47830836371463) (lf 47830836371463)) (node (lf 64325524299797) (lf 1008898685709058072) (lf 64325524299797) (lf 64325524299797)) (node (lf 14295802005) (lf 7822284278442500816950) (lf 14295802005) (lf 14295802005)) (node (lf 1720445434319454302) (lf 9932570644) (lf 1720445434319454302) (lf 1720445434319454302)))) (node (node (node (lf 13355786375) (lf 3375405) (lf 114362497499206) (lf 13355786375)) (node (lf 55528894341157) (lf 107213927055404) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592311) (lf 819740899189112860) (lf 4362592311) (lf 4362592311)) (node (lf 70925010329681) (lf 698140415546802196) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 6346382602072256233604) (lf 3424599) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15772016811) (lf 963880284506996808) (lf 15772016811) (lf 15772016811)) (node (lf 127008023044231) (lf 8265105202209998159902) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449927719) (lf 108862053597240) (lf 7449927719) (lf 7449927719))) (node (node (lf 3422724115) (lf 107213659176976) (lf 3422724115) (lf 3422724115)) (node (lf 8781505959783715618958) (lf 7822194185559232315408) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040845521) (lf 11543347244) (lf 16040845521) (lf 16040845521)) (node (lf 1675403390463279156) (lf 81373255860236) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 118208171532423) (lf 85767007789084) (lf 118208171532423) (lf 118208171532423)) (node (lf 1499191) (lf 6715425574329711493144) (lf 1499191) (lf 1499191)) (node (lf 16577650887) (lf 109964048269376) (lf 16577650887) (lf 16577650887)) (node (lf 3260675) (lf 10066788374) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 90117) (lf 3391749) (lf 130851950936086) (lf 90117)) (node (lf 7896026205551489900690) (lf 963877533110681628) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 65424767508503) (lf 7084369463003828371480) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798001593970114710) (lf 7896161332227578953792) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 13355901063) (lf 3359023) (lf 140750776959046) (lf 13355901063)) (node (lf 10773348927598900822020) (lf 13087637548) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4228309023) (lf 864776895462899740) (lf 4228309023) (lf 4228309023)) (node (lf 1585337444088922192) (lf 891797948303196180) (lf 1585337444088922192) (lf 1585337444088922192))) (node (node (lf 774704907479523460) (lf 3440987) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 24741897609229) (lf 117653516156995) (lf 24741897609229) (lf 24741897609229)) (node (lf 40136939708425) (lf 864785697729937452) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 1044942876092203076) (lf 16577798375) (lf 16577798375))) (node (node (lf 14161207443) (lf 810727101253836816) (lf 14161207443) (lf 14161207443)) (node (lf 35737416622097) (lf 7379481334988652527632) (lf 35737416622097) (lf 35737416622097)) (node (lf 14966907023) (lf 6715425586424339398702) (lf 14966907023) (lf 14966907023)) (node (lf 2007283) (lf 107761535320076) (lf 2007283) (lf 2007283)))) (node (node (node (lf 1597575) (lf 3244303) (lf 8781695096670051434518) (lf 1597575)) (node (lf 84122707067016) (lf 900809546275553310) (lf 84122707067016) (lf 84122707067016)) (node (lf 35737953558581) (lf 116558433779736) (lf 35737953558581) (lf 35737953558581)) (node (lf 761931) (lf 117661971955796) (lf 761931) (lf 761931))) (node (node (lf 110510650499207) (lf 3359035) (lf 135256305746036) (lf 110510650499207)) (node (lf 10846928735012479320070) (lf 13087653934) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 11806492703664705601592) (lf 8265105201110486532124) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892581) (lf 458779) (lf 1892581) (lf 1892581))) (node (node (lf 96217938927759) (lf 3228009) (lf 96217938927759) (lf 96217938927759)) (node (lf 130303739125925) (lf 15033983072) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455614601) (lf 1008905283852566580) (lf 114912455614601) (lf 114912455614601)) (node (lf 197919140249672) (lf 1099005862830047336) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 99516071190675) (lf 107213659242520) (lf 99516071190675) (lf 99516071190675)) (node (lf 797232803100295312) (lf 109960827043856) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 15101206729) (lf 11677564974) (lf 15101206729) (lf 15101206729)) (node (lf 13798700558169410289718) (lf 7674737324360576057356) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 4630683653) (lf 3522841) (lf 114360350015526) (lf 4630683653)) (node (lf 121506572181645) (lf 98967322124340) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548467) (lf 963862689703706652) (lf 1548467) (lf 1548467)) (node (lf 999920077649821850) (lf 698140415009931276) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 7379454317793767399556) (lf 3293509) (lf 9445840948013237714992) (lf 7379454317793767399556)) (node (lf 8486322021408760414342) (lf 864791194952532022) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630403) (lf 6641611579735509680158) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 747687708499165220) (lf 7852597349) (lf 7852597349))) (node (node (lf 44531361898505) (lf 3178869) (lf 44531361898505) (lf 44531361898505)) (node (lf 61026184060971) (lf 6420169578360718196752) (lf 61026184060971) (lf 61026184060971)) (node (lf 7181279307) (lf 14362673238) (lf 7181279307) (lf 7181279307)) (node (lf 59930162339885) (lf 7305586267904576503816) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 7822230218758660702340) (lf 954852741401444376) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8929043885775664726162) (lf 6346391613663047041048) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12544308438262509879364) (lf 7822320306140008218676) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2105577) (lf 127552879132686) (lf 2105577) (lf 2105577)))) (node (node (node (lf 2617319431) (lf 3260709) (lf 13959299128) (lf 2617319431)) (node (lf 1335331) (lf 1597608) (lf 1335331) (lf 1335331)) (node (lf 12953559221) (lf 7895990175650529263644) (lf 12953559221) (lf 12953559221)) (node (lf 794719) (lf 10403037198) (lf 794719) (lf 794719))) (node (node (lf 42334217805837) (lf 3539277) (lf 42334217805837) (lf 42334217805837)) (node (lf 1044931881915957384) (lf 954870336271843392) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1026937276495052932) (lf 7822284265248361283614) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443547845) (lf 1071947981182058534) (lf 16443547845) (lf 16443547845))) (node (node (lf 97316510998665) (lf 3441023) (lf 97316510998665) (lf 97316510998665)) (node (lf 131404458762415) (lf 783718703803252752) (lf 131404458762415) (lf 131404458762415)) (node (lf 100344237589254090412032012) (lf 8264961094718503436332) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7852679219) (lf 882780298319167496) (lf 7852679219) (lf 7852679219))) (node (node (lf 87421443301523) (lf 783715955829489692) (lf 87421443301523) (lf 87421443301523)) (node (lf 93091568025198314593222676) (lf 774702703892070424) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426781003799) (lf 109963377180726) (lf 65426781003799) (lf 65426781003799)) (node (lf 8657838145) (lf 130851816718356) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 548871) (lf 3547567) (lf 792716001547780118) (lf 548871)) (node (lf 1253401) (lf 10469531676) (lf 1253401) (lf 1253401)) (node (lf 65424633159703) (lf 8264961083723387158552) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761481) (lf 117660629778496) (lf 1761481) (lf 1761481))) (node (node (lf 13745036271623) (lf 3244337) (lf 134154378182736) (lf 13745036271623)) (node (lf 125905692598437) (lf 864786796906020910) (lf 125905692598437) (lf 125905692598437)) (node (lf 516127) (lf 900805692481929244) (lf 516127) (lf 516127)) (node (lf 15101305041) (lf 10403102742) (lf 15101305041) (lf 15101305041))) (node (node (lf 17043571204103) (lf 3375457) (lf 17043571204103) (lf 17043571204103)) (node (lf 59926672416781) (lf 1597516) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874309) (lf 963864889532268588) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 1107993270875504708) (lf 16040911047) (lf 16040911047))) (node (node (lf 29139004465171) (lf 900809545336029200) (lf 29139004465171) (lf 29139004465171)) (node (lf 1369129474381430800) (lf 6715425569931664982032) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 999913480043151502) (lf 7379517380278345973806) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16443662517) (lf 129751768203276) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1335443) (lf 3457297) (lf 96768029491236) (lf 1335443)) (node (lf 221203) (lf 107212987531294) (lf 221203) (lf 221203)) (node (lf 1405154423445291032) (lf 6346391615862070296604) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 614427) (lf 698136016694919176) (lf 614427) (lf 614427))) (node (node (lf 110510650499205) (lf 3522875) (lf 9445525689442251440164) (lf 110510650499205)) (node (lf 100617059377319) (lf 864790095440904244) (lf 100617059377319) (lf 100617059377319)) (node (lf 141300197744817) (lf 783718704742776862) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925351) (lf 13288128539) (lf 1925351) (lf 1925351))) (node (node (lf 10671480971) (lf 3178861) (lf 10671480971) (lf 10671480971)) (node (lf 130304007577741) (lf 6346364587667236257808) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027399365) (lf 1008906383364194358) (lf 14027399365) (lf 14027399365)) (node (lf 1049465172316979368) (lf 76974940848136) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 86321931657349) (lf 810737553325326360) (lf 86321931657349) (lf 86321931657349)) (node (lf 1466419) (lf 117657408552976) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 117659421818926) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 8781587004781436207116) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 10000343173) (lf 3473693) (lf 140748629475366) (lf 10000343173)) (node (lf 990895282651873420) (lf 105564391891008) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564843) (lf 6641602571436743295004) (lf 1564843) (lf 1564843)) (node (lf 6510321693) (lf 792718755963994124) (lf 6510321693) (lf 6510321693))) (node (node (lf 9597722763) (lf 3227975) (lf 1044949469739221048) (lf 9597722763)) (node (lf 128104447402149) (lf 954863182198366262) (lf 128104447402149) (lf 128104447402149)) (node (lf 46734412161093) (lf 6715425577628246376478) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 891802896575283236) (lf 7315693637) (lf 7315693637))) (node (node (lf 44533509398541) (lf 3162487) (lf 44533509398541) (lf 44533509398541)) (node (lf 25841409253391) (lf 7379400270195359711248) (lf 25841409253391) (lf 25841409253391)) (node (lf 1663115) (lf 7822203208151649861676) (lf 1663115) (lf 1663115)) (node (lf 15906726061) (lf 91268592222216) (lf 15906726061) (lf 15906726061))) (node (node (lf 17044108140563) (lf 10200834072) (lf 17044108140563) (lf 17044108140563)) (node (lf 29140480991253) (lf 7822131139562495524888) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726246480931749908) (lf 8265096207105371308084) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17248919773) (lf 140747018862606) (lf 17248919773) (lf 17248919773)))) (node (node (node (lf 4764852231) (lf 3211559) (lf 17180917816) (lf 4764852231)) (node (lf 417827) (lf 878297596391964716) (lf 417827) (lf 417827)) (node (lf 12685058221) (lf 7379508363183486566428) (lf 12685058221) (lf 12685058221)) (node (lf 778271) (lf 882790748645785614) (lf 778271) (lf 778271))) (node (node (lf 86321394720907) (lf 3375445) (lf 86321394720907) (lf 86321394720907)) (node (lf 3020251147) (lf 12886237248) (lf 3020251147) (lf 3020251147)) (node (lf 12027736542807803314182) (lf 109961766567966) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892455) (lf 882802294390292528) (lf 1892455) (lf 1892455))) (node (node (lf 792713258540826760) (lf 107214463729699) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 131404458746023) (lf 1008898685172187152) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827939109294114897932) (lf 7896071249239915102252) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16443662515) (lf 7305793433487435923464) (lf 16443662515) (lf 16443662515))) (node (node (lf 118208171548823) (lf 819740898585133084) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702322458773) (lf 6641611576436974796824) (lf 134702322458773) (lf 134702322458773)) (node (lf 12618104422856248672278) (lf 12214435894) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17248821441) (lf 9445525680646158417940) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1106053) (lf 3260681) (lf 936831191234314262) (lf 1106053)) (node (lf 31337759285257) (lf 774708756708950046) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015642742935) (lf 105563317338136) (lf 105015642742935) (lf 105015642742935)) (node (lf 1745097) (lf 117661166649416) (lf 1745097) (lf 1745097))) (node (node (lf 9739988966106397196292) (lf 3424565) (lf 135255500439656) (lf 9739988966106397196292)) (node (lf 125906229502117) (lf 95662612439086) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292335) (lf 109961632350236) (lf 12819292335) (lf 12819292335)) (node (lf 843877) (lf 891797948437413910) (lf 843877) (lf 843877))) (node (node (lf 25840603750407) (lf 3490145) (lf 25840603750407) (lf 25840603750407)) (node (lf 90671650296583557193433100) (lf 1008922871206674499) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12101532530700077023300) (lf 864786797241565230) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15503777959) (lf 1071965573368102982) (lf 15503777959) (lf 15503777959))) (node (node (lf 46732801155093) (lf 10939924496) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751783081) (lf 7379517363785671557136) (lf 106114751783081) (lf 106114751783081)) (node (lf 1071978770662473870) (lf 864786791067549742) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16443547829) (lf 140746884644876) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 872488965) (lf 3162391) (lf 130852890460196) (lf 872488965)) (node (lf 1269899) (lf 963877533244899358) (lf 1269899) (lf 1269899)) (node (lf 499763) (lf 711654508132024348) (lf 499763) (lf 499763)) (node (lf 1810635) (lf 792718755695558664) (lf 1810635) (lf 1810635))) (node (node (lf 110511187435657) (lf 3440961) (lf 8707800042780114944038) (lf 110511187435657)) (node (lf 127005875314855) (lf 954862087988478004) (lf 127005875314855) (lf 127005875314855)) (node (lf 1153027620231151792) (lf 1008898686111711262) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1990891) (lf 15838961772) (lf 1990891) (lf 1990891))) (node (node (lf 11745222791) (lf 3162479) (lf 11745222791) (lf 11745222791)) (node (lf 8707709976289488486564) (lf 7084234350616960499728) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13490495625) (lf 12886278208) (lf 13490495625) (lf 13490495625)) (node (lf 16040960235) (lf 666607515399782408) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136316053) (lf 819738699561877528) (lf 117110136316053) (lf 117110136316053)) (node (lf 7717937171) (lf 6420169582758764707864) (lf 7717937171) (lf 7717937171)) (node (lf 16309199059) (lf 8264961099116549947444) (lf 16309199059) (lf 16309199059)) (node (lf 16577896681) (lf 8781316789903305113614) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 11074117765) (lf 3408159) (lf 114361021104176) (lf 11074117765)) (node (lf 10551960965571011592206) (lf 13087604812) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1400987) (lf 7822194192156302082076) (lf 1400987) (lf 1400987)) (node (lf 15101305045) (lf 936833944040112140) (lf 15101305045) (lf 15101305045))) (node (node (lf 7453250302387237781643) (lf 3424585) (lf 8707800059272789360708) (lf 7453250302387237781643)) (node (lf 97318121808009) (lf 12215148598) (lf 97318121808009) (lf 97318121808009)) (node (lf 97926090784102505085681668) (lf 98966650126366) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6778560549) (lf 1098968479434702884) (lf 6778560549) (lf 6778560549))) (node (node (lf 10035389090457605750796) (lf 3342711) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 61026049777679) (lf 6346391609265000529936) (lf 61026049777679) (lf 61026049777679)) (node (lf 42336231399437) (lf 6715425585324827770924) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960495) (lf 108860778528776) (lf 7449960495) (lf 7449960495))) (node (node (lf 47832447000599) (lf 734173611149213724) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339638464533) (lf 810740302104395800) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832804037) (lf 123157382692916) (lf 14832804037) (lf 14832804037)) (node (lf 140753327849660) (lf 90169885884436) (lf 140753327849660) (lf 140753327849660)))) (node (node (node (lf 9597689991) (lf 3326247) (lf 130855037943876) (lf 9597689991)) (node (lf 1466531) (lf 900814494413422636) (lf 1466531) (lf 1466531)) (node (lf 1548461) (lf 8264952078723155656732) (lf 1548461) (lf 1548461)) (node (lf 14967038111) (lf 1062934733740933134) (lf 14967038111) (lf 14967038111))) (node (node (lf 95117487743109) (lf 3539285) (lf 95117487743109) (lf 95117487743109)) (node (lf 11611234443) (lf 954873083104755784) (lf 11611234443) (lf 11611234443)) (node (lf 13490512007) (lf 10603823134) (lf 13490512007) (lf 13490512007)) (node (lf 7047274535) (lf 1062946279485440048) (lf 7047274535) (lf 7047274535))) (node (node (lf 936845489248256136) (lf 878285499884830736) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 8781505959783715651750) (lf 6715389541134645952528) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966988999) (lf 954857684640301100) (lf 14966988999) (lf 14966988999)) (node (lf 1108019665060905138) (lf 8560181037701221892104) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 118208171532435) (lf 900809546141335580) (lf 118208171532435) (lf 118208171532435)) (node (lf 1098977826827436180) (lf 7895990173451506008088) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14430134423) (lf 117659958689846) (lf 14430134423) (lf 14430134423)) (node (lf 3195139) (lf 8560226080294565445652) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597573) (lf 3244301) (lf 8560226081394077073430) (lf 1597573)) (node (lf 84122774184073) (lf 819741998096760862) (lf 84122774184073) (lf 84122774184073)) (node (lf 1107989974220161174) (lf 963853888912982040) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1646745) (lf 1008923970718318668) (lf 1646745) (lf 1646745))) (node (node (lf 9740205143287027277830) (lf 3506487) (lf 140753327095916) (lf 9740205143287027277830)) (node (lf 8412490009117514285188) (lf 1008913530592428078) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 70922862583865) (lf 10469605404) (lf 70922862583865) (lf 70922862583865)) (node (lf 843843) (lf 11007123492) (lf 843843) (lf 843843))) (node (node (lf 96216999387275) (lf 3195235) (lf 96216999387275) (lf 96216999387275)) (node (lf 90673421238057828838834188) (lf 14362894422) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128106595147973) (lf 900818892795478068) (lf 128106595147973) (lf 128106595147973)) (node (lf 197919140266084) (lf 1071971070926241872) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 46732801122309) (lf 702645109250031640) (lf 46732801122309) (lf 46732801122309)) (node (lf 97318390276241) (lf 7822284257551779889168) (lf 97318390276241) (lf 97318390276241)) (node (lf 53331750395921) (lf 105564793733166) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023543) (lf 7674638245168773726220) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1409392645) (lf 3375385) (lf 96768163708966) (lf 1409392645)) (node (lf 10478164998020038606868) (lf 13087522846) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516123) (lf 774711505353801756) (lf 516123) (lf 516123)) (node (lf 1826971) (lf 1062934733338279944) (lf 1826971) (lf 1826971))) (node (node (lf 7379382255801213173892) (lf 3547567) (lf 8560226095687728234544) (lf 7379382255801213173892)) (node (lf 127005338427527) (lf 1008905279020490804) (lf 127005338427527) (lf 127005338427527)) (node (lf 581699) (lf 774706002426953758) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 16509747227) (lf 1990819) (lf 1990819))) (node (node (lf 9346855575561) (lf 3309935) (lf 9346855575561) (lf 9346855575561)) (node (lf 8707709976289488437388) (lf 83572547584016) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107132035209) (lf 13423149128) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943787) (lf 8559955857719852957704) (lf 16040943787) (lf 16040943787))) (node (node (lf 117110136283269) (lf 900809545872900120) (lf 117110136283269) (lf 117110136283269)) (node (lf 16308936883) (lf 702645109854011416) (lf 16308936883) (lf 16308936883)) (node (lf 16309182611) (lf 7896071253637961613364) (lf 16309182611) (lf 16309182611)) (node (lf 2023657) (lf 96766553096206) (lf 2023657) (lf 2023657)))) (node (node (node (lf 13221798021) (lf 3522847) (lf 135251742343216) (lf 13221798021)) (node (lf 999886538786652302) (lf 117660831776854) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362575901) (lf 6715398554930970476572) (lf 4362575901) (lf 4362575901)) (node (lf 14832803997) (lf 1098963530625744908) (lf 14832803997) (lf 14832803997))) (node (node (lf 24740957921293) (lf 3391821) (lf 8707908152260916215888) (lf 24740957921293)) (node (lf 792726454291169416) (lf 105564055633984) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1026937276696404162) (lf 7822239229252087496734) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15638241445) (lf 891803996086911014) (lf 15638241445) (lf 15638241445))) (node (node (lf 114908697059469) (lf 3416479) (lf 114908697059469) (lf 114908697059469)) (node (lf 105015240155303) (lf 7084261372214724771856) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535388872717) (lf 98967589650476) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911023) (lf 134149546344456) (lf 16040911023) (lf 16040911023))) (node (node (lf 47832447049751) (lf 107213659275292) (lf 47832447049751) (lf 47832447049751)) (node (lf 64324987297813) (lf 11275534360) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443416725) (lf 7896071254737473241142) (lf 16443416725) (lf 16443416725)) (node (lf 1720445434319323198) (lf 107762072190996) (lf 1720445434319323198) (lf 1720445434319323198)))) (node (node (node (lf 10134610055) (lf 3391789) (lf 127556637229126) (lf 10134610055)) (node (lf 55528894275589) (lf 1008900885470511148) (lf 55528894275589) (lf 55528894275589)) (node (lf 4362592303) (lf 7822239228152575868956) (lf 4362592303) (lf 4362592303)) (node (lf 12987084341976450695248) (lf 10403086356) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 702640716170477700) (lf 3490135) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8633859947400709554314) (lf 13422362691) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8486466154191170060422) (lf 117658348077086) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798663) (lf 114359611818040) (lf 7986798663) (lf 7986798663))) (node (node (lf 10134659219) (lf 774708755769425936) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959233624260750) (lf 94567664025616) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14966988943) (lf 7896161321232462676012) (lf 14966988943) (lf 14966988943)) (node (lf 1675403390463148084) (lf 90169349013516) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 118209782210711) (lf 107212853313564) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339772796951) (lf 7379508360984463310872) (lf 31339772796951) (lf 31339772796951)) (node (lf 14430036119) (lf 954868679756578880) (lf 14430036119) (lf 14430036119)) (node (lf 3285391) (lf 107762206408726) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 548869) (lf 3449251) (lf 135249997512726) (lf 548869)) (node (lf 7896026202252887867526) (lf 1008892084880957468) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 30239992635415) (lf 819738700165857304) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430150857) (lf 8265096213702441074752) (lf 14430150857) (lf 14430150857))) (node (node (lf 13356032135) (lf 3457327) (lf 127557308317776) (lf 13356032135)) (node (lf 88255274414894044026257412) (lf 810743601377476654) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 516151) (lf 7822284264148849655836) (lf 516151) (lf 516151)) (node (lf 1585337444088905808) (lf 936833944576983060) (lf 1585337444088905808) (lf 1585337444088905808))) (node (node (lf 1171471) (lf 3473755) (lf 1171471) (lf 1171471)) (node (lf 59926403964965) (lf 123151745384515) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874311) (lf 900814494748966956) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257863) (lf 1062957274601717828) (lf 15638257863) (lf 15638257863))) (node (node (lf 7748434236364146507923) (lf 810737552788455440) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416605713) (lf 783705505100316688) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040648847) (lf 810743595539005486) (lf 16040648847) (lf 16040648847)) (node (lf 16443662549) (lf 108861046964236) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1204363) (lf 3326223) (lf 9076843001849941131286) (lf 1204363)) (node (lf 1269787) (lf 900806791725080606) (lf 1269787) (lf 1269787)) (node (lf 31339772813337) (lf 8265105198911463276568) (lf 31339772813337) (lf 31339772813337)) (node (lf 778323) (lf 123159530176596) (lf 778323) (lf 778323))) (node (node (lf 92919001325703) (lf 3391803) (lf 140753863966836) (lf 92919001325703)) (node (lf 10847144912193109418018) (lf 819754099167117364) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 11806492703664705601584) (lf 117658213859356) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1990885) (lf 1269816) (lf 1990885) (lf 1990885))) (node (node (lf 10671497359) (lf 3260777) (lf 10671497359) (lf 10671497359)) (node (lf 97318390243469) (lf 5756068777307456864272) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638012103) (lf 12080971828) (lf 15638012103) (lf 15638012103)) (node (lf 15638257833) (lf 1108013062084804712) (lf 15638257833) (lf 15638257833))) (node (node (lf 117108257235091) (lf 774708756306296856) (lf 117108257235091) (lf 117108257235091)) (node (lf 864788446912544912) (lf 954842291477512208) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14027399313) (lf 7896161322331974303790) (lf 14027399313) (lf 14027399313)) (node (lf 16577880279) (lf 9445624755439914237964) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 4630814725) (lf 3375389) (lf 130853024677926) (lf 4630814725)) (node (lf 846763051944411276) (lf 107214464679988) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548459) (lf 1008898685977493532) (lf 1548459) (lf 1548459)) (node (lf 1810525) (lf 10403020812) (lf 1810525) (lf 1810525))) (node (node (lf 1138699) (lf 3342661) (lf 891820483057057848) (lf 1138699)) (node (lf 8486322024707295297670) (lf 864791188510081078) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663171) (lf 7822203200455068467230) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 792723704772952100) (lf 7047258181) (lf 7047258181))) (node (node (lf 44533509398543) (lf 3195253) (lf 44533509398543) (lf 44533509398543)) (node (lf 26941189316623) (lf 6641530507245635469328) (lf 26941189316623) (lf 26941189316623)) (node (lf 5167996939) (lf 15033761888) (lf 5167996939) (lf 5167996939)) (node (lf 1639370194860933196) (lf 7674521149379438624776) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 7822230220957683957892) (lf 954846689523949592) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482805) (lf 6641539518842936737816) (lf 1482805) (lf 1482805)) (node (lf 12544200348022960848916) (lf 7896107282434980642868) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 140753999134952) (lf 130851414065166) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 4764803079) (lf 3309861) (lf 15570108472) (lf 4764803079)) (node (lf 303139) (lf 783720896249823267) (lf 303139) (lf 303139)) (node (lf 12953559213) (lf 8264925057125391384604) (lf 12953559213) (lf 12953559213)) (node (lf 6510338079) (lf 738675560569667598) (lf 6510338079) (lf 6510338079))) (node (node (lf 80999653353768227677749252) (lf 3178833) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1044931881915941000) (lf 963877535526600768) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1630279) (lf 8265006123018195828766) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 1098969578946330662) (lf 16443547813) (lf 16443547813))) (node (node (lf 114908697043081) (lf 3506559) (lf 114908697043081) (lf 114908697043081)) (node (lf 131403519221903) (lf 864783497096069136) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827885064449117683724) (lf 100067101294636) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13651122103080490516530) (lf 891787497708126216) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 100615582834835) (lf 878297595318222876) (lf 100615582834835) (lf 100615582834835)) (node (lf 99517816152213) (lf 7895981166252251250712) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426780905495) (lf 954863182198439990) (lf 65426780905495) (lf 65426780905495)) (node (lf 211114890362944) (lf 134150351650836) (lf 211114890362944) (lf 211114890362944))))) (node (node (node (node (lf 155659) (lf 3178761) (lf 9076590800270807924758) (lf 155659)) (node (lf 13745439023113) (lf 13087506460) (lf 13745439023113) (lf 13745439023113)) (node (lf 93694038668630720082395158) (lf 100065759117336) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1761433) (lf 123158187999296) (lf 1761433) (lf 1761433))) (node (node (lf 40133315338247) (lf 3309873) (lf 135253889826896) (lf 40133315338247)) (node (lf 99517145063557) (lf 900827139535339566) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575607) (lf 7822320292945868685340) (lf 12953575607) (lf 12953575607)) (node (lf 17248821469) (lf 738675561106538518) (lf 17248821469) (lf 17248821469))) (node (node (lf 25839664226311) (lf 3408225) (lf 25839664226311) (lf 25839664226311)) (node (lf 33538124849165) (lf 963886879429279828) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535120437257) (lf 1008900885806055468) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 936857584546742342) (lf 16040911015) (lf 16040911015))) (node (node (lf 46731190509587) (lf 107212048007184) (lf 46731190509587) (lf 46731190509587)) (node (lf 97318524526761) (lf 7084360451406527102992) (lf 97318524526761) (lf 97318524526761)) (node (lf 1071971074081079438) (lf 7822239238048180518958) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2007269) (lf 130851279847436) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1597587) (lf 3522833) (lf 108862657576996) (lf 1597587)) (node (lf 1286299) (lf 954852741804097566) (lf 1286299) (lf 1286299)) (node (lf 1405158271937331224) (lf 6715326497336932417564) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 12765570287955020955674) (lf 698139315229851656) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 92919001325701) (lf 3350935) (lf 792724797640802342) (lf 92919001325701)) (node (lf 96218610196615) (lf 900818892459933748) (lf 96218610196615) (lf 96218610196615)) (node (lf 106115624304816) (lf 810740302507048990) (lf 106115624304816) (lf 106115624304816)) (node (lf 1990887) (lf 13288824902) (lf 1990887) (lf 1990887))) (node (node (lf 11745222795) (lf 3195245) (lf 11745222795) (lf 11745222795)) (node (lf 130304812884133) (lf 6420151563962208682000) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107132035269) (lf 12215189558) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925227) (lf 78074452492296) (lf 1925227) (lf 1925227))) (node (node (lf 99516339658901) (lf 810731500307120152) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691421747) (lf 123154966773776) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 123156980039726) (lf 5839167571) (lf 5839167571)) (node (lf 16577650871) (lf 9445669791436188024844) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 11074084997) (lf 3490077) (lf 11811618864) (lf 11074084997)) (node (lf 8117414155484147122316) (lf 109962438402120) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564827) (lf 6715389547731715719196) (lf 1564827) (lf 1564827)) (node (lf 6241820749) (lf 85221546852364) (lf 6241820749) (lf 6241820749))) (node (node (lf 11476770955) (lf 3293511) (lf 7674737355146901635140) (lf 11476770955)) (node (lf 97318121824393) (lf 954870335600754742) (lf 97318121824393) (lf 97318121824393)) (node (lf 55531042086981) (lf 7379508364282998194206) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693605) (lf 1044925283906158628) (lf 7315693605) (lf 7315693605))) (node (node (lf 44533509398537) (lf 3211639) (lf 44533509398537) (lf 44533509398537)) (node (lf 61026049810471) (lf 702640711807500304) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535388921925) (lf 7895990184446622285868) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676909) (lf 96766150443016) (lf 15906676909) (lf 15906676909))) (node (node (lf 17044108140551) (lf 10939990040) (lf 17044108140551) (lf 17044108140551)) (node (lf 64324987412517) (lf 8264852997332330070040) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544308438262509764628) (lf 116560312827956) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 17248788669) (lf 936826793187803150) (lf 17248788669) (lf 17248788669)))) (node (node (node (lf 2617434119) (lf 3227943) (lf 108864805060676) (lf 2617434119)) (node (lf 1351843) (lf 810742501865848876) (lf 1351843) (lf 1351843)) (node (lf 12685058205) (lf 810733699934355484) (lf 12685058205) (lf 12685058205)) (node (lf 1843423) (lf 891797947900542990) (lf 1843423) (lf 1843423))) (node (node (lf 95117487743115) (lf 3391829) (lf 95117487743115) (lf 95117487743115)) (node (lf 7181017131) (lf 12885450816) (lf 7181017131) (lf 7181017131)) (node (lf 98531217821732469624815622) (lf 954849988058906654) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449944167) (lf 891809493645049904) (lf 7449944167) (lf 7449944167))) (node (node (lf 936828446616682632) (lf 98966985793588) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 131403384938639) (lf 11275468816) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027415751) (lf 8265006130714777223212) (lf 14027415751) (lf 14027415751)) (node (lf 16577880275) (lf 7674728314962298044424) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615582834823) (lf 878301993364799516) (lf 100615582834823) (lf 100615582834823)) (node (lf 846776247694688404) (lf 6715398552731947221016) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 12618104422856248573974) (lf 7896161326730020814902) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17248821441) (lf 936830091722686484) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1138821) (lf 3293449) (lf 1107967979624529942) (lf 1138821)) (node (lf 1261021641035644936) (lf 783715955963707422) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 135801968320663) (lf 7822320290746845429784) (lf 135801968320663) (lf 135801968320663)) (node (lf 1745049) (lf 123158724870216) (lf 1745049) (lf 1745049))) (node (node (lf 79791760533807327459983364) (lf 3473717) (lf 140753058660456) (lf 79791760533807327459983364)) (node (lf 125906229436549) (lf 107214061273134) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819292319) (lf 954848888547278876) (lf 12819292319) (lf 12819292319)) (node (lf 942181) (lf 936833944711200790) (lf 942181) (lf 942181))) (node (node (lf 9961448974183116652550) (lf 3514795) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 90673421238059478307651620) (lf 14227767363) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12101424440460528091144) (lf 900815594260594734) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 9076870068535266164902) (lf 1107994370387132486) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 29139004465157) (lf 9664225296) (lf 29139004465157) (lf 29139004465157)) (node (lf 97318524493969) (lf 819734302119346192) (lf 97318524493969) (lf 97318524493969)) (node (lf 1712209) (lf 7822284274044454305838) (lf 1712209) (lf 1712209)) (node (lf 16443416757) (lf 7674584201973245181964) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1409359877) (lf 3211543) (lf 134151425392676) (lf 1409359877)) (node (lf 1286173) (lf 1008893184392585246) (lf 1286173) (lf 1286173)) (node (lf 499755) (lf 7822131141761518780444) (lf 499755) (lf 499755)) (node (lf 1810587) (lf 882790748243132424) (lf 1810587) (lf 1810587))) (node (node (lf 110512261177481) (lf 3473729) (lf 1107982273275691056) (lf 110512261177481)) (node (lf 127004935774343) (lf 954870335466537012) (lf 127004935774343) (lf 127004935774343)) (node (lf 140750441922736) (lf 11275583518) (lf 140750441922736) (lf 140750441922736)) (node (lf 1925315) (lf 15972810779) (lf 1925315) (lf 1925315))) (node (node (lf 11745353871) (lf 3211631) (lf 11745353871) (lf 11745353871)) (node (lf 8707655931444491223180) (lf 7379382255796850196496) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128106595131529) (lf 109962437689416) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726091) (lf 7231790284410349322248) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516339626117) (lf 878301993096364056) (lf 99516339626117) (lf 99516339626117)) (node (lf 92487031301390908245950482) (lf 6715317487938654404632) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14295916691) (lf 100067638165556) (lf 14295916691) (lf 14295916691)) (node (lf 2023669) (lf 82472901722126) (lf 2023669) (lf 2023669)))) (node (node (node (lf 13221601413) (lf 3440927) (lf 129754184122416) (lf 13221601413)) (node (lf 10551960982613777399830) (lf 116559508168788) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 855787295240175770) (lf 7895981168451274506268) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1843421) (lf 1044920335097200652) (lf 1843421) (lf 1843421))) (node (node (lf 1155085) (lf 3457353) (lf 8781587035567761784900) (lf 1155085)) (node (lf 128104984289445) (lf 12214362166) (lf 128104984289445) (lf 128104984289445)) (node (lf 97926681079912863791333380) (lf 7084369466302363254814) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 1107975678689460260) (lf 15906709733) (lf 15906709733))) (node (node (lf 10035389090457605734408) (lf 3449251) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 91276186993368266130636814) (lf 6420178585559972954128) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928551710733) (lf 7084360466799689891884) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449927727) (lf 114358336749576) (lf 7449927727) (lf 7449927727))) (node (node (lf 30238650327059) (lf 711654507528044572) (lf 30238650327059) (lf 30238650327059)) (node (lf 64325255864357) (lf 864783497632940056) (lf 64325255864357) (lf 64325255864357)) (node (lf 14832803989) (lf 7379562420672666271798) (lf 14832803989) (lf 14832803989)) (node (lf 134156258083004) (lf 91269397528596) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 10134560903) (lf 3195179) (lf 135253084520516) (lf 10134560903)) (node (lf 1351717) (lf 900827139401121836) (lf 1351717) (lf 1351717)) (node (lf 1548445) (lf 98966515908636) (lf 1548445) (lf 1548445)) (node (lf 1826975) (lf 1071941932995690510) (lf 1826975) (lf 1826975))) (node (node (lf 95118293082253) (lf 3359063) (lf 95118293082253) (lf 95118293082253)) (node (lf 15772000427) (lf 954873077803057219) (lf 15772000427) (lf 15772000427)) (node (lf 15503909063) (lf 8265096195010743402526) (lf 15503909063) (lf 15503909063)) (node (lf 7986864231) (lf 1071953478740197424) (lf 7986864231) (lf 7986864231))) (node (node (lf 936845489248239752) (lf 878287698908119056) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 8781442908838841073806) (lf 7379472327789397770256) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040730823) (lf 963864884029259820) (lf 16040730823) (lf 16040730823)) (node (lf 2007157) (lf 8560226073697495678984) (lf 2007157) (lf 2007157))) (node (node (lf 118209782145171) (lf 900805692213452828) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002857884217955877012) (lf 8264925054926368129048) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14967038151) (lf 123157516910646) (lf 14967038151) (lf 14967038151)) (node (lf 3219847) (lf 91269531746326) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 3293453) (lf 8781587010278994346006) (lf 1138823)) (node (lf 10268893333) (lf 864780749256523806) (lf 10268893333) (lf 10268893333)) (node (lf 1107986125593821334) (lf 1008889885857775640) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1008923978503880856) (lf 14362001484) (lf 1008923978503880856) (lf 1008923978503880856))) (node (node (lf 9740205143287027277828) (lf 3178809) (lf 134156391448686) (lf 9740205143287027277828)) (node (lf 8412526037914533249156) (lf 11677319203) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 70922862534705) (lf 7896161312436369653788) (lf 70922862534705) (lf 70922862534705)) (node (lf 942147) (lf 11141341222) (lf 942147) (lf 942147))) (node (node (lf 9731956875) (lf 3309923) (lf 9731956875) (lf 9731956875)) (node (lf 90673421238059478307602444) (lf 15033172003) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 110514274869385) (lf 98967321411636) (lf 110514274869385) (lf 110514274869385)) (node (lf 1621353597059760200) (lf 1153035864219058256) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 83417800140907063963435012) (lf 878287699444989976) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106114751766673) (lf 105562780467216) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750363153) (lf 109962840309806) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986896983) (lf 936825693676175372) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 2483134469) (lf 3408153) (lf 11140530214) (lf 2483134469)) (node (lf 10478164998020038606860) (lf 94569275613228) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 417835) (lf 810740302372831260) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 1071941932593037320) (lf 1728715) (lf 1728715))) (node (node (lf 7379454313395251101828) (lf 3178821) (lf 8707800048277673082928) (lf 7379454313395251101828)) (node (lf 127005875298439) (lf 12080930868) (lf 127005875298439) (lf 127005875298439)) (node (lf 614467) (lf 7822194193255813709854) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 16510050422) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 26939175854093) (lf 3342703) (lf 26939175854093) (lf 26939175854093)) (node (lf 1433647) (lf 5829873768000938803216) (lf 1433647) (lf 1433647)) (node (lf 15638012041) (lf 123156577386572) (lf 15638012041) (lf 15638012041)) (node (lf 1071986469458493610) (lf 9002677715489687502856) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 6641530511650192507012) (lf 900803493190197272) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12282388627) (lf 7895909108658213191704) (lf 12282388627) (lf 12282388627)) (node (lf 8929188018558074372242) (lf 8265006135112823734324) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17248985321) (lf 107761669537806) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 1105927) (lf 3178789) (lf 140749300564016) (lf 1105927)) (node (lf 999903581552459926) (lf 123156577386531) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4094074925) (lf 7084333436405832597532) (lf 4094074925) (lf 4094074925)) (node (lf 1810589) (lf 1107970729880502284) (lf 1810589) (lf 1810589))) (node (node (lf 42333143965709) (lf 3440973) (lf 8781713142954398154832) (lf 42333143965709)) (node (lf 1044931881915957412) (lf 107215269232704) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 954873085387358340) (lf 8264961087021922041886) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16443613413) (lf 936839992360697894) (lf 16443613413) (lf 16443613413))) (node (node (lf 97316511015049) (lf 3359103) (lf 97316511015049) (lf 97316511015049)) (node (lf 97318524477583) (lf 711647911062257680) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928820162573) (lf 7084369473998944649260) (lf 59928820162573) (lf 59928820162573)) (node (lf 131407344877742) (lf 135249057988616) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 84022336846697872777953286) (lf 774708756574732316) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93089501971846011145191444) (lf 6420241640352802766872) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704470204565) (lf 8265006136212335362102) (lf 134704470204565) (lf 134704470204565)) (node (lf 1720445433782452286) (lf 108861583835156) (lf 1720445433782452286) (lf 1720445433782452286)))) (node (node (node (lf 11208351879) (lf 3457325) (lf 129755660517446) (lf 11208351879)) (node (lf 10773132750418740527108) (lf 1008913530458210348) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4362592287) (lf 8264961085922410414108) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457348688) (lf 738675560972320788) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 774698310208405636) (lf 3539287) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1417261) (lf 13423370312) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 123155906297886) (lf 1646665) (lf 1646665)) (node (lf 7986798631) (lf 130852286480440) (lf 7986798631) (lf 7986798631))) (node (node (lf 12013707411) (lf 774698305241579536) (lf 12013707411) (lf 12013707411)) (node (lf 1450033) (lf 6641611572038928285712) (lf 1450033) (lf 1450033)) (node (lf 16040730767) (lf 116559775957036) (lf 16040730767) (lf 16040730767)) (node (lf 13724904574675183108148) (lf 91268860657676) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 118209782145159) (lf 954852741669879836) (lf 118209782145159) (lf 118209782145159)) (node (lf 65424767508531) (lf 810731500911099928) (lf 65424767508531) (lf 65424767508531)) (node (lf 118211661586583) (lf 963875879145537600) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293443) (lf 108861718052886) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 90119) (lf 3482023) (lf 140747555733526) (lf 90119)) (node (lf 7896026205551489900678) (lf 1008913529384468508) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 65424633258023) (lf 7822239225953552613400) (lf 65424633258023) (lf 65424633258023)) (node (lf 1761493) (lf 116561118134336) (lf 1761493) (lf 1761493))) (node (node (lf 7305658333200028598407) (lf 3178801) (lf 129756331606096) (lf 7305658333200028598407)) (node (lf 99517413531813) (lf 878301994572759086) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228243487) (lf 8265006121918684200988) (lf 4228243487) (lf 4228243487)) (node (lf 15101321425) (lf 1044920335634071572) (lf 15101321425) (lf 15101321425))) (node (node (lf 17043571204107) (lf 3539291) (lf 17043571204107) (lf 17043571204107)) (node (lf 26941055082509) (lf 1335372) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120453641) (lf 94569274900524) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257831) (lf 1071964473856475204) (lf 15638257831) (lf 15638257831))) (node (node (lf 1220629) (lf 819744752043212816) (lf 1220629) (lf 1220629)) (node (lf 1369129474381430828) (lf 7822203192758487072784) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16040845455) (lf 98967723868206) (lf 16040845455) (lf 16040845455)) (node (lf 16443662517) (lf 114358605185036) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1335435) (lf 3408145) (lf 9445777883324803252246) (lf 1335435)) (node (lf 237595) (lf 900827138461597726) (lf 237595) (lf 237595)) (node (lf 35737953558553) (lf 117657945423896) (lf 35737953558553) (lf 35737953558553)) (node (lf 778315) (lf 123159664394326) (lf 778315) (lf 778315))) (node (node (lf 84122371432581) (lf 3473723) (lf 140753998184566) (lf 84122371432581)) (node (lf 10847144907794593103878) (lf 819754092724666420) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 11806492703664705568816) (lf 123155772080156) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1876163) (lf 13153894427) (lf 1876163) (lf 1876163))) (node (node (lf 11745239183) (lf 3309929) (lf 11745239183) (lf 11745239183)) (node (lf 130304007577765) (lf 5829855753602429288464) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490512009) (lf 864791195288076342) (lf 13490512009) (lf 13490512009)) (node (lf 15638241449) (lf 1071986464089030764) (lf 15638241449) (lf 15638241449))) (node (node (lf 99516339626131) (lf 878296495538143256) (lf 99516339626131) (lf 99516339626131)) (node (lf 864788446912512144) (lf 9664299024) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 15101206673) (lf 116559910174766) (lf 15101206673) (lf 15101206673)) (node (lf 16577880247) (lf 8560226075896518934540) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 78582687194285503361908741) (lf 3391773) (lf 134151559610406) (lf 78582687194285503361908741)) (node (lf 990878240020267148) (lf 100066833752118) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548443) (lf 11275567132) (lf 1548443) (lf 1548443)) (node (lf 6510321749) (lf 738675560435449868) (lf 6510321749) (lf 6510321749))) (node (node (lf 1006739467) (lf 3162439) (lf 936856480001851448) (lf 1006739467)) (node (lf 97318121824421) (lf 900819991971561526) (lf 97318121824421) (lf 97318121824421)) (node (lf 1728707) (lf 8264925058224903012382) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 90170355810340) (lf 7047258149) (lf 7047258149))) (node (node (lf 26939175837705) (lf 3277173) (lf 26939175837705) (lf 26939175837705)) (node (lf 61026184060967) (lf 6715317483540607893520) (lf 61026184060967) (lf 61026184060967)) (node (lf 12175328511995280900106) (lf 6641611587432091074604) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1639370194860933164) (lf 8559964864919107715080) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 7822230220957885309060) (lf 954870333587488792) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 31339638579237) (lf 6715326495137909162008) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544308438262509879316) (lf 109963242962996) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17248985325) (lf 134149948997646) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 1543626759) (lf 3326245) (lf 16375513144) (lf 1543626759)) (node (lf 319523) (lf 783720904101576748) (lf 319523) (lf 319523)) (node (lf 12953559197) (lf 95667980976156) (lf 12953559197) (lf 12953559197)) (node (lf 778327) (lf 747682759824424974) (lf 778327) (lf 778327))) (node (node (lf 81000833945388945089052676) (lf 3211601) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1400875) (lf 1008911876090257472) (lf 1400875) (lf 1400875)) (node (lf 47833655336967) (lf 105563719991326) (lf 47833655336967) (lf 47833655336967)) (node (lf 15369543845) (lf 1107976778201088038) (lf 15369543845) (lf 15369543845))) (node (node (lf 114910844559501) (lf 3539327) (lf 114910844559501) (lf 114910844559501)) (node (lf 131403384971407) (lf 900812294115098640) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939109294114947084) (lf 864785691555921964) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577896691) (lf 936823494652919816) (lf 16577896691) (lf 16577896691))) (node (node (lf 87421443301511) (lf 810737553593761820) (lf 87421443301511) (lf 87421443301511)) (node (lf 134702322573461) (lf 8264916047727113371672) (lf 134702322573461) (lf 134702322573461)) (node (lf 12618104422856248672326) (lf 963870381587398710) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2105569) (lf 135249863294996) (lf 2105569) (lf 2105569))))) (node (node (node (node (lf 548883) (lf 3211529) (lf 9445525681745670045718) (lf 548883)) (node (lf 31337759301653) (lf 92369916772382) (lf 31337759301653) (lf 31337759301653)) (node (lf 93696104730989123407855638) (lf 864774696439644184) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843413) (lf 13422395464) (lf 1843413) (lf 1843413))) (node (node (lf 40133852209157) (lf 3277107) (lf 140751448047696) (lf 40133852209157)) (node (lf 125906229469349) (lf 95662612267043) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575599) (lf 7896107269240841109532) (lf 12953575599) (lf 12953575599)) (node (lf 17248821457) (lf 747682760361295894) (lf 17248821457) (lf 17248821457))) (node (node (lf 25840603766799) (lf 3440993) (lf 25840603766799) (lf 25840603766799)) (node (lf 59927477723173) (lf 963886874261880899) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729259970569) (lf 11544100908) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 1044943975603830854) (lf 16577781959) (lf 16577781959))) (node (node (lf 29139004497941) (lf 954852740864573456) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751783085) (lf 7822230214356251344912) (lf 106114751783085) (lf 106114751783085)) (node (lf 1071978771065159822) (lf 8264961095818015064110) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2007253) (lf 134149814779916) (lf 2007253) (lf 2007253)))) (node (node (node (lf 7158066364012550996100) (lf 3195157) (lf 114360215797796) (lf 7158066364012550996100)) (node (lf 1302683) (lf 954849988058832926) (lf 1302683) (lf 1302683)) (node (lf 1405158271937314840) (lf 7084261378811794538524) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1827037) (lf 10402988040) (lf 1827037) (lf 1827037))) (node (node (lf 110512261111941) (lf 3375425) (lf 9076590809066900946982) (lf 110512261111941)) (node (lf 127005338443943) (lf 900818886352986164) (lf 127005338443943) (lf 127005338443943)) (node (lf 1153027620231151792) (lf 864783498035593246) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892547) (lf 13959913552) (lf 1892547) (lf 1892547))) (node (node (lf 96217938911367) (lf 3244397) (lf 96217938911367) (lf 96217938911367)) (node (lf 130303739076749) (lf 6641512492847125954576) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455598217) (lf 900825489865244736) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 81372987424776) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108525703317) (lf 878300893584719896) (lf 117108525703317) (lf 117108525703317)) (node (lf 3557187603) (lf 756690509505986584) (lf 3557187603) (lf 3557187603)) (node (lf 7718215763) (lf 7822239241346715402292) (lf 7718215763) (lf 7718215763)) (node (lf 135805189939383) (lf 9445777877827245113356) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 13221568645) (lf 3522845) (lf 107763951239216) (lf 13221568645)) (node (lf 1302559) (lf 109964250382408) (lf 1302559) (lf 1302559)) (node (lf 1466539) (lf 7084324429206577840156) (lf 1466539) (lf 1466539)) (node (lf 6241820701) (lf 882790748511567884) (lf 6241820701) (lf 6241820701))) (node (node (lf 13624254603) (lf 3342663) (lf 8560181070686570725444) (lf 13624254603)) (node (lf 128104984289447) (lf 1008906378532118582) (lf 128104984289447) (lf 128104984289447)) (node (lf 46734412128261) (lf 810734799445983262) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852564549) (lf 1062939682415673380) (lf 7852564549) (lf 7852564549))) (node (node (lf 10035244958226898321416) (lf 3252619) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 61026049810447) (lf 85771570872336) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535388921869) (lf 8264925065921484406828) (lf 44535388921869) (lf 44535388921869)) (node (lf 130307833233580) (lf 9127264264) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 30238650343447) (lf 10201096216) (lf 30238650343447) (lf 30238650343447)) (node (lf 64324987412501) (lf 86871619387416) (lf 64324987412501) (lf 64324987412501)) (node (lf 14295916741) (lf 8265105214304626065460) (lf 14295916741) (lf 14295916741)) (node (lf 140753864851644) (lf 82473304375316) (lf 140753864851644) (lf 140753864851644)))) (node (node (node (lf 4764917767) (lf 3260711) (lf 114362363281476) (lf 4764917767)) (node (lf 1368227) (lf 810742495423397932) (lf 1368227) (lf 1368227)) (node (lf 1548469) (lf 7822230220953321111580) (lf 1548469) (lf 1548469)) (node (lf 15101321375) (lf 936833944174329870) (lf 15101321375) (lf 15101321375))) (node (node (lf 95118293049483) (lf 3424597) (lf 95118293049483) (lf 95118293049483)) (node (lf 90068884478223274941366282) (lf 13087801408) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430052551) (lf 963857187447865374) (lf 14430052551) (lf 14430052551)) (node (lf 7986815079) (lf 936845489918836784) (lf 7986815079) (lf 7986815079))) (node (node (lf 7674638247921714299016) (lf 1335363) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 131404458745999) (lf 6420241635954756255760) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040730827) (lf 105564659515436) (lf 16040730827) (lf 16040730827)) (node (lf 16577880243) (lf 8560172030501967134728) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782161559) (lf 864780749122306076) (lf 118209782161559) (lf 118209782161559)) (node (lf 1098981675319574692) (lf 7084333434206809341976) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 103367511432038389123694614) (lf 8265096208204882935862) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3162371) (lf 7674737328758622568468) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 7674728322658879438870) (lf 1204357)) (node (lf 1261038683667218452) (lf 810737553727979550) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 855784546461073558) (lf 109961363914776) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1843401) (lf 1008922871206674508) (lf 1843401) (lf 1843401))) (node (node (lf 9740205138888510980100) (lf 3359031) (lf 130857722298476) (lf 9740205138888510980100)) (node (lf 6641602578041397330052) (lf 963877534318641198) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819226783) (lf 963856087936237596) (lf 12819226783) (lf 12819226783)) (node (lf 827459) (lf 1044920335768289302) (lf 827459) (lf 827459))) (node (node (lf 9961448981879698046982) (lf 3539297) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 90673421184014633310388236) (lf 14228676692) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912455614661) (lf 1008901985317683246) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 1044949473161969744) (lf 1908841) (lf 1908841))) (node (node (lf 46731190509573) (lf 13087408144) (lf 46731190509573) (lf 46731190509573)) (node (lf 106114751783057) (lf 7822239221555506102288) (lf 106114751783057) (lf 106114751783057)) (node (lf 53331750395977) (lf 7896071250339426730030) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443547829) (lf 7674593209172499939340) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 2483101701) (lf 3277079) (lf 135250937036836) (lf 2483101701)) (node (lf 10478020865789331144716) (lf 10940039198) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 499739) (lf 8264852999531353325596) (lf 499739) (lf 499739)) (node (lf 1827027) (lf 891797947497889800) (lf 1827027) (lf 1827027))) (node (node (lf 110512261243017) (lf 3506497) (lf 1153018270220484656) (lf 110512261243017)) (node (lf 100617059360903) (lf 963869282075697204) (lf 100617059360903) (lf 100617059360903)) (node (lf 140750441906352) (lf 6420241643651337650206) (lf 140750441906352) (lf 140750441906352)) (node (lf 1925283) (lf 15973179502) (lf 1925283) (lf 1925283))) (node (node (lf 6420178585566483398790) (lf 3244399) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8707709976289488486540) (lf 684626313297985552) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15638077641) (lf 963880282695057480) (lf 15638077641) (lf 15638077641)) (node (lf 15906726059) (lf 7305577260705321746440) (lf 15906726059) (lf 15906726059))) (node (node (lf 117108525670533) (lf 864780748853870616) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282405043) (lf 7084252369413516525592) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 864790089602433076) (lf 16309215443) (lf 16309215443)) (node (lf 17249001705) (lf 90169483231246) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 11074183301) (lf 3473695) (lf 130853695766576) (lf 11074183301)) (node (lf 10551960982613777399822) (lf 116561320149076) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575925) (lf 8264916049926136627228) (lf 4362575925) (lf 4362575925)) (node (lf 15101304989) (lf 1062934733606715404) (lf 15101304989) (lf 15101304989))) (node (node (lf 42333143932939) (lf 3293515) (lf 8560226107782356140102) (lf 42333143932939)) (node (lf 128104447385737) (lf 13087719478) (lf 128104447385737) (lf 128104447385737)) (node (lf 97926681115941660810297348) (lf 7379517371482252951582) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 792724804284579878) (lf 16443580645) (lf 16443580645))) (node (node (lf 79724190736521) (lf 3187075) (lf 79724190736521) (lf 79724190736521)) (node (lf 91277957943850287122169894) (lf 6641539514444890226704) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51132727140421) (lf 810742496027377708) (lf 51132727140421) (lf 51132727140421)) (node (lf 1648378493627318318) (lf 127552476479496) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 47830836371475) (lf 878288799225069596) (lf 47830836371475) (lf 47830836371475)) (node (lf 64325255864341) (lf 900812294651969560) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443416773) (lf 864791189114060854) (lf 16443416773) (lf 16443416773)) (node (lf 8658018415) (lf 96766955749396) (lf 8658018415) (lf 8658018415)))) (node (node (node (lf 11208302727) (lf 3309867) (lf 140750642741316) (lf 11208302727)) (node (lf 29140078338053) (lf 94568939356204) (lf 29140078338053) (lf 29140078338053)) (node (lf 1564735) (lf 7084369465202851627036) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 1107970730014720014) (lf 1843297) (lf 1843297))) (node (node (lf 95118293049477) (lf 3408215) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745452171) (lf 954873085252239432) (lf 11745452171) (lf 11745452171)) (node (lf 14430036103) (lf 116558836432926) (lf 14430036103) (lf 14430036103)) (node (lf 7449927751) (lf 107762541953080) (lf 7449927751) (lf 7449927751))) (node (node (lf 1543675923) (lf 878288798419763216) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715651726) (lf 774698305845559312) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027382927) (lf 1008900880974053420) (lf 14027382927) (lf 14027382927)) (node (lf 64329148440629) (lf 78074720927756) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 100615985488007) (lf 900827138327379996) (lf 100615985488007) (lf 100615985488007)) (node (lf 1098981675319459988) (lf 95667712540696) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14967038103) (lf 8265042170506912530496) (lf 14967038103) (lf 14967038103)) (node (lf 3227907) (lf 96767089967126) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204359) (lf 3162383) (lf 9076734915458884042774) (lf 1204359)) (node (lf 10268893321) (lf 864777994370547742) (lf 10268893321) (lf 10268893321)) (node (lf 1107989974220062870) (lf 10201169944) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 778333) (lf 15033172044) (lf 778333) (lf 778333))) (node (node (lf 84122371432583) (lf 3211577) (lf 135255903092846) (lf 84122371432583)) (node (lf 8412526040113556504708) (lf 11678277678) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11806208975238779568176) (lf 8265096193911231774748) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 942115) (lf 11811553307) (lf 942115) (lf 942115))) (node (node (lf 87420906365063) (lf 3178857) (lf 87420906365063) (lf 87420906365063)) (node (lf 97318390292645) (lf 15033720928) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027399367) (lf 954862088324022324) (lf 14027399367) (lf 14027399367)) (node (lf 1621353597059760200) (lf 1062977065811017832) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 83418980840614172431630340) (lf 711652308504789016) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106114751733905) (lf 900799095412162576) (lf 106114751733905) (lf 106114751733905)) (node (lf 1513254010118275088) (lf 954858784151928878) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 7986798679) (lf 1152998479011184652) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 4630618117) (lf 3424537) (lf 107763280150566) (lf 4630618117)) (node (lf 85837127663780156267462668) (lf 107213927809068) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11584834534455200006170) (lf 900812294920405020) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1728667) (lf 698136016963354636) (lf 1728667) (lf 1728667))) (node (node (lf 7379454317793297612932) (lf 3195205) (lf 8781587024572645507120) (lf 7379454317793297612932)) (node (lf 6715398561535624495238) (lf 12080144436) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 680003) (lf 8264916051025648255006) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 17180917787) (lf 1876069) (lf 1876069))) (node (node (lf 44531361898509) (lf 3482023) (lf 44531361898509) (lf 44531361898509)) (node (lf 26941189349415) (lf 756690508969115664) (lf 26941189349415) (lf 26941189349415)) (node (lf 8560226109437932765320) (lf 1376332) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1941613) (lf 82472499068936) (lf 1941613) (lf 1941613))) (node (node (lf 7822122132367603810436) (lf 900827138058944536) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16308953267) (lf 8264843990133075312664) (lf 16308953267) (lf 16308953267)) (node (lf 1744981) (lf 105565196386356) (lf 1744981) (lf 1744981)) (node (lf 2105589) (lf 108861181181966) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1006706695) (lf 3195173) (lf 13153894456) (lf 1006706695)) (node (lf 999903581552459918) (lf 123156577386563) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4094074909) (lf 783712102170083356) (lf 4094074909) (lf 4094074909)) (node (lf 1826911) (lf 698139315632504846) (lf 1826911) (lf 1826911))) (node (node (lf 42334217707533) (lf 3457357) (lf 42334217707533) (lf 42334217707533)) (node (lf 8560081976655523119240) (lf 954868685058244672) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1026930679425286276) (lf 100066161770526) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676933) (lf 1044926383417786406) (lf 15906676933) (lf 15906676933))) (node (node (lf 114908697059465) (lf 3383707) (lf 114908697059465) (lf 114908697059465)) (node (lf 131403519221927) (lf 86871082516496) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928551661581) (lf 819749695282135084) (lf 59928551661581) (lf 59928551661581)) (node (lf 1990771) (lf 140746616209416) (lf 1990771) (lf 1990771))) (node (node (lf 84023517546404981246148614) (lf 878296495806578716) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93091568025198314593337364) (lf 6715389545532692463640) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002017000365523092) (lf 105565330604086) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1720439936224313406) (lf 114359142055956) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 13355835527) (lf 3506477) (lf 130855172161606) (lf 13355835527)) (node (lf 10773348927599370608674) (lf 11544059948) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 532543) (lf 100066027552796) (lf 532543) (lf 532543)) (node (lf 1585337444088922204) (lf 747682760227078164) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 774704907479523466) (lf 3359067) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 26941055131685) (lf 116553870311491) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120453701) (lf 783720904437121068) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 891820488761327684) (lf 6912794663) (lf 6912794663))) (node (node (lf 14161191059) (lf 878296495001272336) (lf 14161191059) (lf 14161191059)) (node (lf 35737416622125) (lf 6715398548333900709904) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040681671) (lf 117659287601196) (lf 16040681671) (lf 16040681671)) (node (lf 13724904574675183108148) (lf 96766418878476) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 6715326495144419672198) (lf 954870333855924252) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339772698647) (lf 7896017195049270280216) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164759) (lf 1008911876090331200) (lf 135804116164759) (lf 135804116164759)) (node (lf 3326211) (lf 114359276273686) (lf 3326211) (lf 3326211)))))))
set_option maxRecDepth 524288 in
private def p37895 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6e41f851cf819604da8e6c6710c85472e06580fca23308bc88c86428ad7123c2b551c98c5e18cc2c451c78732030a12ec67504b922ae21f88bb1155471620789631133255444c425f892e097a125c22d0495470e06580faa38308cc11680fa8b6716cc3b9494592b225128dfc27105e600ba8cbc065232d46f620082a8a377123c25648c7901a1fc63f888c709d546e601086bca36f1bfc275c4bb09d50d8e1b1875ca36b12ec03884ec928f24e44a351b3876e11528a6c21f229946c62238453066146be02c81bea35b09bc38686bca3570aa48d4d1011019469e0c185f30b79469604b885f90be468e4ac880ea343248c445c94f1115467e38e919d854e466e880891ea333255c4435197897613ac8cac097118e255c40648ef92aa23ba8c9c4c10a66013c270519184ca44dc14244a188f6128226ac4b909a9463e42e918d92ae231a8c5c2650501462603a80ba967301cc03c858a964f2ce459881db164d461e25c86c50a1613528c2c81b10c11da63b48642a3070f4c363804105052276215886912ae22728c0d181029604f47e051819eee05147c3517f8f321f428bec17b037d040e0f5867304c103fe07f8015020545ee2cd8152a20f12548835175a2ea19fa8bcc2290906073c12a51778d0245d625291739226245445b5171845e09722b5c2f1071e0dda2b2c5650c4615aa8b7c6470cf545b632c878f0fa912de2f584b5900a21520e3c7d10fa61d9c36e86bc8383070400b81c6818712dc22084b48183030c00980c0a29b01d4060504180b213723fac0110fea1fca816c0cf01f93efe34088a18fba219e4ae890a907f0e3c89447fb92aa20fa2fec6d909b50c7e36d82cb0e550236376872080130184031806500be04e4046808b028e17f44338fbf1ffa4144820805d06ba459c83d826f0ff61bac45082bf082610448308ead001200041d383a309320bf4232842d08aa227c18f87f5205a217c899c6c70501228602e916720f6002400082c7205a228483047fb80ba459c83d826f0012000416082c520c20b1c20a902d21021b1c37787fa90cf0524030805f10ce3ffc2bb8fb4924b130c89948678292019402f8867124a3f048a69088924b219c02f85770aea3f12433c5fd028e0524045808d0272018c02f805d0012000443390531f82410c1ae826f0e26459c1609085058e1bb4831902f11431b1c3fdc71f124224943fa87fb10be2284140842d05fa12641d2486780c6017c433871309860174899516b8bf613ea8b4c5f909f5459e1378707059e0b028a5c3bf08a941f61db84189f8701640e14fbda2b2227a7dbc939114117f60a3806100c6017c02e83f91f6e17f47da8ff51fee0d748a44fb787f2051c046806300ca017c02e800900023efc828904106ba09bc16282bf0d461aac3758707058e41ec81686c70e3e24843fa885f05020bf4188874f20f917f60a4806300be17f482188678aee3ee22fec3f9028e052402f805d229217f4829835d1f8117f602e83f922921c4c26181470272018c02f88671f7a145c27d86710bfa15b42bb8e630c8619542d4486787f20174137871305864524046805f22960d7c1ae82cf058e3f147e188671f6d452e0a3814900ca017c8a55165898209b402d802ea2c7457438f482f92b220ba499c957126545862b685730bfa190a8afce750c8545768ac8920a2b71b9c02d84de91872424461515992b2217a899c5fb0a3e13ea433c6ed0d8a002400091330e3e037c49482811003200443340d38466034a8abc0dd01be31628a7c5770aea0dda405c85b0d02202c48b4851a29e21428aac75106ed40fe370874e9f7b3ef4827835d207d454e13782c4a1d3195c874515185e20e341bb514f92be242a0d4c1b7035200ba124c65b049145362be858520f1452e8298fbb0aee414212fc675045e04d412f514984de1c4c16251479182206e4a7881aa28b11a425951338dda44ca89dc22d227520c649c8830925f253c497514392b222fa8a0c713058544fe00580010d961d2426a892f129e230247ac95f11e944f6423890c90f7256c43d48fb922a23ea402c80511f1226e47d8915113544be116912ea277119c1255139872612ba89bc8c31212219289ac89312aa2122897c65d225d44ce00580010d8a1354898c71f117e2564490512f88ea092a896c393095944ae1788372a2531194256512788424496227837aa24709c41398454a2430bc419b511f97460e146b8510988f24422403c8071056054a88ec8b1108f256c423511b850e11ac19851198306097288bc3df116222464ad8890a22b13142638642a22716b42f55111876e443e178846b08a9443623681ad0951442e125824708da070a884c3ad081d441e11781e904b9441637184e0a2072174880c95710d143fe0878fbaa1fb259c25088b9901622e248cc7f112321a82442c93f1109220e4af8882a1f705ec01750f9845e097a87bc8af21eb257c42850f392ca216648a885892bb257c4ae50f188c612b2877c46b066543b6350891f12ae2462875c95d12be22ba874c4710495439e23d845b044e0dfc25280db116e08f4404c8091099209e11380db047a054c423895b104d092611681af049112a61168248894f12a421884a6a1cb089c325845b04751a16114866508fa0952341c6850c3e1a0a871c42708f2129a870c73d08a6190a86fc5490b11) (ReplayFast.packedGroup 6 0x23fe038924091d30994899423b844e08ea128c22904a1095e114825684ff099413f428584ca0a1213ec26504f90a0e1328282847b089c11e423f844e08fa11bc227046d08e6113823889a712e426944d98972136245dc42322110956114825484a708a412942a384ce0a8a276c4bb09d90a9e13382a6854b099c152485b9176216a427c8bb109d210e45d8842905b22ec41648e1922a244a456c91511c1210648a88408fff22b43ff4825915a209240bc8ad102d151e48485468ffb24243fe48cd9212233240ec9091039237e49f88de91ab24fc46a482b927e20aa469c95511a5224e4aa889290ef256c43b480392b6200a023c95b008d236e4ad88da911f257c447489792be225a1dac9390769235e49c89509153253c47447f992b21fe240cc95910311fbe4ab87ee8ecb25043b246a1923a1a82316c9070c59229e481862c914b2414316488f91fe18b243bc9010c59151e46b8546887f22a421f4875914e10fa401c8a5087d0ed644783b485df21dc17747f990ea0bba023c803008d00463fc80108fef1fdc00847ef8fde00423fec7fd00211ffe3ff8010a33308b48cc521980d648a28f8c08323e146de0389218858b09bc16242818d9a0a028d3c4c7234d43a603891b6820708bc08150418982410241fc48f107d17f626085fc924b020c492431f8e0e0c7a387c22d21d10616118818485f709c417d42c184de0b02122c22d0489091e1168246849b08b4126429f84da0a7a14ec26d05390a661368298853709b414d42bf84de0afa26ec4c109b9138e26084e289f7130c27d43c384e60f0a2dec4c70b790a5e136829684b708bc12d4261845e098212cc22f04b1137e26084de89b7130426d46018e1e18028b3c07d22cd45260429148a2b713048ad5293889e112c20c529183c600ba906c2cd02ba02f2154c6f304ce49ec154433b80ee09bc166835d05810cd619a84450675252e319858e8fe7013c261920c8d3f248448f895912ae1fcc4a580110d3e1e8a947c0c702294a360de802501f1107e29384c30bf2107a945c62f0c66162a944c6df246144462499110a50f0604102484d909a10fc48a88a8a50b0f140e15283921a19f2439c8ad10e54676133808d068e46728cfc267068e467a940c04f0a6647e293fc73321bd49f624c842ea4f7466c38f52798c7a180a93bc5c324eb2434476c95b11d949ce88e849ea4e31da432181830b79135e25c84d6a4df099c154523384ce1bcc919526d8de2231a935c13b012d49a637884eaa4cf04b4017520584ce4812932c5e711f318b447c89551205498e3799214a4c31b14376871ca3b3205c8ec871ca4bf476440b525da352024a8b5c08322d517462e886428b07160c32146018986020c30084fa87ef01b41fb4fbf85b21caa006c00d02291bf603186fc925b198c7df442d893a10b22c8c959125916362c686390b21496e02786d92326185405f477d8d9e17043be5259880222748de481f92ae207a49bc94f126d48be18586cb0abe48ba92bc86907114956110804b017d494e3ab8873115a24f290bc6d9242d4946185855f01d1493e09380c0a42f176490b48a392be228c21f521584ce4852926d237245120e64568838a4971b5404e52498d2613aa923c817115a233c274c4bb09d1491623783eca487170468f524187fe486291fc221247b012c05d52238e5202ea909c071242648628a0c26f22811bf637e91bd0ec21e8c9118872a4771eb420e5213a42621ca270c4c109c148e62759237822a208c46551998cb6091a434d19910d120ce4ab8832a46b1a64349923387fe0aa2918c4c100aa137a8dec267237948be397874884bb09748e7522d82ee077a8b5c705098614948b5516786ba459a905c6af0d6200ba8b4c4bb08161bec90c920b11991c0e26187030a4a45a2915c6f70ead48a637b84eaa44f019427552258a361caa911c8ad12a5246e4ac891b0d410b0e13782c2a443255c4a551bd8dfa46f204ec7330e9d026e04d80010139485e2609216a43f1bfc8cb521d908e214a90dc2f908a9468e2a4873c917f468c45f521780b2485a90cc2670dfe0aa290bc53109c146ae133821107fe46ac04d5215868a0a9a909c8ad119e46da908c05122f924a64948872906f0ffc1eb889d106d483e0098023241b1b8c2eb84e0865317640df432186520c8422a520b921221c2904c6b30eb917de360871e8be717dc2f98642a40f463448f5205868e0a9a901c7670dc61af2900c6e30bae464a882c4c1220947fe2058836925322b4494871a9f2b00dc0198f948df71bec2f284eca3fb4794032892723f7026440ac909102947e610f8075017d107e387807909f5107620e8449083d47de02481572395460e1329182906f099c41b51f5840a080c00b8125017547ce4368823929e208a8f8c6b90d5a45aa8f7c017002607fa8f6c013040121be13382a72352026241bc6f300da0aa21fbc26702ee083c1ff82a903be21bc49c883683770a340dd83f387ee110c1f95141810a4502103c66d0d21080e103801f040547ae7978f5b07b63d228f4c47d0cca45d28f3c17b037921f649f887c910322ec44051e58de21c7a8f1c7330eb9478606580f8a3bf04ac01742c5892a125c16251dd8926105a8edc6bb005d326606f8c98a3b322b449451d78e3e47563f8891e8503099401e83110501474e0bd81c2a3a3)) (q (ReplayFast.packedGroup 6 0x4f4e1cb93d1891e12ca9e7c65725714f363d087daa7970eb445153c1a782158a9e4c45d0c9a038c0cc823ea78f048c8fe53c5873e030a9e1c12306ed4f0646f884a91f723ec4b253bf8f361f6a9dec6e505314eee07a824aa773016492053b7891a43c29dac1c927671e6c20d53b185560dc29d7c65722754eb632b824aa7571234258517b81be043c1c0825722f620ac42b53a98da64c8a954c5292551489636c922488574d141ea842aa74f017c0a08092a74b084c990885f01354bd60bd821d00a24bd29d1c051038a08b41218642a1f701ec87d53a18dfe0a9a9cfd323028e46929cec17d078522163638037101e20348ac910111d20a0c94c845d05d222129cdc037028e46949b940098132002404d48858de6018c94c926f075a12041ac888510e94e6637992ee9a5f12740618d2ea72f1c0436d872a99d3170467453958272465a9c9c6e70a5648c2885c07d22154e4640a8927271f1bcc38f538d8d8e00dc379805f101e20348ac910111d20a0c489929924de0eb422e834b06a24e2e451938990f20c624abc0530535077640688332202203c133931b07fe05dc34d82a312ae07729c3c3d304f94d76373935ca70b1b441ed809310be0a0a942c6d325094e0e33990f8a7034634274537f82e603fa3b5c76b07854df6373805b26114dee02b86e507d60a72932c6610b5a49929bcc8f70bcd4dde02a84dca57f146495f53758282465a4a7c0350426253a9b9c6c726454dc6373805b09c54dbe04b92c1902a4b029b6c88b07114dae3788509006e4da63639358a6cf00cc8cb473b8e760bea9b2c03901314d8e321817f0b794d8636386ed22c64c8a935c03300be49aa9afc5fb0a32256a9aec05b09c14d6e01986ed02924d668ec8096a6af15b42fac5f50be2190a97cd2f905054d5628b9230a0831764820457b8ba6173c2b8857b0c854d4e37691d6a6a31b4c8c582fd23954d3e36c852d24614d3602d930aa5570164955534b860e0e229a4c6d126454c2e165930aa65f1b6499745838b02160a902c6f924094d161ea9344a68f1b4c26a53338df200cc09d9332a68b1b44141534387a6346a951c6d325454cfe37b933ea68314b4395533f806605248cb533d8e0a1caa99dc3b708353ef6141842b9f7a10aa97cd2f9033d4ce60bd9170a66f1be41534d29883a0ffc69453358df2018c0a1933386a6025c8d482a6a663031c1a98114a65f146c26f532d8e260b02995c5050e39462610f9188a653156c69a5327a2621352992c06926314c8e01e830723154c86021931f87a60a0a98ec53d009a0b5c8fc531b80da0ffc9375319818e04f48b448a791de229a8e6c0450a02473414152fda5fa248298bc3b70926106a8d0c38923421c8298ac3451a294c4e16b804d00ee4c2a988c6db053547368ac892123c916c62d891cca61f23144008282a61b4b1c42e530b8e0e1b6c984c2c305820a74888829aa60f072c3f75305809a0a5a981d18326031b1c8b152ff80ee0b3405c52fda2b20a0a97dc67522e14be64188862a5ef013c29a80bca5eb176c0e152f3808a1b1c38e892122b2462c978c2fd23ed4bbe363871ea5db233449392eb8de64a5a942c04509ae0a0c2df9284a3371bcc8cd48738dfe01c41a38872a5d318bc2c452e78e1a454a885c36d2215175624a841a8ba317542e841dd82ee083c0ee52e58f061af2066c7370199239601f855b11c94b8e43e8874a49319fc43b890c91cb167c47388e522864634924523780d648641a492369f8705ec7e152e1876e0fb2396c72d0ead4b7e1df85b2a5bb0be435e52db8c6e18f42c752d98c7619042c552d786921d5a96ac91f0e3117762ee84e2819b033417d52d3892212ca8a3c6cb018e00fc18580e9228e13528c3c559230d4b2e9659186a5a3211c87252cf888a092a919c06d24654b366f0855b25972304454859ea337466c93147238e46498a964c91f258f463487452c589fa1c82961c6f109d6463448f92968e73190c39c875c8e47440439149038e66240a960c9270e4149c6361871e9bc300fc9384ce98d9e135a66bccd719d2073c6f04cd783a6074466b52bf8bb21382411c82302294af602786d909bd45a61a29168a57724a415352b988ce12a295bc49104b14ad624a8258a5670ffc90952b187720612411c8230fed4abe166807722651c8e48f87218e461a4c39052ad8cde096a955c5dd22094aa603c8958921324242c652a79d96190a893c493224d4a9633a825aa547156c26a5249a4921352950c01725394a7e36a872aa53b01d4884519ba3364a5a94dd2970d8a010c490914309ad498e0349262a5331bcc15352978d8a1c7294ac70b09f50c0618083c9100549c62ad9186a4b701ac901487390e643a2920c6df09bd48d60bd9108a45318dc31e858a8e8b16443a2520d81d600ba901d0e90dfe0d1443951fd8cde43e28fac55b007e1b148989186a33f195c1235169822a47cc1534873919e21cc153513386be442e38682c0a2130804102849512bf19d487c495b8e2613ea4acc70509f5255e08887f492ab445493847f38a3a1fca4a8c07b23e921be031886e929f14248fe4941845a442a413c461104d24fe379919e927314c492d491d80c6496248ac07d2419244e02f926292131c047df46fd88021bf2483c06324292416036923492071304901490180e245a237dc4bb0df5) (q (ReplayFast.packedGroup 6 0x114c19b8ef29c67111c22983371c663b3c779c231046652ea767cecf2952395a767c30706163b3a739ce7306920d147714e738c8218ec31a863f1cce0d1c8af4e33888e114c19b8ef31c66392a3f8c44708a60cdc3f88ef31c96277c719cec5062208c411994af0aba157c7778eeb098200bc13786a909be14bc29682df1479277e7258ef3088e114c19b8231045a08cc1369165296e00bc77584c30abe1b2c01f8eed14f227ec06d898d13be2bc426a80b5118a38cc40b94b293bf14042818ef105ae38ca3f8c44708a60cdc118844d0466277c73987f106e252f41369165296e00bc26194bf1c9238fc7278e5100d2480c28085031caa0b5c71454bf8616530c53554bd889a111c229833713be1fc41b88e73046208cca5f830b297a29ac01784c1298752bc2af94c19db20d1473554bf9c9238fc7238345061229aaa5ec44708a60cdc739830b14fd52ee54194bca96f08c411994b68fe339cc2238453066e277c2c2857d046208cca5d830b295e3c642ae84c122ca3b74786802f205e1bfc03886a90502137c42e84fd0fe152ee2be8231046652ec7238309295e3c6426094bd94fe00baa5dc57d046208cc1369165005e3c6458554b9a352025aa5bc29b04da1a9c01754b588fa128aa57c231046629dc53c802e9e333c642ae85591c9d3c66729855f1e0139ce2238453066e277c11882331cae3b84a57802f04da1aa47678307147a39cc7828f191e221bfc72b826d1d9e0c1c51e822d13ba00f43548a7709be037427e897b232e02d471d4f1989be147428d82de9ce7111c22983371dc209b47678e57060e4ea442e8a772202156c78c8e730aea3c42739c6ff00e239caa57c44708a60cdc4ef8ee11cae13042618f051e2200fc37f8071295e3b3c18386d314f2462c2ad885d1e324404739d2150afa39caa57cee109863c4437f84c11e0a00fc353829b295e3c7c16b8e3b028e140c8cb54af9dc2130c78880710dfe130478285010d8a52bca5a88cd09d552d603886ff046608bc438892724c60a9c9958e73067a3c64a58c15f026d52be38b82e293bf08c4119826f005e130426186a72962395c7828f11007e277c767829b05920b2c71d8f1f028e143c53ac6f1232d277e2608f05007e08b41838a7913be037453a8f1f09823c143698307007e130c7888a3f05a238ec28194ae94eb25fc2618f1109823c1428088e914ea28fc43280b5102a38eca59c065012d52c6a5894aaa2c7458c47454b186122a0aa57c065273d52b68ac89210e3552ae35384c3098252ac1858a82a95708c41168e4f1ca2391c365829b05920b2c7268e291caa00e428780650de21c7449089272286205426b80990b7e082c10981bf1c8129ae118823314d6299c01754a98612391aa53c2330462459472786ed04de529401784c30d4e394414d85010592489c71454a5846608c48b28e4f0062013402b8e291c82143c38e8927102a528c1098e4ca94702649d380651c7e52862bb8e50a2ff1964237917ea6fb1c4c042937ca93f038c11e549d88f2103425188991165526e138826f06e1526632593d8a92f44bc028945ca92b07cc0fc802ea927198c113864b10ed0fae1f5946aa9230bdc1bb478b8f161e5c35e50ed8e861d04876548f892a19cc0fd9170a91b12540f48258a91719cc0f5825aa91319cc0f59170a90f12540fb8258a90b192c86b54838c96435c89e867ea903192c86b913d0d0151fe341815328fb20b448b547b84ae0c76428867e862f0c7421a8316a8f3257487a848b289e095c3a89477820a164a93cc67124f2164a86bc46101b608f27bad0d11eea140c86b54758cb61f9c3c79472a1db43b438e547388ea1f42a38c5ad0b8d50c632e9430a8bb1974a2e546f872a519aa36c1ad07e5519622c837f28c951ae372829ea8d319748865467855a0b6a1bcc6290a9a17121bac37908960dd2a25c46d289551961748318a8c70aac20e54618556517e9498372a8bb11d4254545b8b720612a2cc7e128a90e8e24783a2a8af1fa4258512d891e44b2a2ac4690fa54f8e32a846927c5514e3f684b0a8a318044ad8418a89f122c33587dca89b152c069544b835a0912a24c6e1053543c624790f0a88f17d42c952098d5a4822a22c76d0b79510e17f83dca2ab04148aa54418cae4fb214cc6e1053150fe23393aaa87b118c9d5543b88ce12c2a1cc6e50dc21f52a1bc78f0fa150d623494338fd24f4a878c39721e150c623a87d2a85721ec448942aa85f11d4124542d81aa44baa15c319087a0f7aa14c7e7284f1e443e854258dba027208ec54b0239508e150879b0839508615b91dca83f11fc3ed541d873a4fdaa0dc48d095950660938370a82f23ec2f554158fd2504e23293f90185504623287e927f1503e07980ed005d047608e80d2a81b0e6c14382daa8170edc1f854098a9a170aa03c6df09c150163cd81c90839500e15884169137226c207540188e61f9c9ffc6550fa14fee23893fa8b6b16d40c253fd909e23ca9fdc65727754fe6897865d06561f4a9fbc7e901854fd614393f30f8e0cca9f9c28707dd4f46232838f27a14fc607a912ea7df13d435e53ed8b4e081a9f5c1b307e14fa603e802ea7cf1fb49f2c66d0b4e195434853e38fda1f4a9f0c7ed09654f7e24693dd88d212c29edc46927a54f1e24b93c6a7b3063c11d53d7889e0cca9eac1b90951) (ReplayFast.packedGroup 6 0x3a823f8c14b0ab62dda06bc0d71d651d1e030820d01251646063813d01d1035e2238453066e1fc42c880d71c5e1d1c0278ea9061638ea763cead0a023ac25f1cd07126702a45bb814b1d5d1d1e0188e29009e01340258e4f1d9e391c4998e550f8239047238e4f088e18d4228863f1cb60fd42ef874692671b2c474886522b2230c49091871ca615d4728850123c9035e06b8e44831305342be8e5281af16443f88031088e114c19b81471266035c5f18189125615f4738492b80ca1b0428486f126b1062603284bb028e0c2c01880c71d8e24ac781805b00b23b3474382650502217443088650fde206c40a80e50312024a495c1470a0624aa763c6c10a121bc48ec926a97c700c42ba830b1e1e2f8c4078ec700b23a0c2be8e6d1e3e4e9a763ce3b1dfd2f8e3608641046218ec31a863f0466450c8ac8281254e459477f855f0a1e135206bc933028e0c2c04485910fe200c42238453066e2f8c763855d1e323c5c786805b205e09949b9885d10ca20542c2816f1cde017c06b93a69d8f051c1858089088e114c19b8ec69e0b14442c28f0e97c724cc0a3830b01121fc42238453066e2f8c763c17516ed2f8e03281470aba3c6478b805b26d640ba06bc031045a2ddc5a0897d0aba3c6406b80590fde062474249338f8224ca54ac4d5117e025a499c4470c6a1f52495c55f228d223649888c309a91d1e2e083db1ab116462298747067a1fc40188447066e22342c8892b1d8e0c24366918b10ba2184499892f152a38f40278f06952b3b1c3668309067a114c226872f0eae1d2437b8a95009e3c648a78efe952b114c2268e291c6e052c8a78e389257111c2298337067a16442268377152a2f8c3978efd1c52052c9178e391256453c499922b1c6d3bf60268e9a97c738f40268ed0952b1b2c018822d0612462c42e886110ca24cc49788c317c6396471e855f009631446838a9509b12f8e36584c90e5e1d5c91787490dee528478c459180622f8c2c88e29009e01347278ecf1c8e1b2c1c4918b1dc34564444459186160e24444859122b248bc1408ec79d8e016c0278e309d8f38d40268ec897c7396471e830b009e3c1c2af8d0701522dda446c453089a1d1c1bb833d0fe200c44468ecf17c61b348c5885d10c224cc445838908a6113419e814d028e394c72c914f0e5e1d5c37b8e50911b114c226874706e60ddc19e87f1088e0cdc118823322ca22340a681471ca63964770914f0e5e394437b80650eae13ac466893a911b015c119823122ca0cf40188ec71dfa3c14770830b071222244468591102a48bc0498e8104263bda770ce4f0a063b82782c2330462459404b880f101a20448a1918d11160e241858e4f1c821b2c67484d51cb63c64a5387c11ca93bf619e8e591e0e0c2c2af8d0705963c8428791a09d8f08cc1189165000e3b1c77e809b101e20448a1881911163c1472c92511e0d3c1603080651e0a0e241858e4f1ca21b2c38984d5124a3c6277ec06100ca08cc1189165045e082c77e8f0504023c44793ce831e3f084c77c4f1180c217ec782c72f1c863a44185855f227d3bf674482131df93b1e03280071dc23b1c7838f130a1a3bce2bb8f1a9dc3393c728850d0aee394a763c30b071222242c88819245e03a477f85771e312f8e01886410c7618d431f8ecf1c8e3b440a38389111222342c88819102a48bc76480591cfa277c049800700ca03a4953855d0aee40ba4efc2131d8d1d1e4ef87471d351d7e332947a8e8f1d7c4ef8eb70e5e3b3c366828110c224bc3a3475f97c6111c22983370fe2277c75b8ecf0c6a18ec320863f21c200c47238e290d9a462c42e91010ebe3924537c06324091d7e3978e470d9a00c48c591591242217441982650032006c22384511dc239543838e4d14de393c25c8ef312321d7c35e86d71cb60fbc1ea8d5a9de71bd437b8e5d0e063942537ce4d1c8e099400c801b088e114402c86d91c820fb435e83d30ebe29bc6a3875512313b86376871d09fa143c2848e4f1ca201649af895b2292390472185e107f20184106922c97c72f8c7224e57846608bca584be38fe2013c2238453066e277c75b872f1d9e08cc1178be30d9a0a04430892f111648bc3a48f191a9252c47354d49869204f41c44be3809e08cc1178ec90abe35246838349015204dc7324a95815a3a240c88be293bf277c75b49e58e0e0b024efc233046245943f8804d088e114c19b872f13ca2a547278e290d96277c72482c10e261c1c7288e550a0601949a94e3b8abe35e254ac30b1a1d279602b804d046608c48b28031051a27941858a951c6a3a040a38e3b1db20d1c37c8063071221a41534e3b846608c48b282cb1dee3c0c10986ed1c7617dc92f80089c77113422884fd0a12144477f8f011c6745244ad8713124a38b62fc841a952b0c2c116855f0d9648bc6a48c511aae24c41a388c309aa13640cc8e7f1c5a0b2c2878e8693cb1cbc0268233046245940188e4f1c521b2c4ef8e490596395428786ed294a17dc72989212286461a4efc3470df2018c92982a68fe3111c22983370462113411987f11c6609b413a9165296e277c0178ef313ca0c2ca558e591c920dcc1a38aa293cb130c229822d089a395c7938f051e2238ec1b98ee1068e2a5407189e49c771bdc01f82c9059638ec78f81470a0652a60329203812e497c94b4ef3888e)))) (q (q (ReplayFast.packedGroup 6 0x140c7564a8f97122e74534c37f16f5299637b919692fb46140744889806e00cc72340e580ae0faa046c0c72471002606b84530462111c1198009011a03942fc9165066238ca2fcc5750bf2143c284922c8bf338dc2808e3481cb035c0468733001213f475084530462111c228863f0466062426086df22ca0cc40728e291c6238e41838505029638dc3858585252a05bc2fc897b0d7a136c3c4877281cb111c2298233046200240c491650662023427e8ea1045e144428494af1ca63e548178f0d04ca0c1c9b98585252a2174432816f1cde17ec40a897d16a6031c02f8e95260e4e9a046c009046208cc04680e522ca06260c4850f0a223c020c4ce390a1638d2072c08d00123a84119822f01ca38a471e8e311c720c1c9b9814b10c2222c6a483891c560cf40ba813681cb08c4119850f0a221424a578f011ca63e5478d902f1e1a1304183937310c22194445881507120d1c76e826f26be00bc74a80590e8e3a12046c00909fa3a8406b8453088e06241988a9d0a1e14240468e471c9e394401b86df2772136c2bb8e410bae528c71f8e5b00be4e14105820d296502364b58eb70aee023476480e51cd502362bb844708a21b7c78f805909b6175c1fa808d1cfa397c072c30726e63b846a4408d88a611342bb8377028e00cc11680e5060e3994063805f0692319c0718d851112063c046488981c6062c5478a930fe903960a38033111220648ac93731cca031c02f834901ca29945348d4703161fd2444c1470066203c44487471a920e24730935f1ce525ae320863b0c6a18fc953896b1e252a760c48ea11c5238f4718896b8dda1b1ca569372831300247508453046211341199165031238a471e8e350a0238dc2bb8e2b06ee0d24119823104da130c017822d1a32319c1448d5101c6368a0c4c233046245941368ea10a1e14247278eff098600bc2bb80571d02051c0198f0708a608b422683771cd6031c02f8349154234646338a9d051a361c0c5818f0fea0236407809280133a84717808d1b820624019814712d6002453a8c8a801325ac7178ea1011a37040c482330462459413684c3005e015c0a38453089a15dc8a78009101a20548808833124e147c74c8e7500be244c771871312b624942f08e889d3349846ce83491cd53a2673a8e891d32244c0bb820d1dc6077c1fc91529e4f017c03089251cc10026019800924d6025c1058061228e3982645c033046608c48b28f131dfe49843628921124e450c40a84d7001216fc105920b1e4d25ae7178ea1011a37040c48147006608cc118916501ae1b84136822d0e66322c91684b90d8a15f42ba8e6d018e017c935880f101a450c40c9101103e135c48981150b7e3b6c19e874f0e1a0b0417e8289050e039401781c51d0606340cc896b0fe9322e7178ea1011a37040c4814729550626119823122ca3a847278c8b0312396278ad1952455322e119823122ca393c01c86c50dda4984645891f1ca246349134189807215d4728818914e938ce36f809c83130624a514dc1811a3a847178e330066051c78a8dc1088e114c198822d0a3e324c6b880e31c1d3c56378806526d6025c40a89270e3a4a5c35f86c31d923b4c2958e8d8bae136a719ce470d8e00dc6458e510de201948eb4c8b9d4215d472c8e330dda04e438e925f1e5102367508e2f01ae0894a57808d1ca6529ca5884e51c8e1b1c01b8f29101e204440a91431152249c38e86ed0dde396478a85f9252a14642c28e4f0b42167c0b784d70c8e15349328baa811b3a847178e8d191608cc1188e8d01ae1b841368e2f1d4252bc261802f011a1ccc3a7828924a22db2046cea11c5e52bc0468e8ca953451c7484e8d9d4238bca5794ab1b8252ec74d4dc18e2e190431d86350c7e4a9c9cd936100c6017c7898edb1cda0b948854d359dfe4dac7644c8b806652bc38b82310466459429f8c8b14ea3bfa645c03319163c3437894a8991709b40198231045a08cc6f0855b23ea23145788d3519161bc440b802f051a002402b8dc1031e3a0a046d4bb098608c4119826d22ca00bc02b94bd1e0e3a0404680331242249c8a1881500121d1c10591471d1952f62618033297e24844939143102a52f46f080090e8e082c8a38e94a97f49849668f1aa97b08c4119826d22ca00bc02b8e851bc23a02746c23104663a3474a91651bc23a42a5dc03326e64e6c9b0886500be018440a80090416451c74c85851cc13ca6794809704160184a5954b1a94e130c118823304da1b848b2802f1c9e00c402b8e4129623ca43a3820b2967451c72154b1901e20548a1892719d2498494b8e5b1cb21bbc37987331cba39243b391aca94f08c41198e51294e1bc403291651c9e00e490154af829a051c72954ab806629d2a53ce471ca24dae032936aa94b025c0328eac9c6715dc28f8ea108a61134228837729462e0c7198e72a94705040a38e3ea943190431d8588a6b301c449f5253818e04f491b52518b0a05ba916c5751dfd3ca6a51922c9e2b397476a939b26c2019402f8f291e2a161473b522d813600240a68e52a4570194276520b846208b402b81bea3b7248439051a18e6646b28a3c231045e17ec100513f8d8a1b1c775805b1d89438611882330d72476a78fc6df0a56137a788c3d508022a92767c2310466482a71dc4470c6a1f043e187d096ef217c04940d781ae) (q (ReplayFast.packedGroup 6 0x1c0438387050c0b0dcc72b859281671fa4259408d8012035c52988e7011a02cc78b82d114e502ce0048a5304de3a640468f011ca6239c750823104661fc48858e6f027a2634026802f09863c342808231045a08bc4ed8a1112f2293c05989a31696295c302820114b6074474a4b4b8b7e06449058e84931b02347298ea114a6239c3f8910b1cde04f4004826f1d323c0406b87330c6a114c223822d0c7e0cc45ba8b771a0e012c5b48d0509961d3c68486dd0bbd1fc60048a5304de3a640468f010d8a394c75084530462111c11982c906622dd4817932322b224843f8802f09863c34499c5010de24a5a3f8d02f1df6111c1168451009602a474283ed12660f4c62580dd16e102360048a5304de3a6475084530462111c1168451046639140a5808d05a20b24198898d098600bc02580a9015e02b41f68b4b0fe2142c5788e8116822cac0c78b708fe33c0c76683070fe126364c68f031d9a3c3c2ad803f060e1b4c8c584ff17c744dc26a498d8c8218ec31a863f131a2f8c6f091f5118a1bc44009373254d2f8e77f8ec90de24c049b9408d8012294c1378e9917c630fc046898d8a0a142c77f408d987e2f8c52988e70e1a0b0419e8ea11c8a052c3a8800904de3a64150898d1dfe38e4378806b01192636119823114a609bc6a3802f1d42239c8858e450296156c0b8898c9a8f3a845f18a53001209bc74c8e450296114c223804d06624b346a34c3f9d422f8c529800904de3a64722814b08a608c42238233098600bc0268331187e351c6f088c510024dcc74d4d47809a08b45788b691a0930fe2858af11a1d2f8e06b8a53001209bc74c88e714e6442c7508e4508a608c422382331e06156c96c84c3005e01341988ecd060e2f8a539d10b0c8218ec71a858a91cf0024529826f1d323a84118822d14e6239c1648c3f1a8e391c72a8e591c9e393402286c70a164984490914322b2135c14191830b7e0f14720804b0389351e750800914a609bc74c8a7311ce0b2461f844708a60cc4320863b0b12052c164826f1d321904118822d0c7608cc11784c3005e02a40578b4b0b1e04dc19e8d470fe2142c7154c3f9ca63c0478d8f17205e4ea437686c52959239e539800914a609bc75084530462111c116823311ce30fc7298f172942130c996802f067a0134198902f26e630ec683886101ba4db261fc00914a609bc32082310c7608cc61f804d244d30fe750800914a629cc473826f1d32114c223844d066248ac018804b29424cb419e8377187e052c6a381270fe1351e7818ec91a8e3b849b94c3f9caa393c2858c3ea4571904118863b0466489e01791d789861622473c2fd23ae239c5ba51d7809a52da473c26f1d322bc4473850b230b3954715c3071d99239e1378e9915e208c411988e7232a130c0178031009630fc0a583070ab64b2c7664c3f845a391c72a8e591c821b4c376929b24c224848ac85270506066461f4a738c82002452984530c761134168870705820b0c1bb8a730b112dd67298307205d2bc65788e4e94e7113422892a90a52493c535c1ef1c55001e2ad800694a700247508453088e1134119822f14a60cc45ba918514e60dcc5358136a29f14a43954a6b827229ac5cfd14f1c8929ae7ca8a6a94e72dd45398b9ea32b190431d86350c7e394418392a6a30b2dd47508a73173e3a741a38eb6973f16147564b7588a6294c75780091d42035c226837116ea2e7c7398e751d0e454c9b98865118646146f094c0a30b013c76791e2a2a739c41a28ede9d0f3b0c1a28e649ceb1ccc380875c973f113422983710c8218ec5cf86b10d6e1d742c74b9f9d5e3a845ba814b089a114c1b88a73088e294c198800901ae08c41198e99173e39d40178e871f2a0c1c764850b1d993e565b780a919fd3a1e320863b1d0d3a6611882330982013c0174b9f9d5e3a845ba814b089a114c1b88a73088e294c1988009046208b41198e75173e00ba743d24b0b1d2e7e5b48b4b015234525bac45314e6111c52983311d5e002475080d70c8208c431d82331ca2392471f84c30b1e2e7c017804f1c9e2dd4925919b1ca92e7e757844d08a60dc47508e491c7e05141a2817113012dd6727924b0a163952539ce9909ca111c2298a5306623abc0048ea101ae3914a508f951d0e29cc28284ff1e0529ce0a5822d14e62da45a580a926523aa25a5cb9f1696038c5ba4b69815e02ac59f8b6901c62d82539c14b046208cc539802e9d0f052c1188233009e00bc7438a7394e63a6c1838b77016a25ea539ca73229f0c1c74d4e87888e114427e8505280e3b342eb85d9060e3c8c74383f507b629b27cac0d7088e114c529833124953ca696493989d331ad4223845314a60cc406b8e898d4e1d3a578c3071d91294e7578233046209b4004804d005e39d47508e45046608c4136804d005e4594754814b0ab613fc4c68af1016a294a73ac4c31d59396e136804d005d38f6229844d046608bc09b858506e52dde1188233147a28fc01748e789ca52822cfcb77270d001e27f803f0b3e23944738007103203a271ccf071cd6442c76c44d3a2861fd40c684d29c6f1e0c3e84e358daa130c39991ad08a218fc8a087a71c631e0c3b94e2b8f5a106a714c12716cd3706198874e9b0b025c8d492049a8f4d2c7644c8b80c649749024aa182d62d8a004c009153b38ec7584a939d52) (ReplayFast.packedGroup 6 0x1bec46389011c923b6c7718033267e025c76e8815124e3c7c8a949018012021c03e86fb1d6625d4463890100f6017404686f3120600cc72191ab1c99240e379800900ba023404b880d22024a644818347232e3bb2481c6f3011a465c7894901801201740468ef11caa3b7c79080331b09231e004801312d6231c8c28f0e918f142446346fb810e15f4004808700fa25d404689030df63c3c72a8edf0066487a37dc975010e240c5298eb3001201ec03e808d0df61bc48cb803312021c248f146fb92ea002402e808d0df5294e004807d0242023404482e316d9240e5398f170a123c32480ce551c86392472e850912011bee7878e511e1a00cc288936e810f25d4004805d0046023475986fb0dc2021c7878eed1cda394406388c724d62034880881f24c63b6c08a833d06923c4c39992092359231e27e850f22b63bfa043c00900ba023404385090de24d9c37885091c7e231c55048898d8a1352043c00900ba004c0468eb31de239547388033230a025c4069101010e3a5c0408edf0dfe241a043ceb31de239c472a8009002646149298f21011a25d404481c9010e1c34444833d23c522267598013230a01740198097101a207c94746fb92ea002402e808d1d6622244b58097101e456437d8f0f1dda46544748eca8df72bc404688891d6625d44b58a750012022416f82b50102023402e88891d6625d44b58097101a4634407915900423bc47668e551ce23a5c9d4939f24a61bec78186d11e423c944818f2292d746c4004801314a625ac2849185a30a141c78b496b9e1e39442878eff1c6625aa8c2c5090a063c7c7814e4b94a63bb47788ef50dda465a578c08d011205ac5b64975811a0024044808500fe25d416f8af102de2db2578c089001202144ba82df089a01fc229837100ba004c75985751cb22bc476f8ec31dae39247258ed89cb3145c9204af1801201745788ef51e423b4472c8f071c97143c9cd4af1911246c4004805d011a46944388815012e392c1a98cff23ea2bc42879184a3eb3bc42878eeaa34b1be490282a722d30d4c73449758012021404482e312e9454e76f8ee324c23b62725ce710a1e39aa550d26b1c8925d6004807f011a02245508ef11c963bbc4ba85112349392e725800900fe39a40428ed700ba454c99985751de9454e27e850f22b63baa550c00900fe021404680891542454c7399169234b01fc279857502de2d9a8b4ce730a2215d47cacedd068a39ba550c44d001201fc229808506e202340448aa09dc3014c7704f0580ae394a006c00d03bd0ca602c83289dfb1c1c94f4efb8a72162205cc21b01713b86370832f05353b1e0ab815d00113a6636a874e9d2b1b5499e4e5b8f220fd272bc07325b12ce6320863b16720022729c3272891393e36883db25f1391e1a2821107fe4e9c8d482a29c831b6c16a872a9c73217c8c14e3580aa4702715c453088e08b411980fb01fe014c1994dc18a0613aa6a3c05101f134260b2804901793416118823304de02140174c3f8da601145f1d1a523152e7e37c8b778a1647d25bac2310466396a5b4c079009e3a6428e86a909bd2d2e28886f326d12a36335825694e7141c7824a5b8312480c7804a57a1ee128a529cef10a123bb2528c08526592636458849e92ff1444363935a916b21f445a4329846208b419449758c8218ec2c747f1a6e617de770838881af497c2fb40af8a0e4cfa054c34724ae4812046c0091d42391409e81471cc601cc717400981ae3a84004808d11ce1fc405484fd0a76148c0578975059239147548eb11d5a3a7409e86c526b2398c2be8eb692eb02bc004808d015214ec27e8ea11c8a263409e857d1cc502be06b8009011a239c3f880a9016a02bc75084530462111c1198975005e09b41988b9f12f525d604680090152148c06b88e70fe202dc05a853b09fa3a842298447045a25cc4ba8e451d523ac475686c514a60cc452880e312fd294e223844d05923a742568ea500e2262421382a894a33a6c7548605808a1b4c5f193a88153023406b844708a60024302804d066202a404e88e70fe23a842268e451d6e29441bb83730aee0b444bc898c94a3013474d83071cae398c09e83491f2926367588e451d364d8475b40a981ae1b7422380090c0a023447387f1015218d42d4868f0fa1181611882330c0a1a9c354802e8c0b035c004808d11ce1fc42298231088e08cc4c6802f0d6a181416b8dc08c0b08cc118898d005e1ad406b874f1c8a08cc118898d005e130c06b8009011a239c3f88ea10c82114c223863b089a0bf419882c914a6294477f8ed90de201c430288e71db215f498c8e6a94a7130c76f8f0f0dfe01c4529857d263239c2529c4c30c82114c31d844d0c0929462618453089a29441b98e571ce62a342808edb1cda3c4c93188691a912946261857d15fa140476d8e6d0de64c92508c06922d1263606b8453088e09b435b8dc091cf1b7c027852f09bd1fc604680091d42114c223844d0fe209b41378331147a239c183898d1cae15f41b9498d84de3924226949b1c7e0d1452048e7845a27641368e4701c629423f8c44708a600244c6804d0662239c3f8808d1d423bf47228ea9060e4dcc430888b0a72341476385750aee3adc6a48e62931b08cc1188a63005d25e67638ea891cf3ac43f8c08d0012035c32084530c76113436a853b0e56))) (q (ReplayFast.packedGroup 6 0x1134043800309fa4a248fa8eb10a12143c0c48eff044a004c018805100a617e47408ec91e0e15dc1bb86c71cd6017c0a0834918ce0fac0498c8b101e203476c915910661c4c4ad9149050624942f083f90316077c74843eb84160834a54422589863acc11682331a0a47040808ed902b60bf419786f31cd63b244838037220623a2001ceb1010e0224759822d0466000c2618415044a00c401c80371a0a13ac080872307d5089620a8003010e132411289df098613946828055245a3c02112c0870006132426182251a0a015402880530ecd08960438003082a13241128eb3046208cc37d91650e4640bc78d8eef1dba1b1c48046fb9db2231c0318eeb1cd6050437d80968e471b7c9aa46fb9dd639cc48142259d660354112822d0466004c02e808500fe04048e08913065e04e472c8ec9012e3b649c68e6a8993105400180871d6608b411984c90e461bec009805d00fe244c2ba91c1020204e417e832f012e30fc7628e871205244e77789131db91bee391841500061bec4efc5751dba018c52985750b0a244e73781412972244a37dc7230d8a132420a80030986021c0448453089a0dcc37d8ed71dde3bd403189df00a60b7c28f857722d234524efc231045a08cc8e0802f020204e413682fd187e3b1237dc8c71ce61bec02f890312d7050404b4903901a205488089272532454a37dce670df62406031893e918f02240828e3d0df604e40ad86ed1dba018c52d4723882a000c26180871a0a01444808ea102821c8c74285771cbd1c8e4b581390986341402987130d8a08b40a086fb118e1bb449089272536456440a8903013203fc39182fd0aee23a4817496b8b0a15d477781411cdd240600184c31a0a021c02880530d8a25ac20a8089045a2404407915913be16142ba902f11d20bf49bf4a538aea3bba4efc4c31a0a014c0448453089a277c1bb82e514a1277e08288c69203130c682805100a61b144b58713012e017c3918585118f498437d472380be3c9c73746fb8c8218ec31a863f1de6457a20ac003010e1bec391805500a2014c4638901082a16143b386c50e4225ae0098921124e450c8ac881509ae025c04d80610416240c8a38e78920725ac4ef47679d923a043638f070dda1c74490915923063bda20ac0551202014c02884c31d6610547648e811cd61b1c02f8097101e20548ac892705061c741ed86ef0dda3c2478587671e0d105602a890100a601442ca84c301123acc116841502e603fc17e8a53101e20548ac892711d2498494b8e7d0dde33a44814a53812e017c7314415845e23148a188171242025c04d929700be018410586ef1cc239dc20a91ee92d7064c14149039da23b5476987678e661d9c36e91ac920308b409c814d02863bac73485851dea1bb494b892122b2240407f48c78e46004c00188c7027205340a18e3d1cd1231e39180130df6000c46380970136018c030820b228e3a3a463c0870e46014c028805500321bec0018815124e231c48180631695240e40a8927101e450c2618eb31db2454c73f87330e1633a494b8ee50dde1b7477387670d79231e76492eb1d851c8e00184c31a0a1bec043822d046604048e082fd02721c8c4748865102a025c0318e9c8e47470409c8eb3046608b4080832f05fa130c6828ec51d86018c05480971da220348808913118d1bee00184c3010e3acc1168233000200c401b86fb1a0a053408082fd065e3b0c0548a730e46231e2c28a5289d7231c7644003810e3acc00184eb120600c401c8037006a08b41198101065e3b2473e86df0bb2138a481c22d0466240c4b5813901f525ae4b5890314ea3acc11682331e1a47040ad81011cda0bf4197805f1d96025c42f88e892d7240c0a6896b101e52924b5c14d1d661904116863b0c6a18fc119915902020bf419788e914ea4a9a481c96b120525d60a6936a92d7014c00982fd01e625ac8ac88e91d3525ae4b588c924d23ab24b5c233045e0194031805f1db639b41b681369207014c0288055045a03fc09c8d350d8a29d47418ecb274a3be2275ceb3045a08cc776806509d61bec04b880f102a45644938901020244fc8f249019d660bf419788e91d891bee1168233120513ae032822d046604e4275803101f513ae09c822d046603ec09c86f1045a014c2758ec48007021c37d800289d703fc17e84ea8df704e411686fb00ca1bc448091c101fe00c402982fd1da213ae474918f09d52406378822d1202470407f803100aa014c17e8ec90d8e458a480c6f100ca475493046fb845a3c4c8e08e3501fe00c40298eff05fa3b2c930915d11d1000e043822d120209bc4b5800314ea3c4c37686fb24c21b1449089272286205426b8097013616fc030820b1d263be410992111d051bee759823104663bfc2608055005e25d402e936887d70cbc817400384de3acc1188233000200c40018039006e00d45398975246e294c03e802f098234d4740832f07d61bec78449758c8208b431d86350c7e08cc4ba92a694e708b411989751da1294e116823312ea39924b5c0871d6608b41198e4b120700c45294901810e3acc116823312021bcc4818eed12d6465c529c0371d8a25d619781009207240c480496b8062465a481ceb70de6018c8ce4901810e02247598edb26d63b0c463c2e31dc11bee3619352810f3acc004808d002601744ba808700fa) (q (ReplayFast.packedGroup 6 0xfca95fc79b0ea21f7a95ec2ad014a0dec92582e0a54f1cfc18c4ea185f2468a69ec46f222218d47608ea50fa61274750832b071a391462280dd1a794a8e8fd8a9c851b0a341f6529184ea0fba77fc87b108e11bc78b8d81194e4a6c06d92910f3206cc77f4def88b637d470f847924e62a726b1cd631cca37ba94dcd811cca3892948c65925213bfe3ea83f30e7e3bfa94cc49f1cce116c62b529188b6385c54e8e651aed4a3e22d8a9ca50b0bdc22a4f139e26259a933c4ef0b193966224844f1cb14996737925da1e6095292bce6f276a0952928c847070a4902926c27507e5490645884a4a47309cc8c25155a89e45545464a0783d6294a081c47f094a22bc4ae8c7d140e39a46518131020548de17a8454a45b11ac149879307dd3c9e3358f26a457079c94851df80e602f28ead1d51b59201e4038856826304c48ef5227890e095a887c13324cd04be11883b9221d04a60978128a44b0a440d883f2a42b0b7403b82e4a42351946f4c87d1095368663e8a9d1bd131966328a9d1b41482e8e780132395480e04082c0a3fb069c0da802ea3f7447425251f583d2294a8f7d0f70949475e87b8256a3ab043c67e51d1870636b28e6c3f107de482c22a51b9889e11142299168a363113c22283ee825304a401751ab834600ba8d2c3bb0ee529f61f783f100ae0a6a53dca7b14fa1af28cec2ab1a89210642088b697cf358c2138be6a33737d42138c28a32b2c7c59186bca30b0ee4017518188d6443c89183bb0d7934361c28d0ca2f70dcc8a98376a2d3448c96e8454977f2efc8bc8c36a2cb11f423c8cdca2c70e0c1c28d4ea2bf014c988513788f644da8a9c07d0585451e12584a900a2472a89fd1811efe414c09f8fbaa26f11e46c74f9587761152793c10f04ad385e64f8a9d1c2d3c0678083f4925f24bc4304f25898a475a791cd3d153a3112790c05509c5345e1c18d169e370e9482e42fb81a20bea78bc3851b013bc6235837d070635146d682871de139de32d8e769e2722e42514f0f88fa095a786c84715393c2e24a84549d2f11b474b4f0983b619a412a4f078d7a3bf415c84189e070edc7694f01889e0ce277fc275062d3bf63d387ab0d793be61d583f08bab0edc2ea4ef788da12a277ac28705c93bce338858e9de30bc419941dd80da0772777c48722f5391e020938491cb13fc472462380c6391a1bcc62306f13bb6035924c9dd714149a94ee78da64732772c6f126553b8e285919a9dbf14049614e718f2a39c276ec6e309b5390e2488e429db7198488949018da22402534c38314d137060328dc09db311a4a2b4747806a1d1a76bc47327f13b5622f93d89da711ac9f94ed180824e1a767c6d926813b3601e92a29d9701a490a43b584d60ed2177c26905dd1fe613487f88a8f12f42a34837841e20da764c4611cfd39be3358e6e9cd312147344b7588de2dd24efc07913bd3b1e02293469d8b0b3c77e4ec380e24e8275bc083228d3ac6382922499d3010c6744e9d88e24eea74bc65b27a93a4e02c92be9d23020c9af4e8f892247f2743c6f706921cbc3ab4e6188ce0922529c6751cc129363708a5287cf0f9c52645dd8dc61772682c4c31a093a1632e94729d0714d495e495b810a256a740c491291139fe328949e9cfb1944939949e9cf3092ca4b80fc9cef12a412580cb035139ce0db824c9ce30edc8e84e6f89161f6a736c1b30f320fc2735c2ab23b939a633393cc9ccf11641c2849e9ccb193c86b4e638cd643d44ae825508061f6a54ec6511539398624b813504c1397e3f18e5d8cc619fa72cc3b915e1395e485867e9cab1984728c64b0cfd39360fd92b4896f12dc12a4e4b88da0922724c66903a209520b6c12502d9390e1ce84b29c7f19d471ec12521f138d633f8d8590ce1f6a69ac493276134568b98680970707a424a841696eb1e443e74b4b88d21244a2b4b39889e110c143833295e30dcc1bb80cb27d12b1e23593d707dd2a86235828727ae4fca54ec0dd047929ce03b82cd0179296e02682d31ca5294e029832f053d293e36e91a0949b05f43b54a2380c64a624efc5231a1124e68a191592509177602c85dc924b01dc1688938922714a495e4907808a1b4c26b490380ea05ec10d820492030f6c1414767a4f60a9a154c3ff055119061188233149e29340174009a3820022275c6d309d5108636980451249000e481800300f2149c26189df1a0a08cc118802f16ea0024759928912023b3c27d85fb083e11442268421153a00244ef87170c76055c7548eaf045e1904058850b14462b1c4dd81cf1d151906226845306e22934520850b120d18ee16e80bc8007000c71789df0ece244c52980090c8218ec2c581272381294e11786410c7608cc2c58ec7026d244e72b876793be244c71d8eb308a6113447389010ece002403b807306e2296c5298ea094b701cc7314a5380ee25e474e9315068a02845c14913920614e448989df8026012400449139672244c8e044eb808a13aa489c6410c76244a492cce907b64c3a489c1570b15241e7ca8eee9207000c717490182ca4702463c0450da6462a3b3c13923820232391c07f1c791bee1658ee08bf3008c8dc44eb89aa44dc8c544c98dee4dd220ac225042647ec43240039c76000a1f5c6d32749089636993208313148416d929e810f217441981de800702247598453045a) (ReplayFast.packedGroup 6 0x3664081847f08b22a6c5fa88b110f6331c9bf8d8e998f0edc9c34b398cea445459c4a99827221d4a60912f01aa06ec8b194a50fc211b454c848929620ba41d28e0d0f22116454d88b11d3e4a4254dc45909492a6643a94c1225e06ec8b1865d294a1f841168a991536353c6638d99091619ac0818459094a2fd4457945d292e43d44ae81a7151a392412a87db289e04146d481c90f361d4493c84f7005e033c2fa54c18fd25292a5fc2a1082d52f642a94bb8ff6085a9f7c58f0b1a15249f74f23892a3c8aa5cd0eb1cd1255e372895707d912ae2558fbaa4af19ac24590f512ba495a372c3ed0dca0fc2a5bc79b0c0552ce24a8418a95f152c2c95387892a4e1a632c67518c9529e23681b507e6014c12252bd892a4af2785c3b71e154a4643d92911005458e8b194af1b31529643a949f8f223a12a3bc18728b94e1e1f7845504ea0b9c18a524d90b210fa456c3ef0dc229f243fc6290ac121d643a8ca68c570c649c5887f0c5622b42b3487588de1e440dd8227294a529c9c387e1295e52c423080db05d24934a4f83ab29661f5439f831910fa51dc23d8874a9670ba423082270c8a439ca3b54b183763602a57c383070235b2a55c0ff1efd52a623f84a4a94f52946cc81390376353c06d916301fe0e947bf54a58fd24e1e0dd8dad08de1e448bf87cf0e7e360423080db07020ba49c38de99bd20c62a51c07b03fd4936230884510f208dc9268312a93f11841f783f104ea061ca4f54a185d20c4a948c3ab25220c4aa4fd181046d49360c3924ca92319cc130547787560edc45184811bb937de6fb8c10a8e71564763540385c21ca470a53f98cea441a9c3c4611cca385a90ac3811b0146066f483129cb3122487a8f268413088c3068208837711ac9c38d45037619743c887d50e961d347698b230772112413982f1071a4dbc2358287066208b490a8e590e0246029c3c46b03761e446a2828726ce51b476983b7270e383290ac0ef065648540175387a3a237d461493b526ff109c82647119dae41720ddcca728061d343c88d4502721c449c3846b05e20a1c1c683311da606ec22483bb238603ec9bf9150a70f1c446a2838d08d60bc414383310f224e1c9fc542184be33f29fcc2871da60fcc1dc93f88e231c448bf87e12842474422d87911a8a3b4c1db9137094a5126458884726db2a7470f4711a842500c8e8845b0e961d343c893871a8a307442388b1050e3b4c1f9827307760edc1dc936d037e1af489b804b0e4a129417087e10e221f12a10d3671c19501e46d882b0ace054c2a09476a8071e449c38d4508d61f5432c828708d63b4c1f991b107720ce49fcc051037d4fa631485c6a7b3447425153d78b52423a9eac5ad096f19a425b53cd85e20e3419953a58c9e4e9260ec45b183a193c70b53bba282164a9dcc1e72549307622d8e1704762a740c88c1ca76b1974897832b0fa933d667a8d30a763193c22d93a5832208ea9d0c2bb06f54e66888863500061cfc3c887d4a71b1d6c1618370a70f4d9c0818e0ca70b07b4a104d179a2e34c29bfc371005246829bac4e326e20154198536f88d60a4494d536d803600b40df5369892212c23cbc46b0f2e1d343e753678fd24fdc23584b1089211ac3c88b75064e0fba932c79b039249929afc0dd04714d6e31c935581de034a9a9c131254946962db87a50f0e469292ec48b0cd64974a27534ba09610048354f718a023dc2879c48b21e54d1e8b8807b21f14d0623581b501ee091299fc95d1cd1415e81d8fbb06a6415a99ec22f04ba0962999c62f0c66164a996c4ef0ce21622995c04901754ca64b08e68a64b005409b53218cd2122c73481db24b90f961f28454a633225c422531583d22e0c20d8711058201f412c531188d60a440da83eca61f01f40408fb4a60f1ef41704df7812237da980c07504094be63cd87dea1e70bc41b8912b020a1d448798a8c85270a4c563483d91da20f2973c07705854b3603b92e6a1e743cca2752bd83ee500a41dc89710754a6e07b83309e471eb40fd841a9dff07248b84d3d8cd645e2695c479084e128a67acbd9084e34aa0d9c3b907dd040ea3481031e2e040c0d9846f08fe04e469e80ff19ea1f84778917f16ea360458f8b23194e1e44319873f01b64a6c425887d06320c5c173827507e60fbc0d181b10892443c069802f257a351267ac1b319e934f60d9847f1a7a196477f88b1094a1f845ba8d81194e36b439f80db24224a6a69ecd3d1de311bc3f094269a7b06cc23f8cf5894a3bfc4584cbf997e399467a41b388b6116462b410382060df409c91d11a8a3bc458f8b2305e21d343a5911b0f22489476991c308920eec0d98e58820711bc23f879102061f843e88ca71c3e18bc22d8a9d108a211c87a895d1162127c7918cfd0cd63c9c54682551b5a04141788d3d1bea100c6a287df1da60e343a8844906ed3c8e5918b1f244a35147698c6588920ee459cc13121f1040e3c8922508de04e408182f11e460a1c769838d08920eec59c83310e9a1d2c07d91c3005252440d9d1ad06e1040e3c892251e460a1c76983f304e611241db83b9030e06cc97c847f094a22bc45890f5108e319470b8f27259a040c61b4f239e464be622d8ca69e4711fc25288b1108e3c8a96ed273046d4b36327823a9b4331f422d8da09bdf37bc65352cb8ce2256a961c7950366))))) (q (q (q (ReplayFast.packedGroup 6 0x96408281530b32186c70a4c11887e03340e08dd3194e538471281991fb12f3621493d91da92efe14480ad05c9297e136826f05b929768e88e0c8fff53846e9443f887e351230fc659286d06ee0cc81ba8937012407d443f83160e6424891288797074c21f4237877a106a0c5c18b1b0106569bf88ae83173e6406694df09361f840c58c4518e6321c22e838529ba30dc23e84a5115e43d44ae8c3708fa19ac737938d289e09543cd81050ea207248938c7d26422efc3068ca28317126c3f094df1f32033423080db179a297c6918a5d1a1a34c4a6e8cb308fa129445788b121ea211c1e590d7046e0bb4175861f0316065412b810b0ffe24f44ae833d1cde513c37a8756979b126ca6f8c1129ba37bc23087e1070a459425288b1108e399445790f5179a358c65f8be70c2a18347104d638c2a358a6f7cddd0fc233949908e0909064e1c73188451cca181c7024c11a9ba3e6424d94df18223c4c24982ab01b611843f08da1251a37bc23e84a5115e22c41e582e7181537be78984610fc211fc25288b1108e32fe30a8cbe9b4303346e94c11a9be53747cc849b19ca03346de8f1309260aac06d84610fc204e42458c111b42458c1738c0b108a39946f74da19b7a1f846d081991bdf18547024da19f02124c11b8fd9108a01444ae925723c2513c22794e29823122c0668dbd01b6118409c8c1125c6063c8b1823705ce2114605d0f512ba4e34a27810529c5126e6a28ca729be04e406d849b01fe39fc066837d1ba638346058c21884637ba605c0cd1b66368442388b125312f3606d8461019a536c6e980db08c24a6445788b121ea211c7328237031e2f346058c2117ce181c61254db99ca36f46ee8c111a7a063c4298847046d4a6623f9299257f108c6fa516381b6089c8b1449b81b6537c24d813901fe39fe7898f7e893703346e994df02723e6406d80ff04be4e1c7c9837d09260aac2308e0d0936536c67e8e1f05ce19ac73f884521ea25749c68255020a07241bd92bf28c5535616e94d505c5538e3a8837aa51b033409c928d29c338342148c28a51b4a340c78c28a9bf1fa47cc846922723512a6ec25f1f3144e624791389f333e646c05215891a12ba7ccd2151f32329a90ad2151b593e660668dd31b5a0ba47cc84890796214c7938cfc9f333e646c054db879622c406d8461044e127c8b1d4c322c54b8e608818f25190f2e06d83caa2c7036c2308227062608da7ccc0cd1ba62d2c6538dad02720e948b18f9886270f4c1e492e306253e6624482e901b6089c22e813901fe3e649b694c388ba530a1e5c461044e211c43d8803046e0f2c18951278556449aa6cc72905c5535e69a844f1cd552eea5d8848a51b3e047ec805125190d9e1de8e6a81a30d9c0685443908a212445188932885530e422884b114621f4a6154d5809a51aaa61c43d078e0c4a21fc4850f42471473442ff85fe10faa2bc41106e1509e1de84548f0b1b6c14e45b38f0a16ca9bfd0f52719455690e938ca26b43d44ae9257089e35b27a6c45f0c9e066411d4f0988f2128a6b6c48b22a92f9e2418f08851b211c11d41bba26a0f7a081c027003203ea066c28d019a040c24983b703760aac20c87b9293d06ee0dd828d0cba040c1db873b8f225322146c0cd0206124c1db8d45055610643dc80cd0206351409c81bb08de0edc249828d0e7639143c894c30f9d255e2379426851b2f9c07c828d0466255a5f3c05300a20fb2081c0cd04be040a3c0c79b081d040e0dd8781225e040c39d8f81233653547064a8d82863d3244fcd3d18511e066fa810329aa535c3c88e850fc206ec789813928ba069ca6381ff1c1a1e047fc8cfd039e30a23c0d16517ce109c54d937f17991dee247842e8d2b0644797442f88de515a081d4d929aa040c6728ddd0376040c6b69469190e036c105846f078a04e43c88f8f1f0210bc44f89450d2a399454688448d2b1e0434a877a951b19ac24190f512ba398c12a8a8d0fc2100c0ed81050fa2186c3ef8e090c6616a43a88ef2a9b351a4a6bc139037603faa6ac0cd250b123c76c4957a50a255a7e6cf9d1ece04ec7e6431588b20c52a69c6752229534609a8a530cea4454663874f0e6a163c4aa94cf8b2613bc2d454cd8e6a164aa65c013037d532623788ad0fa9351e1f8805707dd255e6a38956a98f007400980fca98b22b43e754c3a4360fbc147874e851b0a3407c823308a95306335848b04a952c623787990cb21f52a52c48b1cc54eee0248a72a71b122c5464d779aee01341f651cd820a47329c3c13901fe1cec7c0537f9cc622ba948c4a321ee34f28e6d3bb06f53c5e36d86d707e53c4e78b8e0c9a1b343469842958ea204141ba41b5836a0a541f94e9f9e261f726ccc2f72899363e138826f06e535de1f686e50535353e3d087de8f270edc3c987871e0d331e3ac875b0d7932660fb81f1005d315e5fa808106e11026242866b1cde102412a428d889e0bdc07c805105192fd69c683768e772fd462b80dd1aed0346068873a97eb036c64c4a998b72190a43ac46d036a0a32066c1bb2982458c54c88750cba52943f0846d02721e443ea83a517ea51a474b912f209a3a7c06a80cd198e12245f382e91c1a116454d929111612f9e5f38d6c998f0edc24a91cc97eb21d4236865d0f221f5439f8139298206eca5283a522c62a643f0822d1a9e) (ReplayFast.packedGroup 6 0xf7e1d681ba85f311a430f40b788ae0f7a046cc7d019a0be45df808d05f22c7c63e87ff1d0a1e0c3c6877508ea187ca188499019a04e46e98df51c4a115c6228f1305e21d2c9ba8e1f232a1c941578e3719fa227c17180b71c2a16a4894489f875a30a444f81931a9d38de1788475045a125c22a83e728b931160668dd3075a115c742877508fe44aa3ffce850eea0e3423f80cd1ba637d46c08457075a38dc73342f9963e31f424c808d1cfe3a143c1878d092608b423a912328620aac0668b230ffe0be4622874b232a3bf43929463043e0b8a622c49305563114a6a91b924960dca17cce1f16461cfc249822d08ea448c155837d071a36043a780df0e660be490d837b077a04148a88cfd271a214c42b887b10560c5c0a9814f04ea16640449402a2a3525c0944e7f811a3a143c1878d163e124c1168475224631f424c8b2322a2413473f8f12a2a303346e9845716463a143c1878d092608b423a9123055611fc1be849f115e43d48a88cfd0cd609549c681c9020a331c8928e6aa2a30e3474287830f1a124c11684752246187ca18865d0272534258fcc7d019a2c7c5df808d1d0a1dd458f8c7d23a211fc0668dd31bea115c1d6912b893e38de458889128ee0f7a5dfd2bf1ba52c7e63e8499011a04e489591511c6e3a143c1878d286204e45918b1f1b5a45543a591951dfa1c941598bbf05c6107430d9188a2ab50c439f847f1b02387c06f946510f243d479393f919f9454624c80cd0ffd44ae8e88139093238dc82651298b32132c86350e182624ee40174f998b32055277dc19328e13a86174845d10053a7e23392d29a1b14e491f4c7d98fa34347064e7f998e388271bced70749343604691c708ea44e4a1f8d0c9bef19c4a678ef29a9f214c44883de9a6310941ef4015802a00940e14d0d819a374c6fa83ad019a36046d691d51ba633f422e82e909124e34114924c997f5174a4b81c2993f182c2d44c7d811a30447064c458e4a0acc17182dd009a0a7a608c47526d1252e24982ab091619ac735926508311dce2398e368edf11cc22a41bb88be06ec7a64759804e008409b45bb887a0eaca5f835489e3487476a440f884a103a21fc481279502360468d4483171f849e8408d887e062c63e8d4f019a374c04684f11c1a4afc653847f08ae512425144f186d233f21e0c48b25210db61df841886d30e34155849321e5023604687e102720e3417880cd1ba62c8c239861f06d204141b68d3509e20cc41e08017002616ea278c473071a04e4136828b198e1e0c27887ce87831d643ad8473071a0bc49e683310e9a040c07d86bd003a1e0c3e8861b0c5e327c306929486db11cc3f0861f06d204145918139071a0bc40668e2106ea0ab41e0833106da005c2ddc0ad00a208221e0c38d06ea0abc137847302720a2c1e084f1949a44fc24dc61b0b510da667e8ca722aa3112046c4730fc204e41c682f1019a374c30f81c11646023469a8df5090a13c42dd801505124f341988cbf0e9a468424d878305ca47ac3948df70b520da22ddc38d05e234d459187e1019a04e42dd876f04da0a2c66387830f9e293489f85a90e5214e4171476f85ba0b6c65f8729003a02ea2ddc7e10eb22c8c178826f06d60ab42dd828b235a343487084548b770dac6fa8485164603343f0861f03820e341788139279a0cc43a691a123821e0c22a876f0f8a1ca416885a9182113c61c682f102720dd413782af09e2005414493cd06621d2c3a6849b0d7a0b943c187290fa216a4317894a89e30e341ba82af055a09bc8a8844905e234d430f81c102720db414583c1149a1d2c89f944d0d7a16a401785bb1a6206121e0c7cf1d424b921b6c38d06ea0abc13782f1279a0cc43a5874d01f61af406787830fa218bc2c785930a3e16a2046cb2302720e341788133025a02341b7836d197e09b41458289198e443c87083c0811b04e43f0812d16460e341788e21011a44ac65f844904da0a2c14491c309e21d2c89044f1819a187c0e0910f09e21c9435e87830b761dcc0c287a5040513c627882e2811b37d424287e10c3e04b406681c1071a04e413782af011a470c24d801b05124f34172874b0e9a1ca435e85a90f0630468f58df706d330448cd814d20c502361c682f122420234198874b0e9a0da2278c073027202ec066861f0382443c69881850c6e18f42dd86bd09e23bea698c60b04050da6136836908aa34c46864e21871a0aac249912a9c2f11fc74f4e058a4602ea6f7c48518421e840e991c49ac70eb46b14c9f819e327a6d0c2dd24460b6a6b1c4232939353e12f843e87830f0422a4d318d7200b41e14d0d855e0b2c35e87831a19348e01280fa9a1b1dbc3e24cbf8662126c16d4cb3a1ea25746b64c9f8b52162a3ecc7510fb110fe6a28ca71b42062c21f8c9f1b5931f663e818a993f117c239848918fa327c1c18cfd1e4e214c87a8847115e12943f0861f1889327e22f8ce51e4e214c4238a9d1bfd31f61cc93f6988b117c7a68e169843199c6a74a5d88b64a8a21fcdad087e29740668dd3070630846fa4c1d8326327a608cca7019a116c60e884711621ffc24f443f887e383252ecdad087e304452e8c449823062c239861f087e29746084c459c1a03346e987e10912115c25288b1108e4db46534c119c1a30440668dd308ae329c70f80dd153a212c41581e9092a)) (q (ReplayFast.packedGroup 6 0x55625f1c065006e2f8aaacc037042202629f5c79927d5555e2338e768c0b156c302553f8d9654faa99c6cd2a65135e02284d6aa031954a80555580b634149be525f8de6053492f40b980ea02e2aa9c52302d24e1a472c06b027e2392aa8c06b24d154fe01f953e92070fe42f08902aa9f247c8c686f11b815536032803504260262aa5c539044255260b480c0aa8f24a49314e2da28238b44ad554580c208449b25543a582026aa8cc8cd24d1497e38e925f2a314cc6031813b266155060ac91caa4fb49f41d240338066052404b553f8abe13529b2c50f26c954f69038932aa77463493455398d821c6aa9bc6c30e35254629385fb043e2542a9ac6ff1d96440c463550188d25402a99c30923151d9e03483450ecd54c603b804d059202f2a97c7e3283d54b616a8e52aa571c0439547498e5e0c443a447678de61d9a128c47d08ae0eb424f8251115d515e2279456aa531f8c72f91731e1152ee0c894bb2749549e23e866522ed50a6237865528515496337849122e1548e0e79179084a52f28c8c6d323210a1602086d105090676107817700860672a90d1592689227642f934490d322748db438780e20d1c9028869070d547e5238a4b0846290aa8ec0730175457e16a915eaa3700dc04b551980c6025a8afc32522bd3efe29d8fbea36b1bfc8da488d8abe00fc446922eaa2f132c2e25515808a0a12a89d1fb21c932de65b941e9c1f383c5d18597174d383e2ce859b1c1d12be23194df095d544660f8be901c62f026c2c6631b0946468c884d8a997007ca65550daa1a34eaa87c46329be12c2a86cbdb01222db2a85c2392a1344f433e550788d21f3a93ac6470cc251c493a867caa0b073c241831caa071f9c74255018fd61f42a7fced5243a39221e5c3ad07954f8623493e0832b065425353eb876e4faaa7ec7e928a953863c894e085f31fa417c54fb8c962d3aa7cc45f047553de03e89e49b27364c2c65499891238d29dac47327694d7e328935e9e2711cc78953bb82c64eea738c46d1ce1240602089009c871194721535188be52626ccc12d1b31114e22980030e7e111c19b44d38972134a6c7c04526a12bc66c78af0a8f319aca3c542b88ba50aa9fac46b27e939f62308e7ca8a3020ca28523988da47f491c83f49b1312146c454eb88b653aa149c6d70525228633188a10cfd53a62fd94e8923b084448e54f587de4aac1f654f388c208f2a78ce6919a953be30d860d09f553b67648d5ca9d74f6411e5325821e4c92969c47d1c91489e08792268c6f18dc96954e9810613ea796d37f0d013bce3328845108e43d44868257028a1a026c9cef309f52a365468d931e5a05347e04d139a261372a73c66322ed539635184faa9c7118411d54e188de1f5265bccb712c936166c28680a9bf112422083eea9bb11648bb54db804a005c07e4d9f84da367aa6ac65d0fa9534623f892ca377118c8dd4f0b845e3c2aa67c32f28d9530e8fe84a8a97f198c34054a388b608f26cfc271066532be32486471bf52d9632486471b3d2d466578b6516a152760328edea8f71cfc0014c4fa8f6313c1c18c48a8f70e141c08c5c974b19243238ba4a89319748a354438d8a4d62a1bc64b0c92191c64a4d1380b6344a580c6490c8e2c0271ac6631c695096236923907e20fbc13691fca847072418e5419890e0c72a01d40316a54ef613693bca8072cf47648b5c93030374615497ba80626041bf897aa8070e141c18a669b272a340a081451ea92e066c98c5d153a2e029e5c0b502e546ae02891aaa77b09bc16d53b9908e3b2278ccf191d654e2e36f84da9e431b7c790538780f2013405e537f90a20952546cfbb151a414a18ec665063a09528c2c0df01b630ca154c06d05513c060d881a30261344e235805500b23c02654c4fb0d5a16f25b2c38519512d8e5b18b649a0711b41169123230a115267fc349068a411265bc8e10d012d966898b651a052d8e67f8b6296ab2d5465b838316a52d561bf838516a94dd6332847d26db1a044288256a64b121c3af52e58df20fda5b2c38116c94b8e332847d28f54b4e31e8592a57f23843414b63a57e2d8a67fc385070633fa2f3c6610bcd4afe1bf8b609adb257487a82f10722124c6b652a38cb63a728b2c0b10e4a459294dcf4d243a2f9a94cc12529154a4600f801303894a36092948c84a3121c1148250a4cb3b2488e8a9aa49b19ac87a895d110609543ef83570392508a911c4951c7d47ae113819928863d328f0ce85284a50c28eac6dd0e9d47068e08d44a38b13d43014e3d8cea124471e51c1a382030a128d0f5112e228c128834b0819470e1559418a38302341cf8baca3730eb475051ad83da10728cdc6d50dba1f128b2c2b305c5105601c84149e4f1d6479386bca2c701cc99280baa2ab0aac9498d34a2a316a42c6513583b6389a895c137294544a63e082e0a1fb0a2494d424581ee06ac1224137804a007c09b4f278bf200a409b4dcb8322372a789c74d0f1a1f3a77fc13306e93a7ea2e81a122a2523273fc3ad27150d9e0f283669ce743f473443138cea3bfa11fc22729860c4c11f4e378cb611c407b8e729a9f3b5c74f4c7d89224bea610c485184131162448f26983b11949d541bb87561dd40dd4bbf831e307258fc493226902360468d4487470e8c2584299a77a0a643e7489f891e50ea3ffc4692835) (q (ReplayFast.packedGroup 6 0x119490a80090d5e123c178913922f51906331957a8af351f433e40298d122c8c53c8a0d0c9600a42bc85950c8227447448ac08c8319045854e6588c24e92588c847121a52fa585c7e916e9271e9a88f4d138d29e635a86a70cba566a51fc48b1c911ae6011801b0a7202ea32fcb111cd22b32104cf8d20660c4484b40298052082423487e907470e8c06140298cbe082400d802901fa44ba32fca3f041215e42ca86891646002435a86af0d4e130c26286b905f22d2c4ff8f270b26197c33e890d108e399458b4a3f88d244b2104c20913f71fa49e242098fd215e49fb816702d21a9c016802308d244bc9d58ed91696112410495952b312236233941a8af31a245918579111a0dbe1b78afc911b22343209086911b1cfc00484c3239253f22bcc6b50d4e130c00d84c1005213f44fd874f25d214fc2bc902f05360b2405a82d301fa29e451f8b0b21a23e9c44690ba947f00247d590bf061628fa585c6c1003600a407e84c316162a0c4cb80df1f463e6c9ac8f9694f3002426184c121b2437486990db2166510c85e45798d6a1a9c3a789fb003600a43f49431020215e47d48b0b1506038c50645798fd21ad4353874f286227ec3448b231506198c1888578947f002426090d5003600a453c8a3f0abe02d407e8faaa5d31f0c35a86a70e9e1f04a83488d8d9622324fdc4c3001247244fd843125d127ee26180090b1a041426285890cea47243448b230d6a1a9c4fd874f14765164245875ea5d31a24ae08b228d13002426184c525d21a243478588a5d3002426184c52b921a2c9744f6b8a0a14447b555c980123c942348687222a11342584a33a89e1f743338a32ab8b195410355bb8b5a0644ac0c379111d51fe3f194d0a6971f84acf5145ab024d4256ec9fb13e22b7457189b901ba542a744c6632b4d38ee091934a92ef03540b846418d6a3a222edce850bb651722c5c47b0949161e1c1947e8af32834230864b2a1208f21b7c59716150d960c380d50471002635a86af001219b4317836f0eba15e4ae28751164610c44fd83651cba242c4ae897688631ad4353847527e21d3c3ea87bf0fa50dbe35786b50eba0024317866d16460d942c385792b82423c26184c11f8241bc83c87c300d63b7c84243658d6a1a9c3f0956f27a21d3ca2a40098d5e1ad43ae8579098613142c5958706de0d940938009222a195459184310fc24514ab745798d5e1ad43ae86a70986008c00d84c10af256ecae4868f0b461a2c88a8447001238ec3e9809d071a1902549c4c309822a4aae4d5c90d5e1ad43ae85792b9525e62478978ab97123c2ca95cb12f31f849ee464192f21902ae5cb230d06242c12f84c3098a51e451d55c9964655bcadd85792b0e10c2addc6b50d5e15e42ca875d0ea2169c591825f2b9255bcadd86831216130c262892d28f211fc51055c98d5e1ad4a1a875cab8f11a40594f2d9e5a27b2ae2c4c3098a19d409a858aab87123c2584f0d88ce28ae3f493aa92ef513c51d4431ab821ad4357875d04be1d444fd8663125a1a04218848b121a25dc4eb8f0d145557064cb859b161524f649e8996ab7f192cad350f7a5a643dca5a55bdaada130c260906f20f2140484255bb8c8a27ec1169114ab73192c22d9526ab6f54247a650838982420c83b49ff8c96191c4ff55b5932e167457e4f6d8a123db2acfc02d0036130426386590f1e567aad9c8df122156c642892d2ab5f45cc25153b9a7722432549ca931c5d56b633e95aba27a4e92ad4c64b104d548e0c99522ab4f19f489e935090a3214433e55a5831e085a4fdc64b0c9227eaa09d4310d6a1a9ca09874eab471e443f48e84ab234fc4ac855a18cea561aacfd17f037a177a9fecf4d27fa171aacec79b2675566e3a794fca02b00b401183f9084e1e840e9820520295666016801b038a18540de5597876e563aacac79114f9564e248842eab231d3ca18540b88c6502aac7c7912b1b11bc1f8558b8cb2177aac4c7bb05c1561e116865d2229447688e823aab0b0edc2468416a107130c84191030a024252ac1c28707e5560689e8682aaff0414129557d89122282abdc59b0d0155e6331952eaa170644a85557385ae0a729c1c655098a131c9c140098046006c0045383845e55ca49eca3b021e2a8a412c4912705045649e8825022955de82f849d209d55d618488c6aae719bc32155718c5e12a2a9cc6ed2a7139965418a0d1cca265aab7c7e315dd46460229190aad70e5409391549e5b198c340890b12ba39a43068a02890719942418f2ca5674acc834534b892e43e2792c66d1e493ab633686429d53130c754934b1d5a13fcab0534b8d1a55acab04ea9898241dc754868ca207130c88187c32105440eab784fd0d5e1a9c28187c31ebe1eec3e090a7214a1cac83582d705a240e4825934b008a46dc8819344aadf13043e19076aadb130c260956d20da1414838556d89fe142c83d556b8986130483b84ff21053dc62878f7084d709a41358802aac35584757868d211d559e2d29566a78303749e0468d8d1a1a2488a55678986131433a9566aad3212447785c4aacf04942c5556588c612caab1c47f094555863478ec10d0e1a2c88a44d98b821362898cde10a1644c2aafc7330e6e0dda68fc6a30d561d3a620c193031e310261ecd1f187a06445e9555d8276024aaadc05f0286144404b555980c2) (ReplayFast.packedGroup 6 0x4a258bc00922d12c060048e7695e300245784afd80124682527c009149d2be60048f0695ef002477e4aef801252523c5c0090f1506a600481a895cb0024a074ae3801246fa0e3c009038d1af600486bc805f00240174add8a1a51ca56cc6f300c61b1c01b8ad924de2b7404c842525fa4e3a56ec6c723b12b663798ad78d8e49ea566c32b2a812216031888513b52b060af91de9573013c28e84de956b050c8cb4aa980ae4c2a551c2c726f92a5e0a6954295270b4caa94a878dde54da541c04d2ae5298e2ec821d1f85292603b82cd24a9291602784dc947700dc0308098946705ec10d804b1271289e8ae918294430c446804a0d80a2363a501c4231e110f0621383c093ff01dc168925493ef083c5fc8bc503b62ffa4f6cecd117e00ca4edc0632a35275e37892ee93a3141c5f149c982ca4caa4e3c13d0fe126d60bf9119088212a24d7c47d08b6192c11e88471de649024d3c42921ed268e0c88238933b13d493c4997889e11141f647f1860e1fc24c4c0c71dd925ce00480f124191fde7fc8f4f041a3f62364cc4118791a2600486e12341131600b91ec8987061c872436f8c8e19fa00dc7e30cc63942004c00915fa186c00d40238f2251b2004c6c900361834344847f00462c8c3f184c50cc6002426187f706de1a0c48590f512ba095c519810512e6262456b8d6d15460d2499995b91f2d2626344847f00462c8c33190f504ae04144ae95790fc6002426187a11cc600b49998e9d140525ce344802316461f8c00d860d06de1a0c485895d2af2245c45c89730f422c6a1b7c4fd00460dbc59149738fee1a2423f802316461f8c341890b21ea2574342957903921e6c5418a9b15ae0dfc20e8aa30556298a3fbc4c514751b262628a3b0d12008c59187e309fa56d4341890b21ea11fc33180090986095c08291508d730e1454d465f926e1fda2c4c6f50c521cc42e285c30eae05dc3b0893512361fd4364803b0ac91316262822f0cb2534a262c4c500462c8a262c009098a130c33a85890b2a006c883825f0c1a1a243f195a113fe198c344847f00363cb4340822708b6242c486917712ba211c32f8f4d21ca061ca3f86b92b1e0eac4518343152e39a454346b9957239a455444c785e21a32260c123291900a647788dc8047186400dc0290036008cab78b22804719b432a801b0fc2008c88a86910d722a4c2d18afc8037006c591956100362c8c0048ac080371a2400d8023132d006e23f86630046006c541838508b22a6c8ba88b70c8e23843418b170c2656d200dc4c10706198c00d80231546131c48590f512ba2834004958713a2298c7108ad71cd245e458d86731475130623f86630036008c2608aa3098e242c48b895d117254bc252845712e608b4ac38989135e19c488889c90f4226d24c4d0e3131229148888a48931300247108ad692e700244ce90e313da38844ed44c7ab821a0a260c01b00465704341890b21ea311450695a1147500b63258e5f22e61aba00dc029004608d4260801b1312198cae08adc803708d4016801b098206fc32580230cc6397c4868917108e22e44e386af098e25cc4d794830f220fcc4d382871345131e22d93a5084e2ad4acb8acc8983275c32584c1098e19643c785df1cba061c4f8d2d11219275e33b8029004608d4acf86130f862b642d495bc937f0bc41c883768d4f115c35349b98946192468a46b586fa0dda353c42909451a3624b93c28b271eb4a314431a5c647a41a488a0804710c4011802d197e19749f886a6896f19cc71d44318b262832011c0230fc2176c9a540238c0e008c32d84308047164c25b8b23004600a44f88a03133a420c3dc87c3202a55b44f68683121643d4969922313ad164e25b8b230046130426382350c96164c331934b210619fc3df890d108e1a2487281872b151a260148aee8b2712dc5918235004600a4261802d003613040df859313722b8c0c88fdb1fba14047f0956f2205164e25b8b230fc612dc01184fd0c3a2c8c00484c3098a420c3e1956d0d06242c33894790b26049451d44b780463aa43f093ed00121a2c79240238052002401680230d122c8c30b86090c1e2b644df8af915ee16b49c18a27040211f40e884b71d16400c34687d7200d1a26014868915b2559c0148a21091626e400484c3005a008c26285a5265a16341008ae513ee04140e88e490ebe400c42a87d70c26201476d8ae28d131ad457e87e3098600242d2858d020a184c58086630cfe242c87a86888d6b19d435a49f78c262c0235ac22f2ace26fcac3911513ee191432c845b15ee56ac72f46a78d6a1a9c3a794e09583165479246af88b6558a344c02914763c3c57744ad820a2b02014c0290d5e0e746a784ad0d5e00a43448b230c8a192c7cbce9d141912b62568a3b09161a2459186651f2e00a4357839d0012130c340892d121643d44ae825704aa39bc08281c90f3615ac551834924f22c6c2f290509f2f12b401486af073a119400484c3098a16542c4867114762c6c7cb932128362b5a7cbc0290d5e0e746a7c7e1018512b6248802908ca12b4014839914c524f63f48d4e8d5f2d2c014893d071e1fa4357493d95461a2459195c11f2e1a245918a3b090e198c49e825721ea242c5068f9b8c9619f27cbc7e928253c9e246933a99ff412484f83531f912b0667f905694f303d419846af8052)))) (q (q (ReplayFast.packedGroup 6 0x4f5452a51198926448a87bc22d21ed44561c090fea21f04ec7af4195821e065287dc4692245415687d8a7ea0630c2c818830720a90c2e188830b20553ace74d83111d65440e24983a4a1f750b487d41c58f1e071287dc0db141143de2468467224541f651e80db13b1103e1d6840e87bf108c1ef5013815a0a2416d4fed855641f27e8cfed1e8a404c1098fd09fdb43dc79c82111fd943de107820d1ecd0dde1bb8afd06e1438600e801301f543763d69154a1b71244234945294af295c12a50d985924b9a86ac65101ba53aa869c6510322268c265884b1092237c47786298ac618a42e250d188f60dfc93250bb88fa0e0c8f792269f8745cc3534e5981b244ba591c6490b36549a3f2c1d10639094e09292a483b3125c091825881b3036466f8fc303b2377c129838306fe2e6407a8d6484a7094c6fa8deb0c9207646ef847b0fca2e6407a8d6508b21f8c331917492d31d442c647e59bd6094c6fa81d91bbe1f8c1298df50b3619240ec8ddf08f62c8c33194dd1ac9036606a82531bea07646ef866501b21f945cc8383021e489c42b882b02a6166c6f547e583b2377c1298df50fc607646ef82531bea03d46b28deb01b20dfc324845923d1036632e84751b22094c6fa81d91bbe035406c87e30fca2e646b282531bea37ac324866512d216542cb8de30cfe049c0ec8ddf08fa245c45c8a9b06fa4f2c696496984a637d46f5864901d607646ef84590952199423e8ad30d024dd4a93947f122e04141be875111720dd469682ad12e63a7c0d08db50d4e30323f2c1d91bbe359422c82531bea199423e83850fc6129445b88e11bd6166c324868081b3094c6fa8deb0c923a745cc859b0cca07646ef847d0fc6534434093750ea2242c488891721ea20ac45c825501b2549c0aa84a708ae08446da910d18190366082837d01b11e2e265851484a7186460682531732185c6f1809103b2377c3079429292e36d465f8429003e02ec7a7468986fe1282129c7e7288107663f48d2d217a337c23384b10cd6123c6c880c3073e0e6485e8cdf1732043c6b281d91bea3bbc6f541d983b2119c32b91471f9507663448df528521f8423384b10fc2030c2478d910fc250c43448df5275e36d406a873f06fa3b5c6b2845d05d20c6443c90f5110636443f086891bea3b5c6b282e906fa42f466f866b0916126430487e51be625a4880878b1732043c129835906aa07643aa926e8f170e7c69646898fc21a245cc93c51a591a2689780d50fc250c439f865d217a337c3448c0d221a36d476c80c3091e0df476b8d911aca0ba472c845d27111a2610590bd19be51740c386650fc250c474286dd0eea19742338ad3091642ec6f889570f06191c65f868915a205ec3c58df321a219f448590f5188a4e346c8810509ea2fe493c50d18b3a182c6f150bf85f237c285ec7e918213a3e2338657275a3a3c25450bb8fc2187a859c67521f24d1c58050af8cc20dba843c025003e39da7d3d301002e4622747d52500123a3a796c0db1bd25212728c45b01b64944a794ad58fc61a9a568d4711e5a39223c5c79b0f523e5c6f946898fd211d432e8ad30ee637ac6b28eef1b2244e469645898fc63e9a2b5c2f1137e0e441b891210d120cc2096c2f101de04b4a264115822a1d5a06ccd910ad6377c3f182f106ee125c66f837515a60514085813d1a5a26bc15782ad18fe036422b8db5050e446c9b790ef01de1d2c3c58e5081b31f8c33586490d02242c4ae8e6f0f3643d434281c9121a23b446d847f125a04e433b822915aa2b4406c90871be656c40eb85e3181a49242c486151be1421e93c8df70ada423a06cc6650932166c324867702721f8434093752a4e242c082813d21ea257434281c9289e39bc06c87510f3637cc93c8df709de15046f185630c0e420e2658df081b3166c33486490fc21a0448590f51bbe11f412a81d726ea043c0858107121a23b446d884712ba08a456a8ad1289e39bc37a879d0bc649242a185890eae37c449a891b0fea3ea406c84d118fe159423a873f22d940562458efca013116c88e86ae9083086442084a2964744bca4b865d070611fc2388ad31bea198c3f186490b3645dc3408457121636d487a94e10f2231141978cdf16460fba7e1c25f1b21197e32e94311d0a1dcc8ea45898a8a150c3cf85890eae133c32f4fab88fa52f412a4fa988b62a746f54fa788fe38d27d1c64f03324ff27cbc1d127a93cb64778854865b14344f6432386460cb422a4f15806e05342838f149e4b100c1ff90ae9e1f4034200900893ef0f4c4fb4f098d8a018c9c89364952b00e4286806315290026065805100112be687c844104952ab6556818f13e528ee0398157247d25ae237879129891aae35583b70d5a1a8c57c477388e61dcc78987d30e961af2384c7090fa61ccc0e347898f12293a45fc05f12d5135e3698a3b117e135a783d08d1f92050c7ae4f018b5a19842f44efd8cca4dfc33e47778d9e12e446382830eee43b2779c15b23953bb602a8f2109c61b8c3ea4009801243ea754c0092aad3a7e00494c29cef0024a124e51801248e26a7c0091e01340e0048d029a2b00248d54d01801247f264cc0091931331e00490e098cb00249154c4180124d4a61ec0091d3d1e4e004879297f300246634be380124fba591c00918c92c6e004910e8263002409841298012) (q (ReplayFast.packedGroup 6 0x564207cc99301b3093c07c8af301f2036457540b788460eb405b40d98206268420b847704de03641be8383153e125c3948b07146e19249ba8295125903663888a371342105c394912f01aa102c06c8493153d03664d0912f01b2268420b872908ee2c1c3248aa5090651a40e789cc8e23268420b80f90272125c403905d0e220e92403c9a1082e261c40349ab88b611f433295b9094a04fc8eb49a19412040c09c80f913421ca457587598c96116c52f4103849e040a255c6490747116452f40f981f2105c2478a9f049e26ac07c8417020604e424787590d6e1ac43ae912f01aa1974234826f04da28dc516810f10ae3ee47e2882b068e053c82b84ab01123b5c3e891290745040e35b86b10d521aec8ca40f98206279c9fb83930272006401380f908d2123c891907d1c89279e247838f13cd040e4d58a3713562a7c09c8759021e28240818f7701ba2c1a5c1c0dd08152c3622d9512954b199434089171172242c8bb84a708ae398c5524af38fc20234569c7e315d5297e23f8a5e953b117c54e4ab384e609b49224a5f8fc6539a4d8c5cf234d268600c802701f62682127d429049d2686138826d06fa4fdc4d084730661261e20b84910fc2261c57583830cc61ca420b849515a611dc8bb868108ae245c55e88b928d2438c4e649878c922c1a403c497153d1ece22b8b228e53166c583440b945a043c40343a184de3f547f18fe11ef23f7c5cf8fda84830e6c53041c5a8f6367a010d3f70d520064010826d0482082c4c78a5f277a1ca44d081c5078a4b0c27083a1247e0fca1d0c26f04da1ef43d990b1215642dc86190b908021b4c0228fbc838b09044c78a5f277a07140c38af327ee2684105821f1361071652f87bb27ee09044c78a5f13424ef41378fd70436107420581c5130d09065598019005609b40138241037a2bcc81c905d1fd20e8418381011f252bce3e18a5e95bf211c9a84241956611bc1204ab3803200840138ab30f2239da559cadf0cb62acc579430b86163dec1848f7e95e71adc35484750e9e1f5256fc02b197d2ace015878f197d2ab6332917895570dfc24f4a6d88b64f649d849fda71a0a54a2749c384de09c424b89fc934b115c22c8a6c8f6f198c3ee46958d2a26944e146958d2a1edc55942478cba091a4d8d0b704de09b480790b121563fac03683ff07a6010492c842b21861ecc86049a195d626844c947958f2a2a9456184291361296654f8a5594fe0dfc575440b94aa102c787900a8817102c79290ac94ab42d4792900c9487257445183430fb928b63329226942f21349e449fd82460dc24f9c50b264d279e138827308ca367ca3d8454937716b47d149ab845e124487d49a5935606644cc47b7831e27f2100c26f004200ac1398201296608120e2c26f04da071482e904d207640ac3de87b720b23c4482d49a1870a29fa4c7c0b12779262e3d0840e85bf02ec16f424f849e26163f393e48d2b06440c989e689d719a40e88faa849f183c35480190c2e13840158619038609b465f8103049e26ec556898b13e63f6c7bc8fd301ba036c275424f8c3200ac3078cbf0c2e006401080bb049e1ac430484fb0d5213840e1826d0d2a26ac4cc819913091a561368695032626164c28fdd0a063f6a4c2cf371e6a3cc42808f3b0f823ccc1ea8f3c8d2b26144f380910d29093e30786090032186430b87e70caa00844e18ab315e6093c51690db15be10a49f680bb131e02447a7424f961a270c010802b0caa093c0e8820127da2bcc4e18019004202ec4c780911e7d08660488218931b200c4c6497b88be2f323cac795084a108c4db47959356109c5554241803200ac139826d07de0fb43ca81be838b09cc13681c50eea090423783ee8483090455e4869820a4422120c1c520aa04e400c826d004e03f47bd83d51f0107160e2813904de09b44d0848d092626940e2824113421234249813904de21a420e87b3142d21a652181390032008405d820b07f241544d0849509261104358827304da086c0f783ed09f625ec52a8f811ef23e147bd83d310d1295600c802701f925ee09c875904de09b481e90291f7225ec7ea4a43827226842468493038a1ca450bc3a514bd26961d282da92f70f4c4bd49a1848209bc13987b50831105e1398271045a11d422a4241a0aa04e400c8271004209cc13680271f1e3ae4833903501f243dc73b89a120b2105c22a82411fca0f4c53683851555105e1379047092a124c3ac84171f8d268609c8019004e41547c780f921ee3ae423a9103224525ee50b810f1509105e4bd834515150e8653689a5031e27720e2ca3d20aa09c413984171c8a0714525848d08d211520e2d055082e3e0472281390d621aa435d827309320e147bf83a109262c5c897846f04da3dec00c802b14860f541e98f8f038a3de220bc1390d621aa400c86bb04e6009c07c822d082e268487b83a1092611d458b49a1a09a0e144468a4a882f04e400c802701f208b435886a904e2008435d827304da43dc525838514aa40ac20b89a114b2124c58b8d030482290c1e98fd6934300641388021004e12540f48d03134210a45214a59948204e452c4417827209bc139841723ba12545208a598eb243fc5074a558032009c07c90f714960e84139826f092610643cd91dd039208b488c846d148610a44d08b8303de283c30a8a5908fa) (ReplayFast.packedGroup 6 0x41a4020827f1fce0f5495590a293d3181483a8535261a0df49a490a30f7a269201ec6ff02ca057c7c88fc9060e00f4765953510d641d48ac8e8311d2424a481c9031fce10844f3c7c12145240e37f8071146621ac464926f120646d2439c8732312278e84092b3200921ce150906922d6401420e83ff172621cc84f85750b0a42340a28fc890e70df41508751068e21cc6c5908d0aee0dd2439c8732102276c7ae86f9027205140a58fc91f2201244ee907525e6424c834916b200a4c6c43591591b1d277603c837d04ea0a84489851d0c75276e0a689d293b300dc1218fc901963af4137807d005e06a40bf8f2120ea143453285832101274e4ed91a914dd2736779815b292e03fa4e1c6ed0a164a5c49091430d8a27cc7638001007240dc7ae82d30592416c49f9048936f3f9c5198920935327b420a8f91134f00247f349a5a0d2416c85380c3093a37e24d1c7a7077e106a4d0c64f0332171a4ccc47529a9264e2e78642931f0f5c1098bd2930f005c0098204925f1c04720455d8aba1b34140892f0e9125f61a9933123e63b0a4b7c23115ca114a2b5c4930722526c2b5496d9932294a2b5c49305e20dc415b84730ad62b9411894268ad711cc24982f108a6452c2b5494788b645d2403c457134d1e5632789a28f27118c9b444d9808613623bfc50b1ee11d8e2249456879710941e5429389260a4a394c6651ddd02e602580b88da3005c84346018a7a27fa2ddc46f27d5134e282955087b71b4ca8a428587b60a1221cce5918fd101e36d8a82880b11848f543f58912493211fc461047d0f3621c85ba876708bc59c43618086134a1acc4930f250d2e3388be2861f4e2c689430d88da3a7a149c395238509ce22b8d6284c700f49cf42098daa0a4a0e2c47d0d7105e6ad7867e82e311cc0e2827104e605c43b7416788e229e206cd38d0692513a064c6b70d6205c41b180f902e2093c850824101923d640b18f8d02d242240b3815d1f8a031c1369033007a1ca40348405061e3ad41be80d908ee11041318273069608243e3909d06060c3440384a5114622c43008763079a211c430886310ca206c4a380e70efe193c11d818702f20fd44b687fc860700f4203420984da082453f41678d6e1aa41b040c9849e42841369033080a03e40b882410e52036422086b70d5200640138167100e035489780f902e21ca41369033048203241a5830f1d6a11dc18140c984da40cc01b8171049e428420280f90482036435b86a91f8a05840ac90891f1a0d6406483618aba263a1acc0f902e23f140ac912f06c20c3c44182411d6a0df414a847706b22a2c181c3b3095a228a064c3030192101e4be918a876705c41278729061e220c07c824106fa11dc220843d08661294458884707663f141ac8361153d0ece1369033049e428420280f901b21adc3548019004e0ecc0b3cf8d02ce42243a78101212e1974a2e87d50bba41cc2ac8a948767093c850826d2066101406a912f0765101636686d1080e425a1a5c303069628f41ca8a668767031c1369033006e01a412790a104c6180442e886310ca10144a38815212255744b78a090fde4ec43de83af07661dfc84e460185020a0c84b83cd080f1f1c84e44058de601a442e886522022054937926b080e101427e8509213e400c300907e861f03e41278241052a0df423b8441115e1e541369033052a1adc354898714e20c3c4c7c74f212d261e07c86b70d5209cc13684ad08b22694897945d07de059c2ee874f14ee42248398559212d1e562528aea8e531adc358826f06c64112256c45908b6277220bc4fb0b1905c620b8441052a093c07c8171138612543ca8807095a413411a8477088209c41368a59066203543944807852a2baa3cac0f9052a093c2568a0901f2270c14a93f114b24132256c795095a1e44a8f44ad84e609b43ca83ef2a3d120e25690571f8a0d1c7dc417184de05c481d8417052a093c07c8483100e261c54f826f0926049c1ba87510f2a291c1ff925c8f2b09c41398794930f09c41398a15141e124c3cac021131e4fd43ca480782e24132241c33d02e2110412780f90d6e1ac4137875d20ae09c41368a6100424ef40ab833082e3105c23b8295049e03e4138827302e2295453093f115d62824583898f27ea19444e6897b157905c614a824f01f209bc0b88a1d1516292c249812715860dd43a8925d039e263c4db4171849e03e40b893f1004229820b8c41708ee0a5412780f904e209cc241880702e2296453089e31522263c9fa8651135225ec5424171882e110414a80f904e609b424981711b3e1f1c1f7951f131e1e520b8c26f024e0dd435b86a9003209b401381010e9e3df47bd81711eee3e2c2d285750616137c7c295351f05201e22086b70d5209c413680d506621d3c81880211479120e23b8441052a093c07c86b70d5209bc138826d100e116c25188af21ea257424180d506621d3c52c903113fa284a241c477049e120a403c26f13b2278c4e98493024e27a41ba875124ba073c4c789988e532824241c483160d1c460369205213e47fc84844838ca253aa20bc44101f2105c4c78a60882f187c081824f003200ac139826d037e3fa472d8694852b1fa414a80f8849f03e43f0824f15d60a569e28a60849f1f8407c86b70d621aa435d824f27ca4652127c49915a5040e07c86b70d52))) (q (ReplayFast.packedGroup 6 0x5cc01a8507243e4124834821b2a9a09f459a880f0d26088c8ac8ebd01024d34834931f206d02a603d86d91fce14c405482811eba244c48442818a623f9c03d8fc90152423414087c3006a022436c82a7210245ac74a87c120d2088c8518b75131d0a9e13e86eb0e550a060a1803500be0b541679069206e412410d83d30126203c0ee9159200a0a0c8b58693210209f62838ab4815314c47e4934f1f2241a401d827d1eba086c14082d5059e40dc1e980a885034d3c7c886d91d9e54ac7588707213e42044be904884fb14c436c82d923261854aa440a9a0923f2402f934f1f225574407880d22b2440413e828305020bf43499099054e38cc67f407b815201f4824807b0a3502a6054851ba06e14c48ad417580b64cba054cfe7015241248b3905b02ea42349a785771f2242041fbc307008224947ae814700ca41a410d859e82eb3f9c054904922ce416c36c81750a6224947ae814d20d2086c7468fe720d20f4c7ae827521460fcc7238b2f00ca088c1a2d16b210105d68b381390b2a416c29889251eba05d402a9289265e426484086cd06122742054c0a92102146c4ac85850bc2427c37c906907ee17ec80240a980823af4054908d0a5a15ec2fe4189842641a2054c6ff007a416c0c48f5d0152141c9ca407b807a416c0c48f5d006e1b64009807b200a14c490b920f09c23f9c85185bf041a05dc72740a9807a416c054909303123d74834834509fa141c84089590b0a485c2fd85e1213e3f9c9729004868b02a4849803d20b606247ae9069043600dc0318099101e20348ac934521460d147f392ab0a360c2a1a2c0a9212600f482d906903123d7401b8063043602644098fb7101e45641e98ed105060bf4349886f067a49f2185d2c72101086e10992171fcd0626039815d05b24bda054c03d20b6086c7c8805502b20c2c7ae80a909fa48048c48a3b031241a2054c073007a416c0ac80550de61b1c38e8921123e456488092c72102147405d906923064c6c054430b8a222b64834421b820a00f475d821b1eba018c288814912fe221210dc03d20b601cc0ae8533009e41a49009189247e06268519005106e3f9a054cfe70436401201ec03d210206247ae80a920ea244c849830b1f92161484f8347068a04e40ab87f11f210d16054907503123d7401e9081009e2772185c1891eba00f484080a920ea244c849830b211a14741a29263138e05144368f9111164a241c4830921310c2e0c48f5d007a420405490751226424c37986c70bee551c7e440a9815218ec84640a986163f2401e908110d60c2c7e481891eba00f484086f9015218147c8804902ae4bcc849852910e502a6396830b1f9200f484081891eba13f428590930e0a53a4802806d01520bf418391f71f211cb61858fc903123d7409c863b211a052c7c880490e5a363a481c58521011cb61858fc9007a420442e91010e5a21ae2c2909e8e5b0c2c7e481891eba00f484086f9068e4814152806d07f22544802463b86163f242fbc03d0aee4202185c045007a42040c48f5d00f20df413a82a1068a01a41858f91009217dc09c8145211a148c2ba909f0df24814435886d22b224dca9988c721320bf431d86d50e5a1d3a2fbc34512064234771909313b627fc2fb88c693ff0bf418489fe93b700f484081891eba14a403c870500d2041484f8d930a9202a417e83091d324262481c1891eba0c2c7c8804900d200f4840857502ca427c37c920510d6456446382fd01fa0314508430b80d21b4c01e9081060e4ea409e80c710ba0c0c880855b240a0b6a0c4c03d210200dc185907512061434846857703123f22481c90321260c2c83a86d3006e018c01e908103123f242bb908d029a276c54a8c3f213e156417e89ffa49642620c4c1410311240e18590750da600dc031803d2102143c49f925f05b70b6c84f430b80c600f4840830b21261bcc481920524c6427c4e9c5851f91240e01b886b220245644ff93732a6613f47c8928921310c2e01e90810a361b64382806306163f242bb8585211a427c0a6920510e23a4ca7488151fce1d1c802430b807a420428d8705006e53a4802862320d106261a2803d21020c2ca9988c721320bf448190932496062484f908d0a1a274a481c6f30a1e2b5c5114189811200f4840837d04ea0a8438281888617018c42e88652202205490288bf213e143416dc575211909fe2ba909e807b09d401e827f09fa0c2c7ae80370a0e140c8469075269e1b6490b8f911fce051c7ae837d054241a416d82132a56322c84f430b84fe00f437f8071061641d402284ff211a41a4481886b141f45644f1d34513cd240e9028ecb213e15f47e4430b9d0600f213fc03d06fa09d45078f5d04fe423429d890320ea239c9a79099066a0c2c6b84903807a283c7ae84e51206278a507c037143a42345078f91028e487a50ec037029a487a507c037007a4d3c83a86d3258e203442e88bf23163f2417e89cc807b424c79490930dfe0df413a82a109fa142428285011eba423483a803d141e013c31d937300e621747e491011d95283e849837d04ea0a847c88f2909fa14242808f5d20ea00f4024863b21c2531c9bb865b08e2176425449ff8d8e4b524f4d2631f9109fe13f8f29212514d69648ee484ff496c7e489e91f220124963815710ba363c83a85352512426436695330612) (q (ReplayFast.packedGroup 6 0x428a057c03520ea140c01c88bf101e20348ac918d2aea486481b9397213d02a603586011eba1c1c01a90751d7a01f48b3910b29ee2aa482d909f206e021c8468577253e420484c850300ca1bdcaba918f09d9021e01a90750a1a0534714406b80d601ee292908080d718047ae806509fa00d483a8ebd00d601f48b3910b1552416c84f90370dee1b4c2768f1504c623248468f9122b2056c506406b8c0213f429b8f5d00ca00d483a80391e0e491c04b40558c0a3e4201bc2d905ae416c01e9036806b015401a85331eb900d601a8037242e424a01bc0550a5600d484680370bb24dc481b403780f6412403590810de200dc13e8fc900fa021c4ba905a80f71bcc02a84fd006a41a403d8ad920b640dc05480af1f220c9407290a324e2247c8c684fd21d2146484040a98de6015427e80a9006902be03184fd006602f203dc07b1f22015427e806b210201949cd80af206d01ee02a84fd006a057c035807a82bf0df438b808920d241241718ad9206e09b49bd90a30d860aa43b38149a00a00247e4407b815e420403d909f0de20df402a8717011240dc172803722163f2413e80bd8a564232057c0350bb24dc2054c8150bba249c93890a2810f01ac84086f104de015427e80351d7a021c84f870d06be44cc1639037006e14ac846827d1f9202a409c81491f22002412e82c5239d02a601b8a74810f01ac840807b80ca015401a85d90a56423477580af0d823e44790909880d7146402ad041006b021c840806b00f6401403780a920d200d482d805521263f9c05e90a3129e20dc7ae9049009e4abc539909f02d23bac84640bd80d6021c840906900aa424c7f392010bae3d749ae85092a9a38e481b406b810e4204834805521263f9c27e85331eba0194035407b80f602a602a90930d8e1b0c81b8309214501ee043908120d201548498fe7015240dc8c18865102a01ec85192011eba1424aa6407ba0d201548498fe7015240dc8c191591242021c840807b006a416c4a792711eba1414027918902d24232054c087210241a401a905b00aa424c7f3894f1eba0b4c940408780f641a401a905b00aa424c7f38ebd0a32021c81b8aa326ba41242eb85d30b9e428c3618837200a53a4385858319fe3f2403492ba810f01ec834805521263f9c36394ad230501ee834803520b601548498fe71d7a1bc437986ed2102412484f851915463a444ad92af06be40dc80285e11eba45248c18061041a05dc1fc808680d749b4aa6405b9fce4c0c834404189a63f2201ac07b210200d4020903700b601ac7e4805521263f9c2999201214602f48468505015102f6560815f059246248349049106e4012054c055212600d490090a30d8601ec84086f10e3a010481b86e7006a464c2df853300d63f24039805b1fce248448f882f01520a7405f80bd25020f141058157200a3e440bb803b033d02a601a8041206e01ec054908081af43a482440a985924b1c824407b806a01040549036806b3d7402a90931fce00d402090370436426403d9081125605340a3908d27263e4203dc0552126035c84f86ed04364264360806b1f923f9c16085770e3a4234493881500f5035e10d909900aa424c0358fc91fce41a448185090de2035caa6421b80aa424c02090370436205449382a68613175c9ae42a7a58a456a10dc0552126010481b805b1fce01ec78f908c80f714440a68189013501060358fc900aa424c7f3804100f6086c4909159230641a210dcf5d21260a9c10d9080854f3d7484982c10b0a0a9a160c5110aee423210dc50913ad01ee849807b22b22484160821b0612420210dd0992126161410d42c18d8e1b7c473908d1dca2ae4840407ba6e623a49788f9080d70154849806b206e1b1c03d82c11eba14742979081211a134c9038ee4858301ec27e806b206e00f4824805521263f9c020805f028222fc9cd82c1101e20547c8909922b2249c790890121461e24153d09f0dda4bba03dc06b206e00f4824805521263f9c020807b067a0d2484f82a7213254cc8ac892107ee3d740a082c087ef3f9c020805521264b3483483f90612420474887f3200a428c107842a86131b1c378871a85830154849806b206e3f9c020953310ca205401e90490e8e4dac8028e9121010a9e0359037007a412402a90931fce010403d8349213e1c3419e837d0dbe137c009804f05ca0b02140c575210101ee4e38f91251201ec84c90812a660c244309159111624841c48145211a15d410dd539213d01ee37886c725124264a56953280d701548498fe70dce01ac000803b006a3e447ae807b2092498c43888cd01524204269908d0a5e48c203dc6e700b63af416480772aaa3b84984908121321c3484f8e8722b624ec27e951880d71b9c02d805521263af403d8f5d04360b2403b955526124204386806b213e456c27e926924a6232c7c889371dc23a1c84c421b80f63d7402a90932092498c43888cd01524204269908d0a5e456a054c6e7157101ee02a90931fce06248ad84fd00f6420428b8a97211901ee8ad84fd274e20348c6805f24d101567f3807b1f9202a482d82812102244c7ae8035265e05d402a90371f220c1c834821b1da2217c9d342818152416c7f38281211a4d3c2968f91054e41248ad83f7206d0a9e296803d22b640da140ce831fce02a482d807b1f92051429885951eba) (ReplayFast.packedGroup 6 0x82c09c805702f601ec098912a80f7015481b80072092018c0448fc91e0e021c0a08537125e416a032c00701ad0156003904900c600d483a80390da6015420a8fe700ca203c406914322b246344638283268a0bf41e383d100f642340498577013b43a48404093a1461b5c17e803520ea3b1c483918d2202001c82486d304ce12e475d8fc9010e027484c83050e8215d484086ff1d8646d448c83510b5a22ac3b24087a092427c67f933680f700d483a8007209200f482d8063007227b456e8f91213201449258acd213e4cd47e44065806a41d402a80392ab240148b59081000e412498689e280ab001c8248063006a41d401c85030a1a4204846916b0aee40143e083ff21464d1442e9101054615d467f4007806a41d400382d105960b3c7ae903720b641a401c80550a061434840908d22d615dc8028fc904224e9c507880e80ab01ec7f3803520ea001c16590370da60b447ae803920d20b3c82d826f00aa420403282631f22024c40791592a66231c043909905fa03949258a65213d024e01a9075007222fcaac8148810f00d483a8007059640dc36982cf20b60b447ae8055210201941318f91007254cc463909905fa492c4e6909f09923f2202ac03520ea001c1688f5d007241a4167905b059640dc02a880f1022450c8ac888b2a66231c9a2909905fa428c3de924b214e427c24e80870a422692043c007059e416c1659037006a41d49d48f9100f63f9c1688f5d211a039406583490715015603d8fe7006a41d400382d11eba00e483482cf20b60b2c81b826f117e55647e490050aee002402a908c80f700d483a800705a23d7401c9069059e416c1659037042608944328815274e3f2403590810aee4234072850d07d501ae281954c800f1c1c01a907500d63f9c0038f5d012640dc03d905b22ce3f2402f9069082a13f4281872b21021b5c78b8085214653bc4c7407b812640dc043807b000e3d7401a907500d63f9c0a08fc90aee42042818065082a41a2049c087000e3d7475e809320b6051c0a08f911f92014c03e930a8127021c0038f5d22ce457c7e4813b1f21021e03d80af000e3d7401a907500d63f9c0218707010e459c7e4805f0126203c8ac9069044a40dc29b8e40810f02bc0038f5d006a41d40358fe70086416c0438fc901ce231440b93a681cf416c03d870701ce426429b929e81cf001c7ae80871f92017c057806b1fce00d483a8ebd0d961f0485184d919d2391c2af8503206e3e448408053012b0214985408780f602bc0038f5d006a41d40358fe700861c1c8a9857707f242042818065012a203c40991431f6e33a485180af20d21ef421690a680f7001c7ae803520ea01ac7f38043211a143407280e720b603a488594f7213e021c532807a81d3423400380e51eba039c01a90750a1a02bc0b98b670c362ca2073c06b1fce00d483a80071eba423428680e520d20fac81b80af0086459c8af8fc91f22017c063855b012a203c8a1881909aa039c34c836081cb42347ae814d1e0e459c82d40af800e3d7403581891fcd001e01a907500d63f9c02187071d7a4c4c03b903713ca0cf40578f91000e3f2406380e5211a156c09f814320b64abc84f815b01d20c4484c8ec509fa14a44c4908082b7156c369881d103624c446087491d9a426427e8ec482873f247c8908d027e00d483a855b018e1b4c183830281cb00d483a853b253e42642af83110286039482d4143806a41d47df86d720d2428c1e985c123210396188803520ea157c0218591103a21943e082852145001e0578f91006a41d475e9313206e1b4c03b89e50e0e4b9c0358fe722ce442c82d909f000e423429d929f2132157c917893111861f0426c90a2800f0c1c01a90750086052c0039081255214a4927820b03de40140bb87c1214602f62e08e4e815f01dc057853b1a1102be0248077211a02bc84092a90a52183405f40af9d7a4c4c81b806b1fce279c01a907509fe1082054d2af213d01ae03586011eb901ae054908d006a41d475e808900721434057900500c201ac81b8aa926f641a403e90a304223c1c3678095101e450c26a85590ab6426437d8f9080d702bc80280a9211a01ac834803520ea1b4c030850d00723aec10880bd2ab2135c19690a3101e203440885ad1f22450c8ac918d11522b7426a918b2132155c2a682fd0f7a492c853909f0196050c90c85a10cf223e42f340cb806a41d401c86d323160bf456e90992496427c0288fc91b1e032c09c89d9020102be1a28ebd01022aa481b906902f600d483a80a9211a143401c808904de019419689a91f223c1c0288097101e087449c40a98a6e18047ae806b0bc21c1c01a90751d7a4a7c4ad90992102140c3e090a30152401407290371c822aa482d807d015e3f22072c03520ea00e483480bd913a5562054c7070f82428c3008f5d006a41d403585e112b64204281929f1d7a02043e19069155240dc1ea8b751a3501ae01a90750c023d7403580a9211a143469d40a981523f2403586011eba41a438380bd14a2480c8409005042200d483a85031a6e18345eb40bd8e0e4a7c84c90691d7a02f484080852596256c8a08aa90ada124c81b916b1c5a1f042f885d1262e110c22783bd21464e8c1ea8f910672288205ec707253e426401a90750072140c057905b06be390484f872b206e486436b88c92a42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16c04e8001213200c482d803f209200f481b800721261bcc01a907516ee3b8c7c88fc9065e47da000c007212600fc82486f30062416c02d803520ea1b1438e87671242247c7e49143258e4204291908d230e000449f886a807f016c0039093007e1bc4049403f807e016c01a9075000e424c362871d264e247c8c68077211a15645bb90991f22149c84084d31f924bcc8fb832f206d00fe02d803520ea00fc0228f91206e0b2477090990082156404e4041806a41d400390930d8a00fc7c88045206e0b2477090990e3a247c8c6892100b61d1439785270a72427c840908d22160102018c03520ea001c84986c500d6426403b908d0ab202a438e89f316ee247c0188043008a3e448808fe7206e058c16980b9200a41a4919822125fe4122054c00721261bcc37680a92091027629c908c80d7032c84f92af209201ac02d85270139032e01a907514b640dc02d800721261b14376871d123e463403b908d16ee3e449798fc92432024e293908080ef14e402dc05b1eba001c849803520ea024c03b80bda93a4202049c0072582424a03bc077211a41a401a907500b63d7401c800721261b14aad95451f9240142c2909f0dda44c47c8805b1eba001c849803520ea17eca74895b0d6241240048f09010f084c7f34077a0d200d483a805b1eba001c8498077123e249caa7910121022054aa290050aea15dc7e4805f010e17ec4ad4077806a41d400390930d8a479438f8069210101be2bb8fc880d3001c84986ed04fd016e034904900ee01bc92a8fe700b6416c0499081000e424c01a9075126624848a18ce921461efc8348d2f214d01be0039093012642043788069209200d483a82c9206e41a40378933260626da037d00500de001c84980351dbe41d202dc007212601a48248093210202f481b82cd0de201dc92a805a817b54c4026803520ea4eec48a81691f223f24472908c812701a4824895b0bf6024c8a08a51017a40dc0269531024e15ac98b8296817b01a48248077012649547f38a512282256c2fd9069262e4d0a049c09320b601a4824895b000e424c75e82c9206e41a405e8f910196423406b909f0afe17d48ed803520ea011400390930d8a450c8ac890723060a0c2df8fe7078a088412181c081af001c849803520ea1bb493089c325e6248c2ab8fc9111622a40a28349071616242d040cb8126416c0349049059240dc05e8f9120d201dc0039093006a41d42ba8165213e48fc9308a271fcd02f60039093006a41d49b0860505b502be00387212125024e034904900db4eec1668a511b320d6c8a083f90e260cec7e4895b0bc201dc1378007212629242fd8fe7200a05dc03390691c5a083c1de81df005e20d40269159230640da034c093206e02bc84c8a5b20b601a4840806d24b63f22036c0af2132001c849803520ea1b14049903714b6416c034908126b2427c036857d211901b60039093006a41d4362853480d3024c81b80af2132296c82d806900da3f22034c03520ea001c84986c51dc601a4846893f04fd01b60499037015e426452d905b000e424c379803520ea1b142c2909f127e49841a3806d123e401488082a507f22542057c093206e013400390930de600d483a86c50e3a248448f9143220254fc7c88055210202bc169905b20d2498c9198fc9200a055c8c440af800e424c01a9075270e277c0b18157211a416c7718fc88127001c84980af1242024a057c055210201e401e905b006a41d4022800721263af48a1915911d20bf4057891f220202f484c8d1f09f6032c8468de11f2201240b180fd01fe033ca2e82430be9032e15085750aee3f240348086817b001c849803520ea1b140229159050623a48a18907111200f482d86f304ce022425c918721da157c3bb908d0b5e0ec43b28169105a05545d140af800e424c049c03525d641d2035c03520ea001c976909280cb1acc3a74055806a41d400390932a7a001c849807124d100de10f8fa6800f001c824906900aa3d740328fe7009601ac01b853d23f234a48024065800e4124049903700d600dc02a8f5d006a41d4834822510ba463429e80650139024e02a8f5d263a401429e806b006e001c8248d2920d101ee36d8705229d01ae035803780aa3d740038037209101ae27e80551eba01ac81b804d00f6420403c870529de02fa03dc06b206e13f401a907509ca13fc846800700aa3d740268ac10db654ac67f904920d24c7480283ff083a101c68883752666296ca70406ba0d213f402a8f5d000e412401a907504ea00f482d8065210213fc84687c12a92552c85183f30c2a3f9c1ea924280cb00d483a804500aa3d7403c916b24aa1f048028fe72146083c0bb80bc80ab41a4003904900c600d483a803900aa01944388815119a0264108900522d6027202ac055206e00d483a8039000e412427e85030a1a4204846870522d615dc720806b20090196003904900c600d483a803900ca22f4462881701320844802916b061501ae82d86231f910196032908100aa40dc003904900c600d483a8039011201ac7e480870aea4234783809700f64014482862303ba135482d8fe70ab20b54782909880f701941a2406b80ca420400390490b0a427c37c931b22d64012032c055206e09b4003904900c600d483a803911fe3b0c8db9005067a0fe403288cf102e01ac04c80971fce) (ReplayFast.packedGroup 6 0x1454469882884cb19ac132860f054e0aa2132c229097e12f4326888f11d6186430489cf04c60992154c61913890a9e1318609161d098e3348263096a4b4a152c1a1018d0a8e22d842924e63b5214ec65708e21c3c00484a8853712e425f82978c9e0644ab493b0852b0edc791428583be23dc2f442838cde195c34842818fce1a4213fc0d5227509f625c84bd251e19449e042718cd6122c136c26d1c9109be25f84bb0f4217ba136c855100a098a0dccb1503722afa133c38314b9099625c84bf0b8a061c0c8945d1401098e25f84bb03a217a212ec7752a01093e2e486210b99090e1db86e5010a4cea120c09304c108861db8875257a00ba10fc47f05d211644c6421b89260aac1b9844f1295036687a895d01b108261db958c840305c489e8a9c83df3b5498c840e83bf12f425f887683bb124ca3041c781f24b3c06941bd834203e20d4c0511a4606fa0cfc38d1a690676392828721de082456382f50f0e01aa0c4d1fb047905d611689b50c8505ce1c1917682e31924320416988ea51220b2c73f0fc250c20b1c651104d057e238824a82bb1124892415ba7e2347ca1841578f4216220a4cfd9028f051c0a48bb9033230520a4c18f032632320a3cc6b17f606446e141458e6653320a1c6dd0e6a01aa00cc019216504fe00c896e827700644b6400980320022098c0190e1104a600c87728207006432f410180321aaa07dc0191d1d03e600c897281d3006475440e780320c32072c0191a9d035e00c8d148197006468040c980323262063c019198d031600c8c64817b006462040b9803230f2057c01906b102a600c8bf8813b00641a5409b80320eca04cc0191635025600c813081270064094408780322c02042c01915ed01ee00c8aee80ef00640d4406f80322b92036c019038d01ae00c86bc805f0064017406986460a6a031c62f22e1008622b8a5e8033298400c824f02e20082015c65327d900661278018804f038c9088ec8803309bc015904b1d820a5407c837d020601a489184770192006409284971f962bac504835300d60e6c520401981f20df41208ec122460324081826d20721adc35886a900321aec013874f0202426c3e98f930c8a195403183110aba29ec2569527142501a6015810304da40e414a80f906fa1adc3548019004e11042398e3f0e9e040484d8f9314c20c441ca806914ed00ae14a802a80d32bac0348a0924ca29fa015c06d005601bc4cc8a6104de09b4983406f80de0df457584ad15d6282423f84a51162211c53f8ec9160d01be12080f880db03e435b86a900d900ae07c86b70d5200ac036c2410e9d00ae07c816302ba05a4138826d0056111c96c8b6906723c647228eb314ed00ae07c816302ba05a435b86b10d520064015912f00da448c1b1858d15722984058806f156652c40df406f81f2058c8978169003200ac16c80b1037a0e848b6869480db03e40b1912f02ba05a435b86b10d52006423787cd0f9229841ca80b505b202c426f875d003200ac0de92db0bbe1a541d0406b94ce4994548406988f611f450a406394e227bc0718ada808b257487a866b008a0952030c1c9296d016e8d3864280ab43d44ae94c1008b50147374043892e1dba01ec28b279900e67e5910f1f2500d61568efe8067104c208845480633abc018807b00661e147aa8095078a410c831916b0f763ffc48e8000806300c43e0908a806700cc00985250e0624bc3e1800121121f5c847403380f63d54829870522d61eec7ff90630f860004108908f0186100c24e8bd51a4e53bc042841c80630b5c16582d51eaa410c83190530a4a45ac7ff817520de00e43118fc100fe1c0c4ac80010bc21bf2003c067018e208a000c007212600d483a80010a164234280908100d21b144948007212600d483a80010a1e3d74285908d0a02420401890371526416c2ba84fd006617ec802871120921c4ca9882c90aee436452893170ad64c12019c007212600d483a80010a164234280908109fa256c824857713d100c6834800109fa00d483a80072126142c8468501210201a42878f5d097209940228033043e08848028fe702ee460c1e9885d10c64404418931b033a412411a806d0aee416c7e4803100ce3e443f7804902ca031407d4033a0d2000427e803520ea001c849850b211a140484080690a1e3d7403c89c91f2200c482d806d02d2412491f80bb1fce005c8c1885d22024c6c80285fb0aee4422018c007212600d483a80010a16423428090810aea427c3629323060e21844458d4900dd00060039093258241a400380350002016c021853f211a00c482d90751eba00e484986c52ab655147e490050066018c824826f0e260d74901803d058e427c81b86ed1386156c38e8f91124200248ac91831fcd00ce003805b006a0004021853f1eba41a483a90932a8a40142fd8039211a556c7e480990066082c1098f910402269a021c05b0a3e00d483a80011eba001c05e90928083536c65f4031806a41d40008f5d0072001c84980af123e249c8c68815117e3f24018857d0aee427c84086ed1b8100c60008f5d006a41d401c80af124e205445f8fc91242450c018904904de001c849908d029a378404b809b1f22018480290690012021a01fd57122e100f602f89d2806300d483a80011eba00e400390930d8a018c92f893f211a427c02a82808003)) (q (ReplayFast.packedGroup 6 0x3d3415387e1050a192c11384b9097e12f4331888f11b22afc585873f16123b242b0859b150226541ce80c2854f0b24142427f877e38c2133c7a90f4a01aa10ac7e9238108260c3820883c31d343ea41b788f6099a074c0c904b1025e339807b04c1018e2cb8680801f03e4897400b8dae1b544cc400580c62c641848285141600140048a39001608a433189c105f2568c57f8ab103260b12005c2290cba198c25c84bf097a1924153888f0fc22364a18873f04fe15a2002c309050a282c031830b15da1f8c0c38663097212f4002800b0c9219ec48688db0ac21cfc18140058fc6061c331800500170aa43038afe800b1f8c33186490b36165c0db800512e20c144cf40058cc61f8c0db869d001e002c002869b0cfe1624074890f084e1fec3d18953102e20e404b81e104290c2ea2e8a0a8613018c3068b18855312e425f82a8860f522ca2e949703420252182c67305b50c0ea1887bf133100263398825092244bca2e800922e10b6e32e812504b62be4a4b80eb00f50b3e9a08094854f12fc25e82290cca49220adc5b903e6069c958406394160a1403182a728ba198425c84bf0976061c0d581af0342056c57f85c511d623d42f481c9097e12f405e8a290452223a153c2cf132a198425c84bd0b361924153912e859f018ca1782ce83db07940f680f8859f018c1678a3905af517489780eb05ab525c152415b82b60b5c589864d16090b3e16782d505af191c3248afe85ab0b3c33482d511b223ac48584b9097e12f4897945d01aa061c2e28aff0ad2059433f42d58cd208a425f84bd111d0b3e334822902b612e425f84bd16262c14a2e864d030e0992166c11f023200ba165c49701260962164c7e315d90b1625c84bf097a191c13242a98c8e17144768263921a19fa0efcb1f008a0aac1d4406380c6273a0e3c1b9092a196c12c90f903e218e407c81c704dd06e608f9486836f12fc25e82292491018e0dc81d100c627540e989eb092a0c4a074c4bf097a19fc074890b086e223a031c2630372077c0e881d300c60b140e481b7145e0b0456541b7836e1f842ed41b78cc207440e982a9036e192458442a99d2e072450c8aa705524ad2162c1c9143e2b14160c49525f50aa623a945d010e01fc16041b788ae10a4074c4bf097a05e421d924880c7119c0e881c900c612a432d82a9145d018e0e481d101d2119c0db8051145e092c248806281d307240e881d301d24adc51c40e983920b140748c7d145d0b160e4801f00fe01f416081c32b0a2b2a160c4b90976176483641b984c6077c1628a0b05821f840dc8c1105f228ba0dcc2c103be098c50587e10372176c57041b9897612fc33085e911fa210ca2e8187042e10a40dc42c183be098c50582c5059212ec25f86610bd22014487867f0c9228e457f8aed08ea0b02164c1df162a098c33084bb097e17a450588fd117211fc3538e97157d0b1625d84bf0cc217a447e885b2981098e0ef815b140a098c589426f80ee4662131c15b04de28d413182f915cd09be0ad8e97157609bc5678475092a0062137c667090a1e840e9826f084a0eb444d42c189220062156c4750cba3bb412380590bba138c36f899883bf077c142c15b1641077e0ef86470cce16fc2f0869d097212fc34d869709760b0414288eb0b8a170c0c9820f041a1de44a28921055a0b1427e87190a3214cc2988f72858b056c30e42ad82b6187434d869709fa1c6425c84bb218a149c2928f6e83bf16fc2f0815b097212ec75581df1d4d0aa6248806325710a9e06a856311b64a0a138c5c5030e091a136c7e30945077e28c861c82b7056c13884b9097e0ab4333826d044e193c16088eb03be0aa415385c50b8607243d0818703321dd4a928a1b281628620efc2ad0cce09c4136864f044e077c42982c1108a0b2c0ad8617058a2f9c7a68ac9287a2aba162c26d09160ab433382710c9e089c0ef88531c920b0447588d1046a0b2425c84bf0976145415482a70b8a02240e481db0f36061c11182c484db09b415682c902b654043ba93e30e7e199c13884b9097e12ec25e85c311d623c447a82c111be17a4114856103925494514426d855a199c0ad82710c9a27e407d8a29091609b430c89c0855b056c1388609059a280415682cf0c9a2c0a167c60902b603ec5188229275e035416484b9097e12f445288df0ac62c0a166c60904e2193c164815b097212fc25e93e32a0250a439f8775156e06642e588f111be158458142cb8fda056a164c15b0fda1654ae242c582b609c44cd89b303323c9c4d6415b82b62bb2160c4bf097a199c44742a7897e12ec15342ad8c12199c3358a0101f628c2138c619055a18243078b0f138a09c486d8a2e855b056c3078ae08553199c14240298ac600a42e24285897e12ec142415b82b62c22153c1df26f10a0e32b866f0c1e1864a81912f28ba525c3f3942925ea070c14192ad0ae205d214dc1c904a5056e30c860f02b509f626e84db002653920adc15b0c2e12e43f3829b14163a1476e907684cb229c2e2415b84ca1f8413e860f0c321954a14829b132a282c51c8e852862056c3378cbf0f06050c0ba429b939e0a6c58a427d84ca1f843078619055209f4153860f0fc2185c25c8a0b15023a1476b8edd2aed0aa630b85950b3228944de8af505060a6c4fa42a781be0e1430b89cf15f6024425c84bb02aa) (q (ReplayFast.packedGroup 6 0x4140e4879b0ea207ac8d294e101ce1d343a5899d0bf107ae6578e5d121643d49c68105225e517433b840f0c160c0c91f85a906562a320adc0791c0901b632386491c3101760ad860d00da11fc02e8e9719e62f3c66986491f86190202ec6770bc20b3c32e912f19e603bc5e7859b03d6534466987510f22017407393b50706332401a8cb483d70b3c0bec47f0cc605d622b842902f1056e306806d19cd04ae64f908e80db525c0ad867306b201b489780d501de01ec12d8105025637246c3859b0b0d01b6303867308e20f1432e8cbf0b7207cc0ba825b0a92160430187a90f7201b20adc17d292e36fc095c67302b604ac05e842b03d501ce05d918900e6096a215c44b268e2b8a1acc673092e43e48b881f3012505f63038673045a0f1432e945d225e525c65f840f01de05f470085b903e611dc324825b1c6a160ca5b42cf8c8e192467642a58b2e45ba0f5c35900f504ae0ad82ce818f5224224948b03d604ac06382a528b51086332880b14590fae216800727a22eac003834b0842329467d82f907d6388c6d5837d1a8628b442988471e9a3744143830c88432d2c00343ff8f361f641ba4335850e446c19a87c723610d2e210800728ba0684730842d1d0a1e0c2de93f71dae197489d8469045a39e40678ead17560ffc0038ed9091e10b40468cfb27ee0df432e913b01aa0d2c215442d8fd2001a1f3d42b121901961f3939d13321a940324421800e568c17c8cbf0cba44ec21094da8857102c6d54421a82a001a209c32b0185103e00f801303850d2e1a58e2688130e64ae343ff8cba001c1d9c4912572525c04d435fa8d629344cc417d805e05ec0be933d05e21dba04dc6752672026a165c429031e4b72127c193016d001e70580071756387423f87e72852185c6e88e13049e32941d9865106be0a8c71182cb07b711cc30f424fa8523744a8194750c321dd47118c270996064c214824f107a08621d9c619184d08ae11583af043d0d6e32484cb0cfa56cc2b2418988b606221a8c45922e90cb607f83d11f25001e0038e2681ef03dc0174007975609e40038e0b194a0d2c32586630d022434423928f1c3909e63f18e0a800f2eac705847f000e0b2c6bf84091535065613b82790485001e0ca800717560914705847f040a38740b88917117233ec7058dd108ae350c2518369084637ca102c65d035a1e44a7094cf048d06565d58e0b07fe001ca348412830351740d5832d225d001e7138e0b1756001c165834b1afe12ac70e413b8326085a019c76d030616f2003ce27175600cc1ff82f11a860df42398e0b0fc6309c23f813b194a116c325897b000e3744785911b1be6035421394ea827711fc3f182f117560d2c70e864902e251fc48b875111722b546e8879126de0a1c88d86d129be2bc2019cbab006604ec0c08c251c1202340668dcf194633e43f0842908fa435470d4181827600cc5d58e0b0fc60eca09dc25f1c4e382c0198bab0fc636ac65281b71c3900ce713819517560d2c0198e0b0fc6017467d8e1d0f66374202ed12f01de517432e82fd078a1e44a708e9701964ed419782ad00ba414c815904f0b520f6c27e84f310ba4e0482840339c16125c1a582f1045a00cc60d864914be51fc22b8751026a294c2078bfe8067197411683510302002e2398497045a0bc48a5812d026a294c09d80331c6e03dc1bd82ad048e02a402b800b0f1a1d343744181869608b417884970ede197433a813514a6060410293010ed60f0c04089990ee20dc41bd8643071a0cac2b7835b1f990d4624b82f108e653847ca874d0e9601ac24b82f1026a294c05493a106a1103e1bd808106a10c863a6874b00d506567138bab0696065432e82fd20a644bc2d480ef09fa103c07383c529c23a5c02e84f3065e0ab4828902b209e13a48c783da832b2eac1908ed7276a1f843c8840f184a38246d48cf91b9e10a40ca440f8826382a190ce27045e0e9c2398e0b0fc6103c24a8407225e4ed4190878f082b0ef465f44138fc611fc1a58dd10cc6115c8bb86491c39101e14383b7080e3c2a208c7911e05103e5d58e0b184e37cc8718409916e23840b88e1c876732941d98cfa87d736ac6528e1d07d633ea203c997257a4c4417981a7005d0b2e2038d7e848b125c1788471048a00fc1658093018a4d6c87c403f83c6068401f4407870a382a1ffcdab0706382a1fbc45f04790fae2cd8b82876726ac4d7424588e20912121c3a107650396235822f076e07a424a948d246e039412143d187a2037c06e8c5487a335d406d8c96877f109c86a400799f6350c1e083691be5001600280068023001400843b3800a1a821d4c00512350e8600287fc871700143fa4363800a1a7a1b0c4271be50d7e06e859921a50d760488f98803311c400c435b885234821acc54b26a90d4e1c283a286a304bc88882048697166c70e43459ba24d44652415182aa0d240a8414b935e26ac09e814b26e90cee0e78efc865b03bc152431b8e7e0fbc13a831a864b005c2de4313830202041024311891608a487a895d0812228a186c7910fd212ba185c3b712950c263f593d085930e3c8dd42c58896495a154c79b03923c9a153c7ed27550a1623984db27161b8c3e74005850a198c15380050c9612fc25e822724910a9e153884f000a0a143258227097e12f4331862c854f0a9c17c8b15000a) (ReplayFast.packedGroup 6 0x243448b884711724ec435784270c0e3632219c66317662fc45f6864b08b61a0452f890d122e0df442388b90aea528c1ac80d517d62f441a3c7910a5900c613387e3291e0d1c2938267006229a478d440d8c92191c60c43fd8c92326a1a3c2670b0e0ff433982db068e181ca1b43478cc60494726847b28fe1a0421c890b122e109c44b88b921c6128c1a38433053610322c3c58707f9164621386ae8b0f192c0928e4d0cc61a0448689170c0e211c45c93b10d5e109c6f843fd8ce60b6c1fe8bc08ac70dfc5f443fd88b6192c11381251c9a11ec606866328fe361452f86810686242c45183fd02f1157e324855e84cf161c3f0854904ce158a2c6c2e90975158e7008649191235bc7648847121a198c33e42678b0e1f8402e84730ac6049430f8caf1912304c1338e891b7d099e7898b750f2246944ab874b0642099c27a93330b1739d43e245878b0e523c2298b9c8b0f19cc16d8c890b0e192c6b78e0116223b222c3c5631826161c64491451b7d161e02e8125254a01740f981f900de1e4402e8d330b0b0e6c29645819d923b546aa457fa9da31da2bdc4591a5515a623d85688aeb2f747648bb28ad30dfc54d4563a7e201722afc0e32a15156622c86888aaf21fc2e245498ce2181c32e945d292e50c474289570386474c36e87830b7209342a4814304ce4712294c95729b6070a27bc06f223512ee2308227075a285a25ac90d280e2442229c52708a60b8c1d280311c02192425d8d6f1b36377c06f82e9295650c4742873f0f2236fc1d6845d0c55114e3f1852700620a7c78d42e39b360e046b742dd9d922dba14fca69070a3542065c0cb048d04ae14f805700a6091a024c049096900c6305812b08a600c429386770b52383c82982e3151e05a489f928b151a531c91f8ef6806319dc09584530a4e452427b85a91c1e414c1718b63009a1ef401894a71b4104ae305812b08a6149c33b85a91c1e0b8c116816905b90b8e07f90531f0e2a3c62780db01ba35e216ec65d0ce2163491483031a3e1ce2095c4530fc2149c8a484ef05ba160439181690aae04aa16ec4ef0cee16a427784530a4e0b743038041808244ba16ece0f0a522a3c82940bb8a1e3c22026c2dd05c6013405d44538a4e0e92001c0030ab2114a022ca51008915763a892668743042c08383a0855b005c14482ac8ab31cfc71545578cb216c204bc64b2a1501ee12c81f3012e152c03d453d932e446a29dc6710a5e163491486030f5e1ce2297c4ef2515149e305852f00ba19dc30684650a4e030c70785a9238e181c29e87c10f9e0c9ca87853a8a7b14bc789805d0a7a2c2c3c8874b04ce1f1229ec60b0a5e017433b860d0a4e383c2d491c70c0e14ee0e080c12a1a3ce43648bda8a6b0844797453385120b72298c6a50d5a1caa297c7e900b914b614391b1223514a6546913f21c24caa293c05d0fd2030ca08805c8a4b19944288a2c8a4732c40c98cac8a430cdc370833083fb0adc0fe923a8a3b1ee4301451b8b36368a28cc6630d02242c87a8a2d19ed136632595b6861f0eb40c78d3080e3192cad6405d80ba01c4125c7e3173901c602e80710fc20f6a038c24b078a14640af805d0fc219dc8d2879116ea255c3cb84f30e96099c27a860b061e16a4000908b20f241bc8e487610d9e1c343808779208642144a180710a0254ea125c519195e057c26c851902be01743f084710cc61974a18873f049603543058e071c020d6c6fc44d98cc636fc644950909b114663f1805c8a2f366c5168ce689fb37646eb84cb1ba9100e3c8840289f30c84a70440387e2351c8be405d80ba0f142f086770c0e182c21585a91c1e0c3c3dc87bf0f86422c837800120c642143b086ef09f2250c4a29221124224cc3d19079080617ec7ff44f98d9e1de223cc47908f62dfa279c32116e90c3e26d86e3061d13b62cd8c9a89d30e0c2c544e386fa45d20a5c64b0295137e3318cb680870bc402144d9953a53e40cc8dfa89af166c21044d5a5be0c8202ec60700b912a65a48f4d171910ae33b83c39c1e4f5a02ec60d00b908e611c8c92849b08c454c41e188e61e340f0405d8c160174095c1c10cee178470785a902563f7c3dc87c30f7e051c00090852116418c37786c30ec20f5c3bc89431292488440087a32306100c200902f1ffe410c8ad95310bf612fa0d5c471005e03dc0d5824c858719949b641a787062fda0afc59b1c010176303860d00ba135423f8ba51cbe245c45c815f034d0ab61e186ad0585069e59d86a71721057e156865d08e20f144ab94e1234a0c84254815f034e03dc197842a89ab01745ce44d388fe242c48b94a5117209b2264c47f15a912fe7ba877f1eda433225ec47f097712246c4407b83f201ec57180d28483125c12044b98d0651f40aa44ab9f423ebc76f8fa483d712ac31b81eb245112d60258246895f070c01780ef048d12b619089988957180c3cd8588887711c487e40a5871a0a1c052946682e7115c0b9435988ae280a0f5c7510b2a51fa07bc0ef01ed039e1de876e80bb181c0f5860d00ba197489782ad01de0d641e291a512ae5384073874d0e960cbc035842b89f219dc30587c31c1e16a4842906f205e3b9c83c435980da5174207912f0cee182c181923f25c616a41958105151907ae306805d0c0e44bc077865d195e397448590f512ba4e34a608e6f289e)))) (q (q (ReplayFast.packedGroup 6 0x99c248800905f2571c1f3837d04722cec6118be917820ba4ad484cf020a1cfc7268b0b181a12ec600423980621244ae3837d07ce149c00486630c1603fc33b85a90cfa243448888471056161c154815505f63e74109823884cf058429383e70676099a1f3c60b1c1d0cee2c58031008a058429382f90912198c3f085b128623a14ad18e590e7e1dd419d8b5f19ee330466980df070219f4212819307cd16c60b085270cc6182c07f86770b523e1c33e913d0551162e01880450af311a43f093aa84cf2cec5e7872917d1058602287e100624f14305803105f2122433180450fc219c471e858b04ce308c60b8bcf1782165c77e867d09b207244868c01108e46944ab8ec90c622fa40b084f284cf4f7c13385971a75099e331867d1216243487a884711b623b41338d3d1969099e17c84391be2378c76a8191099636d42e2826716150bee2bc835c851f12248dc40d181a2437c17d4045808a0a3c6d142858fd20a12147c28f0b8216c40228031174e4c940048cf28b8316c402285270b81173617c8e188b931dd4a8345c18cc619fc4868ba7108e35e486b8c9a8b7f0dbc89e8e648b6301146d185b10b7300c417c806c8b6300c471e804519e6011460f804500621224331858b05f2326c70c836f1c6a5414a0c890d0f3637ac0e488471e4e4d446e445af85f250da2d2cf930b43037c4c0459f9b0e4d44633457589de01821a3c4491159011601882f90c16192402285971c1e305c7088d9d1c7a162c331836f293212246758c93121a1e6ca82831d0322211c6f181c929f23c9c6e3404580621fa430586770d06243442380450a4e16a478e828501fe3eb4154d1570b0d0a16338865d28623a1468f87830286040c2fa927e808b00c4305804482c313d43d48602808b162c23487e902c21a0c486884712160be415480451782308c5e78ec91e9a01845f48c0109ea46942794045891211a43f481610d06242c142839d073e15d42cf804500c10a1632487e905f211a490a859f050a0d1c67595051bc50d1e23487e9242a1a0c48582f90b4233dc61c914521a6334c06a83471969168632480d92a0a420c85c459f8d06243442386490aea541425942a98b1611a43f481610c920aa22c5c7e90a9112ce21c8ec91ac90aa65fb86831216257487a8c67199212cc8a294c11cde0aa46c3406192ba43d43389479298239bc31e80608b0f2d3c7648b7a8aeb192433186810abb243442384df99823b2461c42dd85ba2d0a0b0c49102c112ce66495051b2105860b0908e880f166c59d41618966058441242ad841e27c2009c01305590fa63f184de85c711c4203426d88fe09b20b1c38502c501a63708068853f0b8c09c829e861f117c18743e587d20f921afc05306bd144e2428512805b1f8c01643eb8a4e0faa13fc7a704fd067e178819e8a77124c7f6410189260402128c42304a1145623e8a568a27074c4c544cf88c23cb21a6c46b2731027633495b080630d343f184cf069a00c423f8c1f0c16383c6d185130c0e0c14679806d2a0a2284218858925c60c746f5875108ae1e6c08281c9013a3722289cda308fe14546798513193514567078c1f024a393430394371bd6326c213845b2a51144e325845b08610d463238350899f0d343f1834d0a2600c430586490b2e305c2678ceb1b3a4b8ca82831d086222842c481051bc6072422b87510f3602746e345138c1600c42cb834d182e383c6ce847b024a39346f18427060a324c53686071c21133e23d847d199113366e6897b1941114e332826284ab122c277867121ea257412b8255020a072493392290ea24be430144218ebe2284082855c869b3804018805d8b2e182c6fc403180621f8c6cd80310fc6017216dc34d1005017670080310fc215240188c1308a61f843328649090e3bf433e81c9039e242c87a938d020a32246ef95a70f5a36fc3c88b750b160272018c2db00ba00c4210860716c910865fb847d0cca1a0448b88b90d4e361c23e86650d02242c87a825526ea07248bc810528fe137c3a8879b013a36421b1c64b0c92317a018c05d0062332216dcd9b00bb0174147c6470c92181c70c41eb8c96326a0b3c45b21ca083ca5a405d851e11ec0f5803100ba19949ba8681020a242c488891721ea235445c917904aa1a9c0e484df01b21e6cadc84a7042251fc3a8843902ce372430392790c163734272878b1b8d059ea3f8751013b182c04e405d88f6198c340890d122e211c45c85690d4e330465a8cd300ba181c1cd82870f2233dc8d893b102ce30e2147c28f0c0e32ba147c1eb08a6198c340890b21ea53040e581c922f2244446a890d11da12241618111022604142108d850f3624b43aa87510bc238045ce8ddf05b649e46fc84e5013a36fc3038e070996064c28a85130b9a023c1b18a86813b49e44ce91a508de1e441db923b2676351c1f78a511a0a112c18f828f0f8a01ac04e91a30f964d5a229c03119cd10ce26784cd04850b6e27785a525b214ea0f5c031182607ac32486470c0e30620f5cbcf0cca1a0448b88b90ad22fa4338847b0cca1a0448590f504aa07249ba810501b207ac01095b909ea30045e091a50f2212b2133c73f10fd00c613387e30062099c16d847f0cc6523c293845316fe2dbc5c28b2d084e11644dc42db8ce6049416d8e4d086615d433982db18cd15d6331864b0d02) (q (ReplayFast.packedGroup 6 0xe4422945299daa36da25dc90d122e211c45c93b10d5e109c6f244a39906198c6b385bf1bf5114e6eb84850cc60bc44df806f17ea1d4488d87dd1b6e2b7c4b04397963e242a1b5c45908b63142142c90b21ea45e46f541fb807a07ec60f424d8fd2255a0fdc00904be0024247803d03f60dac1c98d3e83f7093401e86630a4e19dc67981fb045a181c70c836f1216128c14241fb8a4e16bc64d81fb06eb2e9c86b8d78849b00f46798009007a123c1cb824d06d7198c3f0956519e6372417c87ff1c32548c6f5424d8cc600241cb803d049a242c1b785cc849b123c87a8cb322f2113c92b8dea83f7211c22941698fc6304a0b3c6631752157c5a7413b884a04ea04bc45908ae2dc203dc1fb0b25017662c9157012e35f201ec00904be00f2009d49103e607e40378e4d045e11cc3b78331002601ea01ec03d00ba2f3a01ec03d0fc2017400487e3182611a4038d13917b500f6332805d0c92093401e8527080e1a0403885270cee122c49684750cba44bc0b4875106d639e201ec05d02ce0934004803d06e9105658f8bde86eb242c87a938d020a245c45c848b17d2304c54d845906fa134c5ed90dd18190cee5f48ec9178100f60b3890b12ba39bc3cd944f0ea243d49c6810500120e446b689bf06ea1124220825505e22574737879b289e1d4487a938d020a53040e48061133a450419091a3007a01aa12ac5b71c61093602e8255080e095420a4239849a32fa0b3c665047101c648b88b9121a211c0388ec9164a07145db407196562ec40a58be080bb01740b3833b0a5d01760b387e100ba149c0048071097611d432e912f292e517430f852888431f8c6b740718842017429385570b36199432480710cf9155e2bc81668a43487486b442182ce0174125833b82ce25e4004430d891e4f72020c2f9085e01020b3c05d02ce0c342cd8b5e861b059c02e85270c92198c340891711722d7c1868ce706763302186c00900ba149c32486630d02243442384df08ea1fa489c8cb482cf017432481670b2a383c245842082cf1924332868112162574a27875121ea4e34082805d0a4e002433b852102ce44bca4b94c729b60dac017416782ce0c32290c05d082b1924332868112161fa420a44a38aea16a220ac57508550f9e155946308320724abf876286d7033c6fb433b88fe1ae215dc4932365032e2d28f93167a038c5a9405d8196095415d852f0cca1f8c02e42bb81960cec12a890b21ea14bc33291791cb21f84a188e850f061e3423a861f0cba255c116800909264fc468f8415162d032e25183e70aba0dac19d80090196165c3058cea8197245c45c847f0d4e243447688db019639642bd8cc08197049c23880f50722448409685210aae469406580a906420aec1ba45578c0e192466885570c16132c6664567884e3962290c47105e203d4290455788ea03d41c89121048e1cfc0c385568abb128c1f3891711720dac19d80090f5a19749f884c919a61e441db853b29910f9e1f3836b8c92199433f836b0cca0cec48590f522f239621b5c6650c9219fc1b5847d0012242c48b90f511721a1435381c90f5a518c98b8d2486d7002412a87ad2ad634ca05ac395055602d4a6c433b84aa0cec1b5852f8fc6339a1b5c00906d612ee3f186651ade3224764884521ea45e4a608ddf03921eb4a318d3286d71f8c332836b00bb192402e867c86d7199448590f522f24e346ef81050ad50cee12a800906d60cec2ae84a286771924332830d0cfe059e332890b121a245c87a884711721a140e48167067601c43d69316861b1994324867f0cca242c48690f5108e45e42bf84931912242c18683b724ad0dae1b584a38cc608e21b5c36b097614bc23f8c39122e22e4486884708b64ec425184270c0e336a297c045001112ee1b583e784aa339a1b5c25500121994324867f0cca0e44178890b121a245c87a895d108e22e48bc83e708fa1a1412b86a70392059c082856b18d232cc8d2879113fa39bc1b5879b00c226748a0832115410f9e332890b21ea45e46ef8d6d12150cee23e86a718e90c3648b88b9121a211c48590f50c9216040b3868485f711646154255a86a002211cc6490cfd01c6485890d21ea211c8bc84b2808b049c2b540318b362e22004c0711b4601c4022803105f219243f0866317ee369c0048527171235442cd81610cfa037c633890d28623a14ad188db11da1cfc3ba8d870ace064c9f4400997ee0be46d3866308d208e400495a31992361c9d582fa847308e471e8cc88473319c5fb82f91b4e198c11c8d510abe39942ca8597108a09546ce423985f2369c5fb839d04721ffc6c382fbaa463642154cec90b2e5422038c5b900e105862cd80dd0322025c3ca86270c4a212c42488df11de159c0b085c68473255c3178631234a1e4417c8469073a13ccab287a908921f1420187050c05058639f85c881a33b240718de880e301143f080310cc612240b082390a4e307c5d38d7908d20be41c082e91c320aa4679822f092219cc0048c9b08c2133c13380710e7e0eac2ca8e0f28aa115427780d10a5d0aa65d383e70a49099e113884d21ad08e60b080450cc61f840188c1f08d208e46bc93ab1bd6099c71e8cf284cf0be470c8d3d2a46214c6e488472b46399464d423985f238641ce8e430ffe33cc6f595231b920c341438d3e82c3122401881610a4e) (ReplayFast.packedGroup 6 0x3b2468543b3a1ca0b8e0c3959682eb0544045800902ea192417185890f420ecc5cc442d873609ca1d9c6490b121e8472f890d108e34b421c839b0f2209ca171cbab27e2192472f8917117237cc2c88ca482eb05440458649001205d401e828506ca4fc41718b6c86cb104465a42858c92397c48688470822565c2618c4683f7192472f41758822350a0a8c08b0c9205d42cd817106a6245c45c84c91ab6022c0ba8171122e22e426486490b36002424c8139000e0fa43d08db502e2245c45c84c90c92166ca3f875102a23884692415182e2245c45c84c91b0e05c448b88b909922434423928f122220ac476890b11ea19242cd947f0ea2027433184e9070610dc6698c75094e19d400c8dcd0b5a49240a88271097212d410881fa84e303542a9827082a315542a88151042617120bac08b001205d41428b910c9216243d0803d06ca334c1d984592446354a1d9c6491cbe245c45c847f11421d442c4879b0cc645d41be8d5b0ad234946da81dd1b0d0d969f8836508b631d21b2cc750cc6192423f917506fa162445087511cbe245c486803d07ca334c69284c7099a089c3d0879b06ca360c42387511c42167a1b2c47322da0d0c6da88ab092a0eac20c85b305660c82142cdd102eb11fc331864902e908867858737207e46c204ac87504420254a5741fb89ca3c02045c00903f6022c0038b9d02e2242c4ae8e691bbe022c004828507660d9200cc49500310ece24a809a850b192400481fb0116001c331867f121624344ae88471cd22e74644935f030e0a14acb8dde850b32241008dbe81371974a4b809b28b9022e0fd808b0cba0ecc142859b0c9200241a5803d08ce1fa4ad182f91d0a1dd421684652272148c93a8cb088cb330c1968cc4885b00f428c8cd3065b064c93a42858c9200241a5803d0cba525ca2e8b5f0922026a065c7a1282d022e0fd832d0cc6192433f890d108e022c2cd858681170a1432486630cfe242c4ae8e69065a032c2168465087210b432486630cfe244441580ff0cee316406f87e90ffe3eb41be85a902aa14dc28f852b011612aa25dcb0b0f2222b2232c6490cc619fc485895d1cd22434a4083e508a60be46b0445388d228aa216c6490cc619fc485895d1cd224345a7884708d2198cadf8ec916e22dcc1db8f0b07ca2de43cc94b107de1cdc81f43e591da211c32485ad03221e54a4985530b890cb614280cb0c920f942cd8b4f1caa242c486895d108e39a476a8b9917220b2419643e581960a141f286630c9219ec485895d1cd22434423842d087203743ca90be885b032c14283e5085a12442048c46885b198c324867b121a211c06e935f04021e540c3959707ff0be46e643e58c9220fc331867b121625747348b99169e56fc196c46509222e245c894991e161e6c94987e908121e442ea87c501022792142c009050906d66a68ec918c5032e3318649001219dc142803d0cfe243442381b501fe500c065859b0b423e1c3e18f890b5214ac29c851f1f063cac7c2808b1dbd06d600482850c92198c33f890b12ba39a44868847007a0cb40da8b5901ba1e5417c8cda865b11945154285975610b41f5832c83f707ec0048663050a0f9472c8e0b1cd21e841e581d312c636fc4028e972226381a1f2c2850012488c1b2c64906c90dae1ca82ab07fe45521b2cce7007a382a142c1fb1c7a002478686491cb2121414283458f4238d2142c6492a0a33ea139c2870a5a0d941f941fd8f2248b46a3808501924cea0fdc1fd03f638f433086490cfe242c4ae8e692446377a0fec0091c1638f40fdc0090cc619240fd803d19ce192401e867f121625747348cdf0c9219fc4868847007a30e426f8ed5073a4edc66941fb9c1607ec67d86492a0a37ca0fdc66319f6192433f890d108e242c4ae90f5298239bc0e4879b1e4e0d120fcc12318ae07620fad49723a651720f9c8d7002106d601e8e69185900f624587e4801300f460f81fb001207e401e81b508fe181c0fa845903e507d62938d7883e7198c293806d22ea05e4213836a836b09cc004c009007a07cc0fc84bb036a12dc33181f508b232ec303828506de35ca0fac663007a07cc0fc8009096e12ec0da847f0c0e114c323856702f106d623f81b50c0e0ab43d6956b03fa01b40fa41fd885234720fac66302f106d63d68493045a11b408083b7234a4c5c0fe921b00d607d405786e5036a00bc1f782f707c912ee9f881f288a737941e08cec86d72e541c28d5e855b116422b8d5684e7149c00481f3045a197423a949728ba44bc73c94db05ee181c15d81c283e707e43f181f903e600f41398b4d0a4e314400482ad04be30ca156c665038a22dc470855c84e707e43f1803d03e607e400482ad04be192c2938b5d197611fc72841f383e607ee3f181f983f600f470041f3807a00242ab81231c9a114c25d8c79084e125ca4881c903e607e4139836b2ac622dc47086630abb0dbc3038c9484e731e4178839100de0dc45fa82a1223609cc63644bb88a6155c00481231c9a00f4331860709760dbc70c42ad88b6192c332847d0cfe05e4156831c8aaf00f464d8453001200f42ab8cf30c96198c01e82851cbd155e679845b0c96397c8f4839786fa0e5a229c009007a07ec641855d19c2125c0918e4d292207cc0fc84530aad1576641864b024e155c2b595051bad155e30384a288a7))) (q (ReplayFast.packedGroup 6 0x56412c41ef8012017413284531c3a1fa42d78deb1936074c24287a103de1e4c6e44323a9621e6439b83ef064640fa132c05d0012114c70e82f919e637ac70c848b0869071e6798c9b0c9600f2065ce6903a6032a0bac529190501a62148457093d017603487e300b9059e22c847b1555058621495a480bb01a43f0800902ea01740b0865d08ea3a1413c89570c3e1dd43248dbf1c0e064c2d685c724ea23ac479859b112e213c5ce92230a26071a0b0c16100ba19240048c891c1635bc3308ec9108a212442388ef121a19f42cb8df90cc219241d986131c0d0586239805d00d200246448e0b0cc2089c3f086490c3e381c2d6819107ca243433e832d0f2a156c2a7826482a7211447a8eda80bb05d403487e1182200240348175064e0be424886491c7a0584330805d169e328462c859b22ae19f44858911110623d44158c472b8e0e4c1be8c6702a60d741748489020a09640e491131e021f5c3d0921306ad0176330864902ce166c33e93b900b9059e330864916f62ea42c3832d02cd05863f08649194a2eac0b08e22864f01a40ba87e11c860fac33084910c920be420483f10f222c2cab2832707e6061c5b6859b0cfa2434423935f188d0fc633083f1188e166c32481612b7e0ffa1f8c6610c922d3c5c88ba926a256fc196c84507e22122137c46727a5071e21c8ed51b6905d6004806902ea0cb40e387e11d0a1dd423a865d0c9209bc2978a3f0c3e1192137c06900120cb43f08e850eea11d4331864904de568c17c84a7045228fc42988ed096616b4a0488768967215444c8853108e373428993ab096509be3f08e850eea11d413795a305f2129e6698cf71df623ac44b93ab0a26337a196c7e104f20d2c139d3c51a85071e0ba865d001201a432481c704e6166c3f08e850eea1974196852f147e0f6c232c95710a6381c6df88ed1df50cb63f08e850eea197474e8b5f2b460f6c2458b911752064c56842738fc23a143ba826f0a5e568c1ed8cd3065a33da0e3ce9d069505d600480690cc6071c0ba84650c9209cc2978c3909be0be4422884907e233da139c7e10c9208a40e88a3f10a62154423880504e60be48bf8581191109ce476864904e632842d68edb10ee1e841bc8439030e064cacb8c7484e7211c76483e51af905d633187e10c9209e467d8d7f08d2187c7118ca51d9205844228bab21ea45e46f981751a85071e00480690cc61f84324847304e6071c2978c390c3e307467b8cdf0b5a0f940e987a111ee17aa0e3c0090c9201a40e3827308e61f842538c890c3e28fc70383e510a5129e004864900d209cc2ca866303a211cc3f0848b0c3e30742538ca1087212ae3d093d4894f28fc42c896510aa2014429848b03a219241f294ff1be237343d08c2112ae17b43a884e5239109ce33187e104f20fac67d8ca505f230741ce8e231be62ab4a9188531ba2211c3c882731a85071e3318649038e1196232852f05f2192461c8cf707ca4a0a232c64904df074480a41c78cc61f8413c8c1d0cfa242c87a8df3155a33ea07cc59b0a4903260e981d119a9021e0e987a1222501de0dc81c70232021c1378077088603c407c80c90b6910d63d08f9687e323bc1d9c2272b750d1e1a38b0a827720ec09d43658f423b6a16ece850eea51dc93a42bb8ea20772142c6610cfd07f614f8a8e80a7014c57841fb83a607445ac41b589ca17a20bac39f242902061b88081250e1dba0a8c391069902be17b82ba813b19742368436812b243442383b281170edc24a822f0ede0bcc235923703f901a604584990c92002404a81390b36001c1f487a1015e3964004808b02a202540578069093204e4003846d0c92166c1a9809d0cba10dc66040698c92166c24c8139000e0fa43d08e5908da08b424c8139000e19242cd809d076e1974208879129c24c441b283ef092a01a2057c08b012a05c44868847251e002424c8139000e19242cd83e90f421e6c1a9809d02a202bc6268c2b18760edc24a853b257a10642ea8c49054207c40b889171172242c441847f09d20e0c21a886906a902be0458499012a04e40b8890d108e4a3c00480070c92166c1f487a10872022c1428150812b0544045864902ea06d42c487a1015e07ec72c86491cbe245c45c85890f3602542b48b890a762db204ac6491cbe242c47a847f11421d442c4879b007a2d4c73885d516f207240f88f0109ca0edc5b08675012907ee3248e5f121a211c2c487a103f62dcc7648b4683f7192472f89171172243442385890f3607ec2b48ec905ba14ec59f41fb8c92397c48b88b90b121e6c23f84991682116c2528b610a762a3a057c08b036a05d40a881fb015e19242c487a11cb102be0a8808b02ea06d40fd846d045a192472f8917117216243cd803d076e0fc42b4865d08ca124c29d921b015e5322232ccc9086f1e4411094e087e305d40da8649007a488c66041fb8c92397c48688470b121e840fd84b286c3113c22283f083f7192472f89171172243442385890f3607ec2b48ec918ce14ec62341fb8c92397c4868847076631620dac175011600240da81fb1afe11641b0826c836b05440458009036a10dc0fdc8b711c207ea21bc151011600241db84371b5619242c4879b0cba14ec39d41b5836a22c44238ca51d9235fa0dac1b5086f15a46bf41b58c92162472f879b121a211c0da853b1886) (q (ReplayFast.packedGroup 6 0x22bc4ae8e6f0dea43d49c685150396073445888071c4e08a458e8dad1d420444303860b0762389470a87a303262534420808f071507e61db879106165322034c429222e01a2095c4750cba50e409541ef86fe36020b5c09f014e05aa0f6c3ab087a11bc18d87ce82cb0ba41bf8895112221f4458831902ca15620f1c1190162068c1114025804a387a0d8c39529ad067e1c882f103f1067605881ec804b38340128d44822f1e44912809f9c7e094c22581e303ce0314037811c80bf11fc7394025806a045c02f9421033e4fc404f87e1004a329c6fa82c51ba5027e0cf82da80bf067402f87e1013e33f46c08ca7140e38ec0ec84c11d92389c31781c91bea21143d08957112e22ec6e9405f833a33f450381d90982048c71381e303ce37d40d88e69001e03544b0805f194d06761ca847f0cd6027c6c08ca71d92211487a94c104ae072408294d70c1a44d46fa409fa25e5174a34835f013e06f208bc035016211fc0ce81ef0fc233f408b81ed873605aa08bcdad1b021164174837f03da329c08b80d083db51a41328dd303da37d42118ea283df02c40f7839b19fa05ae129812503c6079c037816a831319440c441ef99fa36040f782d7194d0996897945d28d20d7c05281bc833b00d4058826527e20e6c14582b10fc2329c6d682ab033a37d2158c26527e2329c6d682ab05b509961148027225e5174a34835f037a02940f6cdad1b02374c07d8df4814b02c40f682b12b121072012c791014a0994ac1802503450b7e32880e329e62124449880908460eb41ee82ff1cf906761628dd30f22067477a8ed30e961c941dd806a858b0f6c712929b05890b6e6fa9321058b183471342ab88b602c41cd828b08e645942088dd305562114424816311261f841ed81291c4a18c4319819904fe01ac19082f50f9e1cf419987750ea209d41f183e1093a10f41fa42ab9e9a18547124287889e0b12013c47f05561f846c08ca71b5a0ba41bf8027022f045c39f8286855736040f78ca685171c9c14582e4833b0e6c058819c83f3076426084970246078c0f381f900de06c20cfc39105560d9c16d819e833b067477a42db8242046c809802e84cb0e441788264855f061cac7429185b642b2143cb751ba506c6058839502d5027e04f946e8347068c0d8802e84cb029427b423f87360a1c29e421f85e604720f7cdad21a2383203dd3af2a024f8c36e87eb0caa11a473c874f019e1acc399807a83d70a440174011876a00420bac5631825021624982ab010a0db20b1c47f108a211c06c924082ab038c8c08ec8826304144b441178ca2038c11f8e7c81f70dfc21183ad043d017e4238174806b30a401a805f061203ec60f8bc117ee4f8c39f87eb27ce2cec08b8853188a436c5e7411781ba195442388db153a30048bf8207184616542d185650996305a07dc7eb27c6017c20993ae80bf54049f186dd0e7e1fac32a874f0d661ccc39a8c1f17d203ec5fb82e900be2f0423080d107024f9c59d40fb8fd60c3203dd5c300bf03ec9e793af045a19b4a2086430ba2536c90594470b7900d601a8be91826307c23f9429180207ac5e0833b2a221944422884b108e20ac458805f17ee0ba41bf823f02cd017e4ae90f50ca250a460087e708fe19540f78b3b070a399c11f842305ce0bac1768c0d17b60aac0988bcf00f6309c3338bcf09260e1419e847f1396185c09a8c1706f616643a8816302aa1f7c02f879b0f3a1e7c08b836d104202a435f83a882630aac24994c1271a072408294631cd60dec221813083df50a4600847f278e2f3ca60938d039204140f7837d17b60994142d4d718190996a148c0108460eb4202860f184507be3288e7d047e108c1738c0d17b60e5469a41eba85230043f38be9183e195411694752a0650c461187750f061cfc68f814303d6510459d41eb8c9a11fc22c80df070a19b430b8643182e16ac2cc84cb0aca237447188ef117222042e5849f07a60c5a0bac651294500d65ed803508e6195460f8c1317ee11eca1487e703c250043c78c010fa604a43ba8c2308ae1cfc3a5864d02ea2f0411693fb05062cec5e78383188a214c87a88db115e127c211866d0c2e303460b808505661664265841d0ac218242a0895482eb3d3442488ef0c1226842d68c26806b2f6c0ba8655071a000c60994290fce50043c78c0102521dd461182af0e4a07ac5e0838d05e210ec32a87e7025211cc3e98617006a0cbc89741eb871a0f7c60680e7033e14cc04c41758fce2f6c23986550fa61d2c3e886dd0eea0e449e393fb18262f045e7866b2852187c6008c231e9a0f7c4228c0d21ea021424983e682b34dc419c40358eb61c94157803505bd039e178849301cd032e1cf95c680bb074c0e88cd88083146c5c2403d80ba01040e3803d00ba002470e8deb0cc612143d080cb0c4238d201ec05d0082071c0ba865d08ea056401e81eb011610da0f5c04100ba071c0ba8159007a07ac23f86631b92132422b8429116e05e4470806d0d0601dc3098e0e83d70174700403d80ba38040f58e7119e601b401e41eb80ba33cc4038dc8838f1f8c700417582b2010402e81c7045e12540ba846f076e3c2c0458323094650dc201959d0b1105d602e81eb050a243448b8847117205d42648dc882b301740048e1c8083099424881ef28ba44bca4b82f9127a568cae3804123a6) (ReplayFast.packedGroup 6 0x27408b93f1011600f45e0408b8c96022c3c8803d001230346138e6912c22f6c423842c813b02743f180eb08de02c4a34860d01e225844b1887b100a1854306879108de02c4a348e3f04a6112422594df0392079cac782750346047406a816718a631341b28c5482cf11641bf94a081e310e47348ca481d711bc0588e3f25321124157847b161a43941bf88451aca4cfc6bf409d8fc603ac3c8803d00122f0404e8999225e1cfc06a8be928ca309c21c933f10f103ae11a847b093200f4a8881750312307a06bd10d289603c407580d682c3166c60f41599afa0484650411b8f4239a447d8eda81eb03d408d83eb02b205845be8205011653ec5c2847916fe1f8c018813e82c303d408d81591722081404594fb0fc611ec1f583451731056608d83eb01ea05646c382050116146c1b1847f1b221e843f18d8482b305640b0818118e905863f181b71b91056623d83eb040a022c0ac8c9b09da10e43f18649027d056622d87e3036e13a4a5c8dea8237046c5c4811b01ea2e44a348b4f0f2211bc23d849903fa2dec174845b044e1f8c54d8b0d115e061c77c88a2827f1e846c2411b81ea046c09f8d868243192c090413fa8d2319c3258d51024311fc3f18e50823703d408d87e30932048409f80071ab631d42b4945d116e06bc47090af1b9904fe090830718e9048632590e71ab5046e3f1811b28d20ff462c84ed06a5046e32581b721ce35e2081ce69172d03d624c803d18022cec5fb81a702d211ec24c8c1f0012101c32480070cc245dc22c83e917d21e840458c0c81a3192c4a340ab83ce4ada051c66b090e0ba422e8ec9108a43d44ae88a329824e341d583b1075e072420d879b0fbe1d543a9834901a102860f28236811f04141e640618156028c017402782f646ba012c4491c7d004e6a28013004a082c013839b0f22560c769852d077203d407981bf22fe52c43cc839b066a3b4c03783bb01420c8415a940c80270854012802700c20bc41c8808f1b7a37fc0b08c870ca2040c2b58ddd084a0eb408d868d092e1d441b88def0026382208dcc8719ca13c469e4103990e04140918ce509e24e32047cdd3004a0584013806102360e44178820b011e08bc091849700860dc4009831303b1023e6fa8427011e115c6fa847f0782040a08dc02707220bc4239856b0236048409f80e700de00bc19882891a8901860308e0c82874e2c0ac40619ba6009c0b0845700c244dc012820b08e6050c0b387e107b63c4c70f8dad1bea33f47128ca703822efc32883ad024a4e9411383df054621143ba88a30f9e0d041a1833f1f663ec49048afc82cf44dc0b38024828705840128429004e023c0bb410399e2047c61b406180c206140308025004e11fc0b08dd319fa059c22b84290fc20f6c7128495194e040c0e494ba80c338342458025004e01846e981670852023e3f083db0285018601380f5048e061c012848b07f2082c70f8dd31b5a01843f083db1d0a38943ba864d15a2152471340618852115c58e848b0cd608a435388070a2a385c45788b11c4e07340e5875521ea2574030938d1cde13bc088834f1c2a200c1d888410f46023c0f94185a44633920bbc48b02cf387c6e9811f194d050e10581c102863f646e58c72823f19444bd4025804e507401240d7818a18c4317917104b6112408f82cd01ae06120b0d3f1004d029e05380c4810f199c043411983b612aa058c3b7291a07a40dc81190346088c0588d7682ab0ef40d285b481a30ba422e80d102aa4e343a1827702260444121413b8a26074c09d414383822efc7ec4103824a0962013c027042a3832071c469085e1e441a34085851e2582035c08500d5032e24683b708d2032c25d4027804e387a034c177032e0012013c499004a360422c8069194e3b2407188451096211c44b887d1162009c23f81031bea109c6958e7d02ce1f841be8dad0246125c0a18dd30f22255c5ba862f2abe07b4130874f03921e048cd4143844e11640c782de820736040348ca709320094013847f045e3b24422895d041612540818dd308de1e441db8f0b2b2e088414a8d4706462dd4713917d0fc2199c9df933a820712640128ec9108e22c442487fb0ca210a4151816706fa35146d6812329ae07240b040279b02329c764884521ea126467e847d1c92389c0138d3d298237d40e487ad28c63512034cd8108b21264012820b0cba11d40348cfd28ba44bca4b818701aa040c6fa842702861f8474289570c3e1dd46e991d3016e07640b28dac8287040c6fa806919fa126401283051c4e1e841e581d30cce39a46e989631d2e20148898e24820701a49118cfc80d311d432e8d8108b2126401280691bea0f0469e87e110a63a144ab861f11221dd46e9824f1c4901a624c802508fa11d432e822d1b0211640fc87e128623a148f089570c3e347c3ba8dd31c4a040c0c98737028636b4249921b075601a41be919d06e5050e32e89571ba6126401284750c3e38940c98e850eea11f43268ad11c4e10a4a1887831a3e050c39f866b045208b46c081ef02ce22c4476942b0ce2190c2d5827110ed07e623a865d1b0209943c894e1076e07e439f83ef1b5a09d40f782e90ad222d418a426587f219ac23e8d8108b2374c21488070d4e385c28a8e27115e1d440e487ad21ea4e340828265224e3512132c66b08b210a470b847d0d4e))))) (q (q (q (ReplayFast.packedGroup 6 0x19fc4868847090e0c740ed9325172a3b2407542238b5e0f140028095264a2dea0b3c569116a059a075c487063a4c940ed8b4680231e740084005878a01ac30a800481c3508c1114005878a01aca34800480371164332867f23d20e5c22c86650cfe134c21c400584be00146608665000a0f14035801b18a60dbc485895d031a3134734860d18a9006e332864b0cfe242c4868917108e22e43c8801b08b64394a54818706fa038200dc3c500d60634332864b0cfe242c002801b1aca43d45f38d6b294a43c43f480ff17560f447cf401b878a1834035400584be001461c800501d6097c6798ec9108e243400d40eb800a097c9428ce6800b00140758ca1078a01ac0c684590cca10e4269836e81d703ac002418d88de062cacb403b8c96052c23e803b04d20c42075c7910c961164332867f23d2242c486837d108e538c0c380e1ab1e0d842248cb2800b0014650800508de191c3c88c8921e22c2c126848f0fd2122c5a7862f0c6644e427688ad125a0b0c22783b70ea24732002c665000a381c8788ba901d63862002c4610c961994a41867f121a211ca7994e301c20634332867f121643d44868229067a122c135800483b3198c23f81d88023199433f890d121608a418e875f04d6228c0338010800b5304002938c84670e841774221870a30ea0e5c5a1230a32ea0d4c1db0a29062e1db9385034602be11980ae82af191c85785ad24ed01ae01c806b007a055c164816882af01ac1e2803902020e441a6803d035207e41328bce8203040401e806b078a00e40c58168820301ac1e2803902ae4444080863f0c6a09fc27c4157807a05840d483c5007201ac16483eb0cc2072c74b840d0d02242c87a8221046e055c5e341cb82c219841308bcf0d02090c485406b878a00e43bd80b1078a00e40d48009007a09c403581cb1cb24c845e7406b8f222664116846f09260edc1f7921b0dc201aa138c03d078a00e40d4877b03f219845e78c1f023a304c5f48bc1108a11f487a92650d0a095c5f38bdb06fa0724082828480d704041db879108de01ac53e4265a64230320f3d32118f5045e00481e7022e2ef20d7c1af1f35098632586491775093e146890c83f300f40048c2683e7083c29a41bf88c2192c11d4161880e058459b41b788c644e20d4c3c504be00e209bc7e903e500e60bb8025036e00f401c87e1179e0be458595a30f22118c21780c308921234a6f8d47080654b4729937114b607e480082c71e7e3fd405d8ffa81971a9435187b0807300940b78177036e00f401c95a30fd216bc09b8c1d019504de1278bce807317842318791085e568c3f48b0b05f2112424694df0186100cac78d4714b6401c0d481bf164e04dc01c424f890e07e418e41b7807a05a40db422197922f9c60141b7804a05dc0db803d179e4c84606841117b506de0bb866102de00940db81cd090e00f40ba82211781090e87a823797ce3032110c16901a2304a0e6c03d179d06e629781b903aa339c23d81d8836f05dc0b781b7039a39c401e8c2302ea19742438ef1215e245c45c8c1315362fa20e6c16f036e121c32e8ef102ee00f40e68e970441073632381cc84434c8460341b78cba3bc40bb8e97004a05bc0dc803d0cc206da0fcc1db1819073618e81db1cb106de5e48bc3179611ec1a84177839a06dc0b78025039a05dc67d81f91afe1ca40718baa83f305dc70e41f381860e7407141ef993619949138853108e0dd20f6c66316be3304a418c3883cf00f460d41e3890e10c20ecd17501a20bea0eac64b0c8e30d20e6c1cd02ee09e20e6c16f004a05dc0038e0b19f6387432481cb0f2251a4652845b21a235fc0b1823d1a8603542c241cb807a309a0dccce706fe33020dbd41d07d505be6c38095830a009404a936702dd01062ce867c806300c4020416f82de038e4fd80e282df33240b78b0b049a347c317863323c62e2433b81b7020a126c2c741b78c963544290938c82df568c63340698c9611f4332890b121a43d4423868504ae01a48724095830a18540c28025036e0254664406980d2528a04ac16f0129035e2cb835a812b366c04a860d1b55025606b8c671b4e11f48578095063a076c6c841b7a8d206120b7c7e31b3500ee33290f5294a1a1412b94eb2012075401d40d78c96191c630403b80760012030c06102dd009606b80251696366a0d7d13d2909069e2cd8dc881af035c0128b4b1b7d06961c08d5a833b2434857411d8676307a06bc11d01ae094c71f8449043a563a0c4ce691bbd035e5a5811d004a062433180d70fc245fc5ba8b9d1c0e1cfc0e380dd82be03741ad80e58c3637e206bc0d70a4e001c0728189173a12243258ddf0f42057c6c240d7831207f40ce87e108422dd406b8b9c833b06245ce8663290635ba0c4cb4b28d232220b6c03d18250476012803d2b26304a07ace69180503ae2cd948081af0ba439f84ce804b00946c380f501ae00943f180eb05ae31d2075cdc921a2356c0ce8d24814f38fc225825302da047405340d7804a022e01e8c00804b022c07a8177030a035c0758615004a318c62d8c610f421f8c7348963100a0a6c76d40259b561f8c0c4884721ca061c012958e8313243472a4185807a2fda0bbc60d0011045e7648be481d712541db948d03d24c540dc81e2813b0dfc62c408b81ea126404e808b022e02c601e81688117) (ReplayFast.packedGroup 6 0x11fc0d68b5922ea22842c4837d16aa02ac5a8406d80da03aea17802c80cf11f411490af0b5a242c447843125c622842c4831d0a86151403386f5022901b6075802d0cc60014095945d225e06f40368e1d1c4603ec152861b1c2503ee22c84d31cb202946a1406d88fa116411a806d0c924c8472c80a50862006c68c406d80da03c607890af1c3103c648b88b90ad2006c6d140eb810a33ec04282cf0cc619fc23f84591216245c4ae88b90f6e55e47348569094a1d443cd8cdf19920df40ac40e18e621d5c2a3893a81b3122c0ef409788fa001404b890b122e134c45c8b73094a0df406c8b1f16dd027623e84a506fa0a7c68780b71ac9026623f8178805b027404c802d020a021407d812719ce19946cd848704ae214c42380f0815b192426b409d991202660908103013a192c332802d020a11f412b90f5115e214c42390e5030e038422d84a5029600140fe8b6d172202b47a6835901322ea40758b98824302146608103013a192c042847f1ca22d7a081c09d005a0414081864b25c5040e0428cc1010a00b404e8127020622c44238ec919e503ae0f2815481571e6c15d409d805a0414002809d0156199423e825721ea2164457896501d62d04625845706b21294626837d189e02dc11040eb88fa11640e28b3f0ad22a6ca5a8b4516860df421180b7168d02760558665005a041423e825721ea22bc0028c7508ae1294093809c816f513c3a8821a805b021401680b701d603ee6b78ce70cca2e740af948081d7322405bc0fb016e0214090814b198102de0b180fb005a2dec0028b9101d605941be81fd16da02dc5cc416588b6192c8f44163810a00b45af40fb810a03ec61c8c5908b20e145918c9a81f700b45a740f19ade3b24700402d8c2a00b201dc64b0c9230ca006c45b08fa19947a68199108a211c0b18b0d21ea00ec486868504ae42bc1c48067001a221a075c22901f6116c1ac803b115d038e21181a8816f252c2278d34801b207c419800c8157021461c402d805a50dc042800519ce199433f890d108e02ac05b8d691e9a355205bcec9037e37ec0cc8db681573224016c02d286e199405580e30cfe24344238f4d122e22e411480eb1afa211c05b40aba86e19fc4868847000a03c40558d5a820715a4664402d810a00b408140eb8b2a00b4332847d02ca192c068867f06fa243442380ea82cb50dc071c47d0cca115c8f4831d02f2072421180e2805b02140ea8c390cc611fc2c488a103b200b40dc879b0ea20df42118cc919be05660ee8cb48207001466940f1800a31d2075c97707ed038e04e8c47036210e205bc1bf29e6117423f83a3060209b2042c615010902ae7648dc880bf115c02f4065892e08bca2e865d017211d473c82f700ca1152042c085007f51740d09497043a02f2007c49108ce00fca4b800f059a02aa047c2e906fe115c21181650ab202dc458877510f64a9c4cc408581c603c40428e81011e198c0ac94831ad1023e078825f004a117c0428e81044e038c0758b8716f22e6c244856905d203ec4588803172e0eac24a8a6a810b03c4071808504be023c5a5802508be192c6ca8d690cc61224174948504ce21141d583ad12ba37643ed81e9092a4eca047c25f004a03c411380e301d62e1c5d5810316f10216078864b01c603ac24c845b000e19840b3808508fe04846a5838322e902160b3802501e2116c11380e301d62e1c23f8b790ad20dfc1748085115e228c0f48495291a220c047416781e2038c0028167024235640d691f51ac1059e07180eb000a2e3c0d691f5172d03c665080e381e2198c0718f4d108e24341b740f1a7f203c40b38e811911059e078825f01d62d2c3238c77000e12f41a240f18cea441c331825f004a11fc075864708ae12648ba8179189e108c5a340eba446059c12f80f11c7a4a64113802501d637b46bd8da501f6380a075c22701d606b46b08d8d21a237920d6ce6921d60d620b3c25f004a03c49118c7b02ce4a6464e41679cd2259c45c8359035903c6323825f004a03c47a68847121a059c3238e5e81e338f412f9299244603c465240eb84be488c6ca8dd901d64ca20d6ce3d1909017e211805e82cf38f40028167035a097c71f9299244611dc6fe8d6b1b2e16346ed41ad804a281c6dd4167844e19842d680e30332488c12981c90236375c6ae93c9108a2124423888f11de24341bc867a81e3038c12981c901e222bc08d8c4d08ba10e4644816718cd03c62f0895d01e1059e1bf84230941040e9fc8085972e021408140eb9ad20a3c6ec409d813a319a071c25f0049008e0ed811a800b038c323864b0c8a03ac1e28005004a0254035824d03ce30e40d682470046185406a827502ce338a0f3c6151979038e1e280e303ce03ac00281770cc2009404a867f122e22e42b48ce681c7038c07583c500d60014012946903d9079e1e2800501d600946604011890e0c740eb875f02220044a4c40eb878a01aca3483c500d603ac325864703ce16eca1b41e7878a00140bb806b0c2a079a075c22301d60f140028177012a198433f890b121a245c4ae8847117215a464494e3030e565c0c4422398b20f1400281770cc219fc4868847012a121c18e81db01d63594acb818721ca35ba075c0e3044616bc585879108de0f140028095090e05dc18e81c901d60edc3ff958507de0b1c45640eb8cc2)) (q (ReplayFast.packedGroup 6 0xa40724067844e2ba43f0805507b6187c6b784410146380202ac64b044e198470385ad1e9a06644228849108e223c477890d0b8a19f42a681c6808b003c64482271b361f84240804519ce2f9c0ed885310aa20143d08edb1c0e45fc1ed8dbf237235ba022c00f19121f8401287a11c7e094c22081c90c3e381c0a98f4c8073184c0e040298c960aa2007c7e1005200f400793c517b5003e3f0943100524fc432e913b01aa11d439f8039001e51a49d593c5018650ec1be8477196a08a46928d191a1e0214696402981621f847428775285e51740c3861b0fc600a201cc7e30fc23a143ba8475007a09bc0b4824928ba061c30d802980aa49d4703401b805200f400681f904ca114c006803d1826003401e8c1f00720034035803d18020034004803d184e115c32480290916199401e800d2642011411a93f100ce138c00d40678c9200a4332803d001a242c3408e590b2e2f6c05a8c1680374c8400d8414808b049c0378029264200f40068045181900e6006803d1826307c006806b0052192401c808b00c3115c0f14039801a0612014c00d007a2f3c71e800d007a2f3c12f800d007a00a4030807700710186006803d179e0034035803d00c23004006803d18260034004803d184e019c091806f8cc2003401e811d035a2114606895d06d62f6a033c391092e048c117800d0012019c5294061807a00340148c13001a00f4030806f02ea2fda030c00d007a304c030837d00df003401e8bc10cc611fc0684061807a00340fc8c13001a00f45e080f108e6198405d8125007a00340d6806f183e165405d81250b2e30340308c1680df11fc22b8227001200f43408a5f1216243448b8847117208f411d826d01aa0f245ed88ab02860b9c0408331092a0a240744061892a09640fb81f100de0182047c1ad176902065f98bef035a2fb201cc00d00720024a2e840f024a48d41294077801a4a8c0b68077001200f4897945d01aa061c0408bf317ca023c6044081801a4a8c0b68077007a2fdc0ba805f1819019e178856b010100a601c802517890036008941d0c36003402a860d0051015670085971bf100a630a800d00521994090864b0d02242c4ae80550312382a02ac029024219943258681121643d4a60848b1b0a0044239800d00aa0a1c4ad81151c0e38046fc8e0b099617948364063891643d44ae805504ae513c4ad8130801b00a400686150c360044022812108b6192c031812108b6192c09c860d00ce37ac9908e1c80cf19940338e131be6027405540638cca37c470c8e11013a018a006c029024203ac10581390c2a116c32581e302de00346d340298052339c014809f0c3603ca04fc121014e0df43ac40298022029c1be81210052488c129809f253207242ca81510c2a382c6ef811b1c0d054622f864b14bd029e053801102d6339a053c01102d6185430d81210c9603cca5f8121121a211c00890e5030e192ca5180d519ee3d3465a823f014d03ce679859719d5029e0148cd2813f027c07980a68047198c32580228287122452141218022507400893f11912050c61c812107fa004422b815103c6319a0a8c66508ae19fc485809d1ada10e20a1c12124464a6421c81ad194904860908c751936050c06c8649264210e42dd95971942061c2d690af0c36243464988ed2a2d050e008815108724c843068ca4824300440148c388083191c0204115a6ee050a081c49328bd03ee0b0803481e300f413040e78462039a021c22f008503b63d2825481d70bf40084039878a00e2035c3c500d503661e28176812b0f1404a40bb81da087a01ec20b007902961bf822a813b1f8c2694029833e0092008c02905f2004204bd0f50452122c9c682331145004604b8011005227ec687406d88be01b204bc0290fd219dc30d83c2810b11741748e7e8023186c008406d8c8e06640364011802200a43f4842a80db1994127867e804732cc72b40118c1a02140148011004601b44fd8d4280db00a423489fb145639640ed811b1a81008e4fd8cb4802300a423480850416001476c87e913f628aca1984770532198c75f906b2072186c036801107a60f547f490a525224aac92a87c1057e41dc7af90950176412a008c16f00460ba43258461063a19fc485890d1146211c1fd823b1b6236bc0cb801080db0754669867f078e24347508caa804731bc638802318d100b62d484168053025c016945d225e061ca1780d500da381c30d80291bf1025e700806d81e2036405280eb0cca01b404e891711720d6404b409d8c921a042cd8b7a812f245c45c890b12ba036422b80a501d601b404e809681e301b46bc40d9814a0364306800681b303ac332800500da355c32480a516e2166c340890b21ea1a1426b816f03b603646a940a58c1a186c016806d014a44bc06a945d030e50bc6be80291ae10296016912f28ba06f4002812b01d6199403682ad1aae35d40718d5f014a341a075c02d010a01b465d8085285e51748978cbd030e0354014861b197102ae2cb86828133198c04c40298c92165c26580ab121a19ec3138625005102ae46d88ed0c5101b6306806d010a00b43318139000e02ac0e288af21ea2f9c22c8385164642ec72c80d91b4502ae23f86b9116e23840b88cf280db03ac03680070cc611640558ba5005a03c40338ba881e32e9411a80f081572e94042800516ae) (q (ReplayFast.packedGroup 6 0x5ca020c029008102560078c33185a166c09f40478cca003c13140418176011c0378cfb001e02540228cc9091233cc3248d850f42337c0b889171172242c87a81cd0b7602b46698201008102ee023806f19ee0734664848919f633cc324800f012a01146c287a119be05c448b88b9121a211c48590f50cc602b402084d926be0b8c66940ad801e00446648205282a334c28b809788ae13a204acb5f008f011c04a80d9012e01ac00780ad145a43d448590af2642003c002846b1bd64fac70c4097808e003c06c932117320edc0358991012a121c002846b174e19247368ba9215e16b448694992afa1d7c18e88ed0f3a1e7c3a981130222075c21985c30b8a1dd4104406189161994114800f0c8e16b471a875f114249243cf810701c1011e03080bb1b4605bc037800f0402011c1a58c62808f003c0b8890b21ea5304018848b0c920b0c4968d850dea00f43ce85e317ee08a400786490cca05c448592490a8643d4a6081d7020e042c0b780eb008e025c05e4047820e042c0078171121a192424586650452115c8ba809904d604f40a092d7126a0e2c1d487f909a209ec40183c9008d025e17c800f002203ac11486490cca05c448592490a8643d4a6081d7121a23b40b78201282a31844f08096817b003c07586150452003c324866502e2242c924854321ea53040eb890d11da05bc5448d95012f10cc2e2815703360f3c1ec8096817701bc51690f51216003c056803d1c3a307c036d0af0c2a3862030cb8900de2eac0078061173a1fa417c9321001e2e445cc8ba9091a01b4a1d804080c32e9c007864900c22e4205ac03d167502c621c8b991f52377a057c00f0872337c5cc814b1bbd02ae23580af03160edc970938503d5029e1c28cc08147003c04fc18100210276423819c8127319c9478da2810b317422f8b80810331dc54e8dd680ef2cec1c28be880df003c00485270021019e007801117c2520c5db405589522e6a020c00f19362d3c63380ad187100a600d800f8fc20104014800f293e0152007c7e3008201dc014852f004a125c3f08dbf1de21e445ba80b10c5e18cc0078f1300860bc40979225077609040498377018a0cac069400f8052019c020808100de02c403b852f004a003c2108085140e001a040c029001e2e7203bc7e30052003c03b80411b7e04043f0917f1c0e38045ba873f0cca527c06e806680ef00a403b406f82be00a63f0806f005202043c981cc810301bc9b3802901022d2c03795a30396003c07f80450cee186c2d48f86810300a4037800f0fc21e4c5af402980de003c3f08101005206dc164818d0c1a25ac1dd8b0b1a3e1e443d8861b253e1f12014c00f00de00a4020816f26ce093432295a301f207ba014c00f00de568c5a78ba70cca4d9c080861b16f600a45d1406f80de2d2c0208cd280df01043f0806f010202740d3809f0c8e149444f816e813f01043f085af0a4a4f440b7409d80820ffa040c7e10102010423491391a490206040804101150206040806f008205bc0d2800f0c3644bc06a8e0f08150206037804102de28b44298847008231d4a428d5a80df01040078b9080831f8c3f0806f001e0104210852704f2198404083db013a057c26c82dd00cd010603780b100de010429787e1013e019c32e8e8528ba1854a4b912f034208bc33a80bd05aa031c0678954813f020403787e30cc6057c0d740418cca01bc3f08081008211d4a18861f0e7e02743f18e0101be035c072409d80de1f8c7034041810219940378067290a211c486809d00821f8c072409d80de1f8c30a8e06810301bc03bc00f049501be01e8077013a11a403787e10102027c608913917ee191c00780fb0a4a073204fc06f17b5027601e806f001e2f0432580811e9a211c486866301f619f2040c2f900de308a03bc06f007a003c59d406f801e1f8433b846900de1974a18912f01863b5c30d85a923c239e48a38d1f298e033c6c9406fa50a020403782f91696328432384ed18ce149461c406f8102003c113864b05f22d2c04f809d03323d344228849108e23bc486866300de330403b8cf280df3d3442290f50c9628b40188d5100de0faa04ec6631b4e386454e884521ea027204fc09f008a02143068cfa813f521442290f5001e19945168031035d02769138cf68103003c17c809d0cc61f840409431225e1cfc06a861b174e035c5d14081801e11a43f0808122722db2040c00f16962d7c5a782f9013a3d34423890d109223bc422819929f608a43318081174e027c03bc07707d5027e0078b7a8103114c0078b4b16be0be404e8f4d108a117c1148b8901022e6204ec00f1751021633081ae81030ba421f40778b5a560433e406f8cc256da022c59b19e5003e00780090c1a003e022800f0fc209ca022c0b10c1a09e4007c7e1008a4f6c05880450fc2003c02a818d22fe01bc29787e31c0e377c245811880ab1f8c6df400f8fc61f84022805507b6187c222825f0a5e108400780671c023b2442290f517ce377c1498d3280ab003c03387e300a901be12f804480cf1f8c64440458fc201149ef87e1008a4f140078067004a3b6409b83ff08ee334c08c8db480cf2d2c62382f9196a350494d8d2c808b1f8c0b687e3001e19843f08c891b3601146ef928d19ce019c6df8e011de2565c318827f00de02ec27981a30f560af48d6406f9ade) (ReplayFast.packedGroup 6 0x1060208d87091600f46008e4910b225946928395016d01060018dd30cae3a746ad8459091619ac01e8c0106fe51042d387e1078212946da88af0c12185c031403f80061f9c6e9403d800618646e9401b8caa006a01dc07909f500c600180cc805b04e400440138006004a014c0030c32004a004c0090c1a0d2a010c00323a10026a3486190006374c0109285001100860028009004200b40328003004602343f08029014e017c66e4029800600a2016c0030012091467e8003000a0084014c023011a1f8422b866701c637d2010c003000a002405c8021004633f4012c003011a1f8423f81df115e07146c0402380062eb2010c0090cba011a00dc7e70251002630c800928d200460018dd2801f19a485d4009807e002430c800d800636b2004c6190006002467e80030cce115c5d68003011a1f8485d40098c320024005c0030429002630c80059c1a000e012825f0012002c0078003000a01ac01282c9001a004432580310036008402280af0f420fa2010c00f000601ac0068b5e8037000c0358031001e003400280250592024c5ad400b801e000c035800d000a00941648031264200440574009800601ac018800f001a001401282c90016006c6178b3d001211fc01d80948037000c007806b00624c8421c8011800601ac0078005004a002607380aa8007003c00d80030116002401180310cc2003c32580210006069c340890b12ba00447348db48047000c5c84011801e0044012802323ea00b2011c473004a124c4ae82f1001e39bc0148c0a804300f4010800318010086004864b001e198c33f802500220bc4010848f071e008c0078011004a0e3c018800304be242c4ae8e690ffe332a010c0030012192c00786630cfe242c4ae80311cd236d401291f50006003c0168021171e052c6dc402d8006334a010c003004a0cf400780210296260c0344021800636fa004c003001631d2001c00f0036000c17c80210cc6000c005800f0c2a0024325867f1216243448b895d108e22e49a8802d29060804020806706b22f7a020c00f07d639a4602402d96660d6459840098006008430a8041005a10e40298009000d014e00783cb0cc6002c0078bb5035a019a020c00b001e53ec592817d169100b61f5802d0016003c01e808f00c100b6005803d1649008600182f9005a003c01e8021016a080460f4021801600f40788021176d00b630a800280531e6c15c878f09aa45b2010c47f08ae198c0058025001e162404c88a122ea1e6c2148baf0ea20df40ee4003801650dc00786630cfe242c486891712ba211c45c802108fe1624450879b0ea2003c24c80291cd202c4007847f08ae12941be803d004a07745ed81030572124c0078011014211cc178800322960c8419b8053066500860059437001e198c33f890d108e0084014c03d001600c41f581168043002ca1b800f0cc619fc48688471216257401e8e69004200a40168bb516620804602402d88d20094247800f00220e3c059402981020152010c453001650dc00786630cfe243442380bd00a9002e01e8029027201bc1a5806d005a01ac00780fb001600843248bfd035a3012010c47f001e36143d08c0c801700b4014813901f601b4035800b00ee300405d80208017002c0168029027203ec036847f00d60094007807100ee300422b8041094901c6897849301ce03dc65f82b70f1e4ed48798bce80db00b423a802518261fa40384061801e03d40428c0e8017002c012402d805200b4036809700c211fc012800f00220914022809d0c920b3c7258cce813b00940078011048a00c46c287a1040a332a04bc061093200c4012800f0022091409c81ad00da02ba049c00f19c253c4042c86702e10186012800f00220914042804500da0182042c649059e3984670406180621984012800f00220914340890b12ba20fca78402d805201b4018800f264200b43248dea8083003c95f88b6805b00c400793211cb201040078011027208b40128061005a44440d3402d804a124c007801105e2149c33b947f26ea1d44082802d06f5018602080250926003c018801105e20cf430a80850b36018470c4085804a003ca3f937500421d4408286b480db01b401240418062003c9908e590062122c0078661004a004417881390a4e19dc249804102be1a04161892d121604143a88c0b005b0adc15c861b005901b632e800f0022011e0f0806c80830e3c446402980522cec012800f0022010412280310cba07841028b57264201b45c54041801e004432e941503c2010430a800f002200c40128245035a011c0368b58808f00c40078011004a2e940238847035a02c4036c12d0cba0bc4238822d0926039c8a5876f035602a415b813302b901060078011282a2e72018c00f002200341f54025807a00945a58040804b025c04e806d06c604e4331806d0082009400780310d022434423809301090276036800f00362e2204bc06d0082028c5fb406d807a01045a5809d015a027404f8139001e010401280c5012e22dc4708171001e004403683ea818b010401280bd801e32241008e00813b027c04e800f003602d204ec00f001a00441f58041004a2d3c04e861517510276007809c813f010485e8041013e028c056c1390cc601040128c1301f602b405dc649183d027e0148041001e027c05a409d813a3d32056c00f08f6)))) (q (q (ReplayFast.packedGroup 6 0x3c0308011011a1f8400c4021802200140078061001202140128021011d0096008800f00c2002404280450706031a010c02b00330f2c03480928023027400840098026008c046808b004600c4008808d0fc2003c0308485000a0024211806521aa02b2007c0130046002c0028019011e00ac04e801108ae0084049800f001a00941b4806c8043183404e80110056002c0028019011e11f40428013100e001c01186a711661fec00880850852181c03181930432182c02f401980324fe404240198032488c011948f007100669118023092a00ac04e8011217a0014004845708fe021421486a7115e22c4459895d11da1fec12f800d004201a41a586671c2e507c3cd8081083a10640f881f7075602441d28019010e12bc02483a70e4a0a2417040919dd20a42040d223005642f4002847f013a00440118009010a1a9c457895d04be0034034834b0cce507c3ce842908ae385c3aa8753004222cc3fd88b111da220c04b82a100da0acc0438081074a04ac17480a521520d54084810d0329021e85e8005013a004421484950032018c03385ad0326193410b85c703921dd44d184ac8073021c048805f00ca00c4008818f041600f4002842900723f62045c4990155021e0188011011a021c21480aa810f01940188011031e082c0498fd91e9e012c8f38ff903a20b04047405d817a01746f340778406051c66b8fce80df131405f406b8cae0a7473c406980d251740374069810e125c24a860d015e04e404e8607081e182c91e806f217a022c1d3809f027201ac7b0807700d1022e04a8087092e1254045914909ea18340578139013a181c207860b089201bc02690bd02720e9407683210605025605787c30119022e303806f013a18340fa80af011a01bc303865d013a1834339851d0c7a08e2043c09b00dd01de048807680df02bc01e806f016e022a037c0af011a1f84306800300de523c0438135012a001404c811f00c9025601e80ae810f0194057808d00de19cc30687e1000643e423b811f015501bea4780af011a1f843f4809d012a01bc3068003015e097c0438099077d02be00980ae818f004c011402b802600aa04ec0130062008a035c09d00d5009e2ec8026817302e425f877f1ed503164c28012817b01740e78cee8177169c00940b9897e02e428684ff1ee502e67b78507219d02d632a824c80cf019ca1480b71c0202b40018067016a0724a928cf303a2182470e40b5802202dc70080ad000602e467980b51936117ca608853108e4e942e640b5816e38042348067002202b400180b10c1202d46f58e1d0276386205cc067016e436c70040b7816e38740598c9b015a000c03380b919e650a4a3a80110082386205bc60900cd02ce0338609016e11fc70e80ad000602ec01180672852004405e8d7901b60e1405940bd80ce50a400883db280238643ba89ba817702b40018067017633cc304860f1c3a38640208046817702b400180670172326c22d92231bd6109c12981c92976183c70c40b98506019a05bc7e700cd02ce22d82ca815b18640334023804602b45af80b305062d3a059c023015a2d7c05b90db173a116c0598ba90c9e11fc2d68655285218643f38011167604ec1518429173252ec7d181c90eea50043e881fd16da110c73540b7815e2eaa05ac7e70c3d02ce3078022815b02b459d8619004502c623382a6815b02b405980b1173a10a405784eb175502c60578bab015a0be405840b3830e063ca2e8b4e8163008c3f58469175204ec9d58b98815f182401140ad802250a401140ab8fce1fa400240a9974636741c18df8814f19bc051c65505010286a1494750385014e3f69440808f50a40084045839e0942020c429032613aa01ec7e9011900d63fb8f3f04263f3a015c7e1011a008a00dc56d0c850046008801b19a600a486d8dbe8053004402980291b9a004400d8cd30506182463a8dd10c2e16b46e3829709963722014c60f0021006e00887e70022011401a8dbf00364b4c01e8c00803700d46df80291722006c63a8853108e4a3c6e44029806a36fc23e801b18ea00440148c01008e37447248853108e4ec40158dcc806b004402093e71721000e0018034811b000c046409f800633d204ec0031a2d02660019136812f000c58e4095800636ca049c0031c4d023e0018cfc8117000c6ff4087800636f2042c003185102060018d8080ef000c5ec407180063242037c00318e501b60018d4480d7000c5b54069800634e2033c0031c3d01960018ca680c7000c7124061800637d202fc0031c2901560018ba08083000c6e9804100a7186460040418006006c63a8dd305f237340c88041108a43d451f804480834d7c6e4403fa75e03540a7837d0185006e0018dd30c1200fc245803d180237440e88e4910aa201400d847528623a1430f8dcd1f2e021c3cd87d71b6a1e0c0fa9003149e107200dc03f264236d400d943f1b7d006e001803d1802122c724885912ca39bc3cd81d124ba1d449908db521ea22bc42a8805007e01045c8866b1ba607146ad8d2507b6006c6e682b30e4a16b40da87148083000c6e980411b7e1fb400194411ba501060018dd30cae3a746ad803d180211640208db5078234f43f08855008e20146e884750c3e021c6e640418006374c32b804127d9011e00186091ba501060018dd30fc20104022c6091ba1) (q (ReplayFast.packedGroup 6 0x4c04a8029013a0702008c07b0126004c04a9041002200640018a45001500460208099002201ec021849522e2257c2b8806c808701ec04a85fd002601ec02080bb0132010c8208093009a261c0058002809b0104043807b01260254270910501961f12021c04f00e5010600980c500f6010402780590089010603d809509b900460088013065201ec04a935d012600c61178203088e11441f68e8b1cf63a6c4fb8ea4802308bc03d80950126004c0088019898a1372008c447089a114420d87b50f72029a002c07b01260254018827d0082031400c8011000a01ec00493f70116031400c8011000a004c001807b012a027c01487c10092083c10880431fa23cd40238f3a8087070476b80708063031400c8005006201040074031806201063e0809e806301ec04a935d0116031400c8011000a004c04980030062016495584e10f8a010478680ca808307048d784630365006600c93f68073030403c92a912b6013200cc07b002603040088c7d07320e4c8b1809100850046002808b0026024c03d80950032004424880c30962031422180c1006e2914a2882d9007100462628011278a462200cc0130032001403d8095008203140e0804480a33f6c7ee803f1e5d001623480050116024c00984b12756124410140418116024c0099593287a080a002c08b0186026405d8013000601ec04a8c7d0082001406091630732010e03d8093013e026c3c68d1f0e9e00ec0a240058116004c00180c30016010c11695a31dae0012021c0950026000c00580290381010606180bb091e0e4ca1d84b10182118c05540159d6e0052018c03100823f44106821300864042020c031015a3f441078f4700823d0a018c05100623fc40218ff280c30244051402780260254030806b004e03149408045800600b6011808f1ea9009e9ae802714c611b4016402b8c86255401587c48063014402280311fdd01ae0498061012a004c4c384dc80c303148a6802300c10026054806b001200c480b40ad9ece3d940208f68811f3f7c109906280db021404c8643011e26c435284da802b0214041806d0036082c00a40978f8601da036c085013247c42b686430006025c8d3405180da3ce2006c00d00a1011602280411e71023e0478099132502ae0e0800a807b3f847ee803d1fb502a67a28f41008e3d1a012c15b1392005c0124015830615dc8b09108800b005400240a38146001200cc0190009009601280048043008400240a7a7fe0012052c0a7000902860508004813f5404002409daa06001204dd3e3000902663438004812f184400240958c1e0012049c609000902463368004811f194c002408d8fce0012044c6910009021e3478004810b1a2c00240818cae001203fc655000901f620084fc80f7185c0024077840e001203ac7a706d901c603d800480a316b414b402380a2008a037d4cb247d019e800803d1ff501460298066802b4ebc02885a70cda40b407e85d1002901b679d80411e6d0126037806d0092011c7b4406fa18e3d9c00490ca80db3d8c01890c880d7406c024901880c70034837406180c23d5201cc06300d641c401c907a80d7011c020906c80d3418482f803d20c901963b487c480c741e4837803d21090186842800920dd017e02f8f511eae00f47a94055883e015202fc05f20e200fc83d405f808a0024836405592b6107200dc57300350026287800880a7166400440498a1a0022023c50b0011011628480088087141c00440418a0a002201fc503001100f62808008807313fc004403389ce0022018c511001100b61db94f4804f0874013402b8bfe00ca014d4290009009632b919f00962502010c60f0d161a1c9b14019a17a18240588202802301d4037400f8a7e02e4004400d89960026006800f21b6003c0098011004200243f5846905f207049d5860900ed0026010801317f6004c008800900323d3417c8c148033003c00c802521b600846664025801e006442290f5002600845fd8a3f0c123712010c0b5001d00662298de3001e004400488491126004c001825d061d004e30c800480230044006c00d1bf1004600890bd000a119c32b8ceb1746004c00c82fd228e44546ce848f27c100660028d7100320c246ce4019800a4ebc6b880ef002600445d190bd19d64f3c233800d188a043c42b882b283600b46f18c17039e00643f6803e8033043c00c833d0cae08b4044814d00422a347da817b040607fc98784830ade17ca010d1cf00d601fc03e8fff1ffa3fd42be8387200500667dd806b1fed004e0098d71073234ea009c00500220bf403d401180a60012007c013007a0152006c005001a1864001400d8c1e011c007800d1c22182467580411c25003e023860f0fce11fc74282830eea33ac05b8e110c9a064c56886091c25003600690db1bf100363f38e1127ca0024059864d0c32000ca1480290852436c23f82a3223e02a4a0081bb0085002e3fb81f300690026038942918d6183c0048c3121b618646408bb9038210a40a4400980e2183c30c8bb900e21824647942918d63234004804119010026038942903822ee4304845321b601da002c00b00220024042800f00c2008400680190046001401583cb096e024a002c08f0022001422b8009010a003c030802b07810066008800508ae003c0308009010a02343f080190782023a00cc009010a) (ReplayFast.packedGroup 4 0xc04a80bb001615b400d94cb081e00843b8846d1cf24fcc29840098002004c001801100f6003c004800b1d16005e0428099010e024c04a856d003600840bf944500c9003e000807b0126004c04a807900aa003c05d80851a1a03040ad803905a6005c0188ca90035003e03d8001012601e494a841f001e01ec0468019003e011c81287d72045007e80e87d7203d00668108047204d003e0088ffa8003018405d80130006004403d8095001e000402f8069041e00f4686806f0096007c0504001800a024c05d80070026000c00787c10f7600042f29061041e00647ee400f810e02ec0078011000a01ec00980951ff63ff47fc9007007e019c79f87bb0182000416c82d11fee3fd420e849d00f9003e015801100f6003c014805f0f820062015c02b002601ec0088003001e00a402f87c1000a024c05d800700a2084c7ad8f531ea200cc3dd80010ec20f5c3be89491002250c88080130006084c03d8225237a3d2418f8f4a805701ec008800f0052417c830803f1e9d00a605d807b0126004c8c48017098a4a7411780290ae2021404c80870126025401540298126004c03d80bb231213141178017253a00dc24a80c1010a026404a82d100ea15c402d400f802601ec049800f018a462405284c4801f031403d8011001e1f0400980450033))) (q (ReplayFast.packedGroup 3 0x1da008c0970032031403d80150022004c0018009009208440118f54803301ec049800112b6005420e80090026000c0088005012a006c02e80c50031006e01d86ad012208bc12d82530b060c94a8e4019800e07440fd8cf700a6018a00ac07f00f60004048809523e2469c0098eb70b06190c2a5801500f6004c04980c52542462200ac07b0026000400a916b004e024c041895b00060314170802d02f6015c01740098002004c001807b0126025400492a912b2006c00c822d299600d200dc07b012600044ac92a900260254040808529960314022401980121f0c0488089001f000403d809312b2007495487c10026) (q (ReplayFast.packedGroup 1 0x1e00180bb000e074c0e8807900aa00942bb92a519ee0174064800d1859002e00880150012000400980030016005c00ccea5042238ba008c0110f72) (ReplayFast.packedGroup 0 0x3f8015001200040098003000a01ec04980950022001c00c800f0015)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37895 : (runProg 6 (evenMask 217) (s37895,get4 s37895 0) p37895).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h16 h20 h56 h63 h80 h92 h102 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s37895 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3328,(R (R Z7301 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z560,Z4167,Z560,Z560⟩,⟨Z1369,(R (R Z4987 u56 56) u120 120),Z1369,Z1369⟩,⟨Z2235,(R (R (R Z5721 u56 56) u102 102) u120 120),Z2235,Z2235⟩⟩,⟨⟨(R u65 Z128 65),Z3534,(R (R Z7459 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R Z906 u20 20),(R (R Z4355 u56 56) u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1564 29),Z5138,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2459 u16 16),Z6194,(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨(R Z298 u102 102),Z3735,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1098,(R Z4596 u102 102),Z1098,Z1098⟩,⟨Z1821,(R Z5314 u20 20),Z1821,Z1821⟩,⟨(R u113 Z2602 113),Z6538,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3994,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1204,Z4815,Z1204,Z1204⟩,⟨(R u103 Z2016 103),(R (R Z5499 u56 56) u120 120),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R (R Z6935 u16 16) u80 80) u92 92),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3384,Z7376,(R u65 Z26 65)⟩,⟨(R u108 Z606 108),Z4212,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1412,Z5037,Z1412,Z1412⟩,⟨(R u45 Z2298 45),Z5838,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z173,Z3585,(R (R Z7485 u16 16) u80 80),Z173⟩,⟨Z936,(R (R Z4407 u56 56) u120 120),Z936,Z936⟩,⟨Z1628,(R (R Z5174 u56 56) u120 120),Z1628,Z1628⟩,⟨(R u49 Z2505 49),(R (R Z6302 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z332,Z3794,Z332,Z332⟩,⟨Z1124,(R (R Z4695 u56 56) u120 120),Z1124,Z1124⟩,⟨Z1850,(R Z5346 u20 20),Z1850,Z1850⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6658,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z486,(R Z4058 u20 20),Z486,Z486⟩,⟨Z1248,Z4863,Z1248,Z1248⟩,⟨(R (R Z2055 u39 39) u56 56),(R Z5554 u102 102),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u63 Z3018 63),Z7000,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3437,(R (R Z7414 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z714,(R Z4258 u20 20),Z714,Z714⟩,⟨(R u93 Z1484 93),(R Z5081 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2326 109),Z6034,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z192,Z3635,Z7686,Z192⟩,⟨Z985,(R (R Z4456 u56 56) u120 120),Z985,Z985⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5218 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2523 49),(R (R Z6346 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z359,Z3841,Z359,Z359⟩,⟨Z1151,Z4753,Z1151,Z1151⟩,⟨Z1871,(R (R (R Z5399 u20 20) u56 56) u120 120),Z1871,Z1871⟩,⟨Z2744,Z6769,Z2744,Z2744⟩⟩,⟨⟨Z508,(R Z4087 u102 102),Z508,Z508⟩,⟨(R u93 Z1299 93),(R (R Z4917 u56 56) u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2156,(R Z5608 u102 102),Z2156,Z2156⟩,⟨(R u124 (R u108 Z3092 108) 124),(R (R Z7074 u16 16) u80 80),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3491,(R (R (R Z7435 u16 16) u80 80) u92 92),(R u1 Z90 1)⟩,⟨Z776,(R (R (R Z4298 u20 20) u56 56) u120 120),Z776,Z776⟩,⟨(R u29 Z1508 29),Z5108,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2383 45),Z6106,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z264,Z3677,Z264,Z264⟩,⟨(R Z1039 u92 92),Z4527,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1762,(R Z5259 u102 102),Z1762,Z1762⟩,⟨(R u113 Z2555 113),Z6430,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z389,Z3882,Z389,Z389⟩,⟨Z1182,(R Z4784 u20 20),Z1182,Z1182⟩,⟨Z1945,Z5447,Z1945,Z1945⟩,⟨(R u49 Z2895 49),(R Z6818 u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z538,Z4133,Z538,Z538⟩,⟨Z1332,Z4955,Z1332,Z1332⟩,⟨Z2189,Z5666,Z2189,Z2189⟩,⟨Z3264,(R (R Z7196 u16 16) u80 80),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3337,Z7320,(R u1 Z10 1)⟩,⟨Z564,(R (R Z4174 u56 56) u120 120),Z564,Z564⟩,⟨Z1376,Z4996,Z1376,Z1376⟩,⟨(R u124 (R u108 Z2274 108) 124),Z5738,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩⟩,⟨⟨Z141,Z3546,(R (R Z7464 u16 16) u80 80),Z141⟩,⟨Z921,Z4377,Z921,Z921⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5144 u56 56) u120 120),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u108 Z2467 108),Z6218,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z303,Z3756,Z303,Z303⟩,⟨Z1108,(R (R (R Z4607 u56 56) u102 102) u120 120),Z1108,Z1108⟩,⟨Z1828,(R Z5320 u20 20),Z1828,Z1828⟩,⟨(R u113 Z2612 113),Z6558,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z460,Z4008,Z460,Z460⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R Z4822 u56 56) u120 120),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u103 Z2024 103),Z5521,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u126 Z2978 126),(R (R Z6940 u16 16) u80 80),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3394,(R (R Z7398 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4219 u102 102),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1425,(R (R Z5047 u56 56) u120 120),Z1425,Z1425⟩,⟨(R u45 Z2306 45),Z5954,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z179,Z3595,(R Z7501 u92 92),Z179⟩,⟨(R Z960 u20 20),Z4424,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1632 u16 16),(R Z5193 u20 20),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2510 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z340,Z3800,Z340,Z340⟩,⟨Z1135,(R Z4735 u20 20),Z1135,Z1135⟩,⟨Z1854,(R Z5353 u20 20),Z1854,Z1854⟩,⟨(R u124 Z2674 124),Z6694,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z492,Z4066,Z492,Z492⟩,⟨(R Z1253 u120 120),(R (R Z4885 u56 56) u120 120),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R (R Z2082 u102 102) u120 120),Z5572,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u124 Z3033 124),Z7011,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3454,(R (R Z7421 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R Z720 u80 80),(R Z4268 u20 20),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1489 93),Z5088,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2331 45),Z6050,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3644,(R Z7691 u92 92),(R u1 Z200 1)⟩,⟨Z1018,Z4475,Z1018,Z1018⟩,⟨Z1712,(R (R Z5231 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u49 Z2527 49),Z6362,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z366,Z3849,Z366,Z366⟩,⟨Z1158,Z4757,Z1158,Z1158⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5422 u102 102),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2757 u56 56),(R (R Z6779 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z512,Z4100,Z512,Z512⟩,⟨Z1310,Z4926,Z1310,Z1310⟩,⟨(R Z2160 u44 44),(R (R (R Z5621 u56 56) u102 102) u120 120),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u126 Z3197 126),(R (R Z7080 u16 16) u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3498,(R (R (R Z7442 u16 16) u80 80) u92 92),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4315,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5115,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u45 Z2395 45),Z6122,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z270,Z3691,Z270,Z270⟩,⟨(R u29 Z1044 29),(R (R Z4537 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1787 u39 39),Z5271,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2574,(R Z6449 u92 92),Z2574,Z2574⟩⟩,⟨⟨Z398,Z3887,Z398,Z398⟩,⟨Z1191,(R (R Z4790 u20 20) u102 102),Z1191,Z1191⟩,⟨Z1949,Z5457,Z1949,Z1949⟩,⟨(R u113 Z2927 113),(R Z6833 u92 92),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z544,Z4142,Z544,Z544⟩,⟨Z1350,(R (R Z4962 u56 56) u120 120),Z1350,Z1350⟩,⟨(R Z2211 u44 44),(R Z5675 u102 102),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u126 (R u124 Z3303 124) 126),(R (R Z7201 u16 16) u80 80),(R u126 (R u124 Z3303 124) 126),(R u126 (R u124 Z3303 124) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3353,(R Z7344 u92 92),(R u1 Z18 1)⟩,⟨Z573,(R Z4192 u20 20),Z573,Z573⟩,⟨Z1400,Z5007,Z1400,Z1400⟩,⟨(R u108 Z2281 108),(R (R Z5770 u56 56) u120 120),(R u108 Z2281 108),(R u108 Z2281 108)⟩⟩,⟨⟨Z159,Z3564,(R (R Z7475 u16 16) u80 80),Z159⟩,⟨Z926,(R Z4386 u102 102),Z926,Z926⟩,⟨(R u93 Z1582 93),Z5152,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2485 u80 80),Z6254,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z314,Z3761,Z314,Z314⟩,⟨Z1114,Z4652,Z1114,Z1114⟩,⟨Z1837,(R Z5328 u20 20),Z1837,Z1837⟩,⟨(R u113 Z2616 113),Z6582,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z472,(R (R Z4033 u56 56) u120 120),Z472,Z472⟩,⟨Z1230,(R (R Z4834 u56 56) u120 120),Z1230,Z1230⟩,⟨(R u103 Z2028 103),(R (R Z5528 u56 56) u120 120),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u126 (R u124 Z2985 124) 126),(R (R Z6944 u16 16) u80 80),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩⟩,⟨⟨⟨Z35,Z3417,(R (R Z7406 u16 16) u80 80),Z35⟩,⟨(R u109 (R u93 Z663 93) 109),Z4231,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1468 29),Z5063,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2314 109),Z5974,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z184,Z3615,Z7577,Z184⟩,⟨Z970,(R Z4435 u102 102),Z970,Z970⟩,⟨(R (R Z1655 u80 80) u92 92),(R Z5201 u20 20),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u113 Z2514 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3816,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1142,Z4739,Z1142,Z1142⟩,⟨(R u108 Z1858 108),(R Z5368 u20 20),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u49 Z2693 49),Z6750,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z499,Z4074,Z499,Z499⟩,⟨(R u29 Z1261 29),Z4906,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2110 109),Z5592,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z3051 u127 127),Z7040,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3460,(R (R Z7425 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R Z745 u16 16),(R (R Z4278 u20 20) u102 102),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1494 93),(R Z5093 u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2338 45),Z6066,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3652,Z7742,(R u65 Z232 65)⟩,⟨Z1025,(R (R Z4497 u56 56) u120 120),Z1025,Z1025⟩,⟨Z1731,Z5240,Z1731,Z1731⟩,⟨(R u49 Z2531 49),Z6386,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3855,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1165,(R Z4768 u20 20),Z1165,Z1165⟩,⟨Z1930,(R (R Z5427 u56 56) u120 120),Z1930,Z1930⟩,⟨Z2787,(R (R Z6783 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z519,(R (R Z4108 u56 56) u120 120),Z519,Z519⟩,⟨Z1318,(R Z4938 u20 20),Z1318,Z1318⟩,⟨(R u108 Z2166 108),(R (R Z5639 u56 56) u120 120),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 (R Z3207 u125 125) 126),Z7180,(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3505,(R (R Z7447 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4326,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1534 93),Z5121,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6146,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z284,Z3712,Z284,Z284⟩,⟨(R u93 Z1070 93),(R Z4556 u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1797 103),(R Z5280 u102 102),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2578 49),Z6470,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z403 u80 80),Z3975,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1195,Z4800,Z1195,Z1195⟩,⟨(R u103 Z2007 103),(R (R Z5469 u56 56) u120 120),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u113 Z2939 113),Z6848,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z550,Z4148,Z550,Z550⟩,⟨(R Z1356 u92 92),(R Z4970 u102 102),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u108 Z2217 108),(R (R Z5689 u56 56) u120 120),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3318,Z7259,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3373,Z7356,(R u65 Z22 65)⟩,⟨(R (R Z591 u16 16) u44 44),Z4203,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R Z1408 u92 92),(R Z5022 u102 102),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u124 (R u108 Z2287 108) 124),(R (R (R Z5798 u56 56) u102 102) u120 120),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩⟩,⟨⟨(R Z165 u20 20),Z3575,(R (R Z7481 u16 16) u80 80),(R Z165 u20 20)⟩,⟨Z931,Z4402,Z931,Z931⟩,⟨Z1606,(R Z5160 u102 102),Z1606,Z1606⟩,⟨(R u49 Z2494 49),Z6278,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z328,Z3765,Z328,Z328⟩,⟨Z1119,(R (R Z4679 u56 56) u120 120),Z1119,Z1119⟩,⟨(R u108 Z1846 108),(R (R (R Z5336 u20 20) u56 56) u120 120),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6610,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z478,Z4050,Z478,Z478⟩,⟨Z1238,(R (R Z4845 u56 56) u120 120),Z1238,Z1238⟩,⟨Z2043,Z5537,Z2043,Z2043⟩,⟨(R u126 Z2991 126),(R Z6971 u92 92),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3430,(R (R Z7410 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z693 u16 16),(R (R Z4239 u56 56) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1473 29),(R (R Z5069 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),Z5998,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z188,Z3619,Z7651,Z188⟩,⟨Z980,Z4448,Z980,Z980⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5212,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2518 113),(R (R Z6338 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z353,Z3823,Z353,Z353⟩,⟨Z1146,Z4745,Z1146,Z1146⟩,⟨(R u108 Z1862 108),(R Z5377 u20 20),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2719 113),Z6756,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z504,Z4080,Z504,Z504⟩,⟨(R u93 Z1286 93),Z4911,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),Z5601,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 (R u108 Z3084 108) 124),(R (R Z7069 u16 16) u80 80),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3465,(R (R Z7431 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R Z771 u80 80),(R Z4290 u20 20),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1502 29),(R (R Z5098 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6086,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z260,Z3671,Z7771,Z260⟩,⟨Z1034,Z4516,Z1034,Z1034⟩,⟨Z1737,(R Z5249 u102 102),Z1737,Z1737⟩,⟨(R u113 Z2551 113),Z6410,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z382,Z3868,Z382,Z382⟩,⟨Z1172,Z4772,Z1172,Z1172⟩,⟨Z1936,Z5436,Z1936,Z1936⟩,⟨(R u103 Z2829 103),(R (R Z6789 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z530,(R Z4126 u20 20),Z530,Z530⟩,⟨Z1326,(R Z4947 u20 20),Z1326,Z1326⟩,⟨(R u108 Z2177 108),Z5656,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u63 (R Z3232 u61 61) 63),(R (R (R Z7191 u16 16) u80 80) u92 92),(R u63 (R Z3232 u61 61) 63),(R u63 (R Z3232 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3527,(R (R Z7453 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z901,(R Z4336 u102 102),Z901,Z901⟩,⟨(R u29 Z1554 29),(R Z5129 u102 102),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2443,Z6170,Z2443,Z2443⟩⟩,⟨⟨Z294,Z3719,Z294,Z294⟩,⟨(R u93 Z1083 93),Z4568,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1811,Z5298,Z1811,Z1811⟩,⟨(R u49 Z2588 49),(R Z6498 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z414 1),(R Z3988 u20 20),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1199,Z4806,Z1199,Z1199⟩,⟨(R u103 Z2011 103),(R (R (R Z5477 u56 56) u102 102) u120 120),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z6902 u16 16) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z556,(R Z4155 u102 102),Z556,Z556⟩,⟨Z1360,Z4979,Z1360,Z1360⟩,⟨(R u108 Z2223 108),(R (R Z5713 u56 56) u120 120),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3323,(R (R (R Z7296 u16 16) u80 80) u92 92),Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3330,(R (R Z7303 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z561,Z4168,Z561,Z561⟩,⟨Z1370,Z4991,Z1370,Z1370⟩,⟨Z2241,Z5732,Z2241,Z2241⟩⟩,⟨⟨(R u65 Z129 65),Z3536,(R (R Z7460 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R Z907 u20 20),(R (R Z4356 u56 56) u120 120),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1565 29),(R Z5139 u102 102),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2460 u16 16) u44 44),Z6198,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩⟩,⟨⟨(R Z299 u102 102),Z3737,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1101,(R Z4599 u102 102),Z1101,Z1101⟩,⟨Z1822,(R Z5316 u20 20),Z1822,Z1822⟩,⟨(R u113 Z2603 113),Z6546,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3997,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1209,Z4816,Z1209,Z1209⟩,⟨(R u103 Z2021 103),Z5509,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u126 (R u124 Z2973 124) 126),(R (R Z6936 u16 16) u80 80),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3385,Z7384,(R u65 Z27 65)⟩,⟨(R (R Z612 u80 80) u92 92),Z4214,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1414,(R (R Z5038 u56 56) u120 120),Z1414,Z1414⟩,⟨(R u45 Z2299 45),(R (R Z5839 u56 56) u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z174,Z3589,(R (R Z7486 u16 16) u80 80),Z174⟩,⟨(R Z957 u20 20),(R (R Z4408 u56 56) u120 120),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1629 u16 16),Z5178,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2506 113),(R (R (R Z6305 u16 16) u80 80) u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z334,Z3795,Z334,Z334⟩,⟨Z1128,(R (R Z4696 u56 56) u120 120),Z1128,Z1128⟩,⟨Z1851,(R Z5347 u20 20),Z1851,Z1851⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6662,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z488,(R Z4060 u20 20),Z488,Z488⟩,⟨(R Z1250 u120 120),(R (R Z4864 u56 56) u120 120),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u103 Z2061 103),(R (R (R Z5555 u56 56) u102 102) u120 120),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z3023 u60 60),Z7001,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3439,(R (R Z7415 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z715,(R Z4262 u20 20),Z715,Z715⟩,⟨(R u93 Z1485 93),(R Z5082 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6038,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z193,Z3639,Z7687,Z193⟩,⟨Z986,Z4470,Z986,Z986⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5222,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2524 49),Z6350,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z360,Z3842,Z360,Z360⟩,⟨Z1152,Z4754,Z1152,Z1152⟩,⟨(R u45 Z1879 45),(R (R (R Z5404 u20 20) u56 56) u120 120),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2753,Z6770,Z2753,Z2753⟩⟩,⟨⟨Z509,Z4094,Z509,Z509⟩,⟨Z1304,Z4922,Z1304,Z1304⟩,⟨(R Z2157 u44 44),Z5610,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 (R u108 Z3095 108) 124),(R (R Z7076 u16 16) u80 80),(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3493,(R (R (R Z7436 u16 16) u80 80) u92 92),(R u1 Z91 1)⟩,⟨Z830,(R (R (R Z4300 u20 20) u56 56) u120 120),Z830,Z830⟩,⟨(R u93 Z1527 93),Z5109,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6110 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z267,Z3679,Z267,Z267⟩,⟨(R Z1040 u92 92),Z4528,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R Z1763 u102 102),Z5261,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2556 113),Z6434,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z391,Z3883,Z391,Z391⟩,⟨Z1183,(R Z4785 u20 20),Z1183,Z1183⟩,⟨Z1946,Z5449,Z1946,Z1946⟩,⟨(R u49 Z2902 49),(R Z6829 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z539,Z4134,Z539,Z539⟩,⟨Z1333,(R Z4957 u102 102),Z1333,Z1333⟩,⟨Z2205,(R (R Z5668 u56 56) u120 120),Z2205,Z2205⟩,⟨(R u63 Z3274 63),(R (R Z7198 u16 16) u80 80),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3339,(R Z7332 u92 92),(R u1 Z11 1)⟩,⟨Z565,(R (R Z4175 u56 56) u120 120),Z565,Z565⟩,⟨Z1380,Z4997,Z1380,Z1380⟩,⟨(R u124 (R u108 Z2276 108) 124),(R (R Z5739 u56 56) u120 120),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩⟩,⟨⟨Z146,Z3547,(R (R Z7465 u16 16) u80 80),Z146⟩,⟨Z922,Z4378,Z922,Z922⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5148 u102 102),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u108 Z2472 108),(R (R Z6234 u16 16) u80 80),(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z305,Z3758,Z305,Z305⟩,⟨Z1111,(R (R (R Z4608 u56 56) u102 102) u120 120),Z1111,Z1111⟩,⟨Z1830,(R Z5321 u20 20),Z1830,Z1830⟩,⟨(R u113 Z2613 113),Z6562,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z465,Z4010,Z465,Z465⟩,⟨(R (R Z1226 u20 20) u56 56),Z4826,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R u103 Z2025 103),Z5522,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u126 Z2979 126),(R (R Z6941 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3395,(R (R Z7399 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u45 (R u29 Z637 29) 45),(R Z4220 u102 102),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5058,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2310 45),Z5958,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z180,Z3596,Z7511,Z180⟩,⟨Z967,Z4426,Z967,Z967⟩,⟨Z1641,(R Z5194 u20 20),Z1641,Z1641⟩,⟨(R u113 Z2511 113),(R (R Z6313 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3810,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1137,Z4736,Z1137,Z1137⟩,⟨(R u108 Z1855 108),(R Z5358 u20 20),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2677 u120 120),(R (R Z6716 u16 16) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z496,Z4070,Z496,Z496⟩,⟨Z1254,(R (R Z4890 u56 56) u120 120),Z1254,Z1254⟩,⟨Z2083,(R (R Z5573 u56 56) u120 120),Z2083,Z2083⟩,⟨(R u124 Z3034 124),Z7012,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3455,(R (R Z7422 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R Z721 u80 80),(R Z4270 u20 20),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1490 93),Z5089,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2333 45),Z6054,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3645,(R Z7706 u92 92),(R u65 Z221 65)⟩,⟨Z1019,Z4487,Z1019,Z1019⟩,⟨Z1723,Z5235,Z1723,Z1723⟩,⟨(R u49 Z2528 49),Z6366,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z369,Z3850,Z369,Z369⟩,⟨Z1160,Z4758,Z1160,Z1160⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5424,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u126 Z2769 126),(R (R Z6780 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z513,(R (R Z4105 u56 56) u120 120),Z513,Z513⟩,⟨Z1315,Z4930,Z1315,Z1315⟩,⟨Z2161,Z5633,Z2161,Z2161⟩,⟨(R u126 Z3198 126),(R (R Z7081 u16 16) u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3500,(R (R (R Z7443 u16 16) u80 80) u92 92),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4316,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1531 93),Z5117,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6130,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z275,Z3707,Z275,Z275⟩,⟨(R u29 Z1050 29),(R (R Z4538 u56 56) u120 120),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1788 u39 39),(R (R Z5273 u56 56) u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2575,Z6454,Z2575,Z2575⟩⟩,⟨⟨(R Z400 u80 80),Z3922,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1192,(R Z4794 u20 20),Z1192,Z1192⟩,⟨Z1950,Z5458,Z1950,Z1950⟩,⟨(R u113 Z2928 113),Z6839,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z545,Z4143,Z545,Z545⟩,⟨Z1353,Z4966,Z1353,Z1353⟩,⟨(R Z2212 u44 44),(R (R (R Z5676 u56 56) u102 102) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3306 126),Z7237,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3355,(R Z7345 u92 92),(R u65 Z19 65)⟩,⟨Z579,Z4194,Z579,Z579⟩,⟨Z1403,(R (R Z5008 u56 56) u120 120),Z1403,Z1403⟩,⟨(R u124 (R u108 Z2282 108) 124),(R (R Z5775 u56 56) u120 120),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩⟩,⟨⟨(R Z162 u20 20),Z3566,(R (R Z7477 u16 16) u80 80),(R Z162 u20 20)⟩,⟨Z927,(R Z4387 u102 102),Z927,Z927⟩,⟨(R u93 Z1590 93),(R (R Z5153 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2490 49),Z6258,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z317,Z3762,Z317,Z317⟩,⟨Z1116,Z4655,Z1116,Z1116⟩,⟨(R Z1839 u44 44),(R Z5329 u20 20),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2617 113),Z6586,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z475,(R (R Z4034 u56 56) u120 120),Z475,Z475⟩,⟨Z1232,Z4839,Z1232,Z1232⟩,⟨(R u103 Z2029 103),(R Z5533 u102 102),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u124 Z2987 124),(R (R Z6945 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3422,(R (R Z7407 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4232,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1469 29),(R Z5064 u102 102),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2315 109),Z5982,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z185,Z3616,Z7607,Z185⟩,⟨Z971,Z4442,Z971,Z971⟩,⟨(R Z1656 u80 80),(R Z5203 u20 20),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2515 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3818,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1143,Z4740,Z1143,Z1143⟩,⟨(R u108 Z1859 108),(R (R (R Z5369 u20 20) u56 56) u120 120),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2708 113),(R Z6753 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z501,Z4075,Z501,Z501⟩,⟨(R u29 Z1273 29),Z4907,(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨(R u109 Z2115 109),Z5593,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3080 124),Z7049,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3462,(R (R Z7426 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R Z746 u16 16),(R (R Z4280 u20 20) u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1496 93),Z5095,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2356 109),Z6070,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z244,Z3654,Z7743,Z244⟩,⟨Z1027,(R (R Z4498 u56 56) u120 120),Z1027,Z1027⟩,⟨Z1734,(R (R Z5243 u56 56) u120 120),Z1734,Z1734⟩,⟨(R u49 Z2532 49),Z6390,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3857,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1167,Z4769,Z1167,Z1167⟩,⟨Z1931,Z5431,Z1931,Z1931⟩,⟨(R u63 Z2802 63),(R (R Z6784 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z522,Z4122,Z522,Z522⟩,⟨Z1321,(R Z4939 u20 20),Z1321,Z1321⟩,⟨(R u108 Z2173 108),(R (R Z5643 u56 56) u120 120),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 (R Z3208 u125 125) 126),(R (R Z7188 u16 16) u80 80),(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3506,(R (R Z7449 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4330,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5122,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u109 Z2421 109),Z6150,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z285,Z3715,Z285,Z285⟩,⟨(R u93 Z1076 93),Z4562,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1798 103),(R (R (R Z5281 u56 56) u102 102) u120 120),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2579 49),Z6474,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z404 u80 80),Z3976,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1196,Z4801,Z1196,Z1196⟩,⟨(R u103 Z2008 103),(R Z5474 u102 102),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R Z2942 u125 125),Z6850,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z551,Z4150,Z551,Z551⟩,⟨(R Z1357 u92 92),Z4973,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u108 Z2219 108),(R (R Z5694 u56 56) u120 120),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3319,Z7266,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3375,Z7371,(R u65 Z23 65)⟩,⟨Z593,Z4207,Z593,Z593⟩,⟨(R Z1409 u92 92),(R Z5023 u102 102),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u124 (R u108 Z2288 108) 124),(R Z5802 u102 102),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩⟩,⟨⟨(R Z166 u20 20),Z3578,(R (R Z7482 u16 16) u80 80),(R Z166 u20 20)⟩,⟨Z932,Z4404,Z932,Z932⟩,⟨Z1613,(R (R (R Z5161 u56 56) u102 102) u120 120),Z1613,Z1613⟩,⟨(R u49 Z2497 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z329,Z3767,Z329,Z329⟩,⟨Z1120,(R (R Z4680 u56 56) u120 120),Z1120,Z1120⟩,⟨Z1847,(R Z5342 u20 20),Z1847,Z1847⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6614,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z479,Z4051,Z479,Z479⟩,⟨Z1239,Z4852,Z1239,Z1239⟩,⟨Z2045,(R (R Z5538 u56 56) u120 120),Z2045,Z2045⟩,⟨Z2999,Z6974,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3432,(R (R Z7411 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z694 u16 16),(R (R Z4240 u56 56) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1475 29),(R Z5073 u20 20),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2321 109),Z6010,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z189,Z3620,Z7661,Z189⟩,⟨Z981,Z4451,Z981,Z981⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5213 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2519 113),(R (R Z6341 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z354,Z3824,Z354,Z354⟩,⟨Z1147,(R (R Z4747 u56 56) u120 120),Z1147,Z1147⟩,⟨Z1863,(R (R (R Z5378 u20 20) u56 56) u120 120),Z1863,Z1863⟩,⟨(R u113 Z2720 113),Z6758,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z505,Z4082,Z505,Z505⟩,⟨(R u93 Z1287 93),(R Z4912 u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2128 109),Z5602,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 (R u108 Z3086 108) 124),(R (R Z7070 u16 16) u80 80),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3467,(R (R Z7432 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R Z772 u80 80),(R Z4292 u20 20),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1503 29),Z5103,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2362 109),Z6090,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z261,Z3672,Z7803,Z261⟩,⟨(R Z1036 u92 92),(R Z4518 u102 102),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R Z1759 u102 102),Z5251,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2552 113),Z6414,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z383,Z3875,Z383,Z383⟩,⟨Z1179,Z4773,Z1179,Z1179⟩,⟨Z1937,(R (R Z5439 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u103 Z2832 103),(R (R Z6790 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z531,(R Z4128 u20 20),Z531,Z531⟩,⟨Z1327,(R (R (R Z4948 u20 20) u56 56) u120 120),Z1327,Z1327⟩,⟨(R u108 Z2178 108),Z5657,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u63 (R Z3234 u61 61) 63),(R (R Z7192 u16 16) u80 80),(R u63 (R Z3234 u61 61) 63),(R u63 (R Z3234 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3528,(R (R Z7455 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z903,Z4350,Z903,Z903⟩,⟨(R u29 Z1555 29),Z5131,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2456 u44 44),(R (R Z6174 u16 16) u80 80),(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨(R Z295 u102 102),Z3722,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1091,(R (R Z4575 u56 56) u120 120),Z1091,Z1091⟩,⟨Z1815,(R (R Z5299 u56 56) u120 120),Z1815,Z1815⟩,⟨(R u49 Z2589 49),(R Z6502 u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3990,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1200,(R (R Z4809 u56 56) u120 120),Z1200,Z1200⟩,⟨(R u103 Z2012 103),Z5488,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R Z6932 u16 16) u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨Z557,(R Z4156 u102 102),Z557,Z557⟩,⟨Z1363,Z4981,Z1363,Z1363⟩,⟨(R u108 Z2224 108),(R Z5718 u102 102),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3324,(R (R Z7297 u16 16) u80 80),Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3333,(R (R Z7305 u16 16) u80 80),(R u1 Z7 1)⟩,⟨Z562,Z4171,Z562,Z562⟩,⟨Z1374,(R Z4993 u102 102),Z1374,Z1374⟩,⟨(R u108 Z2270 108),Z5733,(R u108 Z2270 108),(R u108 Z2270 108)⟩⟩,⟨⟨(R u65 Z130 65),Z3540,(R (R Z7462 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z908,Z4370,Z908,Z908⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5141,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R (R Z2461 u16 16) u44 44),Z6202,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩⟩,⟨⟨Z300,Z3738,Z300,Z300⟩,⟨Z1102,(R Z4603 u102 102),Z1102,Z1102⟩,⟨Z1824,(R Z5317 u20 20),Z1824,Z1824⟩,⟨(R u113 Z2604 113),Z6550,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z455,Z3998,Z455,Z455⟩,⟨Z1215,(R Z4817 u102 102),Z1215,Z1215⟩,⟨(R u103 Z2022 103),(R Z5512 u102 102),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 Z2975 124),(R (R Z6937 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3390,Z7386,(R u65 Z28 65)⟩,⟨Z618,Z4215,Z618,Z618⟩,⟨Z1416,Z5042,Z1416,Z1416⟩,⟨(R u45 Z2302 45),(R (R Z5843 u56 56) u120 120),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z175,Z3591,(R (R Z7487 u16 16) u80 80),Z175⟩,⟨(R Z958 u20 20),Z4422,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1630 u16 16),(R (R Z5179 u56 56) u120 120),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2508 113),(R (R (R Z6306 u16 16) u80 80) u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3797,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1133,Z4733,Z1133,Z1133⟩,⟨(R u108 Z1852 108),(R (R (R Z5348 u20 20) u56 56) u120 120),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u124 Z2663 124),Z6666,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z489,Z4062,Z489,Z489⟩,⟨(R Z1251 u120 120),(R Z4869 u102 102),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u103 Z2063 103),Z5566,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u124 Z3028 124),Z7008,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3451,(R (R Z7419 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R Z718 u80 80),(R Z4264 u20 20),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1486 93),(R Z5083 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2329,(R (R Z6042 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z194,Z3641,(R Z7688 u92 92),Z194⟩,⟨Z988,Z4471,Z988,Z988⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5228,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2525 49),Z6354,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z363,Z3843,Z363,Z363⟩,⟨Z1154,Z4755,Z1154,Z1154⟩,⟨(R u45 Z1880 45),(R (R (R Z5408 u20 20) u56 56) u120 120),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R Z2755 u56 56) u62 62),Z6771,(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨Z510,Z4095,Z510,Z510⟩,⟨Z1307,Z4924,Z1307,Z1307⟩,⟨(R Z2158 u44 44),Z5611,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 (R Z3100 u92 92) 124),(R (R Z7078 u16 16) u80 80),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3495,(R (R (R Z7438 u16 16) u80 80) u92 92),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4313,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1528 93),Z5110,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2386 45),Z6114,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z268,Z3689,Z268,Z268⟩,⟨(R Z1041 u92 92),Z4532,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1765,Z5263,Z1765,Z1765⟩,⟨(R u113 Z2557 113),Z6438,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z392,Z3885,Z392,Z392⟩,⟨Z1184,(R Z4788 u20 20),Z1184,Z1184⟩,⟨Z1947,(R (R Z5450 u56 56) u120 120),Z1947,Z1947⟩,⟨(R Z2916 u61 61),(R Z6830 u92 92),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z541,Z4136,Z541,Z541⟩,⟨Z1341,Z4960,Z1341,Z1341⟩,⟨Z2209,(R Z5673 u102 102),Z2209,Z2209⟩,⟨(R (R (R Z3290 u56 56) u60 60) u62 62),(R (R Z7199 u16 16) u80 80),(R (R (R Z3290 u56 56) u60 60) u62 62),(R (R (R Z3290 u56 56) u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3351,Z7341,(R u1 Z12 1)⟩,⟨Z567,(R (R Z4176 u56 56) u120 120),Z567,Z567⟩,⟨Z1381,(R (R Z4998 u56 56) u120 120),Z1381,Z1381⟩,⟨(R u124 (R u108 Z2278 108) 124),(R (R Z5743 u56 56) u120 120),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩⟩,⟨⟨Z148,Z3550,(R (R Z7466 u16 16) u80 80),Z148⟩,⟨Z923,Z4384,Z923,Z923⟩,⟨(R u93 Z1580 93),Z5150,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u108 Z2473 108),Z6238,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨Z306,Z3759,Z306,Z306⟩,⟨Z1112,Z4650,Z1112,Z1112⟩,⟨Z1831,(R Z5322 u20 20),Z1831,Z1831⟩,⟨(R u113 Z2614 113),Z6570,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z466,(R Z4016 u102 102),Z466,Z466⟩,⟨Z1228,Z4827,Z1228,Z1228⟩,⟨(R u103 Z2026 103),Z5525,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u126 (R u124 Z2983 124) 126),(R (R Z6942 u16 16) u80 80),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3399,(R (R Z7402 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4226,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1438 u20 20) u60 60),Z5061,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R (R u45 Z2312 45) u61 61),Z5962,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z181,Z3613,(R Z7567 u92 92),Z181⟩,⟨Z968,Z4430,Z968,Z968⟩,⟨(R (R Z1653 u80 80) u92 92),(R Z5195 u20 20),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u113 Z2512 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3811,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1139,Z4737,Z1139,Z1139⟩,⟨Z1856,(R (R (R Z5359 u20 20) u56 56) u120 120),Z1856,Z1856⟩,⟨Z2681,(R (R Z6733 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z497,Z4071,Z497,Z497⟩,⟨(R u29 Z1255 29),(R (R Z4894 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2084 45),(R (R Z5577 u56 56) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3035 124),Z7015,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3456,(R (R (R Z7423 u16 16) u80 80) u92 92),(R u65 Z64 65)⟩,⟨Z722,(R Z4274 u20 20),Z722,Z722⟩,⟨(R u93 Z1491 93),Z5090,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2334 45),(R Z6058 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3649,Z7733,(R u65 Z226 65)⟩,⟨Z1021,Z4488,Z1021,Z1021⟩,⟨Z1729,Z5237,Z1729,Z1729⟩,⟨(R u49 Z2529 49),Z6378,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z372,Z3852,Z372,Z372⟩,⟨Z1161,(R Z4759 u102 102),Z1161,Z1161⟩,⟨Z1925,Z5425,Z1925,Z1925⟩,⟨(R u126 Z2778 126),(R (R Z6781 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z517,(R (R Z4106 u56 56) u120 120),Z517,Z517⟩,⟨Z1316,Z4932,Z1316,Z1316⟩,⟨(R Z2162 u44 44),(R (R Z5634 u56 56) u120 120),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u126 Z3200 126),(R Z7120 u92 92),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3501,(R (R Z7444 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4318,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1532 93),(R Z5118 u102 102),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6134,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z276,Z3708,Z276,Z276⟩,⟨(R u29 Z1051 29),(R (R Z4539 u56 56) u120 120),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1789,(R Z5278 u102 102),Z1789,Z1789⟩,⟨(R u49 Z2576 49),Z6458,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z401 u80 80),Z3923,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1193,(R (R (R Z4795 u20 20) u56 56) u120 120),Z1193,Z1193⟩,⟨(R u103 Z2004 103),Z5459,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u113 Z2933 113),Z6840,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z546,Z4144,Z546,Z546⟩,⟨(R Z1354 u92 92),Z4967,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2214 u44 44),Z5687,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u124 Z3309 124),(R Z7240 u92 92),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3357,(R Z7351 u92 92),(R u65 Z20 65)⟩,⟨(R (R Z587 u16 16) u44 44),Z4198,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1406,Z5014,Z1406,Z1406⟩,⟨(R u124 (R u108 Z2284 108) 124),(R (R Z5779 u56 56) u120 120),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩⟩,⟨⟨Z163,Z3568,(R (R Z7478 u16 16) u80 80),Z163⟩,⟨Z929,(R Z4388 u102 102),Z929,Z929⟩,⟨(R u93 Z1591 93),(R Z5158 u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2492 49),Z6262,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3763,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1117,(R (R Z4659 u56 56) u120 120),Z1117,Z1117⟩,⟨(R Z1840 u44 44),(R Z5330 u20 20),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2626,Z6594,Z2626,Z2626⟩⟩,⟨⟨Z476,(R (R Z4035 u56 56) u120 120),Z476,Z476⟩,⟨Z1233,(R Z4840 u102 102),Z1233,Z1233⟩,⟨Z2030,Z5535,Z2030,Z2030⟩,⟨(R u124 Z2988 124),Z6951,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3424,(R (R Z7408 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z671,Z4235,Z671,Z671⟩,⟨(R u29 Z1470 29),Z5066,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2317 109),Z5990,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z186,Z3617,(R Z7641 u92 92),Z186⟩,⟨Z972,Z4444,Z972,Z972⟩,⟨(R (R Z1657 u80 80) u92 92),(R (R (R Z5204 u20 20) u56 56) u120 120),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u113 Z2516 113),(R (R Z6333 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3820,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1144,Z4741,Z1144,Z1144⟩,⟨Z1860,(R (R Z5373 u20 20) u102 102),Z1860,Z1860⟩,⟨(R u113 Z2713 113),Z6754,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z502,Z4076,Z502,Z502⟩,⟨Z1278,Z4909,Z1278,Z1278⟩,⟨(R u109 Z2116 109),(R (R Z5594 u56 56) u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 (R u108 Z3081 108) 124),(R (R Z7053 u16 16) u80 80),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3463,(R (R Z7429 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R Z747 u16 16),(R Z4286 u20 20),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5096,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6078,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z247,Z3656,Z7744,Z247⟩,⟨Z1028,(R (R Z4499 u56 56) u120 120),Z1028,Z1028⟩,⟨Z1735,Z5247,Z1735,Z1735⟩,⟨(R u113 Z2549 113),Z6394,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3861,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1169,Z4770,Z1169,Z1169⟩,⟨Z1934,Z5432,Z1934,Z1934⟩,⟨(R u63 Z2805 63),(R (R Z6785 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z524,Z4123,Z524,Z524⟩,⟨Z1322,(R Z4941 u20 20),Z1322,Z1322⟩,⟨(R u108 Z2175 108),Z5653,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 (R Z3209 u125 125) 126),(R (R Z7189 u16 16) u80 80),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3519,(R (R Z7451 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z883,Z4332,Z883,Z883⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5123 u56 56) u120 120),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6154,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z287,Z3716,Z287,Z287⟩,⟨(R u93 Z1077 93),Z4563,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1808 103),Z5293,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2586 49),Z6478,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z405 u80 80),Z3980,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1197,Z4803,Z1197,Z1197⟩,⟨(R u103 Z2009 103),(R Z5475 u102 102),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2946,Z6857,Z2946,Z2946⟩⟩,⟨⟨Z554,Z4151,Z554,Z554⟩,⟨Z1358,Z4974,Z1358,Z1358⟩,⟨(R u108 Z2220 108),(R (R Z5698 u56 56) u120 120),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3320,(R (R Z7294 u16 16) u80 80),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3378,Z7373,(R u65 Z24 65)⟩,⟨(R u108 Z595 108),Z4210,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1410 u92 92),(R Z5024 u102 102),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u108 Z2290 108),(R (R (R Z5803 u56 56) u102 102) u120 120),(R u108 Z2290 108),(R u108 Z2290 108)⟩⟩,⟨⟨(R Z167 u20 20),Z3581,(R (R Z7483 u16 16) u80 80),(R Z167 u20 20)⟩,⟨Z933,(R (R Z4405 u56 56) u120 120),Z933,Z933⟩,⟨Z1624,Z5172,Z1624,Z1624⟩,⟨(R u49 Z2502 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3773,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1121,(R (R Z4693 u56 56) u120 120),Z1121,Z1121⟩,⟨Z1848,(R (R Z5343 u20 20) u102 102),Z1848,Z1848⟩,⟨(R (R Z2651 u20 20) u56 56),Z6626,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z480,Z4052,Z480,Z480⟩,⟨Z1241,(R (R Z4855 u56 56) u120 120),Z1241,Z1241⟩,⟨Z2048,(R (R Z5547 u56 56) u120 120),Z2048,Z2048⟩,⟨(R u63 Z3011 63),(R Z6984 u92 92),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3433,(R (R (R Z7412 u16 16) u80 80) u92 92),(R u1 Z41 1)⟩,⟨(R Z695 u16 16),(R Z4254 u20 20),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1477 29),(R Z5075 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),Z6014,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z190,Z3632,Z7662,Z190⟩,⟨Z982,(R (R Z4454 u56 56) u120 120),Z982,Z982⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5215,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2521 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z356,Z3825,Z356,Z356⟩,⟨Z1148,Z4751,Z1148,Z1148⟩,⟨(R u108 Z1864 108),(R (R Z5385 u20 20) u102 102),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2731 u125 125),Z6761,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z506,Z4083,Z506,Z506⟩,⟨(R u93 Z1292 93),Z4915,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2133,Z5603,Z2133,Z2133⟩,⟨(R u124 Z3089 124),(R (R Z7072 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨Z88,Z3488,(R (R Z7433 u16 16) u80 80),Z88⟩,⟨(R Z773 u80 80),(R Z4293 u20 20),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1505 29),Z5104,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6094,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z262,Z3674,Z7808,Z262⟩,⟨(R Z1037 u92 92),(R Z4520 u102 102),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R Z1760 u102 102),Z5253,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2553 113),Z6418,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z385,Z3880,Z385,Z385⟩,⟨Z1180,(R Z4775 u102 102),Z1180,Z1180⟩,⟨Z1940,Z5443,Z1940,Z1940⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z6791 u16 16) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z533,Z4130,Z533,Z533⟩,⟨Z1328,Z4952,Z1328,Z1328⟩,⟨Z2182,Z5658,Z2182,Z2182⟩,⟨(R u63 (R Z3235 u61 61) 63),(R (R Z7193 u16 16) u80 80),(R u63 (R Z3235 u61 61) 63),(R u63 (R Z3235 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3531,(R (R Z7456 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R Z904 u20 20),Z4352,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1556 29),Z5133,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6178,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨(R Z296 u102 102),Z3724,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1095,(R (R Z4576 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1818,(R (R Z5303 u56 56) u120 120),Z1818,Z1818⟩,⟨(R u49 Z2590 49),(R Z6518 u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3991,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1201,Z4813,Z1201,Z1201⟩,⟨(R u103 Z2013 103),(R (R Z5490 u56 56) u120 120),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2970 u60 60),(R (R Z6933 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z558,Z4162,Z558,Z558⟩,⟨Z1364,(R Z4982 u102 102),Z1364,Z1364⟩,⟨Z2230,(R Z5719 u102 102),Z2230,Z2230⟩,⟨Z3325,(R (R Z7298 u16 16) u80 80),Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3335,(R (R Z7306 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z563,Z4172,Z563,Z563⟩,⟨Z1375,Z4995,Z1375,Z1375⟩,⟨(R u124 (R u108 Z2271 108) 124),(R (R Z5734 u56 56) u120 120),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩⟩,⟨⟨Z139,Z3545,(R (R Z7463 u16 16) u80 80),Z139⟩,⟨Z920,Z4376,Z920,Z920⟩,⟨(R u29 Z1567 29),Z5143,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u108 Z2466 108),Z6210,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z302,Z3741,Z302,Z302⟩,⟨Z1107,(R (R (R Z4606 u56 56) u102 102) u120 120),Z1107,Z1107⟩,⟨Z1825,(R (R Z5318 u20 20) u102 102),Z1825,Z1825⟩,⟨(R u113 Z2605 113),Z6554,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z459,Z4002,Z459,Z459⟩,⟨(R (R Z1223 u20 20) u56 56),Z4819,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u103 Z2023 103),(R (R Z5517 u56 56) u120 120),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u124 Z2976 124),(R (R Z6938 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3393,Z7387,(R u65 Z29 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4216,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1419,(R (R Z5043 u56 56) u120 120),Z1419,Z1419⟩,⟨(R u45 Z2303 45),(R (R Z5853 u56 56) u120 120),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z178,Z3594,(R (R Z7488 u16 16) u80 80),Z178⟩,⟨(R Z959 u20 20),Z4423,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1631 u16 16),(R (R Z5183 u56 56) u120 120),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2509 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3799,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1134,Z4734,Z1134,Z1134⟩,⟨(R u108 Z1853 108),(R Z5352 u20 20),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u124 Z2669 124),Z6674,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z491,Z4064,Z491,Z491⟩,⟨(R Z1252 u120 120),(R (R (R Z4872 u56 56) u102 102) u120 120),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u103 Z2065 103),(R (R Z5568 u56 56) u120 120),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u124 Z3029 124),Z7010,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨Z61,Z3452,(R (R Z7420 u16 16) u80 80),Z61⟩,⟨(R Z719 u80 80),(R Z4266 u20 20),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1487 93),(R (R (R Z5084 u20 20) u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2330 45),Z6046,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3642,(R Z7689 u92 92),(R u1 Z195 1)⟩,⟨Z1016,Z4474,Z1016,Z1016⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5230,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2526 49),(R Z6358 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z365,Z3847,Z365,Z365⟩,⟨Z1155,Z4756,Z1155,Z1155⟩,⟨(R Z1894 u39 39),Z5418,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R (R Z2756 u56 56) u62 62),Z6773,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z511,Z4096,Z511,Z511⟩,⟨Z1309,Z4925,Z1309,Z1309⟩,⟨(R Z2159 u44 44),(R (R Z5613 u56 56) u120 120),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u126 Z3195 126),(R (R Z7079 u16 16) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3496,(R (R (R Z7441 u16 16) u80 80) u92 92),(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4314,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1529 93),(R (R Z5111 u56 56) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6118,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z269,Z3690,Z269,Z269⟩,⟨Z1042,Z4535,Z1042,Z1042⟩,⟨Z1774,(R (R Z5264 u56 56) u120 120),Z1774,Z1774⟩,⟨(R u113 Z2558 113),Z6442,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z395,Z3886,Z395,Z395⟩,⟨Z1190,(R Z4789 u20 20),Z1190,Z1190⟩,⟨Z1948,(R Z5455 u102 102),Z1948,Z1948⟩,⟨(R u113 Z2921 113),(R Z6831 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z543,Z4138,Z543,Z543⟩,⟨Z1343,Z4961,Z1343,Z1343⟩,⟨(R Z2210 u44 44),(R Z5674 u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 (R u124 Z3302 124) 126),(R (R Z7200 u16 16) u80 80),(R u126 (R u124 Z3302 124) 126),(R u126 (R u124 Z3302 124) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3352,Z7342,(R u1 Z16 1)⟩,⟨Z568,(R Z4190 u20 20),Z568,Z568⟩,⟨Z1383,(R Z5003 u102 102),Z1383,Z1383⟩,⟨(R u124 (R u108 Z2280 108) 124),(R (R (R Z5757 u56 56) u102 102) u120 120),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩⟩,⟨⟨Z156,Z3559,(R (R Z7467 u16 16) u80 80),Z156⟩,⟨Z924,(R Z4385 u102 102),Z924,Z924⟩,⟨(R u93 Z1581 93),Z5151,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u108 Z2478 108),Z6242,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z308,Z3760,Z308,Z308⟩,⟨Z1113,Z4651,Z1113,Z1113⟩,⟨Z1834,(R (R (R Z5323 u20 20) u56 56) u120 120),Z1834,Z1834⟩,⟨(R u113 Z2615 113),Z6578,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z471,Z4022,Z471,Z471⟩,⟨Z1229,Z4831,Z1229,Z1229⟩,⟨(R u103 Z2027 103),Z5527,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u126 (R u124 Z2984 124) 126),(R (R Z6943 u16 16) u80 80),(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3413,(R (R Z7403 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4227,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1439 u20 20) u60 60),Z5062,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2313 109),(R (R Z5970 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z183,Z3614,Z7576,Z183⟩,⟨Z969,Z4431,Z969,Z969⟩,⟨(R Z1654 u92 92),(R Z5197 u20 20),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u113 Z2513 113),(R (R Z6318 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z343,Z3813,Z343,Z343⟩,⟨Z1140,Z4738,Z1140,Z1140⟩,⟨Z1857,(R Z5363 u20 20),Z1857,Z1857⟩,⟨(R u49 Z2682 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z498,Z4072,Z498,Z498⟩,⟨(R u29 Z1260 29),(R Z4905 u20 20),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u45 Z2089 45),Z5591,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z3045,Z7026,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3458,(R (R Z7424 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z724,(R Z4276 u20 20),Z724,Z724⟩,⟨(R u93 Z1493 93),Z5091,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2336 45),Z6062,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3651,Z7735,(R u65 Z227 65)⟩,⟨Z1022,Z4495,Z1022,Z1022⟩,⟨Z1730,(R Z5238 u102 102),Z1730,Z1730⟩,⟨(R u49 Z2530 49),Z6382,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z374 u16 16),Z3854,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1164,(R (R Z4764 u56 56) u120 120),Z1164,Z1164⟩,⟨Z1928,Z5426,Z1928,Z1928⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R (R Z6782 u16 16) u80 80) u92 92),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z518,(R (R Z4107 u56 56) u120 120),Z518,Z518⟩,⟨Z1317,(R (R Z4933 u56 56) u120 120),Z1317,Z1317⟩,⟨(R u108 Z2164 108),Z5638,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 (R Z3206 u125 125) 126),(R (R Z7173 u16 16) u80 80),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3503,(R (R Z7445 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4319,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5120,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u109 Z2412 109),Z6138,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z281,Z3710,Z281,Z281⟩,⟨Z1065,(R (R Z4540 u56 56) u120 120),Z1065,Z1065⟩,⟨(R u103 Z1796 103),(R Z5279 u102 102),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2577 49),Z6462,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z402,(R (R Z3959 u56 56) u120 120),Z402,Z402⟩,⟨Z1194,Z4799,Z1194,Z1194⟩,⟨(R u103 Z2006 103),(R (R Z5460 u56 56) u120 120),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u113 Z2934 113),Z6842,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z548,Z4146,Z548,Z548⟩,⟨(R Z1355 u92 92),Z4968,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2215,Z5688,Z2215,Z2215⟩,⟨Z3317,Z7257,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,Z7354,(R u65 Z21 65)⟩,⟨(R (R Z588 u16 16) u44 44),Z4202,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R Z1407 u92 92),(R (R Z5017 u56 56) u120 120),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u124 (R u108 Z2285 108) 124),(R Z5797 u102 102),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩⟩,⟨⟨(R Z164 u20 20),Z3572,(R (R Z7479 u16 16) u80 80),(R Z164 u20 20)⟩,⟨Z930,Z4400,Z930,Z930⟩,⟨(R u93 Z1593 93),(R Z5159 u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2493 49),Z6270,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z326 u39 39),Z3764,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1118,(R (R Z4660 u56 56) u120 120),Z1118,Z1118⟩,⟨Z1845,(R Z5335 u20 20),Z1845,Z1845⟩,⟨Z2628,Z6606,Z2628,Z2628⟩⟩,⟨⟨Z477,(R (R Z4036 u56 56) u120 120),Z477,Z477⟩,⟨Z1235,Z4842,Z1235,Z1235⟩,⟨Z2041,Z5536,Z2041,Z2041⟩,⟨(R u126 Z2990 126),Z6963,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3427,(R (R Z7409 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R Z692 u16 16),(R (R Z4238 u56 56) u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1471 29),Z5068,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2318 109),Z5994,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z187,Z3618,(R Z7642 u92 92),Z187⟩,⟨Z979,Z4447,Z979,Z979⟩,⟨(R (R Z1658 u80 80) u92 92),Z5208,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u113 Z2517 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z347,Z3821,Z347,Z347⟩,⟨Z1145,(R Z4742 u102 102),Z1145,Z1145⟩,⟨(R u108 Z1861 108),(R Z5376 u20 20),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2714 113),Z6755,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z503,Z4078,Z503,Z503⟩,⟨(R u93 Z1281 93),Z4910,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),(R Z5599 u102 102),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3083 124),(R (R Z7068 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3464,(R (R Z7430 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R Z748 u16 16),(R Z4288 u20 20),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1501 29),Z5097,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2359 109),Z6082,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z256,Z3668,Z7770,Z256⟩,⟨Z1031,(R (R Z4500 u56 56) u120 120),Z1031,Z1031⟩,⟨Z1736,Z5248,Z1736,Z1736⟩,⟨(R u113 Z2550 113),Z6402,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z380,Z3866,Z380,Z380⟩,⟨Z1170,Z4771,Z1170,Z1170⟩,⟨Z1935,(R Z5434 u102 102),Z1935,Z1935⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z6787 u16 16) u80 80),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z525,Z4124,Z525,Z525⟩,⟨Z1323,(R Z4942 u20 20),Z1323,Z1323⟩,⟨(R u108 Z2176 108),(R Z5654 u102 102),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u63 Z3216 63),(R (R Z7190 u16 16) u80 80),(R u63 Z3216 63),(R u63 Z3216 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3524,(R (R Z7452 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z900,(R Z4334 u102 102),Z900,Z900⟩,⟨Z1553,Z5127,Z1553,Z1553⟩,⟨Z2435,Z6162,Z2435,Z2435⟩⟩,⟨⟨Z290,Z3718,Z290,Z290⟩,⟨(R u93 Z1082 93),Z4564,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1809 103),(R (R Z5294 u56 56) u120 120),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2587 49),(R Z6494 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3984,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1198,(R Z4804 u102 102),Z1198,Z1198⟩,⟨(R u103 Z2010 103),(R Z5476 u102 102),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2956,(R (R Z6886 u16 16) u80 80),Z2956,Z2956⟩⟩,⟨⟨Z555,Z4152,Z555,Z555⟩,⟨(R Z1359 u92 92),(R (R Z4975 u56 56) u120 120),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u108 Z2222 108),Z5712,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3321,(R (R Z7295 u16 16) u80 80),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3382,Z7375,(R u65 Z25 65)⟩,⟨(R u108 Z600 108),Z4211,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1411 u92 92),(R (R (R Z5025 u56 56) u102 102) u120 120),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2297 45),(R (R (R Z5807 u56 56) u102 102) u120 120),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z172,Z3582,(R (R Z7484 u16 16) u80 80),Z172⟩,⟨Z934,(R (R Z4406 u56 56) u120 120),Z934,Z934⟩,⟨(R Z1627 u16 16),Z5173,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2503 49),(R (R Z6301 u16 16) u80 80),(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z331,Z3793,Z331,Z331⟩,⟨Z1122,(R (R Z4694 u56 56) u120 120),Z1122,Z1122⟩,⟨(R u108 Z1849 108),(R Z5345 u20 20),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6654,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z483,Z4055,Z483,Z483⟩,⟨Z1244,(R Z4859 u102 102),Z1244,Z1244⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z5552 u102 102),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u63 Z3016 63),(R Z6991 u92 92),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3434,(R (R Z7413 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z696,(R Z4256 u20 20),Z696,Z696⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5078 u20 20),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2324 109),Z6030,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z191,Z3633,Z7663,Z191⟩,⟨Z983,(R (R Z4455 u56 56) u120 120),Z983,Z983⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5217,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2522,(R (R Z6345 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z357,Z3830,Z357,Z357⟩,⟨Z1149,(R Z4752 u20 20),Z1149,Z1149⟩,⟨Z1867,(R (R (R (R Z5386 u20 20) u56 56) u102 102) u120 120),Z1867,Z1867⟩,⟨Z2734,(R (R Z6764 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z507,Z4084,Z507,Z507⟩,⟨(R u93 Z1293 93),Z4916,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2136,(R (R Z5604 u56 56) u120 120),Z2136,Z2136⟩,⟨(R u124 (R u108 Z3090 108) 124),(R (R Z7073 u16 16) u80 80),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3489,(R (R (R Z7434 u16 16) u80 80) u92 92),(R u1 Z89 1)⟩,⟨(R Z774 u80 80),(R Z4295 u20 20),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1506 29),(R Z5106 u102 102),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2382,Z6102,Z2382,Z2382⟩⟩,⟨⟨Z263,Z3675,Z263,Z263⟩,⟨Z1038,Z4526,Z1038,Z1038⟩,⟨(R Z1761 u102 102),(R (R Z5254 u56 56) u120 120),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2554 113),Z6426,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z386,Z3881,Z386,Z386⟩,⟨Z1181,(R (R Z4780 u56 56) u120 120),Z1181,Z1181⟩,⟨Z1943,(R Z5445 u102 102),Z1943,Z1943⟩,⟨Z2893,(R (R Z6792 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z536,Z4132,Z536,Z536⟩,⟨Z1330,Z4954,Z1330,Z1330⟩,⟨Z2187,(R (R Z5659 u56 56) u120 120),Z2187,Z2187⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7194 u16 16) u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3533,(R (R Z7457 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R Z905 u20 20),(R (R Z4354 u56 56) u120 120),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5134 u56 56) u120 120),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R Z2458 u16 16) u44 44),Z6182,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩⟩,⟨⟨(R Z297 u102 102),Z3733,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1096,(R Z4595 u102 102),Z1096,Z1096⟩,⟨Z1819,(R Z5313 u20 20),Z1819,Z1819⟩,⟨(R u49 Z2591 49),Z6534,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3992,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1203,Z4814,Z1203,Z1203⟩,⟨(R u103 Z2015 103),(R (R Z5495 u56 56) u120 120),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2971 u62 62),(R (R Z6934 u16 16) u80 80),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z559,Z4164,Z559,Z559⟩,⟨Z1368,Z4985,Z1368,Z1368⟩,⟨Z2231,(R Z5720 u102 102),Z2231,Z2231⟩,⟨Z3327,(R (R Z7299 u16 16) u80 80),Z3327,Z3327⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37895 ok37895)
