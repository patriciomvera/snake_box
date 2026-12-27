import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s35729 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227975) (lf 7305658325498614562824) (lf 90117)) (node (lf 18144022470681) (lf 16912769102) (lf 972878680487821344) (lf 18144022470681)) (node (lf 97926090784102505085681668) (lf 131952938696748) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925315) (lf 1130533258372415502) (lf 1925315) (lf 1925315))) (node (node (lf 4899151881) (lf 3473791) (lf 8560027917512914272268) (lf 4899151881)) (node (lf 59926403964965) (lf 1135006072344838168) (lf 9002839860469435924516) (lf 59926403964965)) (node (lf 130306155323589) (lf 123157382496308) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057823917) (lf 138004547862560) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 46731190542357) (lf 89620801503262) (lf 9076870019049658892302) (lf 46731190542357)) (node (lf 134702322573477) (lf 819740898920677404) (lf 1062950674377408560) (lf 134702322573477)) (node (lf 119311307415701) (lf 123159530963028) (lf 119311307415701) (lf 119311307415701)) (node (lf 1112522164304265398) (lf 1130512370469748792) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 48929945346069) (lf 138550546030644) (lf 1062931982679539734) (lf 48929945346069)) (node (lf 11584834534455200006170) (lf 7896026205547059920926) (lf 9076861041537218084932) (lf 11584834534455200006170)) (node (lf 778323) (lf 828747552714588168) (lf 778323) (lf 778323)) (node (lf 3211543) (lf 1108013062084804712) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597579) (lf 3178833) (lf 7969822176946659196936) (lf 1597579)) (node (lf 810742502000967812) (lf 138552827101251) (lf 1071965570347876384) (lf 810742502000967812)) (node (lf 98531217821735768159698950) (lf 1008906383766503470) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638241445) (lf 891797948303196180) (lf 15638241445) (lf 15638241445))) (node (node (lf 9887797121270128132100) (lf 954846689523949592) (lf 8560181039900245147660) (lf 9887797121270128132100)) (node (lf 130304812884109) (lf 954846689523990552) (lf 7969930278730879074340) (lf 130304812884109)) (node (lf 61028197523471) (lf 105565330669622) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192090799) (lf 1130531060825522212) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516071190661) (lf 94562832375852) (lf 1071938082556870676) (lf 99516071190661)) (node (lf 65424767508503) (lf 131951864905756) (lf 1071975465952673840) (lf 65424767508503)) (node (lf 65426780905495) (lf 16912072776) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852597305) (lf 972885277557686299) (lf 7852597305) (lf 7852597305))) (node (node (lf 84628054252200188107210772) (lf 131953609695286) (lf 891795194289455126) (lf 84628054252200188107210772)) (node (lf 9224227824150015983770) (lf 123155906101278) (lf 9076843028238220197958) (lf 9224227824150015983770)) (node (lf 1663131) (lf 1107970729612066824) (lf 1663131) (lf 1663131)) (node (lf 3522847) (lf 8781289765007005958152) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074084997) (lf 3277145) (lf 9002902895471056437256) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 7895909108658213191704) (lf 1108013059601661984) (lf 8486322024707295297670)) (node (lf 57729259986953) (lf 1080976072432517166) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 137998776008726) (lf 15638257831) (lf 15638257831))) (node (node (lf 43433863667727) (lf 105563585798172) (lf 1071934784021987342) (lf 43433863667727)) (node (lf 91277957943849737030778894) (lf 1008923974476415000) (lf 828753594659766310) (lf 91277957943849737030778894)) (node (lf 1728595) (lf 1080976072969388086) (lf 1728595) (lf 1728595)) (node (lf 132506990739664) (lf 1044926383417786406) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 30238650327059) (lf 138551552737324) (lf 1098959680723877908) (lf 30238650327059)) (node (lf 135802102669463) (lf 131956428996636) (lf 7969930289725995352120) (lf 135802102669463)) (node (lf 135804116066455) (lf 1135023668020805708) (lf 135804116066455) (lf 135804116066455)) (node (lf 974959) (lf 1044943975603830854) (lf 974959) (lf 974959))) (node (node (lf 972878684850667656) (lf 15033983168) (lf 8560226081394077073430) (lf 972878684850667656)) (node (lf 4228309039) (lf 1135024764445442078) (lf 9003056061838852423768) (lf 4228309039)) (node (lf 1826911) (lf 891797947766325260) (lf 1826911) (lf 1826911)) (node (lf 3359023) (lf 7674521149379438624776) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764852231) (lf 3244399) (lf 6789068428839538032652) (lf 4764852231)) (node (lf 7046733833) (lf 1008900884731887640) (lf 828752495148138532) (lf 7046733833)) (node (lf 1053954476615417994) (lf 819754093462863924) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449976939) (lf 90170355646496) (lf 7449976939) (lf 7449976939))) (node (node (lf 14026907785) (lf 138549405122588) (lf 1071934784022118414) (lf 14026907785)) (node (lf 16308936883) (lf 864785696924467228) (lf 9076680881059448520742) (lf 16308936883)) (node (lf 64327135043605) (lf 117660629778504) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041812513980628) (lf 138002668585008) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 100615985488019) (lf 123158389964846) (lf 9002902902068126203924) (lf 100615985488019)) (node (lf 3825639449) (lf 7822203200455068467230) (lf 9002902928456405270596) (lf 3825639449)) (node (lf 5973385241) (lf 131956429471830) (lf 5973385241) (lf 5973385241)) (node (lf 3326217) (lf 1098992668690514000) (lf 3326217) (lf 3326217))) (node (node (lf 103914386137229) (lf 16913031240) (lf 1071946878649925664) (lf 103914386137229)) (node (lf 12953567420) (lf 918839888643194924) (lf 12953567420) (lf 12953567420)) (node (lf 123709958095056) (lf 747682759824424974) (lf 123709958095056) (lf 123709958095056)) (node (lf 3506487) (lf 1071931485487104008) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457353) (lf 8707610875103090622472) (lf 77978150488493595035746308)) (node (lf 303139) (lf 123159530725460) (lf 891820483057057824) (lf 303139)) (node (lf 125908377247941) (lf 1080981569856520236) (lf 125908377247941) (lf 125908377247941)) (node (lf 8929278100447367282850) (lf 1107970730014720014) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 83572078723204) (lf 702645109250031640) (lf 828739301008605196) (lf 83572078723204)) (node (lf 59926403915789) (lf 1008906382290108440) (lf 7969876235535350530084) (lf 59926403915789)) (node (lf 130305886822541) (lf 1008918478797242420) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590573) (lf 135250333057056) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 83418980840616371656237074) (lf 123158389833758) (lf 7969669061156398088212) (lf 83418980840616371656237074)) (node (lf 134702591025317) (lf 105563585839132) (lf 972885277557686320) (lf 134702591025317)) (node (lf 134704470204565) (lf 131955758202966) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986913369) (lf 1044936279022436408) (lf 7986913369) (lf 7986913369))) (node (node (lf 31337759301641) (lf 100060390514742) (lf 738672805482364950) (lf 31337759301641)) (node (lf 1548443) (lf 105563720056862) (lf 8707800060372300988486) (lf 1548443)) (node (lf 1810643) (lf 891797947497889800) (lf 1810643) (lf 1810643)) (node (lf 3424537) (lf 1099008061853302892) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1089541) (lf 3375445) (lf 7674728314962298044424) (lf 1089541)) (node (lf 8412526040113556504708) (lf 16107962563) (lf 1044949469739221024) (lf 8412526040113556504708)) (node (lf 126457193447558) (lf 954868685796442158) (lf 126457193447558) (lf 126457193447558)) (node (lf 16443547845) (lf 972862741596012564) (lf 16443547845) (lf 16443547845))) (node (node (lf 13758472331) (lf 131952335323160) (lf 8707836057283482812428) (lf 13758472331)) (node (lf 1062952877763674252) (lf 138548666236952) (lf 9002947946860493013028) (lf 1062952877763674252)) (node (lf 100949364644900102929432590) (lf 123158188703798) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 131957436268718) (lf 91269867372582) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 117108525670533) (lf 918841537910636588) (lf 738671705970737172) (lf 117108525670533)) (node (lf 93694038668630720082395158) (lf 1008918477186629660) (lf 1108015258624950320) (lf 93694038668630720082395158)) (node (lf 103367511405016791359471638) (lf 138552692867144) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 729145) (lf 1130531062973005892) (lf 729145) (lf 729145))) (node (node (lf 84122774184073) (lf 112163071557699) (lf 8781478923887937257494) (lf 84122774184073)) (node (lf 4094009373) (lf 1080976071358775326) (lf 8560262142076933308496) (lf 4094009373)) (node (lf 6241820701) (lf 698139315498287116) (lf 6241820701) (lf 6241820701)) (node (lf 3326245) (lf 6124985639985762959368) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221601413) (lf 3473755) (lf 8707800026287440527368) (lf 13221601413)) (node (lf 7046750245) (lf 6346391613663047041048) (lf 1108016358136594464) (lf 7046750245)) (node (lf 57730333745221) (lf 131953072914478) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781959) (lf 1130511268676403222) (lf 16577781959) (lf 16577781959))) (node (node (lf 9961593105864873598982) (lf 918841536836894748) (lf 6789140487533087719438) (lf 9961593105864873598982)) (node (lf 855780147877691534) (lf 138553498730520) (lf 1044926379994775590) (lf 855780147877691534)) (node (lf 14295916691) (lf 1008922876978036790) (lf 14295916691) (lf 14295916691)) (node (lf 16443662547) (lf 1071947981182058534) (lf 16443662547) (lf 16443662547))) (node (node (lf 84023517438318590189256710) (lf 105564793757742) (lf 7969822183543728963604) (lf 84023517438318590189256710)) (node (lf 9076653869361651925158) (lf 864785697058684958) (lf 8560262128882793775160) (lf 9076653869361651925158)) (node (lf 9076770979996205891734) (lf 138554572898380) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195139) (lf 1071965573368102982) (lf 3195139) (lf 3195139))) (node (node (lf 253979) (lf 16913006755) (lf 9076843001849941131286) (lf 253979)) (node (lf 516143) (lf 6641611587432091074604) (lf 9076897081329353392216) (lf 516143)) (node (lf 778319) (lf 972862741059141644) (lf 778319) (lf 778319)) (node (lf 3522863) (lf 8781325793804024987656) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9597689991) (lf 3482023) (lf 972854491231813644) (lf 9597689991)) (node (lf 7046897673) (lf 783709902878392344) (lf 972867685371478052) (lf 7046897673)) (node (lf 59928820162573) (lf 105565196451892) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 16844718112) (lf 16040943819) (lf 16040943819))) (node (node (lf 13959807112) (lf 878296495940796446) (lf 7969876223440722624526) (lf 13959807112)) (node (lf 1482805) (lf 7895981168451274506268) (lf 8560226090190170095654) (lf 1482805)) (node (lf 102762974708232082422267924) (lf 112163071574092) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1135041811574325428) (lf 138004279394352) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 118209782210711) (lf 819754099167117364) (lf 8560262109091584475156) (lf 118209782210711)) (node (lf 106115288719541) (lf 1135002774212558878) (lf 8707800059272789360708) (lf 106115288719541)) (node (lf 119311441764505) (lf 698134917183275016) (lf 119311441764505) (lf 119311441764505)) (node (lf 3260685) (lf 1130531064315183192) (lf 3260685) (lf 3260685))) (node (node (lf 990895282651873420) (lf 954875276826345539) (lf 1044926379994693664) (lf 990895282651873420)) (node (lf 565315) (lf 138551351410732) (lf 565315) (lf 565315)) (node (lf 843811) (lf 828747553117241358) (lf 843811) (lf 843811)) (node (lf 3440955) (lf 6789140484234552836104) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 882780298319101960) (lf 1335429)) (node (lf 1400995) (lf 138552693514324) (lf 1062957271447273504) (lf 1400995)) (node (lf 1026932878448541828) (lf 138554572636204) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047258181) (lf 738675560972320788) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624254603) (lf 105564056256536) (lf 1098955282677366796) (lf 13624254603)) (node (lf 90673421238059478307651596) (lf 918839887301017624) (lf 9076680879959936892964) (lf 90673421238059478307651596)) (node (lf 8707854109071898132620) (lf 1008922876843819060) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298240007368015970476) (lf 90170355744804) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 99516071190675) (lf 138549068849182) (lf 81367081943060) (lf 99516071190675)) (node (lf 9002857885867424759972) (lf 963875883843239964) (lf 1107993268392067120) (lf 9002857885867424759972)) (node (lf 9002984002601856041108) (lf 16913400000) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 974905) (lf 1071957876786708536) (lf 974905) (lf 974905))) (node (node (lf 48930482233365) (lf 954863187500105782) (lf 7674584207470803320854) (lf 48930482233365)) (node (lf 1564827) (lf 963875883977457694) (lf 8560262136579375169606) (lf 1564827)) (node (lf 1827027) (lf 1130522262853320712) (lf 1827027) (lf 1827027)) (node (lf 3473693) (lf 1130537662861443182) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409392645) (lf 3490133) (lf 8781532959386884407304) (lf 1409392645)) (node (lf 100617059360903) (lf 16913399971) (lf 1044953867785797664) (lf 100617059360903)) (node (lf 48933166964805) (lf 918829986596061230) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274567) (lf 1071941933398343700) (lf 7047274567) (lf 7047274567))) (node (node (lf 11611119757) (lf 138551552573464) (lf 6051198666989325418510) (lf 11611119757)) (node (lf 26941189316623) (lf 1135019266484568088) (lf 8781623046772594769956) (lf 26941189316623)) (node (lf 1513254010252525640) (lf 100060793208886) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 132507192107217) (lf 882796796832153638) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7822230220957885309074) (lf 963864889196724268) (lf 8560027921910960783380) (lf 7822230220957885309074)) (node (lf 93696104730989123407757334) (lf 131951864954908) (lf 8560172056890246201400) (lf 93696104730989123407757334)) (node (lf 135804250415315) (lf 16107962440) (lf 135804250415315) (lf 135804250415315)) (node (lf 2056435) (lf 1130534361507938372) (lf 2056435) (lf 2056435))) (node (node (lf 119309428007063) (lf 13087801422) (lf 8560172038198548529174) (lf 119309428007063)) (node (lf 16980123837) (lf 123155906150430) (lf 8707908152260916215888) (lf 16980123837)) (node (lf 16980386013) (lf 738675560435449868) (lf 16980386013) (lf 16980386013)) (node (lf 3260711) (lf 7674512142180183867400) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 8707836055084459556872) (lf 7231862348606289805445)) (node (lf 3825524745) (lf 711652308840333336) (lf 7231871364596804927524) (lf 3825524745)) (node (lf 48933703852041) (lf 1008923975952810030) (lf 48933703852041) (lf 48933703852041)) (node (lf 1908841) (lf 972862741730230294) (lf 1908841) (lf 1908841))) (node (node (lf 11745222791) (lf 954870333855924252) (lf 7969732108252646506510) (lf 11745222791)) (node (lf 1071961176664227982) (lf 864778000342958108) (lf 7305739406784581795878) (lf 1071961176664227982)) (node (lf 8929188018558074372242) (lf 1080981570527608886) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9224480056519836713138) (lf 1130538757541249062) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 100615582834835) (lf 918841538044854318) (lf 7305793440084505690132) (lf 100615582834835)) (node (lf 9076653868811560468630) (lf 7895981169550786134046) (lf 9076843020541638803512) (lf 9076653868811560468630)) (node (lf 48934106603593) (lf 16107962446) (lf 48934106603593) (lf 48934106603593)) (node (lf 3350935) (lf 1130538759688732742) (lf 3350935) (lf 3350935))) (node (node (lf 1269899) (lf 112163272884296) (lf 90163174998048) (lf 1269899)) (node (lf 12953575583) (lf 810742495758942252) (lf 9076870070726705397868) (lf 12953575583)) (node (lf 15101321375) (lf 1071941932861472780) (lf 15101321375) (lf 15101321375)) (node (lf 3391797) (lf 74770012176392) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10134610055) (lf 3449251) (lf 1107962482066194444) (lf 10134610055)) (node (lf 11611234443) (lf 1135002773809905688) (lf 1098968476816900132) (lf 11611234443)) (node (lf 100344827885064449117683724) (lf 963875885453852724) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13429720636300764741676) (lf 138001863180320) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10134659219) (lf 819744752982736926) (lf 8560181040999756775438) (lf 10134659219)) (node (lf 64324987297813) (lf 783712101901647900) (lf 8781623047872106397734) (lf 64324987297813)) (node (lf 134704738771155) (lf 131955087114316) (lf 134704738771155) (lf 134704738771155)) (node (lf 974903) (lf 138004682096688) (lf 974903) (lf 974903))) (node (node (lf 7896026205551489900690) (lf 98966985883700) (lf 9076870022348193775636) (lf 7896026205551489900690)) (node (lf 105565532897460) (lf 7822230222052832739358) (lf 8560262135479863541828) (lf 105565532897460)) (node (lf 1008925627905638552) (lf 698140414741495816) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3244303) (lf 1108004263508508699) (lf 3244303) (lf 3244303))) (node (node (lf 86441664369572614550798358) (lf 123158994116684) (lf 108856349163552) (lf 86441664369572614550798358)) (node (lf 1614019) (lf 123156845625388) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 891797947900542990) (lf 1990885) (lf 1990885)) (node (lf 3178821) (lf 7969732104954111623176) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335431) (lf 3408207) (lf 1098953083654111240) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 123159665205334) (lf 936857579513495584) (lf 88255274414894044026257412)) (node (lf 47834058006599) (lf 864791195690647598) (lf 47834058006599) (lf 47834058006599)) (node (lf 6778560549) (lf 828747553519894548) (lf 6778560549) (lf 6778560549))) (node (node (lf 1155085) (lf 107212584845336) (lf 7969876222341210996748) (lf 1155085)) (node (lf 130303739125925) (lf 123158188458008) (lf 8707755005684329529380) (lf 130303739125925)) (node (lf 61028331806791) (lf 1135024765921837108) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449960527) (lf 891802896575283236) (lf 7449960527) (lf 7449960527))) (node (node (lf 117110136283283) (lf 819749701120606252) (lf 936830091722489876) (lf 117110136283283)) (node (lf 9002857885867424645268) (lf 85767142047772) (lf 1071965570347876400) (lf 9002857885867424645268)) (node (lf 65426915254343) (lf 138552155930696) (lf 65426915254343) (lf 65426915254343)) (node (lf 958569) (lf 891820488761327684) (lf 958569) (lf 958569))) (node (node (lf 31338296188937) (lf 123157517459510) (lf 9002749780780306956310) (lf 31338296188937)) (node (lf 2056371) (lf 918821190503039006) (lf 9076770970644182138950) (lf 2056371)) (node (lf 1728715) (lf 1130533257969762312) (lf 1728715) (lf 1728715)) (node (lf 3408159) (lf 8559919828922833928200) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 7969885227341442498568) (lf 4630683653)) (node (lf 819750800901554310) (lf 6346382606463792283672) (lf 1108004263508508704) (lf 819750800901554310)) (node (lf 57729796874311) (lf 123156979843118) (lf 57729796874311) (lf 57729796874311)) (node (lf 6912794663) (lf 738675561106538518) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552966797) (lf 810733699330375708) (lf 78068547059726) (lf 112711552966797)) (node (lf 61026049777679) (lf 7896161310237346398232) (lf 9003056033251550101540) (lf 61026049777679)) (node (lf 132506252353741) (lf 131953609736246) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507124990184) (lf 936839992360697894) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1237015) (lf 123158389948460) (lf 7969741118750436147220) (lf 1237015)) (node (lf 105015777091735) (lf 1135023664799580188) (lf 7674737348549831868472) (lf 105015777091735)) (node (lf 135804250415303) (lf 131955086180428) (lf 135804250415303) (lf 135804250415303)) (node (lf 1139548161054703804) (lf 936857584546742342) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 119309428007049) (lf 117660831973462) (lf 7969885235038023893014) (lf 119309428007049)) (node (lf 12684992669) (lf 1008922875367424030) (lf 9003074071839315427408) (lf 12684992669)) (node (lf 14832803997) (lf 137998104920076) (lf 14832803997) (lf 14832803997)) (node (lf 3391789) (lf 675614713043927048) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2617319431) (lf 3244397) (lf 9076842994153359736840) (lf 2617319431)) (node (lf 3288637449) (lf 1080950782188306456) (lf 8560036937906308562980) (lf 3288637449)) (node (lf 1663051) (lf 138553498910766) (lf 1663051) (lf 1663051)) (node (lf 131957033582820) (lf 1071941933532561430) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 783713206178758790) (lf 123158389817372) (lf 9002749776382260445198) (lf 783713206178758790)) (node (lf 1466419) (lf 1080950782456741916) (lf 7969876236634862157862) (lf 1466419)) (node (lf 64327403610181) (lf 138554572718134) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664576181) (lf 138001863180336) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118208171548823) (lf 963865988708352046) (lf 9002893894868871446548) (lf 118208171548823)) (node (lf 3825655861) (lf 6715398556030482104350) (lf 7969885260326791331908) (lf 3825655861)) (node (lf 48934106505241) (lf 1080981572540874836) (lf 48934106505241) (lf 48934106505241)) (node (lf 3547567) (lf 1062963871671484496) (lf 3547567) (lf 3547567))) (node (node (lf 85837127537679366701088780) (lf 15032975427) (lf 936838887815544864) (lf 85837127537679366701088780)) (node (lf 864796144030826654) (lf 1080962878158569516) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123709890961617) (lf 1130485979371716622) (lf 123709890961617) (lf 123709890961617)) (node (lf 3359031) (lf 936823494652723208) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355901063) (lf 3359103) (lf 7231862344203410636812) (lf 13355901063)) (node (lf 8633859947400709554314) (lf 810731501045317656) (lf 7674674287159932289060) (lf 8633859947400709554314)) (node (lf 114912724082885) (lf 918833285130944564) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127639757) (lf 118757658394656) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7748434236364146507923) (lf 86866250981406) (lf 8781623034677966864398) (lf 7748434236364146507923)) (node (lf 93091568025196665124454420) (lf 1008905283046899740) (lf 882806686598234160) (lf 93091568025196665124454420)) (node (lf 121510599237829) (lf 15033958478) (lf 121510599237829) (lf 121510599237829)) (node (lf 135805189939383) (lf 138005219033136) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1253401) (lf 123157382455348) (lf 882787994900365334) (lf 1253401)) (node (lf 105565532881048) (lf 819741998432305182) (lf 8707908145663846449220) (lf 105565532881048)) (node (lf 123159866671256) (lf 747682759421771784) (lf 123159866671256) (lf 123159866671256)) (node (lf 3178773) (lf 1071984265065775208) (lf 3178773) (lf 3178773))) (node (node (lf 999886538786652302) (lf 116553870327875) (lf 130849266073632) (lf 999886538786652302)) (node (lf 1613893) (lf 7822338316140471222316) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 972862741193359374) (lf 1990887) (lf 1990887)) (node (lf 3293509) (lf 9076536749378697986056) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 7674593206973476683784) (lf 155653)) (node (lf 1297054836638056472) (lf 16912072771) (lf 1044936275599491104) (lf 1297054836638056472)) (node (lf 97926681079912863791333380) (lf 138550008463404) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 1071941932995690510) (lf 1925283) (lf 1925283))) (node (node (lf 9740205143286557491204) (lf 3506559) (lf 8781388846397831544844) (lf 9740205143286557491204)) (node (lf 26941055082509) (lf 864791194214252568) (lf 9076626836764408348708) (lf 26941055082509)) (node (lf 114912724033677) (lf 131953475518516) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104396091597) (lf 130852286480416) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 46732801155093) (lf 954849988058832926) (lf 675621310113693716) (lf 46732801155093)) (node (lf 134702322573461) (lf 7896026204447548293148) (lf 1107986671322202160) (lf 134702322573461)) (node (lf 134704738771093) (lf 131955623985236) (lf 134704738771093) (lf 134704738771093)) (node (lf 135805122822326) (lf 936849887965347896) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 18143619768329) (lf 138551552802868) (lf 1071939182068498454) (lf 18143619768329)) (node (lf 1564861) (lf 1008906382692761630) (lf 9076870048736472842308) (lf 1564861)) (node (lf 680011) (lf 1130504670667014152) (lf 680011) (lf 680011)) (node (lf 3277079) (lf 1130538761970434152) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335443) (lf 3211601) (lf 8560117987306438590472) (lf 1335443)) (node (lf 1026919682631049378) (lf 138552827994198) (lf 1098987168514752544) (lf 1026919682631049378)) (node (lf 127008023044231) (lf 1080963977804431406) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443613413) (lf 1130512368053829652) (lf 16443613413) (lf 16443613413))) (node (node (lf 9887797121271134789636) (lf 963853888912908312) (lf 8707754992490189996044) (lf 9887797121271134789636)) (node (lf 846771849111306380) (lf 963853888912949272) (lf 8560226089090658467876) (lf 846771849111306380)) (node (lf 100949364644900102929465414) (lf 918839889314283574) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192058031) (lf 1062939682415673380) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108257235077) (lf 107213927022636) (lf 1098959680723746836) (lf 117108257235077)) (node (lf 30239992635415) (lf 138548934672412) (lf 1062977062656868400) (lf 30239992635415)) (node (lf 103367511432038939215151174) (lf 963886874261880904) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852466233) (lf 972885282054144068) (lf 7852466233) (lf 7852466233))) (node (node (lf 84628054252196339615170568) (lf 138550680248374) (lf 1107967979624464406) (lf 84628054252196339615170568)) (node (lf 1548349) (lf 131951999123486) (lf 9076861042636729712710) (lf 1548349)) (node (lf 9224371956932425629850) (lf 1130538755527983112) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178785) (lf 5534689829625983565832) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221568645) (lf 3359067) (lf 9076689871766028861448) (lf 13221568645)) (node (lf 3288653861) (lf 1008892088638734360) (lf 1071986461069115424) (lf 3288653861)) (node (lf 48933703852101) (lf 954858784151945262) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577847527) (lf 828747553654112278) (lf 16577847527) (lf 16577847527))) (node (node (lf 9961448981879698046982) (lf 107215269888028) (lf 1107963581577822222) (lf 9961448981879698046982)) (node (lf 96218744414351) (lf 1080981568514342936) (lf 882796790993518630) (lf 96218744414351)) (node (lf 5839167571) (lf 963870381587415094) (lf 5839167571) (lf 5839167571)) (node (lf 1990771) (lf 1130531060959739942) (lf 1990771) (lf 1990771))) (node (node (lf 30238650327047) (lf 810743601377476654) (lf 7231952420594004721684) (lf 30238650327047)) (node (lf 135801968418983) (lf 138553498763292) (lf 8560226100085774745656) (lf 135801968418983)) (node (lf 9076798002144061571270) (lf 1080981572004003916) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1720439936224313406) (lf 1130531063107223622) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 972878684850651272) (lf 16107700387) (lf 8707800033984021921814) (lf 972878684850651272)) (node (lf 4228309023) (lf 131956429013022) (lf 9076843038133824847960) (lf 4228309023)) (node (lf 6376054863) (lf 1130512367516958732) (lf 6376054863) (lf 6376054863)) (node (lf 3408175) (lf 7969669054559328321544) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2617434119) (lf 3285391) (lf 738667307118886924) (lf 2617434119)) (node (lf 3825606665) (lf 1080958478769815576) (lf 882795691481890852) (lf 3825606665)) (node (lf 1679437) (lf 1008906384169156660) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 91269867290656) (lf 16040960235) (lf 16040960235))) (node (node (lf 9530605704) (lf 138548934631452) (lf 8560117990604973473806) (lf 9530605704)) (node (lf 12282388627) (lf 7527046286976412385308) (lf 7969885243834116915238) (lf 12282388627)) (node (lf 102762974726248130400632900) (lf 15033958472) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1135041812513980596) (lf 118757658394672) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 118208171532435) (lf 131953073610798) (lf 8560226080294565445652) (lf 118208171532435)) (node (lf 466997) (lf 7895990176750040891422) (lf 9076689904751377694788) (lf 466997)) (node (lf 5973286937) (lf 138553499238486) (lf 5973286937) (lf 5973286937)) (node (lf 3178765) (lf 1130537660848177232) (lf 3178765) (lf 3178765))) (node (node (lf 846763051944411276) (lf 112161125417036) (lf 1098968476816801824) (lf 846763051944411276)) (node (lf 12953567416) (lf 963875884916981804) (lf 12953567416) (lf 12953567416)) (node (lf 123709958062288) (lf 1130494775464869902) (lf 123709958062288) (lf 123709958062288)) (node (lf 3522871) (lf 1107960283042938888) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1106053) (lf 3375437) (lf 9002758780282980319240) (lf 1106053)) (node (lf 319523) (lf 123159530078275) (lf 936856480001851424) (lf 319523)) (node (lf 117111747289221) (lf 1135024765384966188) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 1130538755930636302) (lf 1876069) (lf 1876069))) (node (node (lf 1006739467) (lf 774708756306296856) (lf 972854491231944716) (lf 1006739467)) (node (lf 90671650296583557193433100) (lf 1080963976328036376) (lf 8560172045895129923620) (lf 90671650296583557193433100)) (node (lf 8707854109071898132676) (lf 1080976072835170356) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127393965) (lf 138005219033120) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 83418980840614172431630340) (lf 131952335372318) (lf 8707538824106122330132) (lf 83418980840614172431630340)) (node (lf 134702591025301) (lf 918839887569453084) (lf 1044942872669356080) (lf 134702591025301)) (node (lf 9003002018649834406084) (lf 138552827969622) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986913337) (lf 1130531062167699512) (lf 7986913337) (lf 7986913337))) (node (node (lf 48929945346057) (lf 107214598111286) (lf 6789140491931134230550) (lf 48929945346057)) (node (lf 2056381) (lf 918839887703670814) (lf 8781587036667273412678) (lf 2056381)) (node (lf 1810635) (lf 1130512367248523272) (lf 1810635) (lf 1810635)) (node (lf 3375389) (lf 1130537662727225452) (lf 3375389) (lf 3375389)))) (node (node (node (lf 872488965) (lf 3391829) (lf 7969876220142187741192) (lf 872488965)) (node (lf 1368103) (lf 16913268899) (lf 1062963868517138464) (lf 1368103)) (node (lf 1035945575395639430) (lf 123158188638254) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547813) (lf 1044920335634071572) (lf 16443547813) (lf 16443547813))) (node (node (lf 10537246853) (lf 131951596429336) (lf 9076842996352382992396) (lf 10537246853)) (node (lf 8707709974640019669132) (lf 7896125281440327368728) (lf 9076734923155465437220) (lf 8707709974640019669132)) (node (lf 100949364644899552838074382) (lf 131954281726006) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 131957436235950) (lf 137999849750566) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 117110136348821) (lf 94568939372588) (lf 6789140490831622602772) (lf 117110136348821)) (node (lf 93696104730989123407855654) (lf 1080976071224557596) (lf 7305793459875714990136) (lf 93696104730989123407855654)) (node (lf 103367511432038939215052822) (lf 123159664312392) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7047159865) (lf 1062957274601717828) (lf 7047159865) (lf 7047159865))) (node (node (lf 101715094462613) (lf 112163273834572) (lf 9076626829067826954262) (lf 101715094462613)) (node (lf 12953559221) (lf 1135019266887221278) (lf 8707836094666878156880) (lf 12953559221)) (node (lf 6241755165) (lf 1130484879725854732) (lf 6241755165) (lf 6241755165)) (node (lf 3162407) (lf 6789068426640514777096) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074183301) (lf 3490139) (lf 9002947931467330224136) (lf 11074183301)) (node (lf 3825606695) (lf 6420178589958019465240) (lf 1108019656671526944) (lf 3825606695)) (node (lf 48933166948361) (lf 1008922876441165870) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781927) (lf 891797948437413910) (lf 16577781927) (lf 16577781927))) (node (node (lf 10671480971) (lf 89620667285532) (lf 7231862345302922264590) (lf 10671480971)) (node (lf 1071961176664260774) (lf 138554572472344) (lf 1098969576328527910) (lf 1071961176664260774)) (node (lf 16309215443) (lf 1080980471015964726) (lf 16309215443) (lf 16309215443)) (node (lf 16443662515) (lf 1130534359494672422) (lf 16443662515) (lf 16443662515))) (node (node (lf 84023517546404981246148614) (lf 107214061240366) (lf 8560117993903508357140) (lf 84023517546404981246148614)) (node (lf 9076653869361651925142) (lf 774706002158518302) (lf 9002983986652628320312) (lf 9076653869361651925142)) (node (lf 9076798002144061472918) (lf 131955623100494) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3219847) (lf 1130534361642156102) (lf 3219847) (lf 3219847))) (node (node (lf 1286299) (lf 16913006659) (lf 9076861016248450646038) (lf 1286299)) (node (lf 516127) (lf 7527055302971760164908) (lf 9076861061328427384936) (lf 516127)) (node (lf 6375989279) (lf 1044920335097200652) (lf 6375989279) (lf 6375989279)) (node (lf 3309873) (lf 9076473698983914684424) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10134560903) (lf 3252619) (lf 1044912086343483404) (lf 10134560903)) (node (lf 1400875) (lf 783709903281045528) (lf 1044925280483147812) (lf 1400875)) (node (lf 59928551661581) (lf 918839889180065844) (lf 59928551661581) (lf 59928551661581)) (node (lf 15772246187) (lf 101165472088096) (lf 15772246187) (lf 15772246187))) (node (node (lf 13959790728) (lf 783715955963707422) (lf 8560172033800502018062) (lf 13959790728)) (node (lf 31339638464533) (lf 1008900885000323100) (lf 8707800042780114944038) (lf 31339638464533)) (node (lf 102762974726246480931749908) (lf 954875284074168396) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023543) (lf 129752774836272) (lf 2023543) (lf 2023543))) (node (node (lf 118209782145159) (lf 105565196410932) (lf 9003056024455457079316) (lf 118209782145159)) (node (lf 101717107974297) (lf 864790095105261598) (lf 8781587035567761784900) (lf 101717107974297)) (node (lf 123709622509721) (lf 1130480481410842632) (lf 123709622509721) (lf 123709622509721)) (node (lf 3293453) (lf 1062968269717995608) (lf 3293453) (lf 3293453))) (node (node (lf 8117414155484147122316) (lf 963882476215304259) (lf 1071947978161569824) (lf 8117414155484147122316)) (node (lf 581699) (lf 918828887084433452) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 1130504671069667342) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522875) (lf 7231862342004387381256) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597573) (lf 3490125) (lf 891787497708060680) (lf 1597573)) (node (lf 1466531) (lf 138552692867139) (lf 1071964470836232224) (lf 1466531)) (node (lf 1026937276495052932) (lf 810743595270570030) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693637) (lf 747682760227078164) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476787339) (lf 105563317362712) (lf 8560117989505461846028) (lf 11476787339)) (node (lf 90673421238057828838834188) (lf 105563317452824) (lf 7674737337554715590692) (lf 90673421238057828838834188)) (node (lf 8707854107422429315212) (lf 1135023666410192948) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298226494919463764140) (lf 137999715532836) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117108257235091) (lf 783720904101576748) (lf 828743699054985236) (lf 117108257235091)) (node (lf 9002857885867424759956) (lf 123158188490780) (lf 936857579513495600) (lf 9002857885867424759956)) (node (lf 9003002017000365523092) (lf 112155421147208) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986815065) (lf 1130534360702631992) (lf 7986815065) (lf 7986815065))) (node (node (lf 31337759285257) (lf 954863182198366262) (lf 7969732112650693017622) (lf 31337759285257)) (node (lf 2056383) (lf 123158188507166) (lf 8707836089169320017990) (lf 2056383)) (node (lf 1827019) (lf 1044920334828765192) (lf 1827019) (lf 1827019)) (node (lf 3490077) (lf 1108016358136594459) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483134469) (lf 3539285) (lf 9002893888271801679880) (lf 2483134469)) (node (lf 127005875364007) (lf 16913399875) (lf 1062968266563715104) (lf 127005875364007)) (node (lf 57729259987013) (lf 95662746697774) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 1130537656821645332) (lf 7047274535) (lf 7047274535))) (node (node (lf 13758603405) (lf 711654507528044572) (lf 6051207674188580175886) (lf 13758603405)) (node (lf 61026184060967) (lf 123155503497240) (lf 9076770951952484466724) (lf 61026184060967)) (node (lf 184723389923404) (lf 954863182198407222) (lf 184723389923404) (lf 184723389923404)) (node (lf 132507192074449) (lf 1130511269750145062) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7822230218758660702340) (lf 963864884029186092) (lf 9002749779680795328532) (lf 7822230218758660702340)) (node (lf 101717107957927) (lf 138548934721564) (lf 8781532985775163473976) (lf 101717107957927)) (node (lf 119311441748119) (lf 16913268808) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056427) (lf 1130537660042870852) (lf 2056427) (lf 2056427))) (node (node (lf 101715094446217) (lf 116561118134339) (lf 8707745990788493377558) (lf 101715094446217)) (node (lf 12685058221) (lf 131951999172638) (lf 8781695128555888640080) (lf 12685058221)) (node (lf 15101304989) (lf 747682759690207244) (lf 15101304989) (lf 15101304989)) (node (lf 3309863) (lf 7969660047360073564168) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3162467) (lf 8707908112678497615880) (lf 1105927)) (node (lf 7046897703) (lf 711652309242986520) (lf 7305658340891777351716) (lf 7046897703)) (node (lf 57729796874249) (lf 1080981569990737966) (lf 57729796874249) (lf 57729796874249)) (node (lf 860233) (lf 1044920335768289302) (lf 860233) (lf 860233))) (node (node (lf 11745353871) (lf 963856087936163868) (lf 8560027918612425900046) (lf 11745353871)) (node (lf 8781505959233624260750) (lf 711654507863588892) (lf 8560118003799113007142) (lf 8781505959233624260750)) (node (lf 1744981) (lf 1135024766056054838) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 101165472088112) (lf 2007157) (lf 2007157))) (node (node (lf 118207768879251) (lf 95668451000366) (lf 7674728321559367811092) (lf 118207768879251)) (node (lf 1515577) (lf 1008900885134540830) (lf 9076861034940148318264) (lf 1515577)) (node (lf 5973401685) (lf 16913268814) (lf 5973401685) (lf 5973401685)) (node (lf 3449251) (lf 1130522267685158992) (lf 3449251) (lf 3449251))) (node (node (lf 1286173) (lf 10939383880) (lf 828752495148040224) (lf 1286173)) (node (lf 12819292335) (lf 7527082324569524437036) (lf 9076897092324469669996) (lf 12819292335)) (node (lf 14967038111) (lf 1130534357749841932) (lf 14967038111) (lf 14967038111)) (node (lf 3424565) (lf 828737101985218568) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208351879) (lf 3187075) (lf 6125057699778824273932) (lf 11208351879)) (node (lf 15772000427) (lf 864790094702608408) (lf 1107975676205858852) (lf 15772000427)) (node (lf 100344827939109294114947084) (lf 123158188687412) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1639370194458083372) (lf 108862053597216) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 12013707411) (lf 819741998096760862) (lf 8707754993589701623822) (lf 12013707411)) (node (lf 93089501971846011145191444) (lf 1008901984511967260) (lf 8707908129171172032550) (lf 93089501971846011145191444)) (node (lf 119311307530389) (lf 138552156880972) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986667575) (lf 134150821412912) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026202252887867526) (lf 954862082686738484) (lf 9076897043945958047764) (lf 7896026202252887867526)) (node (lf 864792845495992472) (lf 1008905283181117470) (lf 8707836088069808390212) (lf 864792845495992472)) (node (lf 1008925627905638552) (lf 1130485978969063432) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3260687) (lf 1130538760896692312) (lf 3260687) (lf 3260687))) (node (node (lf 86441664369572614550798350) (lf 131955086164035) (lf 118753161773088) (lf 86441664369572614550798350)) (node (lf 1630403) (lf 131952938647596) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 1130512367651176462) (lf 1876163) (lf 1876163)) (node (lf 3195205) (lf 8560027915313891016712) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597575) (lf 3440975) (lf 7231952413996934955016) (lf 1597575)) (node (lf 99517413499013) (lf 131955757965398) (lf 972886377069330464) (lf 99517413499013)) (node (lf 98530627489893313900199942) (lf 819750794525327406) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906709733) (lf 1130504671472320532) (lf 15906709733) (lf 15906709733))) (node (node (lf 42334217805837) (lf 918817891968114712) (lf 8560172032700990390284) (lf 42334217805837)) (node (lf 130303739125901) (lf 131954281480216) (lf 8781541981979301953572) (lf 130303739125901)) (node (lf 44535523106831) (lf 131956429193268) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927759) (lf 1130512369127571492) (lf 7449927759) (lf 7449927759))) (node (node (lf 86321931657349) (lf 105564660326444) (lf 972858889278324756) (lf 86321931657349)) (node (lf 1499191) (lf 954848888547246108) (lf 1044949469739221040) (lf 1499191)) (node (lf 48934106488855) (lf 117653516173384) (lf 48934106488855) (lf 48934106488855)) (node (lf 958553) (lf 1130512371275055172) (lf 958553) (lf 958553))) (node (node (lf 48930482233353) (lf 123157516673078) (lf 9076536757075279380502) (lf 48930482233353)) (node (lf 1400987) (lf 86866653675550) (lf 8707908146763358076998) (lf 1400987)) (node (lf 2056403) (lf 1071941932593037320) (lf 2056403) (lf 2056403)) (node (lf 3440927) (lf 7231763262812585050120) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630814725) (lf 3473751) (lf 8560181037701221892104) (lf 4630814725)) (node (lf 1035927981531652258) (lf 6420169582758764707864) (lf 1062977062656868384) (lf 1035927981531652258)) (node (lf 44535120453641) (lf 131953072865326) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040927463) (lf 747682760361295894) (lf 16040927463) (lf 16040927463))) (node (node (lf 7527046286980775231620) (lf 878300893853155356) (lf 882783596853854222) (lf 7527046286980775231620)) (node (lf 91276186993368266130636814) (lf 1008922874964770840) (lf 9076843009546522525732) (lf 91276186993368266130636814)) (node (lf 15101206733) (lf 138550679502902) (lf 15101206733) (lf 15101206733)) (node (lf 1085498367919587536) (lf 1130517866820010022) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 30238650343447) (lf 131952939393068) (lf 9002758786880050085908) (lf 30238650343447)) (node (lf 135802505339063) (lf 1008923974744850460) (lf 7969885253729721565240) (lf 135802505339063)) (node (lf 119311441649815) (lf 7896161338824648720460) (lf 119311441649815) (lf 119311441649815)) (node (lf 1139548161054572732) (lf 1130517868967493702) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 828746454143238280) (lf 15033958435) (lf 8560181045397803286550) (lf 828746454143238280)) (node (lf 16980091053) (lf 1080980469405351966) (lf 9076861048134287851600) (lf 16980091053)) (node (lf 16980353229) (lf 828747552983023628) (lf 16980353229) (lf 16980353229)) (node (lf 3440941) (lf 6789077433839769534472) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4764803079) (lf 3309933) (lf 9003074032256896827400) (lf 4764803079)) (node (lf 7046832165) (lf 1134993977716752408) (lf 8707610890496253411364) (lf 7046832165)) (node (lf 5302231115) (lf 138554572652590) (lf 5302231115) (lf 5302231115)) (node (lf 15638249700) (lf 1098963531296833558) (lf 15638249700) (lf 15638249700))) (node (node (lf 9597722761) (lf 131952335355932) (lf 9076536752677232869390) (lf 9597722761)) (node (lf 3691421747) (lf 1134993977985187868) (lf 8560172046994641551398) (lf 3691421747)) (node (lf 48933972254741) (lf 112163071557704) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664461525) (lf 108862053597232) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 100615582834823) (lf 963865983540813870) (lf 7674737328758622568468) (lf 100615582834823)) (node (lf 3825655833) (lf 864786796570329118) (lf 8560181070686570725444) (lf 3825655833)) (node (lf 5973401625) (lf 1135024768069320788) (lf 5973401625) (lf 5973401625)) (node (lf 3383707) (lf 1130533262801600592) (lf 3383707) (lf 3383707))) (node (node (lf 85837127663781805736280084) (lf 15033983048) (lf 972867685371379744) (lf 85837127663781805736280084)) (node (lf 106115624304824) (lf 819749695013699628) (lf 106115624304824) (lf 106115624304824)) (node (lf 1013431976714764496) (lf 85221680873486) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3408183) (lf 972852292208558088) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13356032135) (lf 3383707) (lf 7305649320498383061004) (lf 13356032135)) (node (lf 1417261) (lf 7822230218754297856024) (lf 7969822192339821985828) (lf 1417261)) (node (lf 114912724082829) (lf 98961281581108) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127639725) (lf 127553751547936) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1220629) (lf 107212987498526) (lf 9076842997451894620174) (lf 1220629)) (node (lf 93091568025198314593222676) (lf 1080962877084827676) (lf 891813885987192880) (lf 93091568025198314593222676)) (node (lf 134705007239381) (lf 16107700302) (lf 134705007239381) (lf 134705007239381)) (node (lf 135805928259798) (lf 882806692436803640) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 18143619768341) (lf 123158390014004) (lf 891795194289324054) (lf 18143619768341)) (node (lf 499755) (lf 7527091324072197799966) (lf 8781695121958818873412) (lf 499755)) (node (lf 778333) (lf 1130494775062216712) (lf 778333) (lf 778333)) (node (lf 3195157) (lf 1130534363923857512) (lf 3195157) (lf 3195157))) (node (node (lf 999903581552459926) (lf 117653516173379) (lf 135247849455648) (lf 999903581552459926)) (node (lf 46734412161093) (lf 7896125292435443646508) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 1044920335231418382) (lf 1892547) (lf 1892547)) (node (lf 3342661) (lf 747672308155727880) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90119) (lf 3293511) (lf 7969741112153366380552) (lf 90119)) (node (lf 1297054836638056472) (lf 16913031246) (lf 1071957873766367264) (lf 1297054836638056472)) (node (lf 97926681115941660810297348) (lf 1008922876306948140) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 1130534357884059662) (lf 1990851) (lf 1990851))) (node (node (lf 10268778631) (lf 3539327) (lf 9002749775282748817420) (lf 10268778631)) (node (lf 59926672416805) (lf 819738699897421848) (lf 7305793448880598712356) (lf 59926672416805)) (node (lf 130306155323533) (lf 138550545285172) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091565) (lf 138004682096672) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 46732801187861) (lf 963857187447791646) (lf 6051207677487115059220) (lf 46732801187861)) (node (lf 103916265447589) (lf 1008906382558543900) (lf 891820483057057840) (lf 103916265447589)) (node (lf 134705007206597) (lf 138552693751892) (lf 134705007206597) (lf 134705007206597)) (node (lf 974965) (lf 1130517868027969592) (lf 974965) (lf 974965))) (node (node (lf 31338296188951) (lf 105565330628662) (lf 1107967979624333334) (lf 31338296188951)) (node (lf 1548467) (lf 1080963976730689566) (lf 7969930297422576746566) (lf 1548467)) (node (lf 12765570287955020955674) (lf 882790748243132424) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3375385) (lf 1071986464089030764) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1597587) (lf 3244369) (lf 8781478916191355863048) (lf 1597587)) (node (lf 1026915284114751620) (lf 16107962531) (lf 1107994367903711264) (lf 1026915284114751620)) (node (lf 126458200121538) (lf 105564793798702) (lf 126458200121538) (lf 126458200121538)) (node (lf 15906676933) (lf 936833944576983060) (lf 15906676933) (lf 15906676933))) (node (node (lf 10537246859) (lf 123155503407128) (lf 9076689873965052117004) (lf 10537246859)) (node (lf 1062952877763674276) (lf 123155503448088) (lf 8707800041680603316260) (lf 1062952877763674276)) (node (lf 100948774286038799349235726) (lf 954868686333313078) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 131957436268774) (lf 1071946881670430756) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 117110136316053) (lf 918828887084204067) (lf 1107966880112705556) (lf 117110136316053)) (node (lf 65424633258023) (lf 918820091125661724) (lf 1071984262045827120) (lf 65424633258023)) (node (lf 103366625961301253300994070) (lf 123159530078280) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 860249) (lf 1130522266879852612) (lf 860249) (lf 860249))) (node (node (lf 84628054252200188107210760) (lf 12885491779) (lf 7305739397988488773654) (lf 84628054252200188107210760)) (node (lf 4094074925) (lf 138549068890142) (lf 9076870049835984470086) (lf 4094074925)) (node (lf 1810525) (lf 698136016963354636) (lf 1810525) (lf 1810525)) (node (lf 3277089) (lf 666607513789169672) (lf 3277089) (lf 3277089)))) (node (node (node (lf 10000375941) (lf 3391835) (lf 7969930263337716285448) (lf 10000375941)) (node (lf 3825524773) (lf 1080949682676662296) (lf 1108015258624950304) (lf 3825524773)) (node (lf 57729796874309) (lf 963865983540903982) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 1130504671606538262) (lf 16040911047) (lf 16040911047))) (node (node (lf 9961593097067773902854) (lf 85766739353628) (lf 6125057700878335901710) (lf 9961593097067773902854)) (node (lf 131403384938639) (lf 1135024764042788888) (lf 936839987327270950) (lf 131403384938639)) (node (lf 7718215763) (lf 123157516763190) (lf 7718215763) (lf 7718215763)) (node (lf 7986913395) (lf 1062940781927301158) (lf 7986913395) (lf 7986913395))) (node (node (lf 47832447049751) (lf 819750800632234030) (lf 7305739396888977145876) (lf 47832447049751)) (node (lf 135801968320663) (lf 138554572505116) (lf 9002947957855609290808) (lf 135801968320663)) (node (lf 8191327264458147414166) (lf 131956429389900) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162371) (lf 1062958374113345606) (lf 3162371) (lf 3162371))) (node (node (lf 1269787) (lf 16107700291) (lf 9076734915458884042774) (lf 1269787)) (node (lf 516151) (lf 138553498779678) (lf 9076861052532334362712) (lf 516151)) (node (lf 778327) (lf 936833944040112140) (lf 778327) (lf 778327)) (node (lf 3457327) (lf 8559964864919107715080) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764917767) (lf 3309935) (lf 76969035431948) (lf 4764917767)) (node (lf 7046897713) (lf 1135001674298261528) (lf 891802890870849572) (lf 7046897713)) (node (lf 59928820162629) (lf 1080963978207084596) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 137999849668640) (lf 15906726091) (lf 15906726091))) (node (node (lf 114358739894408) (lf 138551552606236) (lf 7305793436785970806798) (lf 114358739894408)) (node (lf 16308953267) (lf 774704903049543708) (lf 8560181054193896308774) (lf 16308953267)) (node (lf 102762089264516544363790356) (lf 16107700296) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1135041812513849524) (lf 138003205521456) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 100615985488007) (lf 138550143377454) (lf 8707800032884510294036) (lf 100615985488007)) (node (lf 3825639449) (lf 1008901984646184990) (lf 7969930296323065118788) (lf 3825639449)) (node (lf 12691760790363645214744) (lf 138554572980310) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3195149) (lf 1130538760359821392) (lf 3195149) (lf 3195149))) (node (node (lf 990878240020267148) (lf 112155421147203) (lf 1107975676205760544) (lf 990878240020267148)) (node (lf 12953551032) (lf 123158188621868) (lf 12953551032) (lf 12953551032)) (node (lf 123709823844560) (lf 85221681004558) (lf 123709823844560) (lf 123709823844560)) (node (lf 3359035) (lf 6125057697579801018376) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 9076545756577952743432) (lf 1138821)) (node (lf 1351843) (lf 123159530987604) (lf 972885277557686304) (lf 1351843)) (node (lf 1026937276964839618) (lf 131956429127724) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7315726437) (lf 698140415546802196) (lf 7315726437) (lf 7315726437))) (node (node (lf 9597722763) (lf 783715955561054232) (lf 1044912086343614476) (lf 9597722763)) (node (lf 90673421238059478307651620) (lf 1135007171856482328) (lf 8707745998485074772004) (lf 90673421238059478307651620)) (node (lf 8117504253868195217548) (lf 123157382545460) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298240007368016167116) (lf 747687708499165220) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 83418980840616371656237060) (lf 131951999082526) (lf 738671705165398036) (lf 83418980840616371656237060)) (node (lf 134702322458773) (lf 105563585888284) (lf 1071964470836232240) (lf 134702322458773)) (node (lf 8117540287063797563540) (lf 16107962560) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 974953) (lf 1062950677531951160) (lf 974953) (lf 974953))) (node (node (lf 18143619751945) (lf 918834390481076278) (lf 7231862349700968775702) (lf 18143619751945)) (node (lf 1564851) (lf 105563720106014) (lf 9002947965552190685254) (lf 1564851)) (node (lf 2056413) (lf 1130517864806744072) (lf 2056413) (lf 2056413)) (node (lf 3391773) (lf 1108015261108060268) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409359877) (lf 3424597) (lf 8560172030501967134728) (lf 1409359877)) (node (lf 3691372583) (lf 16913268803) (lf 1071971067906097184) (lf 3691372583)) (node (lf 1035945575395639430) (lf 131954281660462) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15369543845) (lf 1130531059751780372) (lf 15369543845) (lf 15369543845))) (node (node (lf 11610988677) (lf 138549405089816) (lf 9076861010750892507148) (lf 11610988677)) (node (lf 1062952877763625100) (lf 1008918476918194200) (lf 8560262117887677497380) (lf 1062952877763625100)) (node (lf 1712209) (lf 138551351492662) (lf 1712209) (lf 1712209)) (node (lf 131407344877742) (lf 828753601303609382) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 6641530511650192507012) (lf 107213927071788) (lf 7305649324896429572116) (lf 6641530511650192507012)) (node (lf 93696104730989123407855638) (lf 1135019266753003548) (lf 7674728341350577111096) (lf 93696104730989123407855638)) (node (lf 103367511432038389123694614) (lf 131955757334600) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13872483031964266987576) (lf 1130533261996294212) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 101715094462601) (lf 12886237262) (lf 7305793441184017317910) (lf 101715094462601)) (node (lf 12953559213) (lf 954849988058923038) (lf 9002983999846767853648) (lf 12953559213)) (node (lf 15101305045) (lf 85221546655756) (lf 15101305045) (lf 15101305045)) (node (lf 3211559) (lf 7231790284410349322248) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221666949) (lf 3539291) (lf 9076734907762302648328) (lf 13221666949)) (node (lf 3288653833) (lf 6715326495137909162008) (lf 747687701318516772) (lf 3288653833)) (node (lf 57729259970569) (lf 1080980470479093806) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 1130512368188047382) (lf 15503777959) (lf 15503777959))) (node (node (lf 11745222795) (lf 85767142006812) (lf 7305649321597894688782) (lf 11745222795)) (node (lf 1071952929991475342) (lf 6346391615862070296604) (lf 1107976775717486630) (lf 1071952929991475342)) (node (lf 14430134419) (lf 1135023666544410678) (lf 14430134419) (lf 14430134419)) (node (lf 16577880275) (lf 1098969578946330662) (lf 16577880275) (lf 16577880275))) (node (node (lf 84023517546408279781031942) (lf 918829992434565166) (lf 8707691946493453205524) (lf 84023517546408279781031942)) (node (lf 9076626847213796245654) (lf 7527046288075924013086) (lf 9076770962947600744504) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 131955757334606) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260675) (lf 1130537660177088582) (lf 3260675) (lf 3260675))) (node (node (lf 1302683) (lf 16913031360) (lf 9076897045045469675542) (lf 1302683)) (node (lf 12953575607) (lf 783720898397323308) (lf 9076870068527682142312) (lf 12953575607)) (node (lf 778271) (lf 1130531059214909452) (lf 778271) (lf 778271)) (node (lf 3326257) (lf 738665108095631368) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11208302727) (lf 3375481) (lf 1062926485121400844) (lf 11208302727)) (node (lf 3154485291) (lf 1008901984243531800) (lf 1062939679261065252) (lf 3154485291)) (node (lf 100344827939109294114947140) (lf 105565196501044) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9224444023324234301610) (lf 107756703186971) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1204243) (lf 810737553727979550) (lf 8781532962685419290638) (lf 1204243)) (node (lf 64325255864357) (lf 1080958479038251036) (lf 8560262118987189125158) (lf 64325255864357)) (node (lf 102762974726248130400518164) (lf 963882483328925772) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986896983) (lf 138004547862576) (lf 7986896983) (lf 7986896983))) (node (node (lf 6715326495144419672198) (lf 98960878886964) (lf 9076843000750429503508) (lf 6715326495144419672198)) (node (lf 106115288719513) (lf 810734799177547806) (lf 9002947964452679057476) (lf 106115288719513)) (node (lf 123709622493337) (lf 698136016694919176) (lf 123709622493337) (lf 123709622493337)) (node (lf 3162383) (lf 1130533263338471512) (lf 3162383) (lf 3162383))) (node (node (lf 1302559) (lf 123158993854540) (lf 1107976775717404704) (lf 1302559)) (node (lf 614467) (lf 954857684640268332) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 882790748645785614) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 7305649318299359805448) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3539277) (lf 936823494652854280) (lf 1138823)) (node (lf 1351717) (lf 138552693776468) (lf 1098986069003108384) (lf 1351717)) (node (lf 8412670172895966150788) (lf 1008905284254859310) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564549) (lf 1130494775867523092) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624270987) (lf 107215269855256) (lf 8707691942095406694412) (lf 13624270987)) (node (lf 90673421238059478307602444) (lf 954868684320047128) (lf 7969885242734605287460) (lf 90673421238059478307602444)) (node (lf 8707854109071898083468) (lf 1008923976355463220) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298240007367613317292) (lf 828752501791981604) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 99516339626131) (lf 878297596391964716) (lf 882786895388737556) (lf 99516339626131)) (node (lf 9002839869819446395028) (lf 131954281512988) (lf 972886377069330480) (lf 9002839869819446395028)) (node (lf 9003002018649834291348) (lf 954875276826345544) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986815033) (lf 1130537659237564472) (lf 7986815033) (lf 7986815033))) (node (node (lf 48929945329673) (lf 963870386754863158) (lf 8560027923010472411158) (lf 48929945329673)) (node (lf 1466539) (lf 131954281529374) (lf 8781623065464292442182) (lf 1466539)) (node (lf 2056415) (lf 1130531058946473992) (lf 2056415) (lf 2056415)) (node (lf 3522845) (lf 1108016360619688046) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3359063) (lf 9076680864566774104072) (lf 4630618117)) (node (lf 127005338427527) (lf 16913400003) (lf 1071975465952673824) (lf 127005338427527)) (node (lf 40136939708425) (lf 954858784151896110) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927751) (lf 85222217744406) (lf 7449927751) (lf 7449927751))) (node (node (lf 13758734477) (lf 878296495806578716) (lf 738668406630514702) (lf 13758734477)) (node (lf 61026184060943) (lf 131951596519448) (lf 8707908128071660404772) (lf 61026184060943)) (node (lf 184723389923400) (lf 963870381587365942) (lf 184723389923400) (lf 184723389923400)) (node (lf 132507057856721) (lf 891803996086911014) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7822230220957683957892) (lf 123156846370860) (lf 9076536755975767752724) (lf 7822230220957683957892)) (node (lf 135802102669491) (lf 1008922875233206300) (lf 9002893914660080746552) (lf 135802102669491)) (node (lf 122610110881991) (lf 16913399880) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104664527037) (lf 1107993270875504708) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 119307280490633) (lf 116561320345684) (lf 9076680872263355498518) (lf 119307280490633)) (node (lf 12685058205) (lf 138549068939294) (lf 9003056057440805912656) (lf 12685058205)) (node (lf 14832804045) (lf 1130494775330652172) (lf 14832804045) (lf 14832804045)) (node (lf 3326247) (lf 8559955857719852957704) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1006706695) (lf 3309923) (lf 8781695088973470040072) (lf 1006706695)) (node (lf 7046750217) (lf 7895918115857467949080) (lf 7674593222366639472676) (lf 7046750217)) (node (lf 57730333745161) (lf 1135024765519183918) (lf 57730333745161) (lf 57730333745161)) (node (lf 131957033582820) (lf 1130531059885998102) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 96217938911371) (lf 123156242333724) (lf 8707601871202370748430) (lf 96217938911371)) (node (lf 3288719405) (lf 7895918118056491204636) (lf 9076626837863919976486) (lf 3288719405)) (node (lf 46734814781461) (lf 131956429209654) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852433461) (lf 138001057775664) (lf 7852433461) (lf 7852433461))) (node (node (lf 87421443301511) (lf 107214061289518) (lf 7969876226739257507860) (lf 87421443301511)) (node (lf 3825655861) (lf 1080958479172468766) (lf 9076897063737167347768) (lf 3825655861)) (node (lf 48934106603545) (lf 16913399886) (lf 48934106603545) (lf 48934106603545)) (node (lf 3482023) (lf 1044949473161969744) (lf 3482023) (lf 3482023))) (node (node (lf 18143888187405) (lf 116553870278723) (lf 882795691481792544) (lf 18143888187405)) (node (lf 12819292319) (lf 7822230229749414133804) (lf 12819292319) (lf 12819292319)) (node (lf 123160269340830) (lf 1098963530625744908) (lf 123160269340830) (lf 123160269340830)) (node (lf 3506485) (lf 882780298318970888) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13355835527) (lf 3219847) (lf 738667307924226060) (lf 13355835527)) (node (lf 11745452171) (lf 810731500642664472) (lf 7231952429390097743908) (lf 11745452171)) (node (lf 100344827939107644646129676) (lf 131954281709620) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104396091627) (lf 138001997414432) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14161191059) (lf 105563720015902) (lf 9002902898769591320590) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 1080959578549895196) (lf 9003056034351061729318) (lf 93091568025198314593337380)) (node (lf 134704470319301) (lf 116561118134350) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986667575) (lf 138005084799024) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026205551489900678) (lf 963869287243235380) (lf 738672804677025814) (lf 7896026205551489900678)) (node (lf 101717040857240) (lf 1080962877219045406) (lf 9002983993249698086980) (lf 101717040857240)) (node (lf 119311374647448) (lf 85221278220296) (lf 119311374647448) (lf 119311374647448)) (node (lf 3293455) (lf 1062977065811017832) (lf 3293455) (lf 3293455))) (node (node (lf 86441664369572064459407374) (lf 138552155930691) (lf 127550328537120) (lf 86441664369572064459407374)) (node (lf 1663171) (lf 138550008414252) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 936833944174329870) (lf 1876131) (lf 1876131)) (node (lf 3227973) (lf 8707601867903835865096) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204363) (lf 3457359) (lf 7305739390291907379208) (lf 1204363)) (node (lf 125906229502117) (lf 131955757334595) (lf 1044943972181000224) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 819750794927980590) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443580645) (lf 882790749048438804) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887652997285959254020) (lf 918841536568459288) (lf 9076680866765797359628) (lf 9887652997285959254020)) (node (lf 130304812884133) (lf 138551351246872) (lf 9002902910864219226148) (lf 130304812884133)) (node (lf 61028331806735) (lf 138553498959924) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449731119) (lf 936838892849070116) (lf 7449731119) (lf 7449731119))) (node (node (lf 99516339658901) (lf 107215270019116) (lf 1044916484389994516) (lf 99516339658901)) (node (lf 31339772698647) (lf 963856087936204828) (lf 1044953867785797680) (lf 31339772698647)) (node (lf 65426915254295) (lf 15033024584) (lf 65426915254295) (lf 65426915254295)) (node (lf 958521) (lf 936856485035114564) (lf 958521) (lf 958521))) (node (node (lf 48932092911641) (lf 123158390030390) (lf 7305658333195195957270) (lf 48932092911641)) (node (lf 2056363) (lf 954849988058873886) (lf 8781695123058330501190) (lf 2056363)) (node (lf 1728667) (lf 1130534357481406472) (lf 1728667) (lf 1728667)) (node (lf 3473695) (lf 8559928836122088685576) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9463472261) (lf 3490135) (lf 8707754990291166740488) (lf 9463472261)) (node (lf 1035923583015338118) (lf 864776900562878488) (lf 1071984262045827104) (lf 1035923583015338118)) (node (lf 57730333745223) (lf 138550142631982) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577798375) (lf 1130494776001740822) (lf 16577798375) (lf 16577798375))) (node (node (lf 1171471) (lf 819744752848519196) (lf 891790796242812942) (lf 1171471)) (node (lf 91277957943850287122169894) (lf 1080980469002698776) (lf 9076861023945032040484) (lf 91277957943850287122169894)) (node (lf 16174948557) (lf 7822338321638029361206) (lf 16174948557) (lf 16174948557)) (node (lf 132507124990160) (lf 972868789379727398) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 47830836387863) (lf 131954482970668) (lf 9076545763175022510100) (lf 47830836387863)) (node (lf 101717107859607) (lf 1080981568782778396) (lf 8560181064089500958776) (lf 101717107859607)) (node (lf 135804250415255) (lf 1008922878454431820) (lf 135804250415255) (lf 135804250415255)) (node (lf 1139548160517701820) (lf 972886381565771846) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 972861642219094152) (lf 15033958563) (lf 8707754997987748134934) (lf 972861642219094152)) (node (lf 16980091037) (lf 1135023664933797918) (lf 9076897076931306881104) (lf 16980091037)) (node (lf 14832738461) (lf 882790748511567884) (lf 14832738461) (lf 14832738461)) (node (lf 3457325) (lf 7231799291609604079624) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1543626759) (lf 3342701) (lf 9076861008551869251592) (lf 1543626759)) (node (lf 3825508361) (lf 864785696656031768) (lf 9002758795676143108132) (lf 3825508361)) (node (lf 15772262603) (lf 864791196093300788) (lf 15772262603) (lf 15772262603)) (node (lf 16108036326) (lf 1130537656955863062) (lf 16108036326) (lf 16108036326))) (node (node (lf 14026924173) (lf 131951864864796) (lf 7969741115451901263886) (lf 14026924173)) (node (lf 12282405043) (lf 6420241642551826022428) (lf 8707745999584586399782) (lf 12282405043)) (node (lf 64327403610133) (lf 12885540936) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104664461493) (lf 138001997414448) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118207768879239) (lf 123156980588590) (lf 7969885233938512265236) (lf 118207768879239)) (node (lf 466999) (lf 783713201413275678) (lf 8707755023276515573828) (lf 466999)) (node (lf 5973385289) (lf 138553499222100) (lf 5973385289) (lf 5973385289)) (node (lf 3178761) (lf 1071971070926241872) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663781805736280076) (lf 16107724872) (lf 1044925280483049504) (lf 85837127663781805736280076)) (node (lf 106115624304824) (lf 1008906383632285740) (lf 106115624304824) (lf 106115624304824)) (node (lf 1013431976714764496) (lf 137998239006734) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3424567) (lf 1044909887320227848) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7305658333200028598407) (lf 3408255) (lf 7674584201973245181964) (lf 7305658333200028598407)) (node (lf 26941055131685) (lf 1008905282778464280) (lf 8560118002699601379364) (lf 26941055131685)) (node (lf 130305886871749) (lf 954862082686779444) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091621) (lf 138004279394336) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 29138736029715) (lf 918821190502998046) (lf 8781713106670514438158) (lf 29138736029715)) (node (lf 101716973740197) (lf 1135006072613273628) (lf 936849882931986480) (lf 101716973740197)) (node (lf 121510599237781) (lf 16913006670) (lf 121510599237781) (lf 121510599237781)) (node (lf 135805928259766) (lf 1130511270958104632) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 13745439023113) (lf 131953476263988) (lf 972859988789952534) (lf 13745439023113)) (node (lf 516147) (lf 819741998834958366) (lf 9003056050843736145988) (lf 516147)) (node (lf 761939) (lf 85221278351368) (lf 761939) (lf 761939)) (node (lf 3277077) (lf 1099005862830047336) (lf 3277077) (lf 3277077))) (node (node (lf 999903581552459918) (lf 15033024579) (lf 882806686598234144) (lf 999903581552459918)) (node (lf 55531042086981) (lf 1080976072298299436) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892515) (lf 1130531059349127182) (lf 1892515) (lf 1892515)) (node (lf 3162439) (lf 6789149491433807593480) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155659) (lf 3342663) (lf 8560036922513145774088) (lf 155659)) (node (lf 158331889238040) (lf 963886874261880899) (lf 1107986671322202144) (lf 158331889238040)) (node (lf 97926681115943859833552900) (lf 1135023665873322028) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 1130537656418992142) (lf 1990819) (lf 1990819))) (node (node (lf 10268778629) (lf 107212852977692) (lf 9076536751577721241612) (lf 10268778629)) (node (lf 59926672416781) (lf 819738700300075032) (lf 7674728330355460833316) (lf 59926672416781)) (node (lf 130306960629957) (lf 7822338320538517733428) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057627309) (lf 138005084799008) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 83418980732527781374738436) (lf 123155906060318) (lf 6789077440436839301140) (lf 83418980732527781374738436)) (node (lf 101716973625493) (lf 1080963976596471836) (lf 936856480001851440) (lf 101716973625493)) (node (lf 121510330671253) (lf 123159665180758) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986913385) (lf 1130522266074546232) (lf 7986913385) (lf 7986913385))) (node (node (lf 48930482233367) (lf 100066497462326) (lf 6125057705276382412822) (lf 48930482233367)) (node (lf 1548459) (lf 1135007172259135518) (lf 8560226107782356140102) (lf 1548459)) (node (lf 1827037) (lf 1130511267736879112) (lf 1827037) (lf 1827037)) (node (lf 3408153) (lf 1130534364192292972) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7158066364012550996100) (lf 3342673) (lf 7305793433487435923464) (lf 7158066364012550996100)) (node (lf 1026919682161262724) (lf 16107962435) (lf 972891874627551264) (lf 1026919682161262724)) (node (lf 117661100425350) (lf 918839888777412654) (lf 117661100425350) (lf 117661100425350)) (node (lf 15906676901) (lf 1130517865612050452) (lf 15906676901) (lf 15906676901))) (node (node (lf 11610988683) (lf 123158389784600) (lf 8560262104693537964044) (lf 11610988683)) (node (lf 1062944631225090188) (lf 131951596470296) (lf 8781587017975575740452) (lf 1062944631225090188)) (node (lf 100949364644900102929465358) (lf 963875885588070454) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080995317913796782) (lf 1107975678689460260) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 99516339626117) (lf 918828892922937388) (lf 6125057704176870785044) (lf 99516339626117)) (node (lf 65424633159703) (lf 7822338307344378200092) (lf 1071986461069115440) (lf 65424633159703)) (node (lf 103367511432038939215151126) (lf 131955623100488) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 860217) (lf 1044942876092203076) (lf 860217) (lf 860217))) (node (node (lf 84628054252200188107194376) (lf 13087801416) (lf 8560117995003019984918) (lf 84628054252200188107194376)) (node (lf 4094074909) (lf 1008918477320847390) (lf 9076897071433748742214) (lf 4094074909)) (node (lf 6241820749) (lf 1130481581190922252) (lf 6241820749) (lf 6241820749)) (node (lf 3309861) (lf 6051198663690790535176) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074117765) (lf 3440987) (lf 8560226073697495678984) (lf 11074117765)) (node (lf 2617548809) (lf 1134992878205108248) (lf 1099009158747635744) (lf 2617548809)) (node (lf 44535120437257) (lf 123156979892270) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 882790749182656534) (lf 16040911015) (lf 16040911015))) (node (node (lf 9961593105863866925062) (lf 918820090991370268) (lf 738668407435853838) (lf 9961593105863866925062)) (node (lf 131404458745999) (lf 131956428963864) (lf 972868784883105830) (lf 131404458745999)) (node (lf 14430150867) (lf 131953609785398) (lf 14430150867) (lf 14430150867)) (node (lf 16577896691) (lf 1130533259983028262) (lf 16577896691) (lf 16577896691))) (node (node (lf 84022336846697872777953286) (lf 105564794544174) (lf 7674674278363839266836) (lf 84022336846697872777953286)) (node (lf 7010591510958326464662) (lf 6420241643651337650206) (lf 9076734934150581715000) (lf 7010591510958326464662)) (node (lf 9076798002144061571222) (lf 138553499156556) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3187075) (lf 1130533262130511942) (lf 3187075) (lf 3187075))) (node (node (lf 237595) (lf 16107724992) (lf 8560262110191096102934) (lf 237595)) (node (lf 4228243487) (lf 138554572521502) (lf 9076870059731589120088) (lf 4228243487)) (node (lf 6376054815) (lf 1130517865075179532) (lf 6376054815) (lf 6376054815)) (node (lf 3506479) (lf 8707538817509052563464) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4765048839) (lf 3342703) (lf 936825693675978764) (lf 4765048839)) (node (lf 7046832137) (lf 864786796167675928) (lf 936838887815643172) (lf 7046832137)) (node (lf 44535388872717) (lf 1135007173735530548) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 10402267168) (lf 15906726059) (lf 15906726059))) (node (node (lf 13959807116) (lf 774708756708950046) (lf 7674728318260832927758) (lf 13959807116)) (node (lf 8929043885775664726162) (lf 7822194192156302082076) (lf 9076689888258703278118) (lf 8929043885775664726162)) (node (lf 102762974726248130400632852) (lf 16913006664) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1103514964915290292) (lf 127553751547952) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118208171532423) (lf 138550142591022) (lf 9002947938064399990804) (lf 118208171532423)) (node (lf 466969) (lf 1080959578684112926) (lf 8560226106682844512324) (lf 466969)) (node (lf 123709622509781) (lf 16913400032) (lf 123709622509781) (lf 123709622509781)) (node (lf 3244301) (lf 1044953871208480856) (lf 3244301) (lf 3244301))) (node (node (lf 990895282651873428) (lf 112163272900684) (lf 91262686642208) (lf 990895282651873428)) (node (lf 1597507) (lf 131954281644076) (lf 1597507) (lf 1597507)) (node (lf 843877) (lf 137998239137806) (lf 843877) (lf 843877)) (node (lf 3391803) (lf 738665108900970504) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3440973) (lf 828737101985349640) (lf 1204357)) (node (lf 1368227) (lf 131955623100483) (lf 1044942872669356064) (lf 1368227)) (node (lf 954875284410613892) (lf 138553498894380) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7852597349) (lf 85222083526676) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476770955) (lf 819744752580083736) (lf 1071933684510490636) (lf 11476770955)) (node (lf 90673421184014633310388236) (lf 105563317403672) (lf 9002893903664964468772) (lf 90673421184014633310388236)) (node (lf 8707800064226900869260) (lf 131953475567668) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8855504637150434525356) (lf 1130494776941264932) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 86321931657363) (lf 138549405138974) (lf 747678904554356756) (lf 86321931657363)) (node (lf 6936804533563976614036) (lf 954868684588482588) (lf 1098986069003108400) (lf 6936804533563976614036)) (node (lf 9003002018649834406036) (lf 16913268928) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 974937) (lf 1130533261190987832) (lf 974937) (lf 974937))) (node (node (lf 31338296188949) (lf 100066497511478) (lf 7305649325995941199894) (lf 31338296188949)) (node (lf 1564843) (lf 954868684722700318) (lf 9076734941847163109446) (lf 1564843)) (node (lf 1810587) (lf 972862740790706184) (lf 1810587) (lf 1810587)) (node (lf 3440925) (lf 1130538762238869612) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630585349) (lf 3473749) (lf 8707745983091911983112) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 16913268931) (lf 1107999865461932064) (lf 88859811120685952352403462)) (node (lf 44535120453701) (lf 138551351427118) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 1062934734143586324) (lf 1892455) (lf 1892455))) (node (node (lf 13758472325) (lf 138548666195992) (lf 9076870017950147264524) (lf 13758472325)) (node (lf 1433647) (lf 1080976070956122136) (lf 8707836070477622345764) (lf 1433647)) (node (lf 44535523156041) (lf 918834384642572342) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192107241) (lf 1130504672680280102) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7822122132367603810436) (lf 954857684640227372) (lf 7674584206371291693076) (lf 7822122132367603810436)) (node (lf 93696104703966975552176150) (lf 123155771932700) (lf 7969876246530466807864) (lf 93696104703966975552176150)) (node (lf 119311441748167) (lf 138552827101256) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072827) (lf 1071964473856475204) (lf 2072827) (lf 2072827))) (node (node (lf 119307280507017) (lf 12885540931) (lf 7674728322658879438870) (lf 119307280507017)) (node (lf 12953559197) (lf 963857187447881758) (lf 9076770976141740277840) (lf 12953559197)) (node (lf 15101305037) (lf 137998104789004) (lf 15101305037) (lf 15101305037)) (node (lf 3227943) (lf 7305577260705321746440) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 8560262102494514708488) (lf 13221798021)) (node (lf 7046832167) (lf 864778000074522648) (lf 6789149506826970382372) (lf 7046832167)) (node (lf 57730333810761) (lf 1135023666007539758) (lf 57730333810761) (lf 57730333810761)) (node (lf 9076870068535266164902) (lf 1130517865746268182) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10671480967) (lf 954848888547205148) (lf 7674584203072756809742) (lf 10671480967)) (node (lf 1071961176664260750) (lf 6420178592157042720796) (lf 7231952430489609371686) (lf 1071961176664260750)) (node (lf 16309182611) (lf 1008923976489680950) (lf 16309182611) (lf 16309182611)) (node (lf 16577880243) (lf 1130537658029604902) (lf 16577880243) (lf 16577880243))) (node (node (lf 87421443301523) (lf 918829986596020270) (lf 9076626827968315326484) (lf 87421443301523)) (node (lf 9076653869361651826838) (lf 7822194193255813709854) (lf 9003056044246666379320) (lf 9076653869361651826838)) (node (lf 1777753) (lf 138552827101262) (lf 1777753) (lf 1777753)) (node (lf 3293443) (lf 1107994370387132486) (lf 3293443) (lf 3293443))) (node (node (lf 1269907) (lf 112155286896707) (lf 747687700647411744) (lf 1269907)) (node (lf 12953575599) (lf 1008901985585709100) (lf 9076897090125446414440) (lf 12953575599)) (node (lf 15101321431) (lf 1062934733606715404) (lf 15101321431) (lf 15101321431)) (node (lf 3375413) (lf 747672307484590088) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13355786375) (lf 3424633) (lf 1071933684510359564) (lf 13355786375)) (node (lf 11745468587) (lf 1080959578281459736) (lf 1071946878650023972) (lf 11745468587)) (node (lf 100344237589254090412032012) (lf 954868686199095348) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941613) (lf 107762541953056) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 810734798842003486) (lf 7969885230639977381902) (lf 1543675923)) (node (lf 64325255864341) (lf 1135001674566696988) (lf 8707836071577133973542) (lf 64325255864341)) (node (lf 119311307530437) (lf 123158994092108) (lf 119311307530437) (lf 119311307530437)) (node (lf 974935) (lf 130852286480432) (lf 974935) (lf 974935))) (node (node (lf 7895918115861830975622) (lf 107214463893556) (lf 9076861015148939018260) (lf 7895918115861830975622)) (node (lf 106115288703129) (lf 810734799580200990) (lf 9076734940747651481668) (lf 106115288703129)) (node (lf 123159866687700) (lf 1130484879457419272) (lf 123159866687700) (lf 123159866687700)) (node (lf 3211535) (lf 1130537661385048152) (lf 3211535) (lf 3211535))) (node (node (lf 18144022421519) (lf 123158993141827) (lf 107756703318048) (lf 18144022421519)) (node (lf 680003) (lf 963864884029227052) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 1130511268139532302) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 7674584199774221926408) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3359055) (lf 1044909887320358920) (lf 1204359)) (node (lf 3557138469) (lf 123159664312387) (lf 1107993268392067104) (lf 3557138469)) (node (lf 1630279) (lf 1080962878292787246) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 85222083657748) (lf 7852564517) (lf 7852564517))) (node (node (lf 7453250302387237781643) (lf 83567716098072) (lf 9076626823570268815372) (lf 7453250302387237781643)) (node (lf 95119232770189) (lf 963875883574804504) (lf 8560181053094384680996) (lf 95119232770189)) (node (lf 61028331806795) (lf 1080981570393391156) (lf 61028331806795) (lf 61028331806795)) (node (lf 1957999) (lf 882795697320525860) (lf 1957999) (lf 1957999))) (node (node (lf 117108525670547) (lf 810742501865848876) (lf 891794094777696276) (lf 117108525670547)) (node (lf 9002857884217955877012) (lf 138551351279644) (lf 1044943972181000240) (lf 9002857884217955877012)) (node (lf 1761367) (lf 131955086164040) (lf 1761367) (lf 1761367)) (node (lf 7986683961) (lf 1130538758749208632) (lf 7986683961) (lf 7986683961))) (node (node (lf 48932092846101) (lf 963877534855512118) (lf 8781388851895389683734) (lf 48932092846101)) (node (lf 1466523) (lf 138551351296030) (lf 9002983994349209714758) (lf 1466523)) (node (lf 1826971) (lf 1062934733338279944) (lf 1826971) (lf 1826971)) (node (lf 3359007) (lf 1130538762775740532) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483200005) (lf 3408215) (lf 7674737322161552801800) (lf 2483200005)) (node (lf 127005875298439) (lf 5829873772398985314328) (lf 1098997064119549984) (lf 127005875298439)) (node (lf 48933703852103) (lf 963865983540854830) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986798663) (lf 137998775877654) (lf 7986798663) (lf 7986798663))) (node (node (lf 112710479093893) (lf 810737553593761820) (lf 747675606019473422) (lf 112710479093893)) (node (lf 61026049810447) (lf 138548666286104) (lf 8781695104366632828964) (lf 61026049810447)) (node (lf 184723389907016) (lf 123157516714038) (lf 184723389907016) (lf 184723389907016)) (node (lf 1085498367919587536) (lf 1130512369261789222) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7822230220957885309060) (lf 123156845584428) (lf 6789149498030877360148) (lf 7822230220957885309060)) (node (lf 105015777091751) (lf 1080980469271134236) (lf 9076680890955053170744) (lf 105015777091751)) (node (lf 122610110881943) (lf 123158993158220) (lf 122610110881943) (lf 122610110881943)) (node (lf 1139548161054703836) (lf 1130538759554515012) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 119309428007061) (lf 117660629778499) (lf 7674737329858134196246) (lf 119309428007061)) (node (lf 16980091061) (lf 7896161313535881281566) (lf 9076843033735778336848) (lf 16980091061)) (node (lf 16980353237) (lf 85221546786828) (lf 16980353237) (lf 16980353237)) (node (lf 3375405) (lf 8707529810309797806088) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1543577607) (lf 3178861) (lf 9003056017858387312648) (lf 1543577607)) (node (lf 3825606693) (lf 1008893188150378520) (lf 7969741127546529169444) (lf 3825606693)) (node (lf 99135754527527676485877768) (lf 131956429144110) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 131957033582820) (lf 1062934734277804054) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 96217938911367) (lf 123155771842588) (lf 8781388847497343172622) (lf 96217938911367)) (node (lf 167129056133164) (lf 1008893188418813980) (lf 7674728331454972461094) (lf 167129056133164)) (node (lf 64327135158293) (lf 138553498976310) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664576213) (lf 107762541953072) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 100615985504407) (lf 954870335063883822) (lf 8560172037099036901396) (lf 100615985504407)) (node (lf 31339772813337) (lf 1135001674700914718) (lf 7674737355146901635140) (lf 31339772813337)) (node (lf 5973401673) (lf 1008923978502946900) (lf 5973401673) (lf 5973401673)) (node (lf 3514795) (lf 1130531063778312272) (lf 3514795) (lf 3514795))) (node (node (lf 85835946946058649289785356) (lf 117653516124227) (lf 891802890870751264) (lf 85835946946058649289785356)) (node (lf 12819226783) (lf 1008905284120641580) (lf 12819226783) (lf 12819226783)) (node (lf 123710025179345) (lf 698140415144149006) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522869) (lf 891787497707929608) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11208417415) (lf 3416479) (lf 6789140486433576091660) (lf 11208417415)) (node (lf 15772016811) (lf 7527082313574408159256) (lf 7305739405685070168100) (lf 15772016811)) (node (lf 100344827939109294114897932) (lf 138551351476276) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057873069) (lf 114359611818016) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14161207443) (lf 107215269904414) (lf 8560262105793049591822) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 810733699665920028) (lf 9076861025044543668262) (lf 93091568025198314593337364)) (node (lf 117112149942421) (lf 117660629778510) (lf 117112149942421) (lf 117112149942421)) (node (lf 135805995245751) (lf 135250333057072) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7896026205551422750854) (lf 123157383241780) (lf 828744798566613014) (lf 7896026205551422750854)) (node (lf 105565532897432) (lf 1135006072747491358) (lf 9076770969544670511172) (lf 105565532897432)) (node (lf 123159866687640) (lf 738675560167014408) (lf 123159866687640) (lf 123159866687640)) (node (lf 3326223) (lf 1130533264412213352) (lf 3326223) (lf 3326223))) (node (node (lf 855771350710796430) (lf 138552156905548) (lf 129749620228128) (lf 855771350710796430)) (node (lf 1728707) (lf 918828887218683948) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 1130517865209397262) (lf 1925351) (lf 1925351)) (node (lf 3260741) (lf 9002749773083725561864) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335435) (lf 3539279) (lf 7674674271766769500168) (lf 1335435)) (node (lf 125906229436549) (lf 138552827732054) (lf 1062958370958917664) (lf 125906229436549)) (node (lf 98531217821732469624815622) (lf 7896026214343152943150) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241477) (lf 1130511268542185492) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887797112474035109892) (lf 89620398850072) (lf 7969885229540465754124) (lf 9887797112474035109892)) (node (lf 130303739076749) (lf 83568118792216) (lf 9076689887159191650340) (lf 130303739076749)) (node (lf 61028197556239) (lf 138554572701748) (lf 61028197556239) (lf 61028197556239)) (node (lf 13503516619794991923246) (lf 1044925283906158628) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 117108525703317) (lf 94568939323436) (lf 1062930883167911956) (lf 117108525703317)) (node (lf 65424767508519) (lf 123155771883548) (lf 1062968266563715120) (lf 65424767508519)) (node (lf 65426781003799) (lf 16106766408) (lf 65426781003799) (lf 65426781003799)) (node (lf 7852597337) (lf 1130517868833275972) (lf 7852597337) (lf 7852597337))) (node (node (lf 48932092846089) (lf 131953610481718) (lf 9076545764274534137878) (lf 48932092846089)) (node (lf 2056347) (lf 963857187447832606) (lf 9003056051943247773766) (lf 2056347)) (node (lf 2056395) (lf 1130537656016338952) (lf 2056395) (lf 2056395)) (node (lf 3490079) (lf 8707502788712033533960) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000343173) (lf 3539287) (lf 8781541966586139164680) (lf 10000343173)) (node (lf 1035927981061849222) (lf 702645109585575960) (lf 1099005860212703264) (lf 1035927981061849222)) (node (lf 48933166964745) (lf 1008918478394589230) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257863) (lf 85222217875478) (lf 15638257863) (lf 15638257863))) (node (node (lf 43432789794827) (lf 819740898585133084) (lf 1044913185855111182) (lf 43432789794827)) (node (lf 91277957943850287122169870) (lf 1135023664531144728) (lf 9076897052742051069988) (lf 91277957943850287122169870)) (node (lf 16175079633) (lf 1008918478931460150) (lf 16175079633) (lf 16175079633)) (node (lf 132507124957392) (lf 1130522264866586662) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 47832447000599) (lf 138550009159724) (lf 891794094777827348) (lf 47832447000599)) (node (lf 135802102669479) (lf 1135024764311224348) (lf 9076689898154307928120) (lf 135802102669479)) (node (lf 135804653068439) (lf 1080980472492359756) (lf 135804653068439) (lf 135804653068439)) (node (lf 9335178535360133824700) (lf 1130522267014070342) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 972878684850667668) (lf 15033958467) (lf 9076689879462610255894) (lf 972878684850667668)) (node (lf 1564735) (lf 1080981568916996126) (lf 8707908156658962727000) (lf 1564735)) (node (lf 16980353181) (lf 1130511268005314572) (lf 16980353181) (lf 16980353181)) (node (lf 3506477) (lf 7305586267904576503816) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2617368583) (lf 3162479) (lf 666609712812425228) (lf 2617368583)) (node (lf 7046897701) (lf 7527046284777389129752) (lf 9076545771971115532324) (lf 7046897701)) (node (lf 13758980235) (lf 819754093060210740) (lf 13758980235) (lf 13758980235)) (node (lf 16108036324) (lf 1107970730551590934) (lf 16108036324) (lf 16108036324))) (node (node (lf 14026924169) (lf 131954482839580) (lf 972855590743572494) (lf 14026924169)) (node (lf 12148170899) (lf 6715389547731715719196) (lf 8781532975879558823974) (lf 12148170899)) (node (lf 51132995510293) (lf 116561118134344) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664330421) (lf 114359611818032) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118209782161559) (lf 123156979802158) (lf 8560181044298291658772) (lf 118209782161559)) (node (lf 3825655833) (lf 783713201815928862) (lf 8781541999571487998020) (lf 3825655833)) (node (lf 48933972287513) (lf 138554572963924) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211529) (lf 1130534362313244752) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663780156267462668) (lf 16912023619) (lf 1062939679260966944) (lf 85837127663780156267462668)) (node (lf 106115624304824) (lf 105564659580972) (lf 106115624304824) (lf 106115624304824)) (node (lf 123709958095064) (lf 738675560569667598) (lf 123709958095064) (lf 123709958095064)) (node (lf 3473719) (lf 1062924286098145288) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1122313) (lf 3441023) (lf 7969732107153134878732) (lf 1122313)) (node (lf 59926672416811) (lf 1080962876816392216) (lf 8707691955289546227748) (lf 59926672416811)) (node (lf 130305886871693) (lf 963869282075738164) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057823949) (lf 129752774836256) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 29139004497941) (lf 918841536971112478) (lf 9076861011850404134926) (lf 29139004497941)) (node (lf 134702591025331) (lf 864791194482688028) (lf 1044936275599491120) (lf 134702591025331)) (node (lf 134704738771141) (lf 963886881375436884) (lf 134704738771141) (lf 134704738771141)) (node (lf 135805928128694) (lf 891813891691561016) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 31337759301653) (lf 131953475477556) (lf 1044917583901622294) (lf 31337759301653)) (node (lf 417835) (lf 7822239229252087496734) (lf 9076843027138708570180) (lf 417835)) (node (lf 761931) (lf 137997836484616) (lf 761931) (lf 761931)) (node (lf 3162391) (lf 1130537662458789992) (lf 3162391) (lf 3162391))) (node (node (lf 8191210140077751713934) (lf 16107462734) (lf 891813885987192864) (lf 8191210140077751713934)) (node (lf 46734412128261) (lf 123156845674540) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990891) (lf 1062934733740933134) (lf 1990891) (lf 1990891)) (node (lf 3211591) (lf 7231871349203642138632) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p35729 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b9a338c6610ce1547e2fd85fd004d5366a6c8804aa270124a89551d8a7a05caa8dc4e1255114161f9863d0a095466320865aaa2f185495455158e2249e2a89c48908215446248950f8b261782a60d4c125455436107823eaa1718fca80c61f0cb5522ea458082a9835134949950124f25304a84d2552a0f09349335505a552539e38292aaa983016c1f5820f0c82518c11f919106360cfc95594cd0a421ff4401887310c61d743c194c12542062c04180030295530602d94e72982020aa81c01d017554061319266a9ff198c34754fd85661a7aa7dc33f047d53e6357863b0d4d53be1f894eea9ef1abc35354f58566499aa45d48b0fe553ce0f08134a9e307bc8ec54ef809a104aa76c711255553ae3209462a9d3134c2808405250d539e014802f005a44bc943850129cb0fc430f8412a9c7002c00d862909fe104aa70d4230ffd537e005801729bb140c1858132a9b71c3495554d9909e1ecaa6bc179037206cc950912f0a3603bc0a454838b26122a29bc5ff0d5914ce29b85330b45152e1f994828a9315242c8854aa9ab01eca1e54d38d8e18a430454d189b61012a67c62909fe52123d5c3f10f5553060c191d882930fac20f81492982200aa66c6370a42107aa65c1af085701ac044434f8c9201bc215434d869a0e341a754c98c3a196aa63c86b0ee15316007800b02d9530e005816e884b0fcc21254c190c61e0a18cc07508510c5618c8385062952fe2d685cf0bb9508603d9420a97b05642e98546a97714e421254b98c3e19520cfc1752226065490041758326067c88d417182ea005c0b854b7841a011c11046e986ce29ca372c0f102591a5637485f10dc91a4634a85ef0d211ef643487bca96b1b5468254b38c5a08a227bc4f70b4552c636386e283fb0e241c185d103f909061ea83d7048152be1e98346a95b03c40b7470381e204ca37fc6ff0bf21c0aa55c3d107c117961e794348bc717942c385e2a95322143f5c3810fde1faaa53c32d294b21fc3eec8710fb9528e37e86fb068a15120f4c1cb03d152861088271004d527e1e783daa93b0064304549b8c7210761f5841ca6ab4d54390871f26994d569aa872b279152661f58067083d525e38587092691525610786470c11524e07b853309a15246044948f80d2039aa46c4ef2909522e43a875ea91351fc4104ef99dea1c1c77c548788a610e46c5482d90e220b2a42c3f12907010c20946cd8c121cc436685a2a82f0824a0b821890df194c55347538ea621baa40c3e9080551fe43987fca8fb51f4a3f91e904864772a3fc25b049e473aa3ed1d123ea09248f35107831a060c0cc9106a8f715342ba54798c761952a39c73128e551de7448e790e2639eaa3ac3e90c22111420154738d92168aa38c6df0e7551be078812e90a70f54429546d83920f0c09d81f0a8d707241e380c103e511de36d86d70c1107ee0e681fa88e311c42bf8476a8d3149ca33d41f0f351cf62dd873c826f1cbc39d873d0d8e188c30441318262003c09b43e5841a01043158309044d0f8e1f2838307c51d2e026840e8e9300243a587488f1319a4230442d80f210b22a0c8710f1110b61f985410c9210b2a32c61f0819518e107833d047d141629c842a89eb13d428285a2a8c30d14a27545f85ca0e829d7c3f30c7e10aa9a0d3af26824d0c3899346a75f4ebc9d48717276d4ebe3958715275d517600e816e884f0fcc213545b87e208340278026a8b3131c2d1545784de0a8aa2ac8750ef5217e439885e9c07381470185a2a8a718b40278410a8a3213c3fc544f8d8e1c02213c53b084d513631f9446a89703cc1d047a980960c3409947518ea21ea204bc1d1012d21064318840a8930fcc213544787e610a2a22c6450c9a0b2aa1ec3f32879510e1c382cea88300740bb53e5894a1e763aa879c903b4f9440e543f8cc61a92a1ec64d085150ee325823ea873083c120412981e205b208bc129022e009aa1bc1130246009aa1ac26f059d079e2dc81e6a8670fcc216543187e61934216541b8396506aa17c3af07c150b63fa876790d61d9aa15c3b107c150660e59418902f21ec40b54298fee1df6431877c90b321ac42c4b2d8b6216cc59647d78b5e12323acc7590fad509e2d883b7284b1cbc39e542390ea1fcaa10c64d047d20d643d88348eab1d5440e47b990ee1ee241ec8511079507e3a98838a83b20f442887e0a823072ca08541b8b7a50661d781e8a82f1fe442787a6a82b16ec24954138fa621c43c754118b7e0ef40f4540f84de0b2aa06c63d0ca9197e2b08d268cbb19742f6865ea81717e42ff86a4a81317b42f786a4a80f190c37e540586de1e4aa01c21104260e82a00c26f05514ffe39783bb0d161cfa9fec7090e0e48c23c6c8770f191f4643b87d0a7f70fd41fb85a2a7f30b6c17b53f78aa6130c27353f58986149a9f9c2fd27dd4fc616e93ef84de0ecc1d053ed876a04749eb475b8eb620d429353eb83d207941da8132a7d30b6c19653e7824a070a429c1cd02ae07ea3d5c62908251aae43987aa8d531aa42fb86aa8f931d643e447478e8e214c2f553e590d222029f1c2bf27c322043e2c8690f891f0643d87c0a7bf03c401353dd839a07f29edc4c70a1d1e5e43d8796a7b3220c3cfc8510f3d21e643d88788f270eac1ed47578eae1e4a0f3c1cb023e079a9ebc1cb03cd4f56336839b0b45) (ReplayFast.packedGroup 6 0x1894a8953f187a64fc2955c06d08050cce19983a0a553010ca6552a79002531c06447fd841e0d14a1d4241841e09040fb475d8ffa21cc3ae817d01054a96107833f0c9608ea951c7fd10e61d740414403841e100a950c649297520ae43b882aa5270fa430894d0a0fb0fac83e52878c960cfca2751d9a8e6168c07b84d0a32301eca18450781ea168a27bc50709ed10161f48404a25f0edc1d047b58f6a499a867c04d004d21861078860a0fb146c20f4fef8a0206dc2ba4b6b841e0cfca1048678a4620e62c2883910e2211a430c33d28411fe603a94328f6b3fbc13380068f630eac1f044038c9653ea0a6c727000f4a8c003863f07e6100c0a68fee8f0706cc53b4403a546001c31f83f308065324a8592a9250e112c3da92a08ee313cc2d1476d8b6a143a214c63f047f0fcc0a6c06f0851052e31f83f300f610a2003c14b00a64a4c1f592a3047e3fbc035806d00d2464492a90cf041618e4003863b0c7a4a9c95582b909421484193814c800f499c11f8fef2546100c949865b0be2052c03490cf00da4954035919100a6001c3b6832725551db618d86fc800f0ac431c820b045e1ebc3d8886b10c61dc43c191d903de001c061469f856218e410583eb09421a7c430886710d61fb440087af0eee1084117814501911a7e25083438cc21a7a11fd2a3047e1904a84423f96d64a4a0a6c22f29b210820a5d29308064a8c11f814d254210fc21883431fde4a1c92a80432a02082c0338639011218ec31e8179035a06cc95392ab232244bc28c80ef064e052c3c188630f6253d4117467390e61db20a6c3eb2546499ca6b81b914f602248978043007a4a1c83e814d0c7618f495387412555182e143861308d619c20a6d2a30cb6182c30d92a5050e11ac0a687f9109e216c33954d7a4ce4a8c7f794d70c82093492a54d796d63fbaa60c1b12a453a7600e80d896d74a8c20184352a024a1a11fc23f252529ee0da8a77807e02223f9c61f0fe508fe11f952c829b187c943860b2a3600e420340078192001c20c814c8f5b001c0a3423f868608fc950434388064a8c2189527250d08fe3d6919106864a8c320820f24f2535c7f795270cb608f411f94c9250e186c1e992a9254a2dac044803f007a44bc18a907d2a360bbc235817f14f6530453b4b6ba552464486792791d3a06d48ec81f7225e0c540f782ef07c62daaa6bd26704c649e21a1c3430f5b1eb4a8a92aa8fe71404a7747e590f61f941c047ada54619041078345047d0d0e951864124f20d0c95594c92a610d0e93392a30c82083c93c87ad2a4e196c11e823f29924a1c30d82c306864aa495287f3007e00f4897831520fa0a9ca8d82ef08d60a1c5e98bd5298316d424a47f3a546186c95292a90be6499c93c8e9d0112036c06681b520fa0a9c013912f062a0a1c07c951b05de13245ea47ada4f2098c7f7440388061eb40378fef00f654223dad4bb29cd1eb620192a3252653b4a60806d24aa01a48679267056218e4035919100a647643d692a10293061c0a447ada4ce433c8ec919103de0ac431c94d704163a74a9f817b225e1eb4117831b064e4aac31e865b0be21bf23d6c3eb0f5a1ed43d788750fda21ac3f988070ee2107c0618517000253a42ba553f94a254fc53454f181de060426d80390215535ea7894d6a983530420155078d8e1beaa60d4c124aa541c7f7551b8c3e1874a8d9286aa7f0f5c0fb54eda9da01b4a9655178c36198c357868ea9d3545ca74553d85de138408555058c6a128420e54ed9fde49e41289255298301cc0744403a5465134201477b841e508228ac1a90111144628885890a29100e94994c11fde4a8c201877b2a0a46440bc8089007e44bca7692a103224762a76d4eb24aa19749338089007a41f401f912f00864a1c014800f0c72019c1f58e9d23b20754a9e841f0ffe201443a884f0eca1ecc073953f063653141ba837701a60eac0f194ed15e154fe31c8067041608bca76c2b305aa4a9ca7680a2aa7b145c2bb857502de54ee2d695398ba21782a82c179011200fc897817b23b11dee95194c11fde4a4c3bd8402820f00d407784db03aa041a0a4c06107d6146c0f7841f02922004003886b0ee2030a3bdc77b232206b40448043007e00f4a9d477baa0a495431c80672a7241f43bd8089008600fca9dd287225e41f474e91d92a7607549508a3f09b607942dc8aa0aa7744bc83e8e9d23b2075451f81e50b7216cc2bc477b87d606e40d98087254244bc8ec851b01de00c40ea841f0ffe21d43bd810709a6137426d92a9250e1874209c3f1082554e601e80db0112476486781ef29ad54161078641047e532419f9504a9db11ac35792a48807100c30594ecaa6f1074a9ac0c7298e2002a76d2790cb618f4a7655338b720792a98c70b2551100e201952da4aa54b493c552b872a0b22201d2932a56100c83e552f8cae182413b86a1059d100ea939287006a1904107823d055e0fac32d861b254a11ac20187f9109e1f2c933828705ad54ae93c952b24aa54b61259266aa571904107823d047e0f4c01e92791d3a022432d80db0c3a476486792a92a5646441a2870b255554ae09c81ef03ee2e24a02836316d954a632d85f10df5549e3209500aa4b00e426d80ef080a052c3f8877f90e61dfaa89c3f12a25545e28085032a2e4a1aa91c53d068205c2a90c30b0a06)) (q (ReplayFast.packedGroup 6 0x4a74077803905de13840a3810b28aa1e028eac36316dd15be9ea81b9036a55c4aaf918d2aa231840f7952d23aa15bc24d95528adf54b42b78b7d8c7a54a22b7d55f231a554463081ef069a2df40fc957b0b22161c289856ea3ab532431d863d2aea0d345be957b23a9557e93b842f24e947565be81f7071a0e0c1878c8d06aa33125bec35d16f931868ea842f23ad1c2ea8480070e1642ccaaf9547219a10dc86881b50372533ca9390b12192436418a90c505de0c74ab690d718c1557e03793af2acd53ee934843724c9523662281451839240631e95068e17039c1f8803d000e55c438581b5036621d4ab5861f082610440898085015253ec1078026848301b432082408e1755c40739509000e24040dc94cf062a557c30f948d2a4e1c2cab291d7221a474c8e791e309360c741778c6198c20d3431e9500aacb187c385803d08220fc40f780850152196c2fe863b004e55d407c8385071a0f6c0fb8b8c8e17462c8cc870b0cb618f48cd555f810a2404a679509000e55c40dc83152a92558ca9181ef2abe07dc1eb83d5047250eaaafd5650872557aa38c2e301f12406ab880e707e200f4a8480072a3621d4ab481ef0c3e104c20889012ada55d2480c5b510ea06fc4808085007a02a4ac48026920317f448094c928e207e2ac4c4c901f20e141c682e305be0f841b85587a87649f4927824f24c156162708d14a31b463c217918c9a3b3474abd8b9aab07164c2ee55818936146c68d557f8a36147494f554d904a1fd29ead3d500de4ebcaa69289088a4ab2a66c5650e3e134ca66557da20a462c1779198aa27544c93d557b8ba207e2abcd297252a1cac93b5577a4f64ab41299256aaeb127424d929aaae714243d5557180de5122ab7c06f275d55b631d9500aad749dc21b927aaad3464c21b918eaacf434caa081b9299e432439090d8aacb4a5c95c913109360bbc5b74e9b9d323a6c2d15563a32a10e48c75561a32a07bc8ee555f8e424a72aaed18703de473aaadd18b03de474aa84d5092ab300f407345e7a902179c20e55578c3655563578658aaa7494c93b824b24c95546866842f21955456a8a9276aa9f4a5c929824f24c954b6a969297088a4a12aa6c44f08864a2aa84c06b000e5424a248089299606b493d90c924ee10dc24d85e31a39552e3229432aa9349f421c9276aa8f434c21c90ccaa8b499421c926aaa87434c22290caaa83434422790d2aa67186c32a553184964742a3ac46728e954b621c842f251554963128410a4f318c493c5523a3ba10e48eb551ba3b610dc8eb550980d65124a6595090bc60d4c1f18ce2aa2b49941329296aa274ab41329268aa13001c43a93d52a4e53eea7d84372a0b49a41259256a9f749941259252a9eb0f8c66e54ef814a009aa76d40b0df553aea049478a9d30bbc53c54e787aa53762e893dca9a718eca1f54cd882618a486c54a3a1a21cac86954978b66079286bc49b0932435a43ac875252a10e495654718b22143aa1dd43b24d6092c92c543b84a6099492653eb8c8e08f29ead3d5252a10bc94453d5888610dc9425279883a4766400887b904a12d243bd131087244b2004c77d001121d62278437252d21ce0c0952490e34fec8ec486b8c96528a434c069288d1a7e02f869e90c7072c9f54241839a0902083c191020d215639993d490a30fc4a1d484f836e5372426c3f129a5212e1f594cc90931c1ca4b4175833205d2418c72f28e1076e0e381da83e707240f94219841208620eec1c703b9077e0e381de83af071c0eb41d9838e0762200c3e90801101e1f4840683eb07240fa41f1839207c2117c20b045d107e1f5841e88370fac20d442187d610823f7c44924f11f8e3f787e28f431fbc3d047958fde1e523f4c8510fd1204e42888308fdb214440947cd8fda1f323bbc7ed0eed1d863f687608e9f213c3a74805909e20123bac84f0ee91dae427876a902321a4408480990d220223e9c8710fa51f9e43b87e68e9b21dc3a6480d90ee2032421c87b10851f6643d87d88f4b218c3d2482590d620923b2c8750ec91d1643987448bd721542f54585909a1612423c8470b09211642485849087210c2c247e9909616123f3c8450b090e063f483808e9b1f9c1c040098e9a00223a2c74500111d3e3a78008a9bf18e4033849b0839536e0e59532a9b3191421254d780c25412a68c1b729bd52fe2b394be869f0fcc1a7431987e60c62a59c20d2965524e1fb9492a937019ca4d478987ea1e2239ec72f0e7951ae2e5946a8e970fc43a5442780f2109aa32c3f128c92cb62d78b2c81f3073c07c46d18e621b4213cc21104f108f6107823c8477083c11d446187ea11820f1c1cb03c507960e581e483d7072c0f54229841a08a2113c20d044d088e1068222844b08341124239841e08e2207c3f1081d10561f884148cdb1ccc336473b8e5e1cea39cc72f0e711cde397873685cf084c17344d187ee1342110c20d044107e60e681f883ff07340ff41f7839a07da39fc72f0e7d10461f88410881b0fc420647fd80ee1ff2a5dc07729d5514e1f89452a7ff16ec9ff544f80c2019c862543b89061042949c37507560dda156c4c70a85053e0a78026854f0a9c1c382aca4f300e4949526780de495632294468f6b0fcc29c834e829b198c3464007a4ce001c0a6824f24a905363da8007029a49e495594daa843) (q (ReplayFast.packedGroup 6 0x23e04782788193017406448418c8653b2413d54d00c51ebe309808b006a0a1c050942d290118ce158805f0116119c0638673104212c225ac5910a19100631d9556819307bc064433b89b61002102c5b10e6d051e1c381e8823316bc2454001800201b40a387ae818b046407c4063806a51d2000c205028e542400380012ade0314866833b21ae431431c90b300c6001c85a84b51546107c0bd8187100242c486888250fe6432c32e86af096e119486a44b58c761484a9490da86770314000956f219a4314102949b1002209425a8006818b0cec00381472a12081442080070936031454f44b38c2a101219dc147000e542410280012ade12ccaba863b24a63a648c791d703de0ceca648187252a19742bb85750d5e55ec2d68737174912ce000956f24a654240a38205231e3a648eb81ef018a0cea1a7c34f173e04ec65a434f827e04f45bc40c59a3604fc09e8cb123aa2e6a000c001218a434c12790c68003001ca8482052ae2515402e814701ce00f4aa7947d2b0e022424d8a9f03de05ec0c3800124f24962000c49b00ba537c3ff88012846531c06280c900020ac4935912924d25344938860f0aea3fbc269840524c50cee528953f03ee08b41ea8a84840b051c00382050676431403694310c66554219dd509040a42cc19d800700c60d3cab790cd2aa218e430f878108c615bca8090db0c76148486b8421291212ca1a7d54721a6550c1a794cf21b61c1c86c4205828e081403687afaab20222319c043011109061c18350840b051c10295710676542400385772af60904217863301ce1ebc41392508f5f039c003842f0f5e31848e89501284218ec8ef869f23c11ebe31c8061000e126c0f7882724c60ac40648a53298e20043d78421027e08ba413c65d2a0250843f7c63b0d791e0602186cf8c3e1042319c061093646348c380430c3e540431c84110ade18ec231919b232e12cc15c88210d5651fc11786f5084109060a3833b040a18cc2bb85750b5a5424abd865d2ae2001c8c7925323ae07bc93282b1048212bcaba863b0d5e1784a6495010b261cdc2458baa848307bc02e865d000e0904529817b225a3fbc94284652532186c357856f25361d0494f4633840a55c4a8480070c66462c927955f24ee556c02e80430c3e126c208846324c20ac41204633840a55c419d81472a12001c3679553085e126c3c09251239e533c3f981850c651e06003849b0d9e0c7436780070f023184a6787f323c60c54886817f29d11e060c281ef14a6475454346cf800e463c8c691750936533c3f991052afa0c540c78a788c67497418a94e9224d0816ab880072a12051c19d943b2a92558ca9182050936194c94b420583de1fbc319805d2a5a533c102878128425514aa782b1049e032495a94c70d3e20043d792b7084208bc290831b0d9e4aea102c1ef00ba54b404580c50ee61e947f7887702f6075410246cf8c864a4c1ba8fef0e021b3c18b46338c6618e494b47efa4a610e492c4781a10210e483d433b828e001c3c0833b2a824344ab7843721991e069ea80430eef01b4044456f8c7a196a19dc0072a1255c443a93d50086187c20884632ad2546ca7d80e7284215bc21b9257255e1a7c19d92b08adf07bc02e800724a60ac41209575067718ec32d4241819212cc3bb8826828f051c19d81b50372090485890c90ade1e04869864129920c5486c82ef07c631a23c0d0c904ca431a2b7d0c9218e092c8624241867606e40da9571028e542400387810fde126c2b786410482532418a8d2b173607bc88691e318f60bbcaad4d2b862a55f463d456f80c2001c24d856f1a56493caad928724c134ae68e81ef2a6255723f7d18f225a475c93b81ef2aa6190412094c9062a4a741778b6c8f0306e40039515093634ac03687ef23261e04aad8b9a8f03464c5cd956103de1e028c9c1f707aa0f5c11c4d2b8372561a401c3af27ad15961e881f6867755c419d90cd2a1242cc868851b028e178c695433b8aca55c40a39509000e200c12092a703664aac19d849b232647648ed92b303de14845cf5193a326346a953c007254e126ca7a52a7a31e475c0f783e31711200ea8481472ae21594003880303660cec24d8061108247648ed925724d207bc943d4df05624a9a8ecd581000d210624d918723b2537a19dd18f225a475ca8981ef0c7a5324a80865b0a224a7494285f109c21c045ce833b03ed200e401950524f5200e00395532b0215be8c59187049646222b2d571028e039c01e81792a1215bca5190b321a6434486686310a36019420f8803108253342b290cb09b21c4c39590d921b64a1c86454a38ade55c40a39509000e528c95595130936346c8c995810a424aca8c9d1930a32466aa89d18f252a475cabf81ef1a5655ec5cf54a3800e1fbcabc95812a251fbe8c5919504ca46223c0c26523a115beab8814701ce00f40bc95090f0206cc2b790b32162434c86290d1219a18cc033851b083e1ffc401942310821fbca6690ca8adf55c40a39509000e553ca2a95810add51568c39195049e46223c0c781294643223c0d571028e54243c08006a3ab0f540fb4781aa2a55dca1d958123151c2e16f80f88adf4ab492b824f24d1051e0bc9509000e1c2c9ea81b5037255c4a969551231a017463081ef2abe15bc036864104825434a64831b062a475424d9285225a) (ReplayFast.packedGroup 6 0xa1c142906b296e4772a7ac2fb2826076aa56c93b0cba52b2a79c83d110553c6324823ea9db18ac11154ad879a53741f083e3075e0ec41b694ad0bbe16b432f94e0a9d343dc91881ef238d52b6a6e85cf295a53865e38d35168a2b2c32982012461537e23085a2a9a302c40f454cd834e076c645c78d0f0d24ee32e84bb01ba037c49d8c8aa973194c6934abd809a549232fc65f154e157455e465f8ac6197aa56d4ad154e155c56154ad8ab6158c6965491a41a07548aa50cf879a1e4e1b487929f330d8c641493ba8320f341f083e3075a0ec41b68691168a2b2c69a80810ca63f747cc90530402524404d81d508d6033c2e881fb019624ec49e8fb5205a05848674c8b81ba506406f865d079a12ec68b8b2b07c20f8c1d583ad06da322c5fe8aaf2912085c07f80811fe63ed4a51c04b044152465aa809b15b152263298d16a8eb35540608c5aa8c7188411154198b665062a30c6531a3d21be437865328ab0804590543b8b6607a2a16c079289132c61e68cb0a7d706a4a5653df8c424f560208224a7a701c49ef512f8dce1b8416e912ea7a320a4275507b80e641ea3d4c5030f513a760388e9d02ed4f2e2e981faa78b01d492a53bb8d6619629d1c04701d512ce27084b2a7031d54422477180e61dc29a9c7e50f9e0bda994c5ff0dcd4bde0238224a48b18b492252bd865a507429352b78d6652e282ec04b20b94ace2e993dca5631b2c17352a7808a53ca339c1ef0ce54a76316804f21a94a6e03b9462a533012c315830d044d4a1e41b8522a4f3012420752538c5a013c20a478981221e2213cc279074149462ff85ef0dcd491602784128a6b14d429785a2a3c7209425891db88c6514a8e5c5010e9545be3168850a25b187c42850ff809e436286dc04d2ae521460248850a18b11cc856c811108941763108f8f860e089a7c6c079289929ae16e834a8f9718fc18c47b38b6250923bac6210cb518ce31f865a8843193411e41498c6a016c015849925461072064c0c920ba052495e825926510526064905d02924bdc12693288293032482e932904ce4f2c3109518819318cc01e81491f1a4d4c0dc93290112532c029806f00da01a407091cb27464bdc87f93bb248a18e41588243049e126c95e93cb019218843ba94c70cb608943d988010c760a5c1178421059a04fc53546339f1e472c85693290c664eec06f90ff248a022c02e81ef218a002c03692f70562030c3ba8243049e1f2c95e93cb0c42089413d82d6a18b18cc9dd81491f1a4d4c0dc924501be43fc7c791cb215a4ca43c1808922de01040bd8033257918ce25681491f1a4d4c0dc863300865242319d329215a3e3c8e5938107d200d423390c521fe022c02e90db00de01b49d192f7085e126c31950db9f1e472c85681491f1a4d4c0dc93290f0602248b7804101de4af410482830e8a1d8c05050c582923e349a981b91f1e472c0348783011249148b7804102f644b495e4f8f82924ca4a65804121b64af27c6d0c526523e3c7c6825704964af483e92f6a3b30104a654847905a211a8eac62b044d465e32094c8a30f0b741e9834a8407161c2a34149829201bc10192bd0082461c113918d8bda511a8c3d329029201bc8c393cb04064af4020918d0111464e1d99400a31b0994127935325ee0dac3bd51878852052285ac0b5091d292609293da8eff054c07c41498efe29249d18203257a01049e293291f1e3e343108227076641f497b8149086210dc9c093bb28a6037c07084bd097643fca008659056218ec9e884a1188d05267c68f8f04064af483e92f7008218841139329029243fc03480db011242d41259352a16b42b49228a4907664e8c10192bd278a0c1c0d6916f03c6472c2a481d50a362c720a4d3a31f1a3e3c10192bd20fa4bdc31c8041278a4ca415892450292092c8e59353216301ac0d68088a0fb010403690d89a3b18841124a4984064af402093c5044a1884315907d27951dfe9e58203257a4f1438f93d30e560f949a94203a78a080c06f93bb01b608541539329215a0a0c68e877f149134760349255289a4eec9e586bb089e2fca101d3290406292686d91ca840743fc9e282032776491452493cb216a347421b90b09a3b07bc09c8d1ca16b126c8584a49a1fe017410193bb278a49140f78139089e1eb49d1806f1a3a127485a47ad893649e23bfc139278a4e8c2a4851b086e2fba101c13921fe08549e2932901c242b415392450506061c0f7803322de080c0d9825726a5080e524957b14c100ce0f7808b050600cc0ea809d0ed21e94101467380ba19cc3bf87ad018545d62c885dca25b12b49c08215265242b4153848f0506119c52f510589b6101286dc25b0486095c9e592f729764d4a86cc6410c424356a86823d044e4fc411250d38c5a089a868c3ad07b60e3c15450cd8c5a0892865c0410441431639393caa16b49549e850b380720fa4077800929e142c621493a2a0fb1c7c9e944958e9a1f6c196448f891e162c24a433b80720cea83dc2c50c8e50e23b8c2c527d513f627e87709fdf019483e4d2b8c965182658c36d07b50a6e1d0808f8536199c0474c7b88c61a32410c3cd07b9179e01a84670962208c410942328fe179a630c06129ae0ad4a9a4baf85ba0c3a5d5c64b04792a1e07c802694f307bc2908bae94a75384a6b48778a12105243ac5f70d19)))) (q (q (ReplayFast.packedGroup 6 0x30041f183532a5220c41408bd929c22cc45d98c49191e353437885cd074e0b6c0a2832d0fb61f843ee874d0f3e21fc0fa82b70e85538622d947517462d9c5df86f10b921a7420c94e0a8eb172ca3a80c11876305c62986f105b6051420c8557065a507429554758b96518461d93e518a55186378869d28c130066aa8d491a6a357c62d8bc708b62f6406093e51ac912a60e283ad07c20f441e783bf038a0eb4aa194d1097612b41f18c0109522f1c5d48ba31766509422d83fb0b9219bcaac846c98030eb4aa38c010cbe1ceca1286890da619bca3a869d1882116c1fd846d1016203c41a882d21c2314c2e785df0a9e15ac276810114dd51d6269840d1a720fec62486f10ca608b432e92db254a4dfa254c1c507c60eb41e786a909a6550ca6884bb0952347c69c8d5516620fec39d94250d1210349098201156a0dbc373865d0d8e1bc4329937e895317340e283e3075a0f3c35483d1077e0e441c784d32a86534443784bb095a554404c80dd015a103c254845b2aae51d4a12866f08e6556640588792aa5555e22d90ed094e0fec40c8d35101a5094337847289531aa459584a91882173c06085df218215ac1008aaeaaa3173426982a30552189caa8955708b2116c6a484a90e76173c18494730dcd555e25387551102554e3788742aaa302f4a3a80e307ca1ceaaa1c1c5075a12ec25685a50b5a16c4a55954507c2357c6aa8d491a6a2f1c600838f0b92116c1fd9475094e2064406846d08de026433782a8a7cb172c0a2841927ca07d2a70c81d094552e607f81da8cbf197c5985489862e0e541524281838a0eb443784bb095a5514a558bd9095107160e283ab10de12ec2569545050216b44188bd9295612a46aa8cd9178e30046b2845b0b920f0ca3a86f528c3129c40ec81d0e8512a66608d171a7231046a18ba90786172434e84190dea03043a1881d09514f3609593d68cbf1a7457a4281838a0eac14085d90b6616c4a5583e306de197c32e94e0982353cc3a14281895a12ec43781c5075655141408d491a6a355466c8c111abe30042e4845b078a1bc42d383fb0e8621f4406846f0132026ca0c8b449803355434e8c5a85030eac397873b284a1b6436e86d30cde1a3c20685f70cca198c37e86550502173c2ef854f180232e468b8d1f1a4e551c1e286f108b6169c2e48f931f2a1d0c2d1887d09821f9a600cc01198e34e46a586f107f651849bf4c01a97230046608c410de21a74a4493cc9803116c60054b9989a332c34e86f129724f32600c5a707f611b4407882d09c613042d18f350e823cba140c42505020f146008d171a3e34b469395470de2116c2e485a709861d0c7c995318fd2220a600d5311a7235346a586f107f630049bf85750e4e0dbc99b5531aa6235646a18c5307f61bc434e9382aa631bd420c954326c631041fd8c4c850332e46638c2319a21bbcaa141c590de12ec14085b107621ceca1286230d1e17fc2fb86650cc655140e286e7198e32e42d8872f0dfa2f642128cd10dde54c20e2c281076212ec2d8873b284a188c34785ff038a1b9a600c3fb0aa24dda0e2c2810b622f644378281076216c439d94250c4612ec34785f70bfe1bf41e295450cc610940e28c531812353464b869d04da17241d282db0de255420e2c86f05020ec42d8873b284a188c25d868f0bee17fc37e83c52a8a198c33286d30e5e171437a81c50f9e3004a988c8317e630ecaa383a505b609b4aa8cf93295352a43a15531aa8654c2600cc01191e553e1d282db06b2552610b82f4aa871a7420c93a4838b1bd42e2886f05020ec42d8873b284a188c25d868f0bee17fc37e83c52a8a199439788790e86551c0e29531aa8631220e2c6f50b8a0f1443c87430d3a3004647826d074a0b6c2ab87e5038a3dc42eb9530aa8f347c34e8c3aaa8b0f3c1f0554388323d3ca9885d72a83155c9cc553f879e0b3aa98c5df2a2713c42d150fd883214aa140c4bb05023522870c5c908321bd42a884c30a450be62d988028503304425d869110de355422d8cd9193e0b6c1d285c905022d142d983af03d24f5c06e80fb05f21f3c1d283e107c60f3c1e8835318b61aa45e382f30d3a0304870828521f90be61e283e1079e0f4462d8bc704da07243f2428190de33641e283a5095a074c2d5809b2a26357c2d6953108e611bc1fc82810f16077c07d80ff159615b428685910bbd0a062d681c710de33641e283a505b61f6442187e509820a0417c856d0ace0f8c5658d6506a654d6378813f06590be6286850b01f61b4c0ef941305f154c62d681c7074a21bc66c82db0976202c40a879710861f943ca84c104da077c62d80fb01fe2b2c2b6850f0a1a18a44288411010e038c0de80bd01a604e40fa8bc6aa53071c0e48ad8aa470b6c3f24bd98b9e2f62a8dd0ad08d9544e2d38d35168a0fec04d95152a2611baa8ac3a50b4e026ca7dc10503bd53d606994dca99b15b4a56c5ad0bbd2f662b385de96ab034c167493b8c8208ea3e4c7c9103d21be25d83cd0cba433c49d94dd295a153c1f083e307460eb41d783b106a60db4565886f17fa2fcc5768bd916aa02042d580ff04025332437c4bb159653746a494fb0e3221bca7a551390221e42a7ac65319062c8410b85ab01fe53d2437c65310de2e8aa7dc4bb0d225374a7d9509978e08045a2550580820222a7dd23b23ea) (ReplayFast.packedGroup 6 0x31fc62f86ef028a468a5f9c3a9042e44a414581050f6e548c659428197e22fcc5908f9919060ea410b8280ab9307541454281850232c4aa285e3197230ec2b6856b078608b416d8d271a5a04140a282f306521f643e74b1d95ee2c0658e8b00a7c71a749f18742ab8f207c2c181c517e2079c2d993d701f604741f1835306da571c0db9566ab8f07245f98d27190632e41e585cd074a1b5455186f105b61f3c3e9838110f21f64135826d0e860cac61d869704560f3c16555c5954656e41454c8186da0f8a5f8cd3317e20ec465881c907c655141f0835306de0efc6408c39196e570e1d282db04da1bc41c087dd22e1555e26680f8a9530ec46585455876250929ecc5cd07961bd49ec532980e608e258cc56d0bc52bc625d85e295470e9410b836305f52a7e08e81e28f93189c11244a7857e1f242534a85879e5012534c73b284a125631193290d1d0d3e118837484fb09f417941c58b0607141a79455154d0d3e2c181c5103e12541a785b114d10d3e40f8583092a07141f184bf0bc2173c1a783b114d32c8c1008aa8869f160c2e683cb2a8a0f841e68a8514d208041a78b1915e21bc434e9557294a1d0a534c5cd07962a7c5518a690de2030434e93d9828a1d0c9ec81f4838b207c2c18495075e16cc9eb94a90e7656bc25f81c4a95334d41d785b327ae12fcaa283e307c2178c2f08353079a173c2ba812b197630f46428d211a5e0b6c0609588892b52a45528bf11a660ebc1e581c90b7e1cecaa283e307c24f5c61c835306160f341368c81196e0e94378813b05b61252ae0c7c7057d55261d282db06aa085c17995b9052954163138222a9532a941008b1e950b2a141008b008f8f1e7c3e3541b875632c22c1c58317492f662d68bd88b07207c5a5858307522b4c1d28b6d0b7e2e241d893d70e760c2c1f14b9b8c56189c39f4b798166506a2c1c58317122d761d8873d0d062e8a2c1cb990b0621f45c483b129522de41e286f107c20f3c5ae8b9b2a0a1d0a5cdc69d1735160e5c483b10b06552439d45838b0655262d88ba08b07207c5a58b8917421b4c3e8878d0762160c569809b0b56077c1f1954914a203fc0808b6d10622e72aa4c35319620dbc5bc8b6d05b655222c1c3b12b761b4c415880d28224f5c04c80fb2b822e742d3858309ce153c2a985df0b9e2e7a2c1c5a70b06130c2398b9f095a56caae0d3d701f61f4408f93cd14a22db41b282f705b60f841e68b78ab7f0ef4a1255bd877a079aaddc66f284956e63e987baab6f130c2a98526ab6b15d4ad9c5cf0bc156c631194feab5f17842f185cf2b5b140c2ba55ab897e1782ad4c231295d19de34086770c11569e04380eaaa0b17245cd481f903e2e8440f8b89075a2e94a828ba2ab4b0eb41f055a386de0f8a40fc81f2b4556862a984e72b4220a2ad1cce319ca567c67355a19086116c66e559f87765412acec4bb0b5e1772acac0ad2b29566e2f19599897e3392acbc6410ca956560538026aab712ec05a868b2ab5564e2c98490963b0b6c58e5591891a20ce31284128eb31d6441952bd8ebe020a58ec3c30a9e15ac2b68b1d1636171c0a286f309864af2ac7c5b10e75563605a80eaab17116c23655898786171c0a286f303ea0cb4ac1c7dd0f3556062b585e2aaff18a4208557d8c8e08eaabcc073059d55961dc9564aaef132407c5575848e4b22ab9c23101a20b22ab6c5cf0bbd55ae419875905f555a63ca8832aacf12fc2f155658b665342ab1c5cb018207d2ab0c627044d51861d695449a63131c2a2481f903e51841d683e107c60e3c1b78d331a62557e34282a9054a1ce405691d4a9c302c4a085171845a0caa40fd46129c2207c1d68cb107c60dbc8b895478bc6473625f8280a2e315ac2b681b10dfe1a548b84cb58de232d28b8ccbb190a34bc69486f1028a1b548e6481f875a32c42d894250d0a2c8465c881f0de20a041f185e306de15ac0db856d19061bfc69395470d5204148b8555d8b9e15ac2ef555bab061242aa1c12506255186a309543154d556603480d88fbf1f143ef5543875a51845528aa92a0b16c4a3ac685284951860bc820128c251d4aa19505163e02c40f183e307c20e3c15482a30d0254a6183804b044d54160bc84bf07c255141c783cd2a0a02c41f185cd07962bc4580813b2aae1f843cf9528aaaf08b41a986f10661541607380eb054601a4a8255518d0e02d415455439a625384590552983ea030458c54f586161a52a3acc0128ea16cc67154e1816250623cec79d094d52a61e683e0a8eb5184a688c00a8c30eb41dc8c0196122a3c1008b88970b17444294b378f8a0af2437c6f505b652a240fcd3519ca15fe1d895448a3f0f5ca7a44a98c861bea15bc0c10b961a742538819103e1d543f387a1110207d428f8742850312ec256886f038a0eb4aa194d1050232e46638cc119b22c1c22d94250b92071c2d5954529560f843378c23170a0efc060869d094e206440f8755101a1f9c3d0888108da07d43a183fb0a3e332c5ec8cd0850312ec0e283ad2a86534415b84a909a615fc256954529560f8c1f08353077e0a045ec8c010b5620c4598947515b112a62548b2b0b5234fa254c5a70b562cda15bc1c5075a12ec25684a92a8a52ac1f083bf056e352c69f8c4d1776116c2e480c128c10ade0e283ad0976550ca6884a9095a5514a5583e1077e)) (q (ReplayFast.packedGroup 6 0xe6c1c889270596163c2cb85a10b3a2154474801100260e5c5a687cd07f257b412d82571b26360442ec6410c3e100c30494c90da11f365a68d69050e0e241cd82a911d2249c7188d8505af182c42e87cd055e0b5a5a6c38907360aa44748391124e0b3c71885a10396163c0e680430082124caed808701be579c5fb8ae3169a2ff452f86bb0402513473b84991ce52f5627082f117a938c62d081cb0b1e37446cd8287008600fc2498f2f1c6211acaf455edabda013c0218d76abdb36140208e96abd720144324bcb867a5312493c927128307440e6892d81b2038a493c927125a36c412d82431b9627446d9492d8b1e1684474804309260e241cd82a9124e2f2caed8043125a250474b492d8086096c121892d08d63c9c4e88eb097973a9412d82431795249e474838907360aa42d081cf0396163c0e8945b0096124c4938f2f1ba238c423582872bd32b8c0ea8e8297973b247bc89d18c8208f2493c58f0b4207440e7945b092623a4020838907360aa44938d69049a36cc11e864104ce372a493c287124e2506235892d97961a745fb49279b0a0934758823d0c82099c79349158a720d2a474c38907360aa4494892d07120e6c15481cf0722163c0e8892713a2576c47482cb041e009ca12894091d3576c0e781d1122a23a47c282b31d8a083c01385fb047923a648a81d1039a03640e781d12bbe083c01383f111d1576eaf495db1b9d2746493892d07120e6c15485a1039e0e442c781d109260fc4013820f05965774aef89152bd227446e755e985060a1c75155dfabbe0ad41588ec8abbf16842cb858f0b3a37841598e02abbb07440e680d8924f24b41c4839b055216840e783910b1e07440e68eeb1b6e3bbc74889270512124c1f88027041e0b2c7548915057203646f2492d87120e6c15485a1039e163c0e8892d1dd636dcaee8e91124e124424983f1004e083c75485fd0bea09249dd8ee6924f3a4414481cf03a2249c2358ed707e2009c2fa8410abbb0e241cd82a9125127466d98da51b620ac414289149253073c0e88928925b57741c4839b0552073c0e8892d050a0a1c4948db0927b10bc4e8492dabba0e241cd82a9127a16840e7858f03a2577c249892d124e579c06f95e51253089410685f3004d249e0e781d1124e24a401355e7abce11a42328dbcabcf37142358f1c925b0e6c0e7839103a20734164891511d2009c49588e72bce249a474c1cd125a24a447495e7818237b42358da4abcb579412182591af15796746824d1aed578eaf1825b049e3a32af1ce9f04863b02aefc38907360aa40e881cf07e2009c2fa85a10b1e104424881d1039e0fc401384bb126957761c4839b055224f40e781d11d8a5774013820d2bbd57761c4839b055224f476295dd2bbf090c75155dd8be6089249ec5a1039e163c0e8820f004e0fc42f98493127a373caee82251d4557761f88f2b0be6191c141892908ce3d64aee93bb1ee957761f98f4507e23cac2198922927b163c2d083f10926577414289292bbe24f4af0c25b1b9524f62c785a107e2124c14289292bbe36f4232893d1b89577e14283f108d611a478e825b1e4e24f6359893cabbb17cc1f895dd050e24a423582251d2d57761128db0922b073c0e889151226009aaedc2851b610c963a18325057920c62db83b710614a76326807b253957661848222abaf026c0ee55d58d46511aae9d411008a2fc20b3c16302ce009a168c30d05a1574613a82ceab9f0fc41fa848aab9b19f433a8608ab971b6436e860882d30f542e9816903f5571e2fc85ed0dcd56fe1ea815703ed56ee2e9815903f156be2e9815903f50dee1ea816503ed0a562cc85930a8d0a3e14a837b051d566e9b39047086a4e1aa7fc6b129fd4ad621784472039300614182fa88e717b42fb86930d750716acd81c508e6300467185b3256a339aad0c4c30aaa139aacdc1c519ce56840e284731802338c2d9959aab430714accd59919c5566ead78bf088e707142398ce297e316fc5f855898b7e4ad61de873a9feb3fd495a825524b546663e98aa2953f16fcadf42d18c5608a208ec5bf02390b36168838f0599207e08f94da8b070ed454f4473838a160c40f919908e616c46734c1b85aa09b414844739836566c2a7856d0ad6337c6738ce117be171c261809b0b56072466e83cb0dde116c3f488430fce220c3c5880b106e1d0ca8a8523093231a423983b72b75306e66d84bb19ce178c2f0856d0b2633943418c1b0e6d548e341848aa33307142c18b0919ce317c63485b303920ef4a088bf103ce02cc07d8cdf19b656641408ce10b8e130c2d386d52b413e6626188429a6b16cc2f04cb38dde56da62fc5b327d9047608e8bf09837124424580af0f552fce059941097e30ef49eb4485877a5044242873c857f030434e82be963b02cc0f24b0181ba0b3a140c5cf0ad617720e2c583103e07145f88281075e0ec41d58b1d07c60db41a984bf0bc615b42b581b7037206c434a80e901d602f4a5b8f99190a15ac2b6821718262fcc5804c138daa34a25f9d1992266041465981451a452c761d88d3485030714ad195c7103e160c0e28bf10502551425f8cb107c60f842f18353036e06e40d883bf0ada15ac07480eb017a0264a5b8f9918262fcc58e4c139826306c62f8c369f332f6c5e88bef18bf0b6cac44bf384da1bfc0e482d517e6) (q (ReplayFast.packedGroup 6 0x6ae31281aa93db13fc206494d8bfe1a4a49ec1cd038a35d2425c08b094231823aec04d0dc906ae24094fe813b198ca4a406380c602743928ee680c702747738ee300c624f476d875d1afa010c0d58ed68ebb00a413082690882095402d8e911da63aa402584031c2e3bdc3ae8179036238fc951884a8ebb016c01481cd179638fc3ae884a927b0274773893d129a35f249ec063013a3b9c0208e91049224f24a6c255127b50f4754492783de28da474c21b0545016602d805900ae3b6c75488611c7d1f3613482611da63e3c748406380c60274773805111aa3b5c0e881cf0f9a23a401347cd813a1f3477348e987e63b6c0d5c4330355235631288b789021042031c09d1dce073c0e88063004e1f36106820f01fb3a441248ea880c73b7c04e8ee71b6e0fc476b80630fea20942338445096d02766db85a1039e163c0e8809d01fa009c1f883f31dae3b6c3e68edf091a21a6233893c8f9b02743b3821f00a103f604e876700a2087c3e68ee307120e6c10682a30c06083c04e80510c3636dc2d083910b1e3b7c07e8ed7091a119c34786af1dde0b2c4a6869d13c503f61068e910712072c1cb87f31c2e104c27f8ef3062e0bc407e88b68f9b02743b380510c360824106838907360a8c30d8db70caa153c0e585970b1e176c46a8935013627b43418a2a8f5f54043b3c1cf03a2547a249c39b072207440e6863b0c820b2c06c409d80a2027404fc6b50cb90276028809d1dae186c0e68edf0c663b6c217809e858b17dc349421f8c36082635a8654813b014430d804f00863a4404e8d7c8357073404fc1c51ccd027612395191d510146474809d00a23b5c02780431d2235f413082471dce549c7544051813a36dc77588e907120e6c15485a10b1e0fe4309846b092601441448e910096385c0208d7d07f200a40e5858f0b3a06ac10494810fea1fec3b38761044618ac779851309c2321c59380ff013d08262268435058a3b9a0d5c0411afa087c0d5844d086a3b9c3198eda8357012c70b80411afa00a4a4087f50ff61d9c3b081ab013f020c00280fd013d06ae0258e17008235f40c68e6680a3163c2d083f9092602746db8eeb08d623a41c4839b05520144020804b1afa06ac1048ed304d2094477391971d5108260d5862b2bb106ae70b83f90b1e16747798513124d01462c785a107f2124c04e8db71dd611ac474802907120e6c15482091afa01440d58d7d1d22097476942c5a89a3b6a0d5c46b0c260b140bc81b703563b8c71f844b00ae522ca4042c588d6297c0408bea8413072c571803f1c2e03f60ea8e66813b23a41c4839b055216842c782c51b9e1ebc2498f2b0f9a365c02095db10d23d1404e8dff01be3d64233842f17d502767a280411d461864104803f1c5e0fa401481cb0116018473f81d5013a021c3b1876b14721d143d380fd043121a692a82c511d21f346cb804110d23a8a019c17b006521a61cd83910486096c7628f750c8208f443482ce97a7073442ec1c51cfd1f36162838907360aa4474801100261f341338f748f9b096475186210b420e6c1c8824d04c63b147868641047a1b0c304866d0ee254ba3d7c04f00863a8c3a8c2591b2d0b5e04580a0858b1ebc1c4839b055223a416b87cd050e16842c782c507f211ac249838907220f845f042c587120e6c15488e905ae1ebc3a895ed042a038caee82c52bc91d463e682870396010c01f87512bda387473781d5010e28e4121825704b605ec7588efb1e4e52ec72347518b1e16840218493007e0104143861308d61d44708885d1c4a2ff45f58243085e384c71086472baa08f242ec46b0b1e1684249925517d638842198e2b0d66197242ace73086639ea3a8c85517d601040e58ae30052021c52f80ff0202101c3fd87510ca6086474f48558086010401f88550c76532242ac1cb15c60e242c783970b3a0c5c2898bd3020a2fe23e6cd690086010401f95db1b62096c6e5863b299236a46d88dbd0712163c1cb859d1baa0c5c2898bd48f5f1ebc16b885504ce372c31d8dcb11d20044009838907360aa41c8824d04b2098c6d98db110ba08f431087cc90ab5774162824d1b651ebe16b88e910aa2fec3d782671bf65774162824d1d811ebe13387af1e4e013c6ddc2591d3d1ebe21a87ae97f749541338f40924b18ec95b485590aa01fcaf2828711d20e241cd82a90b42073c2c7859d03a2516c02586210926098c49295d90a2609347588e131d9a11ac493c4e117f124961268eac90ab0b5c42a81d1039a0b1406c485580fe038a3e6c5ff2a5d1ebe23587ae8d870e5c2ce840317f50b5e474801100260e241cd82a90b42165c1c8858f072e167442a892705961f3412c826704c6217416b8ea51ef21b0c788485d872e16746d88dcb1b761b0e3108641080638c216bc58f0b4223a42cb859d10aa0e6c1c8892705961f3412c826704c6217424980290022004c1c482a9050e1b0c49282d71d2e3c645a6c6210c650b5e14382d6924b072c74f8f27009611ac7158ae303aa39ea361c6c31e4e184c305846b086a215e42d945129011b0e31a83eb050e19843208b4d1d2a3bec31086130c1611ac3048857124a1b0c3a34b4d8c820e5c2ce94bb08062d343108e318c122feeaec86d0969b165c20b859d0a9a3a5c71c8ea708d614845fd485d8022004c1cb859d009e3a7c42e8e948f9b) (ReplayFast.packedGroup 6 0x7bc5ad4c6180c637ec07184b100de37b42198df097f30e6c1c882cf039a07147338ddb1b5a3a0c73d824f1096398c2108e7297ef3b0415c8f7897d7274c5e6c49d09363d22210c07b08412c9e201854693a716842cb858f0b3a37d470184991be12546358895101cd255e6fd824f1bc11eb621c87ac92ab399c73d824f1cc5254603180690d6203aa47fc8ff1d52099c76048ff849a095477346c380c6002c1cd83890d8635b4039895512a20aa447f8d7c92a3255403186c31ada01d403980710c3635e46be839b072210046cd82cb056615bc4a8495580c61b0c6b680731af235f41278d9292a335c46bc8d890b2e0e441cb859d1b420d442a68521064e307a004c009021523fe68e95e48d8702f4071449389423112031c0510d86124c258806291bf36f46e584331b8122de0e288b5916e22d421984491e7922de78c8f27087a3c8a45ac8ff1e81209e2f985f5004d12c63128043116d018e2588063116a1b0c46f8041104e12c4031825b12a239840e681c492a3578ca1e895091bf209c03181d1039e009c2f983f30962237c36149299b7a3bec73781d5060e387246fc24f04b609943b381cd011224a40e28951044e25542198eb111be3bea4aaceb511be3bfa4a8c25b12aa10cc74c49298ece39847318e6b044e237e1b5950c90ab215473748278d86237c48f882691bf12c403188b5841a083caf148278962372c24986c300c601441cd81cf0712072c0e888270d62037c6fd8e7b1252237c1518e9f12a20a0c71588b5007e009a46fc1cf0396074402088df004d2546af18e9f0c8e095c0198f092536394a494c1cf03a20754715803f004e0fcc7a0803f1e4e02240e681b5038a23fe2188f66904f12c4361806300a2209c49484b11ef2018c1cd8391059e37ec15a88fe9253124c06f86c291ff12c47bc8dcb09261b0c031839b0712037c210823d1bf63d043b384a100820a8c74f82831799209e7bc8f270736073c1c8858f0b3a074476082cb0566578c12586270082089c784802707ca0c1c7be85131c5613844ab44b18926027c0284493892612c43b880e6896325443618493041e018c0e781d109623d5441383f3004e010412d8006904f25442588f550d86124c107891f1e3a073479c8433038a39da258c6c30926083c48f8051039e074441386270082089c3b380272a1a0fcc867892911fe119c25889b091ff0fcc47f89b0925316842c7848d1355209e03186c309262544413820f123e0e6c1c482a3287a16842c7848d12522fdc4aa846713a52556793825b1d2d24a625888ff08ce2fac21784451e8123fe78c84991e5d209e13d889d104e255244ec0411251209e107891f11fe209c2228dcb05063a7a413c20f104e50f444e4827923e23fc41389d3abc236c2413c28308ce3a7c752882717a925566e28283000d23fe47f8dbc92a719044a040058932119c00249518926190402889418c36196a496ce6104ae39aa44ec5a10b2e163c2ce8dc105063a6a434c66329f1124e031849310d2578c2d085970b1e1674a26889c923f073c0e883f10086009a44eceb504863a6a2f3c767288d124e434806312820e441cd84930592168444e838910d20a8c2f386c300c601442c78953123e12344a88467125a3a34a278ddf0c72126c04582b12a6d247e1c8839b0592254c0e781d10086009c48f89d30506126c6ef4953839e0744217895100861d9c013860312aa53dcaef891312a60a0c86b49519d2e37b4758828309360ac45e6449390d2018c4a884932bc525561c48397087210dc4198e9f1ece13fc28082831efa38ac18b82f1122d124e028861b092655524a8c39b07222c9a4a0cdb3048636c244ec89d07120e6c43482a300a216842c783f1091a018c1c895dd12820b2a47fc2831d2d22761c4839b10d20a8c02885a10b1e0fc424685e700c60e44164889d11fe577c4a0d5172bc523fe4a8895508ce126c6f6489d9b66369424d82b112a921a62f381d1039e516c2d0858f091a08343618041004e22740318051039a21a46de842f1281232645388d904022422434c1d1039e083402080270ece516c31388691d62093c32d8f26913b0fcc361838903960e440e68dc11e32119c46488ff1ce607541008e21113a26ac0d983da9047083402080268bcf3ae46e286c300c6073c0e5858f0b3a0744127824304963d540038f03041a516c020905d07ca009c78e8e251ec2144c27088d103aa39da258cbf91b81001621780350962179c41180050eca02825fcc4991ba12f5624c84b0928307146d6493d8ade151a361c6c301d524b61418bea8d8724f4361892c927b24f44a08d9300c6073c0e88bf91e82364c793843517a92fee1318f0897f3516c6dd4b27859657724a0c6c300a21ad430d839b07222504acb82ca94bf09641318e948d87014435894d300a2297c49e80630d86364a168c04b05a11b0e331824d04b2098c7608e9f1e12083c323862712521b0c009860894bf014449e839b07120a8c59386b10c4e297c5eac1cd038a39ea593c05107120e6c15186270d6251e252fc1d1039e516c92a8a3928f2364a51cca39086a51e47a04a39a8f23c9a49ec06304ce24f40318a3784b635da49ec93d039e0744a2d8a371b0a10cc2248d891b1e0fcc950870d1b4128de1338062927b018c133893c925b0e6c1c881d1039a511c32682cb1259))))) (q (q (q (ReplayFast.packedGroup 6 0x1b4164806f001624b4072838907b6361407387af01fa209c4348bea904f3ae4781824b1dbd1ebe313829f04491d9e031803d0112018c01e88270ece22741c880e507120f6c0e781d11252009c10780fd01c219643d786af289a26b448f89d3179a12847ae492980c624b41c880e507120f6c0e683f301c2071448f8929127b10644d849298b1e26e414089c0923f03944948efe916f24b40e781d100d6018c01e889d127a03f4107891f004e0fcc21581cd035e22da49ec06b00c600f441387670cb524b649e8e6300da03947338063113a24b249ec0e51cd6092c73349298b42165c2c7859d1db6018c12b889d1d35217671d824b1c7d208e75a824b1db50b4e132824f1d5903962cb859d039a03940dc81ad164a0b4c1078403123e151c4a99431116a0714a3b42d381ca06b40dc85970b3a0b4c411861b127a55ba411cb2505a60fcc41180fc85a72c9416987af81b6018a169cb2501ca217430d81ad0b2e16740dc854507360e441cb81cd0ade0d4404387670f5e54cc35782c905a628ec7318eb51d7a24a4758485d81ca25540d685970b3a06e42a28b25039e07440e68ab9038a22d4258945b000221744f3843712ad2c9604280e4957307347318ec11d6a3af421e81c494f3128453c4a3b947637c47a78f491e7a0ae4193851d183d28ee2cb85a10b1e16740e68a3b1f2a3a0c70183270a4207bc5c04a3b839a179c6fc8e090a360c9c60f869d1985179e15c84a1092752345af42d38b2e0e6c1c882d30b3a15147288dd71c76392c72c8e5f0a320ae424940e587360e442c7859d01ca28ec034806d00de01ac1648e3b1c7e375c725824f04860ac47298e3908024f7c82e83e51cb2179c7068e5b0a2612847238a4189c2310a51dc06313db00f4044489d853e2272072c0e5001600f40314827839e074441349e79ece092475e49579d7209247aa40e581ca04e41c48391072e022403680fd0c3615bc1a883e106ed0aae2908c4481fb578c07e8ee681cb039431382ab0449249e4ab8de491bf190c35345e78f021a1c32e42ab853e523c03140e589620384031806d00de0aac3138227060e0392155c09f039a2554af181c51dce3aa42f3843310b90396070806300de01b406f84b106a6163c2ce862707ca089c28980e50556384c70b824f013e38aa155c1390396165c2ce81cd0aea15342b78955038a05ec46f8c6103aa249a072c39107360b2403180530272072c2cb859d0a8a0aac10580e51c523b8c6fc8dc91cf20ac40ea817b1475039617480e51be23c647108dc1011642ca072c1cd01ca3874707892988620712072c51b039606040728929148121767a082491d31179e74b82491e4d0aae2ce858f0a1a165c09c85451d7a3ad47588e1301cb146c26d8181157101460728f5900a2002c2f38f2b17a6217476282ab1bfe01d40348f451b2e11047ba8b2513cd0aae42e8ec517a6179c7958051001603947ac839b07120e441cb80bd13da395c03580791b2e3d14220843f1eea3dac89687f329c638bc7c48b251d460aac18b82f11dd60b2415895db17912c96896839b07120aa486649ed817a217476285e71e56014400580e51eb20e6c1c48391039a27b46cb80e11dd60b241548e7f056243340f795db168d27b642e8ec5049a3baa42ecbd30bce3cac028807b00da3d146cb84412a4e3dd22f3c1cd10ba179c6cb844d086a3dd47a28b4d00a2006c0058d6d1d8a279e1238ea28bcf0144005839b071201b40378f4508663dd42f38d1d055203940708f588bcf3b1475182431dd501462f3805093c718a44f645e78bce3dd40728f590736073c1c481cb03a207340708d971cfe07142268f2b28b6012424189e6919710d420e475189fe1b9a2f3c0e51eb2179c6cb944d1e8a0734031912d1e5610d442e45e781c20142072c1cd1cfe07143a88dff01ca3d1424d88cb164a278c7518389072e073421c84371eea3daca6787f31f120c5c71782f116de25c40f7891f00d6395a072cb2501ca373c02488cb00de179a465c751119535b60e781d1041e01ec0134b2593c612b42c785a109161d440728dcf01d20e6c1c481cb03a200f44f3c2a501751d4677589e31d4603946e780db0ea1278e5e989e31b2e10ec2298f45169a3dd24f1c9e301ca373c023806f1e8a10e42178f751e56347405a878093c703946e78047041a073c0e8945b004e0fcc795842f1e89232e25680e881cb2f4c0728d970132363a072c0e51bfe02646b64823839e074441140e581ca365c465849d09363e149338f44919703946cb84ad0b42163c04c8491119601bc7a289e31e5601bc7a281cd1cfe07143c084391ee9278e233842f1a25232e0728d97095a16842c780990922073c0e581d111963cac23389e313cd232e04c839b039e0e240e581d1123e516c46589e30556026c49549e793ce2c940138e7f007e07547174da580ee0cf411c4d8f895a16842c7849108a6111c7ba8f2b0c3e1044005805081cb01fc05e8099095a03926c2c1cb039a35e65868d75971a08045494d718b9a07ca6b6c06900a135a600580d8990f5534a404bf980e603624a8c95100c601a4075806300e601a436186b511fd2fde77384411db525464a8839b0722039c35a8063059e2fe463080e3097e12c4035806d00de21545fb8c871dae10cc76d4c8787360e4416795df18552fde0e68e5317ee) (ReplayFast.packedGroup 6 0x422274bc30f1cc2089274ac6f50e8505960b28161004d3a3673f8077059131163988c449cff0b3c16486472a1939ee2da94589cf33f747e782491f99355e2b08d569cef50842894e6f899a168a735c79b1ccf15040d04e639cc24bdc1874e61861e18ac1894b5f85ba2d7a706c5c70aaa383272fc5c927c5396e44187429cb300fc0974e578b761a0c39f4d9b9b360a42729c26d05152ffe3a1869d17fd39462d481010ac213b2723c6490df9149e37984c30aa605142934e439b360a2a71fc25f259137a66f4834a9c773ff47f2825f200d38e62cd858d0a1938c609c81a09c5f172467c4c8b8de621de26185c710ed069e64581a69c5316a47144e2b97e20c2cac44e219c4249acaba90169c43388412a8261249938a608081da86030e5418082a49c4b0d9c54c4bc98e5e0ecc5e482a50b1e0c2439f4e219fce09247fd4e1d8202568270bc5fb0c021a926ebc3b30436375a709c3b30dba1a2439c4e1184c6099c12692d29c1f092c7ff4e0d898621da704c433206d380e16e83469bff0c8c1604dfba3ce42e415c91f89bf337d46c182651b2937d66bf8ed504d23ba26f8c06b02d937b61ca82a2817316e405c4de98c9601cc11e4de58e861a7467c4de180d605ca6efc35f1531375e01e82a29bab0b3c16486471ba301b4a864dcf8aaa4fd26e5c13b06592dbe2dc8b6e9b931734a364dc5827e1bd41974dc184de0edc342873f06120a926dec6970d6d36ee34b87429b6f18ec3044db38d0e0a9a6d8c6830e7936b62c48544821b01242864109836207ea001c10d000604226d4c2131b0905562c39592829f05540a740d7839e0b7c9f740d581ae03526d0c21b02420c526cdc7bd0f210aee1bf82ba9b2f1b841894d93822a049c0134d8f827e068206ac0d5004d28a60888026944b289451486089b0b0b7c0134d81a8d60f1cae04d7d88b633e26bbc7af062d35b61658c61059d34ae0238d1c98f701cc2014c6180e65432622c2e10741310e2f885ed0e012f261d98bc8843b08741534bfb809210525fbc06d04712fae13783b300b24fcc1514bd386fe0af25e6c21b054d2f2615282fd85fa0e825b7c12b03d52d7e1ea83a0968f09cc33649b1876a26c2592c1450b8e07c205cc3b3025602e40f54ab9876a4f5a351c26f05491a8635086a30c11297e1e193e4947716c4aad4a39874e52e20a4c43b029128de01c910491ff0ea447f44b3807212ca4f3c06b27d5274e1dc94d0936316e49e649ad8a7a34aa4abc3f3254125561e894dc8687128431a82b5068525469aa87070e2a1c4c9a5476f875e079a23ec62708f90c0e181876e8ecb18a43b2492d87e635b2494c04f21991ece1d887b2924f013ca59491f87a256ba47fc5ab2bad237e2e8856d0bbd232ea299421054522de0588582913b02cc40f4877a8d207c2004c08b00620022434c5c7027a07c242ec45b0b4e1612413c15707aa0d1a411d3dd0389201e2de81e88f9b1a2c39e44878d2e1af223ec047053e08a2198c47d090e168a197c33106fa0cba0f0c04503c2540c953476f81e64ac23b2c04d10ed1d2603580f1035205ca361c00b288d17a603880d8872f128461942ab816a1a32072c01b2939031e240945280b30144029c82301ca23fc1cb87af00c601ec41180e5072e189c3d780630016089413d885d044e0c2418388ff00e601dc029839b0b2e0e442ce805904ce3d047158dcb1ca637ec016817d0bd2031c41382cf1ef215347c082b5055517a60458f410c4e0e242c784a109363de47aa86630d621cec34684630902028451c87652579016641180e511fe0e5c3d7806300e6189c005822504f621741138309060e01dc02983890b1e2fdc76d8de500b2385c6db8e3f0116128424d802d02fa3bbc76f80830cc61ac43af87650e7631ec0504397872e3b9c1308e90872f099c6dd40e5904603943618d7d1b261ebc51b40c78cc6208c1cb859d11fe191c42e929b00b2099c12c8f411bf6394c74f83eb00b6189c3d780631b96006c005802b011652541138225060e0c2413d8e2b0da203bc95282af018e1dbca6387650e92200416b85e91196118ca298f2680b3208c42e8bf71c7e3b6c773805904c218c4748841d0c4e1ebc40380631b6e1d84005802b01061f340be8e1690bb217413482671da521765fd8ee690470e441c483e110461ebc4a8865c8f5f011c3d7482381ca1d9c4118d7d1aee095c6c084011b36209c3a08da0904703943b388231d22297c20088271d4a1d04753482384ba096476984011046209e1cd8391254a55e420148239dee465c3828ef28ecf57947548e91048e35f2169c201165d03f632981c481cb1d9c042876700de01b4034892d072203941c483db10ba361407e892705a6208c2508ec904a63de2169cf0905a63b4a07ec76700de165c034885d01fa0e441cd806d059203941cb88b7068e16740e686b52a6618f42a688271c8637a47568eff0bce3c42413c597116e1d9c037859d01fa1ad4a99863d0a9a24b40e681c5072203941c483db00d2361403688271bc2092c6f2485d925a0e44072838907b6361433180fd0d6224b41c881cd0ece01a41cd806d059201bc45b85970b3a1a9c46f863b0a9a07143b3806d00d2249c07e84b100de03944138f091dfe10cc77d48278ece01bc03688b7125a0734411885d083207bc0c28a5481fb0e443b380690736)) (q (ReplayFast.packedGroup 6 0x1b02af9c8231cc957c62f686faabdf1ccc398820d07e218b430455ed8e561c4c78b55eb8e2a3dcaaf4c7271df9579e7b684b11ea5321e7a18f29086a3652307c6110c1e3cca25bc4650c26321c25b55e587621ceaaf1c28520fd57862ec8534abbf18a49ed55dd875e078a8e7ce7904c209548e755db8b9a0f24a35869d1cb71e7c72d55d98d0e1af2a0bc1fb0389185e2e883d103f5086630c9416806f00dc30b82189d6b0c2475a451580d600fc28a55d781de0022a4cc6392931215e235803510ae182aaead5eb0685570620c8cfcab63001c9a2914785e2451aacbc21706c24982ac9c5cf1a61560e5578a6301362912a0bd417080d3aa600b8ea8aaf30ec439c53db8b5a159c9ed554385ba0dacaa15575876236c2aadc63f08495556060879caa9b0e9c0ed553780e62742a7bc3cb03e94bc6377852aa5d353dc22684412609149e2e385268f5b01843d652a587864a9246fc5ad11bd4b1e1d694aaa57b0e6c02c866f07120aa2534c5b114d121be1e2886e856f0f2c15b487387d221ca86fc25b04864ba20eec1dd0f3140ae8158445209d437695e90dd21f20acc86f52bda5e24af4963552f87060d2aa8fc3a917d1545e00a800b01751dfe088877ea59f405412392c49c1f383c967824d2035383e1318e0ea5f34044961825125f1544e3148414aa0713fc18954ff80f250caa7dc64d0c112fee2448bfaa9f3098412392e8a9ef4c2c21a9316a9c75224a45d02b2916413aa69d017202210cc80954d18bda50caa63c3b70e7d53161c68383062152e607a812ea967090c12c9002a91b0834a4654a78b7e1cfa17ece2105fa3ba46bf8df984aa3aaa6facdf91be952761d5949e9adb0e5416e8d6c96df0ed45b740c5899203128f3cfd123ea09548f3548f889a4d925afc1cd16bd3fee3428ea49bf337e413182671e15364e6c993d69c2338447fd4da18766086c6d08301061d5226a449371086a4e42a46c2110549522e2199038a91311042269358a8f3189c349477f899a1dfaa3bd329175629aaa34c15f1c05516ea29840d0e9618a418a545982020682581c6f116050c061d98300a4af0e3c0fd4e119c22495c12782651ff9495e70890070496408a4a6c5f11299401633e868308293fc692b900504863fc292bc259049a495a16fc30705bd513e20880110c1150c6057802685bf514ca1840c585be0312a1ec5f50c061a4a3bfc2df0efd0b162f682c4a8630c2428944fb89f6544aa09c82b09c507763c681dca7eb02ec07353f3817603aa9c2d3852752110482253ef876652229f5c62508192fee3128bfaa7cb0e341c18316945300fc5148088860b018c2d142fd860a0bf271dd3e527de4fac12482611c754fbe9f2826904a638ea9f5cfe904aa493a9f2d3e527d6091412e8e3aa7d74b4c1239022a7cb49f492c82511fe54b2696493e50492098480253e59fe2095492b52c9a55a413c12392ec9ff74f9496092c904d23fea9f2d3e5202e094c80753e584aa094497f53e38bf213429e6c2df022203e29aac6210add4d2e03880731c053616a018d8507414bde03780e8a3d70ad415891eaa5e30ad415892f0a57b0ae49904b5b8bf217b437048078166201a5a4cb5b05aa2d22845d08b051249a295bcb4b0aba2d3a958c3c122e139862c480f89b2f39846cb52a7802e002c09a52a58b8e05140fa52a38c0a17cc3735093a12607548a542bd85aa0af2950d5892b622a7a5d0ca5701022e828cbc2a90096558215ec26d057944164949505296e123a866cb530402298223bc5b708ee1cea7a4c6d51e9142e62ad813d1cd621a2859c2db1ed5079e0f386e6a11318ac3714d5d9aba327278ecf1d18e50b9e11380170be20b9a7ffc10119213f96a7695050e6d3b161e18ec49f2b08dc1a64f8f874e16a4a7d4bd3845a0d745e991709f1308e45fb807703753e160e381c915ad02de2de811b016d3e0612490469efb1714261885d19f13a561e28e949e5f03fc79740b7816e0792366c6490d993de62f68f2a9d3f1d0c6b88e9f06553dd66e4879b0fba1bc46e54f6b84da0e943a64f67875e52aa6e5c2db06ae372a7b0c5f90a6d3d763e882f682672fc4ae981329eb316dc6804f5587760e827a7c6270d193d261d38ebd1dad3d161ab832c9abb1b546ae4d8f8ab6363a756cb1315323ab407f9177222653143724f4185b60bd279ec3c51d2a1bd409f94a68f9b0eec3e64e958b8a3a5279cc1691a0d3cbe0818b349e5717bc3564ebd820a3af2793c2e3069538c62a78e309e471a0c39b4f1d86ca2a6278cc6d305f53c462db873a9e1b041436a82f69e1318fc3044edb8da63b6a781c6c72b8e1bf277fc0450dc9399e733878e9bd30e1c1ed4827ab7e055c6f488269df70a8c77bc6271dbd3bce11882c89ddf0b8c1d04eeb854a3b9e0238ee38c42089a76fc041044d3b6e10a82f49daf0e9c2d4810503b53b4e01f812c964b0f0c5924ecd8bda1b8a764c04f21a53b160a285c7065a560c0f84ec199520d546394ebda8260bda75cc2a9054a3ad602391d49d63011c022830e9d5b2e4c54c813b19513aa6005812e9d4f17341e581f09d4b0edc36f85b70e7d35c61e58d709bbf377c6544d259d2e0104187479387a61e4a552caa50ac615846924aa5957615745524ea38c42187418a4e9f84561a5c05e82cc9d3708c4ad4807105993a6698092610512) (q (ReplayFast.packedGroup 6 0x1a4035806d122a0e741c588b701c22b44191843307b624a425882a887b73acc1278ed886472454004806900da01ac45b80e1073a006c1c583231caa4f7c04f82a886472b441c9859503fe1ccc398859b041a0c8c7618de31cca1884304863d0c7615347688a791d950c8e5688393073a0b2439987310b2a0e642cd820d064637f46f386210c1218f431d83510a9a382cb068e0486472b441c9839d05921ccc398820d07b607bc19182b105723ba477886211b6d0f6e1c9859503fe1ccc39883990b36083473e86210c1218f431d83510a9a179c742432395a20e4c1ce82c90b2a07fc52583db1dd239a40c2832287b70e4c2ca81ff0b1a0e2c0f48acf04960c8c6e683db1cfa07541838e2c86470e4c2ca81ff0e661cc41cc859b041a1884304863d06a215345ac8b630bce0c8c79e4ad18b1a0e2c0f48393073a0b242ca81ff1be63adc7268dc31dba39d415881ef159e292c0ea8185049e388c780905d1e8522de0428008892312446f1824b1bd512462488eaf1da23b2c2908321056a307a248c5e704963c4a1edcec304963c2a004c041122a0e741c5808900120fc42f985fb044a089c45b83db01c20aa424895ff04123da47a184311e511246044839307e217ec1ed940501be03841c58399299629ec0dc918d29921244568843315ff3c041328edc95a316541c993dd07e237bc7388e4903de23da248c59507264f747168e7d1caa37346fe81ef03aa2b421edc38b07323c94b00918d29923d0c02fcf29085e3d5a004c04101120e742cf838b0732002402f83db0922593c76443db8b3e0e74020800900be0074044891507160e641068f2514f606e41ed95951cc608821edc041011224542cf839d0012017c79281b914f6532c1c98097019a5824a3b8e0314520f6c2178eb71e02092c76e43db87160e4c1ed858d27ae36fc7388eb31c3e3bf472481d5063a2bfa514cee11e0a092c75d405f81c2037c04b4009808202240bc8915073a0e2c1c983990b36083401380ed2682124407080df2c120ba451480f9035a05446928e7f05523e2425880091dca3c1c1258ebe8013579c75b8dc31be63c6c711820b00be0fa426d8008abcf10c47598ed904963bf2248c915073a167c1c5858d1e4a24a4a2980b52aa2124432e866f2bce583c79d843d1ead583e22784371e85579e79f8f690872579a792cf252c1e3cfc2178f52ac1f110c2188f3a9e4b3c6c78f84371e492456b12963f008201bc04483f3073a167c106891501c2037c04b80272c121dfcab85609873a0e2c11082270c4e0aa29a0d4cb14f603e248ac9152c4a58fcb25804100de02249a0960f03721ed4b045341922a5894b1f964b008201bc044963307e61ccc2cf839f071616542c683990b3608343168ec90a9653ec36681252c9e143c1f29341089e593475f564fa99e4632b26c253049e3b8476a844f03723b92b25c04100de0224b19839d07160e4c1068f29125218b476495ef0a96514c45b94fb0c8a049405a95511d863dec7168dcd1dd20b2c1598af503aa39f2b24d633041a18b4a7d96479d86590e1268ee8ac4b5894b1989151e5216541f9820d0b1a1ccc2cf839f0c5a1b347c18ec92c863da4b2387091efd591e18496458e223c2ab21d6252c662454794862d041a16541f9858d0e66167c1cf86cd248a13fc7bf87051f05589648a84552c4a4914386859507e608342c687330b3e0e7c31686cd1ee613fcb20c7191f2d58963988f250e2a589479b47158e2a1c1c77e90891e6558fe10689151b0e18b42ca83f30b1a1ccc2cf839f0d9a368cb198d952c7e58ec6c6563fa48a113c6c884ff2c7b1c1c6cf563b91aa24a248ac653122958e66bd824f1afd58de770824f1d75463653d81b9062530661f9839d0b3e0e2c10680e10112025c15480270efe088248ad633122a3654037918d2c6624546ca806f008202241f987330b3e1cc41cf8595072616341cc820d29f61b3430482271d863e0c32296351eae110c7b494cb037239541a58f0b06423062b1ac20b05d202240bc83e9073a167c1cc859b01be03846fe8dcd012e017c0138a2901da03e471680092996136c7b45633841a1884784491588963da448a96291f064224b18c7051efd24562138f0b07260e6448a82511d8524563bd8915232158bea0b8e7ca9f71ccc39883f329f5540e92285012a0558b62d384c309ce116c2e18846ac571cc432586faac531cc4b124e478e62391ab13c7191b3d589632485390df5588e38f8f3eac431c1c064561f9e9a58763838f5091ab013c1ce838b11a94226398872f2111586e398872f0e323bd4844c30921115866399839d072619149e282c90d5923568b788d505513c26399873107e63c226d5c7330b3e0e7c2ca858d1e6e3c6c1f986cc805b208c738402b805600b46d5561788d65202b0ac441089a3c6ab09cf6908823642b06c3270a425832b08cda31ea210d479b49978dde265ab07d60f1e4a11147a9560f8892113c78f560d8566307ab05cf650e2a3c12b04cf370e2a3bf2b03ca992c0b2e4c1008b12ac071c9c3868f16ac03580421c84451e35580679d84331e3d57aeaf58f06abff57fc219843d1e4957fe79f84491e3557f63958f3e98333ba4761839d07260b2c7bd82b31831307624e8c1c98330e2c1c983db183157ee3248318abf3505c73255f79e02019c75755f58c4e) (ReplayFast.packedGroup 6 0x379c1278de289231cc439789f70139106e03080090056000c20d84911f0e1ebc6e984670e5e3462248c41b00c212446ce802f000612da248c06108ca19bc308841b001200ac35d8003073a0e2c9ef8d1309361244702461188360024030802b0006107c7c3860f88ca345a248c0db0551107e399872f1e9d106e24c80030e5e3482030c00900561ccc398872f041a3c7c20f8f290c420184796868d0d5e3cc424c8a050c1218f43a08f3680c3002478f860f1e6212643078f310c6a00240308f1f0056000c689841b08d221946df8805083a016c248460f80c219bc20f8f290c421ccc1ce87310716083431d86090026089415487711d663b64126849181b6361a20dc41f1e5218841068ed9083618bc31d86411e623acc33094fc88371ccc398872f140a1822030c0091e3e000c6f7849b00c21244400406180c21cc420e841b0c5e18dc28b86fb1e6d124624d887a883f3b641328267049e3bf46c38eb300da100c38a8f36880b3ddc48080c8872f00d4b0b40658e3a3c12004c009072e3ca4032854f00061634397859b0146142c7bf8c130e4613643848c7d1e163e0c183822f1c590e5e1cb80650a9e105c39885950b361c7c38980a31b3e3e5c12a886b1d9d0f6e6cc82671dd90e5e032854f014601942a780090b1a166c28583971e523dfc1ed87231e150f6e26c854f082e1654397859b07b6151472a851b1ab50f6e02090b0872f0194001839d072618c430783db1e6610147f78e5d083e0e5c355441f87b6107c032440580061ffca118a371c66101420fc72b1e291016a9483070c4e0ac4a5143db8e3e01921cbc06d067a037c73f8bf680cb0e5c38c8064872f002431c839680cb18e40048065072f0f6c7b440658c72019430895e880cb124431c8769253218ac3188639072e000c398872f11323c5c77e8e1b00721b8426984050fe251fc48a89ad2c56391428b8065083d2456318841700060e4c1cc95f71d5e107c12a85171b061bfc8ec83469133000c2ca839304d2094c13288991af64764afc4899a53218ac00187330e621cbc10689151b4635bc4d6864b0dc258ac6b986090ad205fc44c4915800616541c991d9282e39a23b4c7271e2918e61cb8009211218e47bf8f9714961aae767824f1de918e61cb80090c721c647c146398ed200240018719045e2454716422f9e52292c76180670c7212cc3f886ab28fe28a4a4c949b0c86145c7bd86ff06361a741174a4b8e62192c19f86fc94531cc437d86fd0a2e0cfca4c8ec2922b0024a948307036e528c3138375067e0ac438c96471b291da600490891ede1c647b444919ede028e31580a28907215c6e643db800616541c98df523b258ba1cbc48307b60e5a241c00906464224b2243dba1121bacb01439780120c8e386963081471cc4397929901450026310805f00120c8c06e84830c820e5c778824d1d950e5e19183930006002406e84830c820e74310805f05960f6c3978d210d3a0e5a1edc3db1cd1120e3108733073a1cc41c5820d0c12082400982a904490f6ea9b824d1cc90e5e0e280d3187612fc61c43238b2a188402f83930006208c1ce82cf1d0a377473482b5072d002604f800905bf4f7c158c39d07160ac2004c0090cb9028e71c86e0801318843598d9d0e8215bc6d14003922a0024001862105be514c2b7961101461c146cf90890e22360a051c00905be514c1918003122a18842b79611086a028c3828f3281470b7ca2983232112028a191c00905be514c48a80030c4215bcb088d8b1e36111c79d805f0e823d2a16fc003073a0e2c16f89292aa2197216fc003005602e625e865c814710d476c82631df9017e31d93ba8057167c2c6848d0f5e122a001c05f001224546438d951e8624a47649453248a10fc21d827b05d2118c26996131eae45bc2808dcd1c5a00ac73e81d5031a028c001877d0ed1017e004891507160b7c764924500be02e422084551e7e13fc2b48f4d2a861bfcb0e40b985be0e2c6c5843d1b2213fc2b48d9f2a861bfc3838da280bf245400482df1252514c76492450172017c24183231b1610f46c884ff2c4d0c8e397844108aa370c79f85011c4639d40ea818d148d0b7eb0a8d8b0866361a02fd4871b1a110479d4009922a0e741c5804100123b8c1108ec9044e189c02f8f432c020ac607082a880bf002476480411dc6245402f80e12c11017eb00805e801300240348915064601ac036801b0e660e743988393073208341648a4b2c020b7c79d8df31d6e393476e8f43056218842b7860906a23d4431d8327183a3d2a16fc009010a24541918a4b2c023c94035806d00d2006c39987310b2a16342cd820d00be4f7c310860907b628a416f8490945317b42b7947a892317b4b008393073a0b242ca81ff0732166c1a38a29085e3ca47248ed90ade18ec2a6849094970c8c0048915125257bca2983db87260e74034806d059201ac1c595510d520f6c79d8df31d6e3b747a5849d14950f6e1c9839d05920f6c2498e3d1c82393c6ec849b14970ac462444938b2a0e4c1ce82c90d5207fc1cc859b09263ba46f38eab1de218f41a8854d0bcd124e35484931d76378c765849b056a3122249c5950d520e4c0ff84931bee381415984991891124e354859507260e642cd82b1116e3dec7af863d09360d442a68492916f0ac42508c4887b710e4b1b43238012)))) (q (q (ReplayFast.packedGroup 6 0x28c7a58d1301b608ba051c7330e6218ec304872f13ed019600496331e36188403084ad00561ccc398872f041a1ebc1ed8dc31e96119c4fb86090c7a1d047a8402d801200b46c580091e863b740518064845f12746f940a380123d0c76e80a304ca3c02051c0090c6901961278eb6805b083401682b100ca366431394fb2c710196004820d045e0b7c1f98061095a00ac398820d01460e5c38f87131f163e5c20f80650c9219da1cbc3f30e66167c1cf85950b1a08347b68f6f0c4e1c1c3668f7285bf010403084ad0056000c2ca839307321ed420d82df2996505c3bd84671c6e32bc73283271d150b7e02080030b2a0e4ca6594171d021ebc6d742b1805a0fcc03084ad0056000c399839d0e620e4c1068f771e521ebc3138dcd29f6182477484671d8619147bd82cb056630c2016c00305620b7c0168f7b0b2a0e4c9e288231cf900b6001859507260e5c79893c500590e5e020839307320e5c3bd8403083701bc3da8089299606e41a54403841a0e5ca7d862b00c211942018ef51f221dc410694fb0c56381c03084ad005616541c9858d0bba3a1c9ee8ba704ca07bc78a88611cb9100e1cb806f0c9a50cc201871f1dca099478344038b2a166c4308b26872f0184232804107e612b401580030e661cc410683970c8a182431584031d9e106c38f8ebe88373b3c037858d0b3629ec70a85132b09100e037824f04a63bd476a871f1dca0f760dc8088872f3b2c1278ef085bf0ac41f987330e6208346ca8d9d0c8a18243158d9f0e0e1c7c6d196291b210ac61588d7f00c20ac46c384651b2a1a5c33784ad00560e741c986370d7631041ee82cb1bea01d420190892c7a368a158c0610d2e19bc256802b00060ac416f86bb0c1e0e5a1eec697073a0e4c167842118820ad430843978d2e0e741c9839701b60b3c210824f1d650e5e337839d07160aa46df8469050e2ff216fc061000612b401586970cde12b476c86bb0c1d0ac6030866f1e52119434b8061095a00ac00186bb1a2d0186004800300c20e5c33782b108360b7c7a18f291b2a184c1ee80e109061aaa16fd63305be362a20dc2b100c20e5c00480030e661cc42c6872f0b36083420d8f1b1e860fa430986210c1a41748448e230a263d3425984e10fe2198450a86088cc318bc31d863d0c823d2c7a88eb70cc21b1410587468c1b0024780800904c63b7220dc2b12c663ba412694d51d850ac615880610c1a0024352841b1b163c0434695fc8d4b1a9420dc6ab08363672355c0030b2a0e4c93380df10463a12352d0890012362c7a696230d1b000c2ca839323b2505c73a460d8012183431cc63921121c647a6463980122bfa306d4d50937099c6fc42b180c2194415883dd2c3637d2191d0890ca20c8a1eec0030b2a0e4c1ee42b180c20e5c337849b0c1a010403780df05623064a6882248c1b18341338d868c1b018424d83970c1a000c42b863904ce35ac75a8d9f0e0e368c1278b6b1af518e63288df48c6f0abc15984211af5126e0048265049e099c7808eb70c6a362a1cbc009072e3d1c76e809f1e86126c6c58265049e3c0475b8635a5560f94b0f449b813e3d0c248c2671db90e5e10683f32c660e5c7948f770c4e53ec7748ec3049a3654020806f2c6a089a20dd4d52c310e5ea6a80030b2a0e4c1cb8eab04aa35fc1eec0df104639a21cbc0030b2a0e4c12782671af6037caf9422f9e5a189c38a8daa80c3002479d96331eae01840048f3b2c663d5c1f987330b3e0e7c2ca858d041a18ac36690892c150196399872f28f101867b187070e3e3d94b148f528013002411780611eae019438c8f6280cb3b8413382651b1a0f947824061845e00243108ee100c24224782824b2a323aea030c009045e000c0158621072e0f6c7af8ee10f5e371c4258df71ec601840328c7b0e0a3d92030c22f00123d8c0158621072e0f6c7af8ee100c2000c1ce83930b1a166c75d82cb0566092c782905d1c4e144c2708c34872f188411780610012000c399839d0e620e4c2c6859b041a3d6c1ee8f5f0c6a198420d86090c7a19047b28ebb072e371c77082cb056609341258d8d1e0a036c1f2905d1bee3d8c7138513094229021cbc20b0c260fac1cb87f128fe1d1c37694988837004c68e822f00120f74030839d07161634397859b0552124420d8f0489233b8400d839d0726098c1258d8d1d76036c16789d087bb1884399839d0e620e2c1c9872f041a18ec30480131a3a0aa424883dd13991246117806100121634397859b0837417475a8e270a263d8c2708a14845f0184004802b0e661cc4106841b045e188431d8609002634741ed839d07161cbc154849108ca27da248ceed09221dc4763824d01b63662248c72f1c02126c50243db8e661cbc357868c845f0184117846508ce0f6c7bb87af1b990f6e20d8061045e119c24883db0f5e1eb46d343db80c208bc2328eed07b609941278f0f1d8e4aac1f280c90e0e3e2a117c009005608bc0018d168c631ccc1ce83930d4a1aa432382c889231dc424886311d56099c06d8d7a8c63095412780db1afd12466dc824f1b6908be00486c1001200ac313841b092218dc11782552c8508be31b8631049e08bc6ca46379d861c643938ecf21123aba117c003049e092c78583e52a523dfc1918e2d045e3e0a318cee91d5635fc12987191daa0f9477a46119bfa) (ReplayFast.packedGroup 6 0x2674a1c95a307c6089c37e81b9045a1bc4966925f04b24032306c3f507e21a2c05a94148b3f00b44ed45958b6e14322c6c72f039616fc9fd431385ba0da4189446988d223da2c1ca0d0202229a2a1c317036e0c4226ec6ef1445136e1d783ab1175120e1fa83f12a4511a644a82011185106e2d8872f07ea0fdc20d42fd85fa071220dc1cd0905101eab3802d13b9041e2e78544806b0e3ca1540338036004c044402d8036004c203808908d2041c016841b07c500b6234802d006a10f42188107080e17cc00983f1241e037c07083e3261643ac84d81ad03660dbc8d89157044e00cc945449187a24aca234c9c1005a11a42d6855d136911a601a85df07cf173c49e89b8806b11a401683f107e600d4392935a806b0fcc0168449006a0f9c99e4035805a1124083840707e64c5c1f9921d01be038401a90f087cf1ca40164107805a0fcc2348491086211242219386806b0fcc850808b006a17cc1f3801b0026022485887832376457c083805d01de07540198779252e1d141138583110d106e203801b0f06004c858802d0bf617cc1f983f10cb253242b784bf0a22152420d449b8b66177a248c3f307e212449ad844f26ad124621e843726cd120e2e885a284170f5cad7406793560fec4da402d8bf617cc32d8491005a000c009801b0bf617cc1f983f1116a43540339371049e4b62033c4070026006c1f8849b0906037c070802d000617cc2fd83f3116a43542488089044e0ba40bc83e708664bb485390f70416019c1259349035a0f9418391c7278245a427095d68937004c0168003003617cc2fd83f107e622d486a84912722093c971449187e60fc42348491262900b62fd85f307e600b424d865b2721126e1f9802d252a096c98a402d87e200b42348491a63a10cc984402d8bf617cc32d84070026006c1f8848301be038404485fb09224ab4853824304ae4bb49a4823d035a0abc0164493850642a2248c43304b64a22241c48326ca10cc9d44483887210bc9b8440787e20fcc203841d08d317cc2fd865a883b522421f845508964d6a203c5fb0be6107432d8406883b17ec2f9865b0839101e1f983f1080e0866218843d205900ee01d8218883f285436a8982883b0fcc1f8948a883728642a88a0c880f409c202c4492075100e1eb93dc87b716bcae7439f87e60fc41cf92090872483a1cfc42f088a48721cec44d1c110e661b59468872f383c97c433789c2101a199c33706650d262f685f70d1d0c8e0368782863f0ebcaa242fd8ba2177a16fd2e929a50ac636f954284a309448bd851d2449094628d8519230908be117911509b2448a117c4dd09b648520a4c50d2afe143a061d23123e60994900406584b60192051c5ad0bb90196017825f25f900be9a18257263500b60bc90f7011648c4a7491c700ba030c3b987a5040d00ae2d895e48013013c001892d2539000e0158003005a3d4c00495ef1d92019478283091ec61c7c384802e80cb1c5c395802f9eca18f47ab402dac760022015c0091d920e2c1cc9503001200b4af7802b0c963b241849641064600b600495ef00561904001892911aa3d5a015c003001257bc49488d500563d5c31d94532bb21972015c02b0006002449488d51eca3b2418487071ec500ae00495ef0c7a000c49488d51dc23aec1278f56800700247648929009e0e2c1cc84ad0056019400194cf0a02514c18981b9011201a405a80e68007000c00495ef005e028c325802d1d56094c76a40a3800600bcaf680032bd600be032802b001218b42c6859b07ca00ba032d245001100b612782651d5d000e015802d00ca0024af78ec91252013c00183930732514c92280a302923d1c7a18f010d0e18f43208f5106923adc18f8cb8829312b41ce838b0292049428a808900d201b4aa884931c7a39141258e4082930e2c2ca83990b360c4ca6781490c7a19742a18687080a3c3c38b8f6c82933c2c7748f6904963b0c32587171f05028e004924528a600ac016862d1252013c1ce838b0726166c1f295290eda06e4044806900da554416486310cba3b0c7748f431bfa22dc7bd402d80120fe4b25402b801200ac051802d2c920024af78f430c823b741268eb6805b028c015849100123b24051820d0c5a53ec328802c80570024af7802b0c8237d4004862d2a523b2418480a30e660fc4398802b292a57bc3258641029208bc77c414980ca3ddc7bd8e2d1cfa1ebc0c681491b9908be13380a3895a01946cc87af01d500ae00495ef0006028c0158ee91d5618ec77884992936478c400402b80060024af780a3045e094431d802a84a3016c00495ef0c5e000c1268ecb09321074400882523b62f52117c39d072635fc6bd8d950c760b2c6ce8499056630ca051d6390ca200240168ec880cb19bc032406180c224a2032c00912520e741c582a900c302d4a29402faa52143a016c07f073a0e7c1c98df504ce0bf2004c00929aa00b400496330936591a015c24d1d850026004802b0c723d0a015c02d00123c6c0178061095a00ac001820d0c4201947a3861308ca52043fa8859045e09ec33880a31e9508be0048f1b00c201947a38465005a00bc001861329021fc431083e90e661cc410694631a3a004c30486410cc23adc7a6825106123c02016c061095a00ac0048003073a0e2c106802d0c4258cc78d8d8b27be01947a382a908ca)) (q (ReplayFast.packedGroup 6 0x18141f886010df60e7c377872f0b62019c79a936307ce4fea201c82d101d0e7e00d86010cc2271a019c3d716a900862e984028027004c4ee8297080e17ec2f980130caa0fcc1f880210b7a0e7c42a85d90bae4fea010c297080e006c010841b08d216342eb8728804328d4009c297006612fc203801300421c542e785750c021984acf876927e51c5625f87150bc11ca6203801b0b62106c2f084690b9e2fc4ad695888e2b16c4300c01b1399167e05e859e8bcf0f3ca07459fa3d637ea2a1c0b1054513761e695a4883f0ea471443f7879621a21fad58707ea095c12d824325a50fd63d682451c7d0f6e0dc81ad0a910b7e1d587a50a85006e00d8296804b184c42b401b880e006c01080250bb20b7ca3092c701b20f8c07481b907e90b7e01285b10be60b7c20385d90b5e180434986bd146900962fd85f30cb6107c2e784dd0e8a17ec30286fb004a0fdc1ed802b0836101c00d8013038a167c04495a30ada4a8a2cfc3f10e521c5421d842f087240b226ec49707b5136e21c8453204d009620f85cf07b6106c0128497879a50aa012c5fb0c0a1bec3a2857f004a006c0bb85fb2872008406c82df07e6461491292492186179c8f6441f8bc20fde1ed87b30cde1cbc20385d700b24fea1edca35097e28142f085cf0b820f6c203854f0bf618141fb856d0df623946408745038e0b7c1f98a15144627842d4841909864e3c9d28523092e20e21fbc3f50bc2173c16f8a352a720f6c30085fb0be6009400d80130c0a008406c94612a8a1af434983ab025a0fdc37186fb09b6137420f917289b722c42cf88d10206136a2cfc82314290fd600d8013011203a21edc3db16f2559430085f30d1e1ecc51a43db8396101c16f86010be6167c1ed93fb0bae55941fa86930d79160e00394b3259d0f6e1d7839307c10b7e30085fb05be160c1ed89cc89070f540fd43db87b60a5c16f85b3080e16341de85cf27ae56b439d43db852e0b7c203856d18be4a8cac489cc85bf0b7c70b8773052e12e424189cc85bf201470b8773052e12e41ed8687002617cc1f885fb0c021ab4aa283ab04520f8c3fa86af080e0fcc00d8c8103725434a3e81c50e2a54b441282de900b0a5c3b98e170972120c2d785fb0c021ab4aa283ab004a004c09683f70bc2173c2ba840687ef17cc30286e307ed1dce410877290030e2c1f047738ee618042fd88051001209612c824304b6401a411c1011161200640086010be61a4c70b85fb0be6196c3604821852e12fc70b4805a8c21ab2400c7730c0217ec1d895450d591dce14b84070bf60fcc30283f10fea1dcc234856b0ada26e437d8067134e1bbc9b189cd1e6a3cdc1f385b127f51dce3fa88f70ee61e2c3cb8d71017a20023b9c2971c2e1dccacf89cc90030a5c70b84bf002600844e6959f27e91fd614b86010bf6147c35647f1a49e49841268fe88f5b4b0412492fe80cf019c4d347a5871a50123bcc3ab2955160e18f86ac8807034c20143f587ea0fc42c147739186247447f89aa8ed356242818bf08e8f15ac65886fe8e8b1bc44cb45bd87e60fc473e8e71086639d22c1c5bd0b050e7e1cf83f307e2482c90c843324511c561f983f10e2a566c2198733888240a2394c3f307e24d8c821844d27411c561f983f126ae0e749c347079c5204040d346ed8da61a8a032c419094500be032802e8dc31a0c54f43f787e20fdc2da85128d9b03fc0d0459fab121b4c54f86850be618145f8831f01f650ac1f18f67077e0f341a98e2b2a4200b4491894b131625bc47d83a504da0b6c0e49352852f270414b88d90be618145178bf12b120f8ca90859e8d8b000c86a46ab8b521b549fb46a387761a1439c4671877651d2330c4bd090716ec241460f9dae139eab484e68c1b09b40608d808b0702cc246436986c6474a14bc6050be617ec3008a2507c60a5c0e9802500260da409681b70b3d0da63068369052e25ec2c185fb0be6006c0098227047a183c33091412276090c89946618be6181437186e70c6f16dc31ac68528a918361f18369052e074c306460f87e20fdc36986d5145e18d4506460d8be6004c114893912c225ec2c185fb004a006c11e821705aa4934894822d025a0db44ce43698afe28ba189c6850d450a5e3078a0d03a6160c2fd80250036004c31b88a7025e158414b8369133a54341898961045a44e42b985fb003654342c1910f11920f442e981fb0cc219c489e4313804a006c1e7831301a607dc24881728627006c4ce8a0d114e15842c18025121205b409d857922110a5e31b88a706ce0eac2c185fb00360a5c4ce950d226e08b4a4f8960852f160c70c83f12286386c1d585f30026181416e83cd062644bc6cb830f1d2e0a5c14c860d20c2453423589f08c6f0eac658801b0bf62a1411e896106de18144ce822d0dfa0d7437892d48c1f20c451745838c1e229c07d86ab11b2160c07f897b0c6e28ba355c0fb0be618141f883f70d8a28342dc851313621aaa362c59f0c1e134c2bc46ab97e21b8a0f5c3bd03d51a961b488208d1b0eac18946718de22672330c02500360d04a8e4659a0b24dfc21a93a08c1f183c4e046398b7a2c72193c327267d18de1f883f70dbe18d62db85128c6347fc7e98441240518be16d83590de63b12307c60f145d1846938925d049a3fda307c59f0bf617cc00d80130c0a0ec42bf8cb112c2) (q (ReplayFast.packedGroup 6 0x25c22dac213079a0efc30185f50c0e16d430286e31346223c01587b304021b9c45e87ad16f21a3a371c7db10fa173437887431b961a7444f46058c0e084c1e685fd0dfa181416d87db10fa173410983bf041a260c37883590e860cac159954724e615ac46846058bea181c4d1802b0dce18062b695468b6b1f6c4cc86f106b20b6c8b843318662084c369802b07061b4c4bb86d51e222822198c6d304260f3c1e683d1077e24fc4d68601287a260448789a312ca0b6c0e48f6b0fb6260c5158a1f0b6a0e4c1c884c70b1a173c198460194620f441e683cf077e181430084b91455181630289ad0da6180c2fe85f50c0e221c515858d1302243c4d18965143e0e940e485cd04da21bc34e8a008c0b26b42d68a2a8c03260448789a312ca0e940e485cd05b61bc413687eb110a121e24387428b43083c10685a11dd23a4c1248eaa8b43083c10686050c023a82109c8010022084400c8213003e16841d889c707420164031866f0e7a02ea2d0c5f50c0e25f438083e3127e16841d583af14321b8c50885fd0bea083445689f101c2196c337820f0d8222a4470898101fe236a470ca23228122b650888ad135a08344c088e1145603fc2d689c10402243c4aa85d101be178250cc70107c616841d783ab142224fc30185fd0bea181c0dc86e3143226b42888a29110d28662fa86070dc617f432d8981042e2862514c97d145212f45184a298bfa540433786c1146116861f1870112fa19bc2fa8011042200643038213003e0e842ce858f0396168403180bb01c2122c5148a110dc628d40dc876d082528a6008801906de0222508c011004606cc09649f193e20a24143927093e3421414290908e030f841f183af075627c45148a4906da24fc2fe85f50c0e083451b89810daa1c1438c82f1142215a432d8701257529264c088e101fe22b2514c011004624fc514812d036e28de107820d13021c6c10b8ff124d128a6107820d1302085c8949127049a3e9a4e0d111050a44324bec059280628dc1d585fd0bea083c10683e314520db453c8917149228bc10782110486209412c82d512fa40244e08942949325a42fe820f0422181c1068a4905aa25f4525894294f30f8c1b6893f042e17f410782110c0e08344d18a4905aa28c44b28a4b8596292c37e86f11ff1292e107820d049a099c92c86af24b529262fe85f5041e0834517c65b1c4127c62fa86070dc6083c10686118c2227c49658247203128a61d788e10bea17f432d820f041a28a44128e2094530eac01183af002204b451788ad01fe28a2520c0d3059128de1f18a350372551c5154a19841e083450c4a35802200640444a19943249c2517c20f041a44a4893824f226128a61d58980944745ac127913a94334ae4127925c942b49fc98082832129283680782472581281689187192239014e1088213075a523402983a093ef0f441d8940293e30964121900a833b063c7d1417582ea06440cd819d1f5505d60ba9021031e3eca0bac175031a45220c3c18713e2060c0c6910893e3061c7d9817b1f85061e0c8819b030e3e8a4f0d16122b210bc8b349dda39e39e48f4824723b9276e37a89aa85ef1b4c17b49cd939a276c8ad844722a1276e21a843b22a527367d78fad085e3ec24e3c1cb0e5e0ef4a0149c18d5e0b2a4dcc9b523be0a0c8fb49b585120a1c8e849ad93021b5450849ab85b63d124d3c6df14912676167809d0591265e10c902693170f44a154983828a0d6437983c327d125ee2a98c8a924f0054005892692df1064aa049618ba222c24a5c3d729b92396472878a927b0f5c06981f692731574496c3fb0b4e13b248ec91d1955249e2e8814f019e07e248eccd9123a248e71583e2923b335466c83af16f25384aa3876914d124561d785b328764f5c30b88c912a90f9e13783e68ebb09bca1a83e7859250041f382a28a17143c3ae850a921316c42ef48fb9cd607c2273c4e703b523de1db873a91cb1e5ca3548d9aaaa51aa307c5a9020a183a46ac13d1c190a7614c829d07412346498821712e9028614380a091930234022801291874f7445dc38303d122de03a9448916b123c4938006855b173c15648b18b5e12ec2f048a782a2056c203489980922fec20a86290e7d2256332809108c1004e00993d2910f004ca27487b8026364a435c0131b5121960098d8488ef004c23b4165802605920a7c013029d035600980d4813b004c04e4677802619da350c0130d41059e009816690c3004ca1b48598026573242bc0132b95045e009811690ab004caca484b8026528209bc013026d18260098608804f004c0134823a88e20862fb8460900b13846a047f5809643623d6c7692acd1e9600992a900862a1a3b9c043081d08e65d5834b04711d16a7885448e5301b453d47158c823742330d0cd15d51816001825b049e3a3a300c25b04863b0a2fdc8eb05aa239a2f9cd4d0d3a314a2decc131909163626385670a15076608081d888d3004c1e9826f05ba4fc406b81d1257a3ac4013934b1de5106e02789292326434a147c217051d101e00980a928610fce00980ab29dd0fc61f891771fa605f488943f1a20e3eac0bd8fba87cf004c313809c873f003ca614297a3ce0a5c7ee824d23d10a5e133824f1f9d019e1b59186805b10649c7401b81a656fa009c01b134e00b400982970ad626e42b685fb07e6) (ReplayFast.packedGroup 6 0x485c223803700be449401c864101061d7ca1184b304d100de0028fe300be44940c9817d240e52ec8c2400580be44943208e89115a479402e9071000a430c073821f01920a24004921708d600e416b876b0f4e532401b924a800b01748388009242e3a2445691e50c3201b4320805f224a1dc48fd9249000a48bc10f80c908d6182c42d945129920cdc92540058506002490b80051269017607080db218600f4036922f068624d48c2805d0012485c74488ad23ca18643208dd1063601b402f9125082e10bc20d923907ba031220dc25110e5031674488ad018a47921a1ce89115a4794a5d80c5a40e095c8fd406188ca119c06487af20e1017e02f8fe3018a479482e806080bf017c28b87292ade48e428a825084d35324925405f80be09a41918fe284d3017c82e80c523c9094e05e80e880bf017c7f1806184a6481a02fc51500da27443208dd107a6461c1a5803f041e01b43208dd105c6009c4e88e89115a479439492390012485c066875d00c2105c218854918fe085c5f7400980be49044a291fb0012017c920824323ca41744ac425384c647ea0a5c7232495031612c91fa8143250c8f2405f8012017c90380a123ca09841248fe3064647b2050c62d2a51017e004804d04d2097c1298fe323ca47b4487862d248a04941134009801247ea027c1b90eed00c6a6a91ec801300c492080c523ca013c0508009218601a402f80c784ca238202fc0312482028491c80c523ca017c1f280c680bf017c92040c78e3e492a050c0a11fc5002600491e5018b00c449f4061a9aa4892004c62d009e02f474480a11fc6031403680090d8a4894323924909420ad4a29806101ce12c425e841b189103160189241049e47b2050c0310117099c920405f8e5648e2018d1fb006248942148fe3029622a2018d1fb018a430c892895d245e44b48388031128a44b4838808b0c3e090c8f280c728a6032423180a10ec6217c02f83432491257606284ad2a4e47ec8f6824323ca018407340c5818a01a40398fe312ab47b412691fa91c30f7490340c5a3f625548f280c51fc63a2447088a9849a47b2062ce8911c247b402793df0f0222a492291fb0766256485880c50cba212caa849598496481a4aac943128b549c8f64943848647ea49fc25b248124d6a2692248e571cac903493180165122495c3bd294d246630e861b0e6d245e1b686fe917707e40fb85871175244e18491d482e7003c0058172921f01043bb490b839e215495e48f19d92123a017c02f000d1d761e9838505c60b9442a875c91db0f4c13782c904621cbc1dd88ed10aa073c77748ed87761cbc1e9826f257a517c3ae48eb8b8a4bc214ec0030539239e2b489a684270f0c10941d98b5207623fac0030fe91aae08286aa866f00e419b4219887e08621cec4450739238600190fe91b7000c86c42ad8ace0ab22c6c5ad0b190ac61db82b091a31874a58403785e200da45ec5cd29ed22b6001907c912b2474583447f88fe2252454c6211dbd227e0018e92911f0f045e9488d876229a2437c5c510dd0ade0e482b6911704846d0487b876a21ea443c38d1ad922161e18f7490030d7ca9a47eb86be363a3a8c3c91cbd1c061e18dca8c0b0eec30246e3816a36ca2cfc56b2a8d150e3978f5487730ee42a142ab8c0617d4108820d05460aaca4642b38b3e37ec86082b3216d1a9e107820d0fe2090c12c8ffc8b43180c2fe85f50032181c00f89c3144a15fc2d085b1239a1a9c4b180d9121627fc2f080c10b9e1a7450d86fb11091816342948c86270eec18941e7877a56242fa860718be079a2fdc3b70ea1179e35882cc8b43073439789f680a70eb410785e7079e523402984010b4116d62b59566866317440fd42f5937241b44da9063050a4192109c14512f507ae2dd8f2282db16fc0f540238c0e084c1e685fd0dfa0cc417a83cf07a2006401183e306de05b42da85fb041e08343788605111a04ec8cd8243233d181610782d5045a222c09d919e8b6b1bc410792cd234608b4475813b11190cc617a8213079a24641e683cf128a0b542da8331133200ac4d145b5879a181c2fe86fd041a49cc10689990e1a1d044d187b3133e49ac357926e86630f341e7894505aa083c008899913461ecc4cf86df0d062644802898d06624b0c1fd89868663091c12283e3079a1b7c4c883d111e20dbc185888f17e2158445e83a904021c1a17ac213079e0f341e882f511ce23b447888eb041e083416a822d042e493217ac33104260f3c1e685b51226250c4a283a505b6085c1aa82f50f9e1f64302898312b118164a285fd0bea181c10686fd0de24afc4ae8bd90dcd16d60e48213079a0efc30285b50e02268a2dac6050b6a084c1e783cd07a20efc371896910022662371c60704260f342fe86fd079e0f441df86e3122e1bc416a91fa8dc7072416d88010dc51c0649f90b31301181610983bf0b9a16d43cc81f3079e180c2fe820f0d5a167a2dac5b50392084c1e783cd07a20efc38087eb0c0a200630385fd0dfa180c2fa8019003e00ac3738bd90d5a0364400898f132a1a7406088858dde4402400c1c905b63dac495873d12611fae2fa8607130225a401586e717b225c44ba873d8d3a03049ec470192ee072410983cd077e266416d86e39ed624d2302c93f2166268a2dac5cd04260f341df887d0b6a25a437887430d3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18b430b81690a7614f496386a5132624bc378809b26c649e485246a590ae21ec42385ab0ad6153c1f483ef10c222bc08084e51052071c1f783ed10861724501462d90f6215c2b586a50c5a218408088ae8c5b1a9442d887b108e16ac42b856b0ace228448180ff040225cc2e683cb0c5a04ec86789928d4b216c43d88470b56071c42b856b0ace0fbc1f688731142240c10085cd0796210c316878b027655340ed899312e60e8c352487390f6211c2d588570a9e0fa41f784e510522184448891090c3211c2e785b110c221ca448c87b108e16ac0e3876b87de1daa423c87b038e215c2b585670a9e173c1f483ef07da22c44f4889b0b5204042728829108e27923b5c3ed0ed521ee2e788a910f6224425688c98b9e34d2454c891095a173c69a8891118a12bc466489190ae159c44888a9119e21cc47148a990b616cc453c5cf114d224642d85cf112216cc453d1cd0bc122462e7887b9162231a439c5a710b6215c2a783e907de0fb43d9802b0cde1b4c201405f8b5e173c02f4861895a178242fc5cf0d41216e4e585cf018e271242cc79511fd19e61d886790115215e2e795471212272a42ac1c71199213647185ab13e9211e2e488428e570fbc1f5872a8fff12eca5f405d8b9e01723fdca210ab2277a3e5c0490f551e9e21294490bda002c20847a5882216323bbd5fb0a891dc630192868ed7173442147678b9227ea39ac31b0e691d8e42384e4880711b420184e28ec31b4cac4475f9262103a3aec1c70fcd183e36a860e8e6b1bfc37a80048e57180c41b85248d3f1bbc34f84e88e3f262c47146d19052138a353c5d10d4316c42f0469f8a4620d4414452d87de0fac377852c8cef42b4237466387de0fac37a852c8c5b07241f783ed0b0a1e840f8461993522fcc460461387d200ac36984e901f60be4306c8c72aea2372305cb7911c518261f783eb027a1492276c4ad0bc513a6274857d09d9181e06a81fe8c0b3a9436f8d768c070fb41f787e68af715f42bd86ef0a4517f61af835914e517ee8fe9203086647fa2fac075275d16862d8873e828f0aac0a380968967043c1554245848a095c96244998ba205940fd448189024faa245c6d518cd11de126825924bd11a613a80968837106c2348a3f020a2a82234c0ff02062c6a20dcaf714ea040463e4011802223b220bc0111215101e00888c887e7004449343438022229a19dc01112290c8e00887a485af004423442ab80220fca14ec011080d004e0088012850700447844269802221ea12ec01108ed05960088164829f00440a740d58022035210fc0110ced084600886a082cf00440b3420f80222182106c01110b108260088856822f004408b41e78022215209bc0111099022e008813680af004430440278022009a029c29d0449008e1c287350da100660f181e50706161c0fd401180221684029401180a6004400c401f8d3a183200cc6050046559c4de40118022022c107820d07ea06e451a401183ce014c302820f041a1d9c01180530e5e17f42fa80110422006400f891b11220d9c02b837906ee0edc43283d3128e0b5451741e780a608243028011003e12fc10f81e727e508260298605004626f2029ca2b1392008c1d680530556180c2fe85f5097e196c10442518372559a117c5d11a69087e25d85b10bea181c06395670d0636c42c987370bf6122a104c6ad0d7d052e2d6857481931744063c5b12b5503167fa80c525e6091c82940c584c2092480440a1842e0bea04fc3b70dcd022e2fe85f50cb5020e1da880680f71bc400240618dde001202fc4b90bc1017626385670a8d016e1eb854280af083c10687f10d4e283202ac9290096144201bc5bb0e7d009635f86630d81002610d886a800b47ec00292410012485c012844d1fc610cc912806f089200dc91c403182f215d2012d1fb004a3f8c002808a804b0014920802523ca096c8fd4025806200948f6806d000a4904004804123f60994063920724720f94858832304a2144411785491a4500de12d80c700824792018c031004b0014920824f23f5001600291ed014200dc0128fe30012485c31080410852489402b923900b6449402a81b907ca022432d924b00d218ec25990c314a6492202ac00500aa47b202dc00523da417402a405780b6449482e805680b71dd431d9249004a3f8c2149225006e016c91780df0cba430c8fd86b529ae5754064405b8eea18ec92480251fc610a49128037000a47b400492170932526c3ff942300c20cea02bd2072532052a01bc0251fc6002490b8037247210c42149224806f00148f6803700ab481c12591fa806f00148f680a1004a3f8c0dc800523da002490b862100824764319865b01124614912863b00d247ec2179249218648bc34f809f019100964aa8005806e00147f18009242e017c892803923f60094861805500ae1fec3b0808304b210d48f28b4d2449015e8fd80570c82016c10f80c880b700147f1805f224a190400492171d12184ca64924b066e12cc12c846b086a47948389225008e01ec46d4025806e00147f18009242e017c89280391d1201cc3b887cb2492489421a805b01061d7ca1184b3249601740648259004a4794838804711b5017630e80570c82082202bc0051fc63a249178057240e09748f2805d00e64e8c46d405d800a03a202bc0051fc652ec8c280570012) (ReplayFast.packedGroup 6 0x2fc41de85b905fa0fa41f587692b12509451386d70a1208349ac864926ed00de17e88d708da0bf451685c509a60fa41f783eb0b7e0ef424293d7282203ec5fd80370da61a7a242c3bd0b7e22640b6804d0eca1054312892a88db0bf446b84d30a2e152c242846d0b8a0fa41f786190e5620a4272817b2419121628b84d30909152e17e83e90ae23c82236c5a708d914b65f98a2c8a4b01bca68854a890b0bf42b94483845a0cba236c9bf16f227ba17ec4830a5a0fa41f785e50b8a0bf40e385a90c3220a423684850aa2211c35284e509c604e437a80fb020a1b4c30b88f30d1a23ba242c5c50c0620dc241852d11f2185c09c88470cc615544c48b85112d11b62f285c50a5a0bf42d481c70c061e6430c878b090607b41e5885908da071444b8b251dae2624a0d896c88db0bf42f2852d0b52071c2a8885685fb1794296848505fa11b446285510e3e2584459446d85fa2de424142fd890a17942bd82fd09060fa41f689f511c6506419d8099122211bc0e4861910150bf62f285c50af6120c29684d307d20fbc1f685b10f6619bc9f5846d0a9e154417e89cf1cda546a236c48300561b4c3d9866f0b8a14b41f483ef07d60fb42718829105e20d430c88110a4a072423681390c2e23f2242c5e5090a14b42d385c509060fac1f686090c5a182c46389f506760c7c30988fd129e20a4060869d102e12aa305c4830c1255d430544a784da129a316ca032aea2792304c52d0b4e120c46e8b7913e5121629685a70a9e15442f189df118a12144e745e5890614b4316860911a6179435b85a713d62fcc51046b78c5a120c19d89050392506404c857b07d20fbc1f68845102211bc05989ea8c1315ec241852d0c5a0fac1f681c70b521824301881913f6129425180bd0d2e1a744ad83cf28865512304c62d0ecd15ee29686090b52169c241857b11c627d4306c0b3283115ee304852d0b52169c241860d090600ac36984ad0c1216942f1854f0a5a169c31683e907d6200c07d84e9105220d45f9857b13d51826256862d0bc6153c30489d70d6e17842e8871f11f11ade2d889de8c1312b430485e10ba217042f1854f0a5a134c31686b70aea1b843ae81c710ad1d76459871f8392215a370c4830a5a0fa41f783eb10060ebc07d8cb109ca20a441a86190a46072437a88f28d6f120c31689fb095e28744f595751441182631685b1144216bc25685e30a9e16cc42b81c7118e12bc42a44838a5a18b41f783eb07da26944db85510906224c2e2860911ea17445c289850dea148c41b86b7095a08bc2f088c10b4a1d7235bc9af0c5a26dc24188930c1223d45c289850a5a26942a883ef07d6171437a8523283e21fc74a883b0eaa0fb4252869d017a252c4a44609839214b443085a70b521822241c62d136e120c46081c70a5a16a408083e9134a15441f784e5105218661f783ed0b8a210a241c52d0c5a26dc4d2855107d20fbc0e986b7090620dc41584e50b4e182630c89ca890718b44db85c50a5a26942a883ef07d6182429288f5027204fc2e884828d6f16cc29680fb02062ae44b546a587de0fac3b8452d8c5a1c7c2968a070c5a28843d68a1c8a5b1a9438f941901321adc29685e507d20fbc1f587fb13aa1bbc2ab8523106e20345098a0f0f661b8433789e913f212bc23847fb8ede18b44268911115e1fec37783cb0c12507c18f887f1406259c42dc69d0e8521363b495468e3f1adc29686a50bca18b41f783eb119e231446988b30aae1bbc291883f106a1f8c43688e3005620c436988b9130622fca54888906ca194c39646b78a5a1a9419d871e8d4b14b44d988c113961eb44e245e58c5a17142e688d306762412241c483130914b62f286a50a5a26cc4d489cb0d6e23d406489c48d6f17141f783eb0dde26942ab8523106a21b4a0f887f0b5a0f2c3a18697106227144b584b90d061cdc35b86d30ca20d8c396452d8a5a1a9437785c50bca074c0e383ef07d621ec2ab88570a46507c43f885b109a23f41e587430afe253c34e89e490b714b4439885a90f717944e789df10e714b435286ef0b8a18b41f783eb2aea21cca5486ff000a07142ab8523107e1f8c507890d134220c44c1897e90e721cc2ab855b112d21ce37785c507de0fac291883f0f42243445588678796216242dc6a50dde17141f783eb13be284c48885570796148c41f87a1146612e42f1856d115e216610088688a5b1a940e981c70c2e04e4296898b12c22132352c62d0bca27ac31689b7144255d450e45e5838e16ac430885910b60eb443385e50c5a071c2d5886110b2216c1d68867140e16b42e886a50bbd179631689d70b56071c1f783eb07da24142e687e713f6206425784a5094602f406086970bca256a433c8610c5a215c29685570ab604e444b8617038a1cd4658898890b718b4499885b1241218631689a5136e216e2ab885690b316ac0e3862d10b2216c2e88617121204e4510852d87de0fb42e288390a59216e04d85ab038e0fbc1f6885b0b8a215c2c285570f2a071447f485b8b56071c31683e907de0fb44eb89050b9a211440889fb095e11ba42cc5ab038e18b41f783ed0a9e1a9442b8a07120a15b42e688a30b0a080442c485787de0fac1f685c50dde219a352c54f0b56071c30b81390d4a211e2e2872a8d4b18b44c58a208c5b0fa41f588570ace216c43d884708c6)) (q (ReplayFast.packedGroup 6 0x574c13480a502ca24f2466c1f90e92038a3b8c0770bcf179c54f41e587aa4f740fb858703c911b616a8c0284f3034c746893c83cb0dec23681610556218c071803f03c909a6a0880a517e20ef42df81cb07aa0dec155811704d209e433a877080c31bfc03048b997e2504405288b89197082418b48c783ce185245cc8b92b11231653188ff1489200e4018132918703a438a86be846b08d416648c1819a034401348bf87f6562a45dc3d3059a57441188116816302c430a48b9822e1b6c36b80d10462084416648b381ae2f24337868900b22fac62281e701a22672457c0e701d200f405d42bd878208b415e48ab87621a8c34282a91d6a0a92454c13b06be23ea452d1990f1d228e1e6942e914323fc04d8d9a8d031a0436048479252528c28643b9875e02c41dc91972bb90d6e1ad84828e9f0f248594735a85e0f3438fc37507c51a061628846843b1a0410e46cd86ca1b321a5c04d069519e6263871e8b7716ec33c4605876e1812029c62700a5065e01c953c82eb05d40cb45b9874e16e2385c5170e6917961e285e48c2b0eec38543378c2a0cda2f2c13f13b50b5e1d982d687ff0eec342873e87fb02b4075403787fe0ff401b427384e209cc2304571876e1b7439c41e3876e082439c41278ba615c409380ab014a14240b381f8824f174c2b881270bca059c284874e824f0ed409381e2913711fc3b8474fa7ba0e3c3a788c284534e2c9d9843326d505b6114804b008e05b2173c2e71cfd22664a893c0912322440034897a8a6232c1524721a2c2457c3909144912708ecabe86410d71132e26585489123437c4484537a80e190c29b4891a58a092498d42ed85da451a37ec2330df9223e36a8bbc8b2b131c2ca48898b0e520a43dc39501f2212a37ec6f90699132e26586fc90eb09c404b434baa4a436c39f4057872a09cc1a586f700ad21ce77582a890c3010ca89419f83123e920cbc19f1f4a3f4c0cb8fda90b317b443a4857a43648c4219920c90ab073ca2548478d7e0094356484588aa1124814482f8b6e239a413cca519460fec6504817a48a0a9a38fc3bb0b12132c39d871f28491dde0ac85d30eee52f202dc26f00b5200e0e78e6e8ff7010c02681bc8c6318c402185fa8fd30aa4153804b10951dc6928892a8ed719a43b3c09508c117f62fe8a8306ca31723b2d4b518ed080e2c482028ec70b741a840e58df21bdc0724733ab360e7439993568ebb212c04b460787ae181a3a7c58b012d1cc600e84cd29bd1cae0af80668e3f1a24373470b8d0a5002370c15d0a8a01bc0de416385c6150a06ac5d307ae4f740fd816301a91b7e378888e8d6f0d749584279803a03cc13c46a59aae2b0224ad589092a2a7a34fc6890cf6015a346c8410595198e3788ca68c331bc4668461385b60d647a4460b89720552051c56d0145180e1fd846e806f180c01b46098e62517a2f5c0f9004d00de01b85ea8c0700dc3a7457b8de2330a296d2790e96525a275c2db25610fa61f48cd289cb1bc45c044ab85ba209a24cc0c10ea112462d9943b27ae01141ea8499011a53721f7c5bf0c690a4e3378311042a0a4a1f6c45b28d6030434e879c87d716bc25c953880ab0884a76805487d31bfc03d42fd8c52103201bc2fd137e0bf401b849105fa13944cd8037038e0fb41f783eb114a12ac48f89070b9a1fa43f083e914161bc451683b10b6e239caa2860912f1139617e83eb114a52a451644ab89560bf450b8037038e184c42b44ab85fa124401b43eb85fa00dc0e383ef07da27f42e484ab13de16ac29685850f161e842728a1707d6241c100946b1b9228e44af899b0f2625e2272c03705fa12ac4f785ab038e156c42b44ab85fa182a248c5ab145a180c4f743e9806e0bf427588a5020216a41f483ef0a5a20a42b084e487d70bf401b81c707d60fb42488021017a27f44af85c90d3a12aa296c2fd006e071c1f783ed0af513ae17e84eb2b4625e2275c0370b520bf40e386d5020a13ac2968829120e186448f8a168c5b12f40aa46138aae2762275c03707d20fbc08284ea8c130b6c1ac92b112bd16e607f836527f100de17e80370b72282c2ae89d88b730bf446b85b90ede26fa2dcc2fd006e22942b189d88a5b0fa41f793d103921daa00cc0192b76046c087850880330564ad795bb00320e341c180cf27ae398415544078a1207e201bc2fd0a5a00dc50b82fd145a0bf44df941101322fc407d85bf05fa101c48381c90b9a274c5bc89370c1216e44bc83a50c261f4c5f880fb2b121b4c551461385fa1eeca2a857f0cde306c4af460985fa0fa41f783ed141618243b145b9898e16e436f8ea5025639dc5b7460b945a0bf4301d575144d15ee42185c913f9101e2e9849107a250445f8840703f512ae3018819095515c62668163022a1c2a01bc0370a5b0bf446b4037806e14b4ade857a8a9705440ad82aa8a5b00dc29685710af618245f8810f01f6574c17e83e907de0fac505890709ca152c414899b106a171437a85228c130bf450585a713dd179628488ba8af70bf451645718a5a171c0e482fd07d20fbc1f68a2d141627bc5f885a701f61d8a296c2fd0a59142606785088a9756fc1bd85098196009a01bc03705fa2292236c37b07aa16e40fb93dd02c2164c155814709a50dee067837a806f00dc17e88d708da282a269c11729b511b617e8a2d0dde) (q (ReplayFast.packedGroup 6 0x24ae20f88ff1a791f7e5828af302761f7a352c55b0d4924a659b8880864b172434e88790f820c943f2492781fe085c49391128eb31aac3ac890c924f528c8e9477786f2474a39cd52b06a105b61de85bf173605b2255c36b07aa12aa340c52728ce4a921bfc7772b750b863e8874d04d61a0216cc38d072a0b844ce429385b20dfc1db82930e71246e3ed87dd0e9a21fc13587430d2e00ca2f3c5bf077a4f5ca0884b3010a034411885e701d1245639e8cf889071bcc1ae81450a4e5074241490d874e3c32485c3a71f1e1b5475e48cf9f1e55a4355484d810a009a340c3bb119d04460888121004d12562df93ed2b7a1252307cbe501362c4a19dc4c30aa6183a027c45b0d3a2452016c6df0746013c42684bf005a173c5ec80c70bc21a6c2d9868107a20f841d58ab106762aa2340c5cf018e071455884bf0b9e2f6434d80c70d0256941e6946114b629c455f8a8d07f608b455b84af0182439c99492d68d0312fc2e785e10b662f6434d80c70d0255141d5833b957e0fec55f8a470d2a04c454086d5020a4562016c6df109a0e8c25f802d06760f4496380c92a720f842d683ab121a2ac2016c6df0746246c55883a30dbe246c01695a528c2242a016c3a3109a12fc02786df12360714340954511de0eac5628ab714ca2a0425784190ca6085c016938726aa001a490c3cd06e9242e1e6890a921b2a045628a65148e243455f491ba8560f341f195470aea20c41ba402d8dde00b248ac5a712231bbc26195310e85243635595692a29241e16a91a2909b1b7c1d1884d0b9e47343508aca909b1b7c42692c7120d242e55b8ac514b629c439e8a8c920f2b2c2bf942b079a2b0c52c8ab514de241639e8a8a909b1b7c42688c593162b2a426c6df07462134565857f0f6600ac1a486230d1e17fc37d86a915862964ac18ab514de1bbc34e80c1215e4404a8b808d01b12136565884d1246223240ec4d703bd1b7e02783a315362a4436f8a3d153a03240638d750b82173c54b845b0192293c1e585ab097e1bbc5478419095e0adc53388ef271e231434b881d00c9231635e86bf0cfa15ba457d42109fe1cda36fca91153a032406387ad2ace2fc4ac48a4f0b9e2a542a78a9301f61b4c0e4962d152d180e25f822e894f1a7406084a688df170c7cc43ef8b4e116c257860287472b2454c81e9931607a215dc35d045a120c35b81ef057507a654c8ac7159250ac1f1838f11562b245308a990afe29b416a8a9928560f3454486f114ae17341df857f14da07a4030c0610e8507a654c857f03d229b2032c5c308b612bc03241e98d3a2aca030c8810f8a21fc3ee86de809f23141f781e9009e518403041f386fe0b02030d59f258e56941e68a5b14e22adc2378a8c809f07a41f788c500c215fc55880610a3e15fc52d8061063e15fc523804f0f16242a027c061063e55141e585cd070e0f8caa384bf079e1e5c0f980bd059222bc074800d009d01861d18ab1018e50ac2e783cd00c22aaa237c6f12bb50e8e1f183a308de241494983e107a2296a482c0c9018e29342e7870b14a911be1d184bf0b9a0f2c482846f148e241c05e81f30f321e34485c8ff14c9241e07388af01d2545c006808888df0f8c1ba9547018e20c4237490587460f8c1ba9547097e16cc4d895b48c5f1bbc56243a3879a433ca1583e1285e0e8c31746818d021a64481c6bd0c763cac32d4699858a2502317ca7114ca2a04523826d05aa24120f4c3ef118a07a4acf8a9c83d30fbc46281e90d31097636c820c83d32a4452e8a9d0b62147c52784bf098a28f447f878b0f1e1e5c43c882d1ae202f412e8a7303d22a5c2e794bf0bb62a542a781050daa24b454741e98b9a0f2c377862f0d561d0c5418a950d2e0f4c35e82cd059e19d411981e891df23bc212469ba7d6519436043b5841a509212ec3b70e76509436e86d90422083435f8641059907a61c3825c822b0ed455c8115055607a234cc3ef118a1a640648a9c8d330fbc4628a91153a13145278a6714ba28f447f878b0f2e51ac54944c5897e1eb406385e308df173c2ba43ef953211bc5648a6d15322314262898b14ae242c31b8abb07de290c76b89030f15131654c890708df15fc56440378d321a6c24e84c5006e11ba483c9071591241610b8904920f241c52b898b1531241e5308a6d15322ab4483890b94fa433c54486f12bb62aca483ca6d078e07244838a8906b20b6c37885cd0e9e21f43cc87db0e8635c415c832a920f0e9413683cd05aa085c482942f1485241604d8e4311fd240e3cb946b156523165638acb15362314a308a6f258e50ac52c8ab5079a240caed48c580561ecc311866f07621cbc34785ff0cce2abc531857f14de09b41e48905148a23140e383a90f161e5c3f282d900b20e841e88ab528d62962482c2f92a8e54841f149038de22a2a47ec00527fa48dc389923e91f30c0475c473f87761a2430e873e91eb4d9c9d4844b208d23cea23831925ed23be45b88e682c709bc1e9816291db538c20e899691cf1914a6a82cc8dd30d8c37448e18fba0d6a3efc35b0fbe0af246ec8dd14711d6e4708a388afb15f43ad48e3827e04f45bd48e181fe0d9473348dd81fe399a46dc2d51ca5235e09f86f51b9d234e1c7955e919f0a9476d873e8c0b0b74095860516dd0b5e39793f105ae163c6e041e581a60792134c72f2822) (ReplayFast.packedGroup 6 0x35400d8bd7003e262c1d883e3285655146588b5306a60efc5e78bdd045a173416d86f106561f7443f8bfe803f2f9400dc0d500c204a4ade85b700362be400f898b076255d4a15954528aa32c45b98c89077e30543378c630de20a4200fcc73003704a42db80d52b7a018400d898b07620f8caba942b2a8a5154658873b06a60efc13e86d3003e0b6cade8f85074a1bc44a38b65187e16ac04d82171e821f3c3ea87d90eae260c19681df18a204e407d8569037a16540439524803f16dca2a866f13160e945c18c2104da085c16a828d0f6e1f0415f8cc48037035409495bd00363b040118b131952071c16d83a5078a38bc378801f185624f409c891b0659007e3788e2f078a007a086c4ff1111008e00d80d5025256f40308f85172632a41e180230d0612f42e6810d03ca30aa086c6f10e9e21f42434023803632a416d8b930786035409495bd16263e1476083a50b6e33bc04d802306e2085c08686f1049e1bfc2b484c7108e49ec93f926104fe0e043e9871b1e81093e94194b7212d04361b880d5025256f45898cef013632a476085b70e5e19bca82805920ee1bc412792830dfe15a4263810d019a024486485a303de14fc8c5424f8b9a0f0c47f878b0f2e21e43ec8e9e8047035409495bd00362e4c7c28c2b19520f0c2e686f1003f1d3c43e8de48037035400f801b2b7e05a405e8c2b05aa33e4683826d0dde1d4200fc01f0252018461580230d0612f40f2c5b70e6e1af436d86d70421008e00f8c2b03ca071c09485b701aa33bc2d5809b051e3f941b1821719de026c2d583d300c2071c2db80230e6e509436d86d7070e084416586b90466196a011ccef19f2116c0308b930b9a19bc33e824f0046130427390c4804711fc337805907a616dcade872f0b4617542b4810d04ea03344ce86090dee008a086d5170219093e83b82e3210e0cfc839824f0ade4202171c70d0e8242043579082821b02ec107810c85770334ae8428f99de03545c9821707a601842e685b72b7a0aec7489075051e1cdca1286db0dae0e1c1088b010d790a3e67c845b074a16dc397866f08fe0a3c3db87bf10861d5c3f684c111ba11d42d180fb07f217542b48594857752dca3182bb2119007e0f282d5172609b41d2821719f2030415f801f0ea21f0c38287b90fa2572455142c385c6044cabb42bb8ca6338a0f2c12901aa56f4589412981aa018409481e513160ec41f19575285655146588353077e0b0c6318af916e6322460a86f1045a0b54148866f2af2224c78192cc85230b54136809b07520a4445082bb0f6d0b0e7c2827d058630fc6108c4b01360b6c48542c385860b6c3a786f10fb64ac2161ccbf1992545436a8105114909f67c28b0512922bca0f2cc73025201840f28683097a340458986d5020a2a8c3ea88130eae3e3c04c848f07f213a42ae8ce284770d44210854c83cb34046778b130daa5454082816d8f1e20b40b0c93919c504a606a85bf077a05b45f8941101f612cc04c808502525154aa28cb12b1219bc36995c71e0608ec0b08c63182a1bc411682d5259905860b08c210de2085caa484771ff105861d28aa32b72306a094cc7302da04a47608bf3090a0dc410b8ce31a0233bc1fd927482530354639806128222fc42f3809901f60e94615826d042e0d8c16a828b0f761f4c3b082fa81ab03540b0871e822f51ac66240d597ca31cc54c80d5162603fc0e381611952045c030837303ca30ac010812883cb1bc41e28b1301fe071c16d8357074a09b43a787e50fb61e2c3e78801065a23742dc8d07027233bc36985d303f60e0c72b412999521bc41e282db06ae1bfc68393030bca1f6c1d287d104fa1d3208bc0d52c0e05846ef83731d5903c60988f2f222503565f2816100c22fc4a0895d3014a03c409480d501a624f43a4870301d21dc408b412982c205b41de88070dbe0dcc0f28c7281e30ef440386df17e205841b98ddf02da31cc5c98ca90276085c8c5812901e237c403b87f083cb30ac16a959682c3125c030862d17ca31cc54c8361042e1ddc0f28b132c0e03fc069893d02c2250c677860f06f244ac77f907683cb1ddc5f28c73042e2a641b0862d07a6018439783bd03ca05b445c8bf12ba60de45c981330e060b8c42a918b295e0b0c0f790c88eef249c5f28c73042e2a641b0816d0eed058625e81608c5b2f946398a9918560b5410b894b162603fc4a7960702d2341c67c85c307aa2f9413683a500c20f2434e86ef0ea21d0c05e887d27ba1e343dc88dd05160a3467780990cde18b24a7c94b124f2c4c5f28c7315320d841bc892692972f94639821718560b5413683a52b122fc4a0886d301f60264ae24945850e417a1f6c5cd07d905861ea837b03ee058407348dd9626183c2d581de83af007caed946b0e0a1e643c687d11802075a273c4af19c5068607f81a109ce237215dc7c10fb20aea15fc3c9057d01866068d0d128a252c16a8cd5078a1bc46a885c90d3a01824a5c57f18ad25261e2894786c6570a4a2c4971a19250ea5b90cb01c524fe5c18201160924de49b8199030a3f2249bd025030646a2496c357125924ce4998a7c926b2bcc1008b6492672dcc1008af892632e9c1008b288f0b155c87e457d820a1b54ab586aa89cf15f43c2416182c20a72188c5a905ba2ebc18880fb0da6139a497cc21110a3052496c36518c5)))) (q (q (ReplayFast.packedGroup 6 0x3c641ff41298d3a17241e4878b10f21d0c3778f3881e3015c0bc81ed185631cc677801f1626581c1d380ff0b5607940ed40d582f204c407891131ffe2be202bc01b0f9a006c09483bb005a015cad188d307c1015e00d812902863fec02b861505ae02646778d01195233e4378835d19c6157432983ef101e1d4c376872c80af006c094802d02863feca708c2b162633bc68083c9038e015c65486f1045a03540568cf90b921a7402787431a0e21fc44080610fba1f145c986b7018207ca06ac01b025208b437883c90d0a0eec154816104d62e4c2e68cf90d3a03043a193e10581015e0168c2b028633bc2558b9301aa006c0a085cd02521a141b5888b29c22c4c0e383c91ff634041dd86a31c2633e40278d070efe015c0f382a5010a0c340dd40d5803604a40a1802d09562e4c2e6868506d6222ca708b13038e30ac1e48ffb1a0233bc1dd82a9043a015c06a8d0680af0e3c1b5815f0efe0e6402b82371095058615382a904360e3c138814f03f607dc2c880cf022221ea0abc01101a2231c20b81628287006c0948143003653846398b1319de340436a810502ae02640b68f8e82af006ca708b1318e6340408286d506c60e9c67781290d0a0a9c10a82fb0faa204c0b041438b6e19c20a0c15b02a2079a094c01b0f9a006c68683bb005a32c4963946107c20f8c1df835306de2f0c6a88c5719aa326c2e6869d0de20b6c3a194a52561045e00293a126fe4edc21781c4817f0f8c01ac03511550186add877f0a11007ea70801b80c2006c1db8db10036007c05f8179022e20c44c58c0516a6433c4918bdd15d61984080813b078615841af811d8b9a23ea08bc01f17c902fe00f801b005a568c5f240218b8a235a00fc01b003e568c01690cf131620c401083a9017e34f46648bb90b56026c10081dd1b9102fe01083a9003e262c00d89231f0a568c01690cf0b52040405f893f126208042bf83c5013624d40ef82d504da1e2c1928bb0817f006c00f95a3005a158401083a91062262c495878b0f2e02fc1af8dc917421c1a05fc0210036007c41895a3005a24ac3c585610752262c86783b7170600dc610949f06a61c1c0408cb6806f1e5c08b40218036007c418898b2b46433c01689231f0a2b5c5948b05166a1bc4010857f0fbe24d434e82d2804315848678b050de204ec1af83cb0b9a3a9c47d879b0f4215043ee8753034a0cbc597885d04aa135c396401f8036007c67780371062340408e8ca9078a1bc405f812716260ea408088dd0f1621e40108c2b19f2172442d40bf99521bc468085610b4e05e437f8d070ae6171409f84c31ee202fcadb411d803620c4680806104d22c4c0e383a9020223743ca8f7d1e7100de00f801b076e00b401b8ca90de220c4680811d041656ec61580bd19f209b416a8750823b006c1db802d006e32a43788e2f19de047458985ab038e341c2618129185624f467c813908b620e4adb41299a0e006c01683b7006e32a41e28e2f023a2c4c0e38cef01ab013c67c403785ba56fc0ab837b06d6032c08880e4803f006c030801f185600dc06a96050b7e562454f81150dba1b64068820d042208d206accef003620c4680801f185603546548b930de217341e1802d023a2c4c30783a919f204a43a1887d101a093a094cca9003620c4680802d023a33bc0948d0719f2116c3bf860f1626169c37885cd03921a5c0a180cd01a20444013808706ba0504030801b0d7e1af40758d2b0cea07c432084e70b0507c61db88871195050e677845b003600b408e860f162620c468085a700c232a437882cd06ba230c0a0c4ad19c60fbc1fd855d0ca6203c40a86770ea61e5440e872c8253006c4188d010b4e17340e484c30a4e02fe41b8d7d0fcd00de06a8ca917261bc4677801b006e1b7c6ef813b1b921e643cd878d0a821f743a9883111fe0cbc6808b130ac256240d286d304aa1cb201bc5cd078607244dd801b023a2c4c30785ab11fe1e2c3c887950f2e21e44088b2503e235c43a18d07028605044178d0119f2116c05f803710b9007e06a8ca91726006c1db872f055e0f6413e81292c0a2fc4a0881cb2b12007c54f41298de204a213ec0d519522e4c00d802d04fa340441789151a0d09f65c980d519521bc400d802d023a17341e18de519de183c43e880d049e33e2094d5db19f103566778b9300360354589860f0252581447f8791102233e44188d01049f0fbc67141e58f161e5ca358cf8825333bc06a8b130b56018400d83cb0b9a0b740e483b7005a0ac41b58d01025230ac1e98cf908b60794683872b02be1bf437b80e52b520834088857104220aea0f2c3d306d60b7437784c312221f9c34b88371d360aecadb811102720392094ccef01aa2c4c307802d00360ac4680836b07520f2c16e81c9076e09b40948d0702be039407d88dd0f161e443c787e50f7a20b414986d302c104a6136801b056234041b58b130752183c1e585cd05ba07241db86ef025203ec5d780e5042a04e4659883d107e220c3df87a10e860a2c15a88bc82532c4c2d583a90c1e23743c587910f1e1f943de882d05261b4c9fb40e59a4a06ea06ac01b19de047436f8bf101f616fc00d81150c0a34042d3806101aa341c0b59589153e38ac36e86d90cea03947ca820c81ab173409e86ef2b6e20dc415876127ed008e1e586ef11a9007e181829a8037) (ReplayFast.packedGroup 6 0x123c005800f001a343c15584d3292e046c2ba4355891e342c005800f001a343c2d982ab0bba512426994970b2601342468354891f343c2e78d351a1d08be1178d0e829b186c0a64065890a341468784bf090e2e5c37783cb0b8a1d0c440875500ca339a243d53b1a1d121623185c51a1e12145cb85d10a3e11d4617802d07921a7405f8cad07aa07ec09c86ef182256da242c4c30b4e116c2e281c90fce20dc37785530a46106467344759a1e12fc2e880a31a0a2e14656847510fe507c67e90e119cd11d6687851f185e2e146568e950d3a33f222fcd0f097e16bc1408d0b0dde17241e587430bc21a7424f8591185e22f404b8139279910760379432880f2854142828720ed10162d98ab887ff50b4a249571254e06f21f7c0e11df50b0e0e385ab08b60b0c15b83ee858730ec1618c4c87df2e8c1618bba87cf0f4c0b3809687af01d4aa542918d3a13b414843998d0607ac44487cb02a90e064478b7681af035c44c8951269e1c5c9e740d78da621244a893c30e464d4202bc05701ae0e0447a844726e10e06229948e86ab33cc6828cfd19ce0d5420c83fb26b10d5667385511a090cbe38c93c283e307c461643258e5e200a189c64106990c2e3778b0286070d54275430187a24f2a17dd58905cf571ca6442e390220fba170c3852a5d06861b281a085af2bbc10b8afc85a755c4a2482cf80ea038a15dc0c105750b0e22d846f101622fa05bc0b3097a227405b848d10661af2160c68b21690afe03580e88417082c5b342bd86e2070a15dccf519d6329467f845b14bd0ad66ea80e280ef061c03b42b1874e15f214dc5c30f090a4e2db88ae8523172c46c4147802a051a10dc5a91c3907762e28cb281af153c06b41a583ba06920e7c0ad0435058e0e78162851f073c3984147803a051a146c28d21160a1caf1428da55e124c98f428ba946432c0e1427faa2e036213ec4b317e109de10b8b7684eb0544161416d842e05b2135c135039e141a134c2db06b21d6208ec11d2a2e510405d4097812e0854068829d2b4e009a12ac0ef032f0cdca148196849f310c2b7423384661d8a04bc275019a117c05480968433538c476841d04321012120d4450ff1067e21d939082ff05fc0cf42379a960404598423584ee0b3a10ec4cb0a89086e13783b311d1085607480e7010a0a72106c0871099082e34e8bb284131f1c15e41ff8d5a18ec36041f781ce556407541f38bf23b320f8c69d19f5079637786628243504c41b406180c204840308159010e06f20eec4bd016a1a1c47886e2808b011401f80e283b70f1cab141d9870e09e20d2c4bd220905de1118f7902ed062e04381b30bd505dea8294630d7105b600395051169059e0a88f2681e303c47fb92b904aa49720b2d03f20aa10cc818415781023f3202bc0d700ad050e00d8d0e82830e14120411d801e002c0bb40f181e20924130900a81e34bd4123905681af035c42288f481af110c22784512059033e038945d0bd101de88d910303163e9202dd047270a10f481b4057a056411201ac04d082100ce82893bf04aa4bba00fc00d1ad1006e00d87cd00360eec3978035003e073402b826f0066034c1eb805b188a0f9c16480d7015a079c32380770d3e181c47c8587298d015e00f801b258e015a05fc021016353cc74a40578036007ca70803500ae05e41dd872f1c4a20c468686850d4619c418085890b0e03c40588377019e02fc08e838f0552029c0b380f9080d04760e68543023a09c40b340bf82f21bfc2b98141017e333c377934c823b03e428481fe819f4a64a379257054902c60788b5f04e202c406740f1815a2f32067c27107aa161c2c4816510f6033c0ff40b187aa4a6415380ad02ca02c205fc1790dfe1bc42b98141269902c616e830b025e29ac0588346803f00d400d83bb0e5e007c05f826f293a0f3c45940bf81e2007c00d94e100ae02fc5e1811d04022d0208ecbc319aa04ec6e486f10f36238462b401f803600d400f8d0d1c2609bc34286150d4619c436c858b042219b435c86bd0412190406e82cc81e300d400d8037219e007a058c017175500de397801127e2034420b401f806a015c0bc8831003e581c6868b13006e02640588b92806f00dc67740b19856340467c88e503b100de01a801b1ff61a1402b8179054e494c2bc8aa5246648342359068806b00d400d9461016100d600d80b129c2015c0bc80f102ae18dc4c58035182a318c57c8c9116e624cc1e4835f0ac2040409d811c806b006c351863700ae05e478194e10262262c496814302da015c00d8637131653847978635006a16945c1893f147200dc3c5416d80ae006ca7086371e5e2c1401ac6f1006a453a0abcc9b01e2006c05894e100ae4b1c0ab4161800a446c389911c82af2d0466a8bc3040222120a1cb65126a24ba0a0c1790d4903c600d80b1079a0eec1f040d5801604b2058c01b01e2015c0bc8d0d0162055c78e837301aa1854189804702ae09bc0e680d307ae0b9c02d40f181e230ac6868c731952007c58983a7038e006c34282db0782015c1ab86f119f2172434e874310fa1f44170890d1eb1035633896070b6e0352094c2730b4503c600d8d0d0d0a015c0bc8f1d01e230ac6398cef172653845898cf9038e0e9c07f85ab0792172434e812903be02640b482a71a0e0854377804f0e86340443e85b70fa2)) (q (ReplayFast.packedGroup 6 0x173c3508b44841308040ee823b219e225409d83ab2a8a0b0c6b08c532aca35342f98c090412076a161c2c30b7e16cc6b342c3ab66121211dcb151a1a232468441dd827a0804018845f080a121411d8d11162a562436981dd058508ee242845f080a0eac8679545112a551c11d85b30242355439e8c5a88bf26c458a83ab219e551459888950e7a2bd2202cd030756433caa2845f1a9508ee2418af4806310146a1823b19e200c438590cf198100c62468ba9080a08ec6788487005a35141008b2b136200c4aa344059a9210141bf8d44880b352411d8d450ace16c4202423b99e2121c0168d45091e04e430b8ba9027a04ec6a18cc10b9e0f346a485b10056515431184930ace223437394610cf21b1c365823a89273514678848f0272121c0168617175204f46a1837f1a91123e1178487005a35142468ba9079635242478b2b01fe0e9c1008ea70f321e347148d3f17b2350c248c3652171123e6788d4505f200acaa394e10a062232246ccf113163522243ccf1091e08bc243848c891f3514678859f19e2123c66094a91a91123e6a1849117523d9c5958269091e34fa248cd4513061f8441e85270c0234fa247c8df1a8912366a2848d1a9216c40909546891b33046a291cd0de20dbc2b694bf27ce345c6a186ff2ae225bc69c4487a83633c2041cc5f010600b2242c01b1acd0dfe2d8956c82cb173c2b5890882b316c447b40cb82ca032c220843526f5032e9ce844d26bd01862b581692b760564030837f019613341068371038111d632e934888071bbc2bd43258f621c7a099d3eb102d049e09385b30ba21cbc5f98133064a504444d828e87bf15ac030419d897e2f9a027caed15d6013c56685d1018e2bba0a9c1530226555a027cae115da013c5748aef076215fc1f08add15ca0f3439e8ade809f2bac5ec819d15de2b74573957515c6173457583c703922b94063804f0b9e2ba20cec3cf28562bba0c9c3f1032606747dc41938326441c88143af926e48121d0c61f0c4a1b02004c3b30742219400480ad075d0efe5ad94c8875f0e146f6418b835a062a133c085047900ee8fc8267247a190401d83af1fc100ee133923d0c820efca64924712a6490c8fc8e83115a1ca4a9391e12242484c14284e105e200ec232846b245a03848374267877e47e4133825b04ca3f848f092050372243a1dfd1f9077e48f4133825b04ca3f848f0920507ca4aac47e43bfa46a47e47418641077e3f8445691e104ae481495594c9000a1c2492343bf8c8247e41d7c2590eea4782119c3d30df208ca090c54f076e1cec36994250cde10140908cfb1a0633c468484c304263392161c5a71052568410d83ae83bb20d40ee421388b6169c1fd84af080504862a783b7131600c4016836f18be52a43a383df28b60efc1e781211776352c6ac8ccb0e7a3132090c12108ea084c5d48ba305862b6223ac6a91a86186469685f307f64e0a109c5cb0392084c660804f1845084e1098681038a030457a8c41058712bc1614121976634e468f8d4d198e169c1fd84c30242149a22fcc4d0e7a2252202c54f076e1cec36994250cde173c2b5802d0bc212b48e68cfb1a0633c467285a707f6562c407882d1ca213a41d7cb1501f61012117c22f16ea327c4c58c748557327c1178b7519360ef4248870b18c908be64f845f192e08bc57d83af18ea080453f857f29520aac647445f845e2bec1d78c75040229fc2cf8c9a875f31d41aacc9f193647342bf86a1191e305c2e795db0dde325a171c81f023e09d42b680a50a9608340de42ab982e1cf4632422f993616cc63a83af239a1784aa28c8f0b9e305c64b873d114631920e7c55b0e324e5a0b6d15322c610cc8ad40b784022e52032c0b717d2343c15580651a1615ac54e85671a0a173c6738d11116212fc679822f0b4e2c5c080951f0136077c3c882e319f902de05b8d0f05560194685856b153a159c68285cf19ce559458b8201172e147c0b48c2f195a1bc468888b1097e33cc34d8cfd07f612bc9b7869d0a6e4daa05bcd111a1e12fc0328d0b0b9e33f405b85e08237003400581cf01b102de68782ab00ca342c2b58a9d0ace3414673822f162e04042d78cf307f612bc88c91cb241501966888065172e11d468784bf0a2e0aac243857480cb05b46798d110556343c0328b17016e2a742b68cfd090a341205bc3550556153c09e88670f36507c475406599e6343c25f85170b66046c2f080b719fa104430f95251b7a01921aad5c119cd05b667395c119fa117c54e813d0556145c2ba8d0f1a2212fc2e3854f07961bbc1aa883f283e1e8443f886703ea1d0c58b849d02d9117e6878d11097e171c0e482ab0a9e15b467e8d05045e0d542618b17106e20fca0f85a910561f9c3d0887f0d56117c63b42ab9a22559c687422f9a0a0aac6798d1119fa343c2d9822e8557343c059811b0b660aac41995108557343c2d980b32a1e1232117c4852b66342a0b6cd0f136231dcab28be9016605b205bcce71a160aac2ab822f172e171c68785b30b22164c67e841907961bbc1aa883f283e20d43d087e310fe21b43a18d110d2e1a7461786bf0ca2123c6828575090a02dc679448f8dde343c2d9856d13622a7463b813d06ca1c0445e872d195a02f436988bb0a250d5637785c71a1e23ac291813d09862a742b68d048557178c687411b86aa) (q (ReplayFast.packedGroup 6 0x4ec1e186f113561f843ee879f10fe07d415c874283b7006c66b81db03a7006c1d58cd70276551462c86f106b61f843cf81d283b7221464e41d383b6354a0cfc23f07b5055e1b2822e82471bbc30c4103810a062a02dc05b089e067c2469038807700a41e7942f28c20f8c1f08385070e034c0e9803b0206044c09188c11cfe545c15a4103a8c20f3ca1583e307c20e1406981d3007606dcab386910cba1ec4a5181b3070e50bc28f80290e964a9c0f081570206071417a804f17a22fb43098bda80770f8c069803b0362551a01dd1cd07c60f3c1f0838501a6074c2f1856d037203ac93c80e9017a15ac47787b128565184276851f0052245c0f98c6120f6190408181c5000a1d0401d41f391de0f3c3d883e1070e0b2c34b81f3139a1a5430883810422356c9ec8ccc8423138438286d5091646d40a28c9883e71a542de861083a712ec45880970bc616440d881b701f1055ea229446820747340cd40d3879e0c94014c3cf0f26055c069851f2856074c640942f28c20f8c1f0833f06820cd41c3838907160b2c16484e70c8600a42c885870b9e12a40f982770482210411184bf2a8e040c09885010f06196c15f4103897e03e446085750a26196c205894d0d8100a616480cd0596147c458802d0ed60a5c01490cb01be178c2f087b50b1216b41918695020608440e289e10702080436a8b38842344448878243221900a616582c911621dac14b802d0c86147c03b80292a0a1a4435886af129a1bec108853907420afe0cd81c528f900a616582c911621dac14b802d00ee0334321851f057e12fc36085e101d6540428285ad017600a408189cd038a0d140ca410381fe040c59c4345939a446425b9114857f0b2c16488b10ed60a5c28f868d29d650245ec85390a6252c420685a30bb2066c20d81c514090ac60c18fb6852f04c427e94ac84ef17c4af841f383e6541a13ac6d51abd074e0e983cf28561e4ca178afc83a7034c1e7942b0a3e1e4c5bb815707c60db419f83cf28561bac3c983e1070e0b2c1648697017a17341e5874311061e7c6b88201150106960ab83cf0a3237a449e87fd1481034e3c9801b193a055c37583cf2a8a0e1c1d68c0f042e034c0d28d530b920da419f850705920b2c5e280bd0d2e0f2c72d8d70834b034c3c9801b193a55141d68c0f042e0c7c5a1815703a60d1419f893d178a080456481a500360d8c93e86531a65069600d8345127a2f1419f8c9d11a20d8c940918b1aba07bc13a90c91182021c09181a483a755141c3801b063e2d0c1e78a41178a08046408ac881a755141d6801b063e2d0c3c98c9d02ae518ca5190cb1286034c5e281a51c220a5c1b68201159106961a2833f03762b241b083f082af06941f1801b06da2b243c98c9d06a60c7c28c8b43178a03fc10083cb2172358c0e994610402006c64e80ff181e055ca8294a3296e447c4a2911082af006c10b81572219074e0b5834e82af34cc3c18156834b0f8c1e7942b034a0db429387930a3e4734ad2831f09da0b5c0038b3303a656cc59184af1659074e56d8b3f027a1bbc8cd9273067a0e7c23b90b11ff106960e991cd079e50ac28f83e306da0d4c3c981a516ee296c07f95a509da2d5caa38277000e0ac4a5f869502620e0489942b197821bbc1588005226a2ef4280929111de0714217929e834b1e4c1f1836d079e50ac8e682bf0a6e069410080050a8647341e7942b2b4a13b429f45438dde326229fc20101fe1bbc6058d2f042e020488687831f9906963c983e306da0f3ca158acb005a2a04562862f2b4a06945328ab7042e23bc5548419253d14de0e991cd0b9e52fc34a81310a6e22c401645378402001429f8c93020214da29fc0ff0a6f1c148914527948e2de401642bf81a20afc1a745238b62006a28cc507070e5512283c3d301a6159419e8a4089db0884a5b804101d513ae1cf808889d307cca64434f87c60db43c9834f01a2136a203c4071d31139e1e9957289b70f4c39c44738c7e11ca26bc72f1a21134e3d284cb8b1a01349ed44ab895645448af844922b912ae25591690862455a255c43d095512ce85390990866427a255c43322a9127e24f84ab276e10bc9bf44ab887210cc9b7449fa71e4d8c22293a0893b17642994493a65a4ce421a901e891f16ac3ad448d889e10e48274487800e53e47c09002889f016c0cf844f086e40ea0cfc45308a2067a02dc05b270a115421f938688df16248ba439da34e05ec8a5418193ba0604964430fa99e4ffa124c5190a3647220cdc46f0e660e7426d4195a3023f7c0be911e816f02dc58a419186ee0c3a0c3cd3b0dea32f20c0c19103363ea47da82491f4d01de0c38077030205f40ca917c83033f6c0c08fb8890718a42d041dd89760772237c73308de111c217903a88df40b421d935a856f2e5467d803108b62c542d58d09185a13b415b439b81821e740ed4129873604a219dcb0919be0714670833b18d1117e2c5950e880b16bc45881550b265642109cb8b184e33b4674873d19450826101828083bb08248e6803103ba00b410481ed038a084c03242c3810a021c07080df0eba083211dc46f0da1084e2d88831076e0564a1286d30cde557467d8d031a12157426182128413077401695a31a190776242820903ba08048e68b151a1226c42d985cf0bbe0484032420983ba08041048b41167a) (ReplayFast.packedGroup 6 0x28e42d58d191dae34a41b280ff01160a4414b83c70ffe42e46974211825a32120c9c109154e04240169575155104b610d81091552022c10d82910326433c1088dc90f361504aa383e30a9e0d4c096421b852216c486788a703c1064e867819303c1022e5d2810914a201ec14880fb0446022c5b68831173a107c5a5959f1745022e0848a5100f603ec1118a390b562d745cc407b811601ec115898b16da0a4403d822b13160424528802b0da61e3c41680fb044620c45ce821b173e173c4c580c7174508ae03d822b0f161e5c08490cf042237240169575154d08ae03d808b0f161e5c0848a751b92125c108412d81f6088c5d28d290276516203dc07b025a022c3c58797190a2e9486782f280f70a442e8822b0bc2178c2d682910c2e04242ba81690a7a01ec108422ba39a0a42096c1091551022e0968109154e022c3c78541045604b44c58ba30f161e5c1fb8d2c84570a4408480fb04462aa4697855b0d9a04e409e86171749022e09680fb04461e3c3e981090116084411585b9154d08ae14880fb0446184c369802b17b234a2045c291025a0ba408480fb032609d4098865d223a1c3438c800522461be49288695076216c4045419397b20a42096c12d05220ba408480fb032609d409884970d2a16f48914193825a0f34a1582910b5a03ec111878f0a821e2c3cb8109155203fc1b281930ba2185c71885de83272e940848aa905220fdc15a412d84220b6c07d8223074e0ba43c787d3052204241ac8613025a09d41158d28825b084414882e90f1e1f4c2a0878b0fb2042407d82230b5a064c01680ff0b721fac369802b1a5e173c2b3858d098e4f6c26584d30c3e142c2a2812d0bde0b24723828e832755d425c83eb297e2e944c18d2e8213568c0c9891f038a0a442b5816517b2042434a85bd246e1c9432e923e832732040c9821102120a4407d822303c2071446f8d2d04d2349a0c9c2f7038a064c0848c8285ef04241e894051905042614883e306da0bdc0f0810903890bde2da829082130f442e881092acd03ee17b8b7901f50bde07d8bf319cd03ee07d81c51ece0a443018ce481f70bdc66e82f701f6339414884bf184a16cc18186ef19ce576c0648b8881f70bdc66d829119ca337422d851f17120f2c2e681c92aca2f7c25f85b301f6337c2d3831f05023384377891119ce001434b83bd2b1e240435f431f99b6147c5c480fb19be12fc0168023060756cc67042f7852247342d9942f2b660f340f042f39b920842164c2c90e361c1419742c985924f3c38793c085931c3439293c8857f2f6424b81e083db07b40e28bd12b3e0d5214dcce717be567c67240fb81f60a4600d8d3281f703ec3cc8463079607b40e282bf00764734a5f81e105360a4461e429b83da07141d88cb1053621a401642bf83da071467284bf297e3384434802d055715b4ab3429b83da071414d946b1a350a46a358d2081f7118c0f681c50f1a23fc11182bf00361eb44d88bf12b7a03ec01682ab0522116c5ec8d1a85570f2c24882aa8523006c3d68ce5003607b40e2829b17b21da41488d1a857f34cc1e581ed038a26c46428ce705f21dbc07d802d06ca42e415acbd91a5d0a6e01d8bd9186d0a5e61e803b19cd09e663c8ed71a2909d607d82f9083508ae17b802a8327433c0f0407780ee00b20bfc3f1032606140bf416d845605b2120c5930bbd08ae115915f085e455a115c439045508d65c88201162108ae222915084472c24591849704462b4c5918b1f16120f2c2e685b128aa07240e2872f0422078437885cf02ca56cc5ec80050bbe28fc2408b1b0a7a14c42a7946d027622a48bc8e350b461e8426a84df08b21612111cb23163e03245904211994232dc65c84bf1976262c2d881c52b6607820fac4610cd208d20f9c4112bbe103a0f0c6ff000a1bbc65a41378f5618a409b84f508ba10420edc3c912521d0a0ecc275045d074e2b581bc831736b4aae4009882e00220a9c3cf04f105162fd86310f55015600d8d0f0036335c0e98ac903c2303cad18c9d00aa358c37981530fb61f843e8883d2a9e35743b7818b178a05140ed8d3283172d0c0e38cd705b6078460783d129560e1c13c8c5907823daa0a9ccd70de6260c1818bc518b20f440ec94aa80ab006c0e98ac92b46062c43f87bb19ae1bc464e8cd703c2303c10b891f178a0d6416d83a503e61f6c3e8954f05e61b4c6ae80fb0ad2131c28880550a1e1db42c38d470dc2054c3b7809b1685054e2b48cd703c2303c46d8c59079e55141c2838702a639fc38d88c1009241fa0f9ccd707860d6416d83030656316411583cf2a8a0e1c2e68dbb0595062e00d81d31592335cad18c9d03c2303c1f18217123e2f141e1835905b60e943e987dd2a9e0bcc3698d5d01f615a4263850f0b0e1b84382830306560cb40c58c59045604e416692551a61062e1ac82db06060cb462c81392a8a03340de838503150786ad18c9d075a0784aa28c5883c31bc41e28d530b921a743a1887f0fba0c0a0e9c01b03a50086010941d1b89074e0e98d0e83b70a6c6a941d383a6006c5e28cd70ef232747b38b43038e0f449638c0f2956354c1c381db04f231620edc5c9078a1a743a7887d2aa5074e0a181c90036335c1e1813b03a6327416d835703b608045a1831f285e31641c781e106521f6c3a783b9181d07862e68c5919ae))))) (q (q (q (ReplayFast.packedGroup 6 0x44407983ef071e09bc0f882390d520d1c109812f07f64ccc986824b25bd04c61dd85230036004c39d804b001212ec06680e10452008cab2959f005a04c418694570d5202dc0f89235242610c4910404b8036148cab6804a825f30a45c782bb19e9012e02580090026006c29185df0b260b0c1dd873b0b2205bc0a884bb019a038411480232aca567c32e812f095505be0428087037e21ec108404b8036004c25d802d0a46177c2e8804b04525594acf822a80d701ac275412f8dfe008c58a8123000a0754259909d089242aa025c01b002600241dd85230095033602181e0815b01ac6f094e702dd012ea1285df096212d2004c04b001202b4a6a955b1c2102b629183bb0036004c25d8009015a03dc1a580232b3e033207bc1c302ea00b2056c04b0012006c00984bb0a460eec39785d7284a1cec337867b00b201f42d184fb28e6524c26880f5037605fc016404b8012006c00984bb2aca148c1dd872f0b9e032c2b58567284a1cec016866f0cf60164147807d093a05fc3d4812f015a012c151838f0661032e1bf801a8013148c1dd80090e75023e07a80f700ed0026114801b0026008c25d959f0a460eec00480cb0b9e1744a12819104de023c14c80e305a609d40f080cc8097012c13a80448323173c25d88970ba255940c888ef056d064601180cd8cba086203bc1bd00ed032e00480959212006a01bc6a903e207949e340098452006c00980230976567c29183bb0e5e175c4f194250cde19ec344805900fa13eca3980090dce548434f826f006e0c2415180dd11ce03342b586ff0cba194c0f2865880fb11fc230809501c5002629183bb0026006ca12866f00b212ec2eb82290e5e00241ca838f04e209cc094808f09f651cca4980e303f62fe414b84d10ad614c41a883768013148c1dd80130036509433780590d1219ec25d89e30bae08a4acf872f001215ac14780cb015a037423f829f03ce213c2d1849d2bc201f433c833305fe0642065c5230776004c00d94250cde016433d85d709761cbc15180e3061219e43b385a280131aa4011800905a619740f880ca801319bc02c80dd08fe00240fc85a3014f13eca399492801319bc02c80a708fe168c27d94730aea1344373801706d60f64004422980364734009421181c20f94151416d87c650ac418892082c7003c00b80888027004c0b1816d0aea217c00d40138036148c2f0801b2b3e05b4009816303720f8c108826910c219740118523050255c411481af010a06d404383bb0b2221eca38942503ce0a8c0908ef68457340c05b829b0ac2446a114c6ff03ca127a0b6c21104520ad40b642299632006a108c013003628ec18782c082db006cacf802d0062006ca5f80132aca567c29183bb0e76178c41894cf0a0608bc011957102da084407f803b0cbe2cc435484af045107b6ae394468027004c0b1c5e30035004e00980e8823719343208108819b1a241dd801105b20642009c22b0036567c29183fd00260a0415f401380260a4406880cd003600ec096822b0582009c0b1811b06e617f413d81710a76054e0a9802282370a4406880cd004e0b6c1648417077609bc11582c10a461cbc432886b058e046c147857482370a440b182c9019a09bc096822b0582006cacf83bb0bde17dc33d85a1054a2d1c13c81710cae07b2009c2db05920a440688417019a09bc096822b0582006cab2852307761cbc1358131023621ac01380132972168c23086650b4209e4152426b85b60b2414880d1019a08ac160801b2aca567c291872f0502044407588b7015a0424135873f1042195216dc01b0456567c2e782bf916e0afa164c291003608acacf856711de0afa148c291014e03aa15fc65d02110a4614880d900ea08ac08482b58036567c32e429b9a06040458a4297803a005c06c42918d4e006a13dc1bb005a17f41f842798b32118407c830d24a109d60569457003d08ae11582698a460eec39d422b8c5203ac05a80ad0821015e02b802284472e5409e8d08842308bc07f8b1483db14ec08441e1aa4a120c20841c58b32133443a80268007000ca29924508f239ea0d3c419004506962ad86cc8337521420a80b301d5064e51c80ff034d05861b3835d1505054e24992b5203610ec99540818102008a02dc05b0045052e1d08412825b04b40a583872955052e09681a502a504b628f81428213066c01140fb8432008a072c3fb0045022e29585810a5101ee2b180238212071403d802303c101ee03d8ce30b9e022a011c07b19ce01ec0848b890796071467180fb044616c40968023151e0a0467086ef0296153c2b6833b19be0edc1b582dd098621dc09c829b02b209ec1d480e5061a0c420a5c07b19c604b42f1402380f604245c485cd038a03ec111814b19c204f437780230ab6068466f883118d1052e03d8ce30b6256cc096c07b2b31042603d8ce30ba2022e67280c719ce01ee148807b038a47342e8808b021217840a59546811701ec0e283d1021205a4192407b852201ec2d6808b239a54e203dc08b131601ec08480fb04462aa4694841f258e2fd2045c211011655d4148802b0f66188c2d8812d021203ec11582750262571c2dd8655097656d40b0408b8522084415f829103260844096808b00f603ec11182790b5623fc51c81ec8457084415f8290843703fc2484211832601ec07d82230422) (ReplayFast.packedGroup 6 0x8b407983a2845b03cc1168007038a49940ce9263225a41d43f9912923a2075411e94650ad2536c59d81a7165d08f625e848481e708b400381c524ca067493187f3225247440c684bb01e508b60e2820924c9086e0058412838b10a40e280071fce09240edd50b24c5071632e86b324de255c3a09272836755c445b80e8835b24dc1d78fe10312460a0c5d057276a08249cf41298402086a015c02b169e2ee4acf8bbc80572ee425f802b171e00ec8678b6116fe09b416a822d177a16c4ad98bad02522eda015cb8f177200ec5b0826d097e2dc41d28bbd0b6250ac01595b3175a0f3492895c7176e1bfc34e8b7f0d5a1bd47c9886e8253170c34e86f503b50256210893b17ee0422002c1b9035a0a0409481b905022bc404a891702620a0404a82250cba06cc17c81ad0c2e0db40dc81c50316186400291c922da08f407080df215643ec0ea81ef15a908f623793b701f204849bf418ba4624f0c8b4830b09ca0754a7480db214d0256112865d03720a042f1818b0086025414081b90366021414880e10ee61044a2981490bda1664264820d052e08f4a3e418b8316089432e418b831602540dc95710407080c90e923102fe483a128c04303e5089612882808407080c108826f2411080e90d81912419041eaae8589040653c4083421da2ae075484d4159a922426207cc0430292103a04ac291050206b40dc81b3010e03e40c5809502b212fc237957102921d943b98695043a08949b6817f275908960f0817526e908769cb936102424e320a4c5ad0291082e0f3819126d905660dc81ad0522021c07c818b1a2202560ac80090cba04c486595711a12025413b841103a22f9c10b822e83a34ab494b817f25150716ab8809481f30dac14081ad01f2062c0e284bf01be197437f81e5026243ec0f791c8838b06e42f18280833f0ecc154418b837206b414081298b9e04a4a78818a825306e40d68281024f080caae40f986d60214043829101f20a040d681b9036609ec2e7877f041a074409384bf01c2037c32e84d70252071414a8549033e0b0c14b92550bda0d2414c822504162d2495b926f264e0a2484741c5a9e2151410e8599038a190c14b829904162d2498c82112649049e2e7846f0e8a049a13dc36b0dfe03e40dc9571171a2e44377823104f509062c582408533082c3548b4926410a5e460846885230a040dc8af08253173c0948d30851f4c2c98b817f263907ee98482112609040e0d985b327ae0e14a4b81b901c20294237810281f30a040d681b9036617440fd838d2af6021c06f850908de03e2140c05506da050a13dc1a7273109e698b92e504864a5a13ad2db2616090c945402388ae008a139c44b004509c6226802284df1124011426b895e008a134c55d0045092622380228473111401142378ab2008a118c557004508ae2a88022845311040114219887e008a108c43d0045082621d802283cf10e401141e1886e008a0cec43500450646219802282ff10c40114175885e008a0b8c455004505be22980228263194c01140fd8b9604c204ac0fd0129049e2b5820880330064093416b8b960e6a0b0c19d17c904ce93c8132829b1abc0a640c7818e006a0acd5670035051630f94848277056400d40c98192006a09bc523298d04c61e484a6825f16cca4b803f10c5035600b80d48257058c76941298b5a173c02e84c727b619242869447001604da090c443004503460b580d10462136a089c55f0045027ea12809f0e6d03f612491c70a424f0a079c02d0ada5192066c4510045032e25e84bb090902568dd93910a3a4e82010c31b0dfe3d9c0bc8171027600ec378835f235600841ba8e2b18aa16cc4e98e2b120e302a010c13b0b66274c3788f6702f20c6c0b886ff06be46ac04a8e2b00421cf423691a2812b0c6c0bc8374804304ec8d5803b05f204ac1838e2b2336313c8d182430041012e306802c802755d455b401182124f1435f40098036148c00480112ae2173c2ef801b00260024008823f0bda17e4ab8806f01c24af425d852307761cbc29a856b0ace1cec13986e71bae0222008c3bb0036004c25d80090a461cbc02585d7284a1cec34480110ada0254042808707de1b9c09484cf10950256009801b0096148cacf8011097615b409040118776148c00d804b0e760024ab280110a063aa453b40118776004c291801b00961cec00484bb0bae1cbc00884f102520844acf865d005a025406682290046559406580b70bf5032e00d8013002212ec418802d2b3e055a008c72f0776148c00d959f002612ec004804b0e76197401680950452559400880f306ce032a079c02d01be1aa405b923d223a42fc90e84a1046d032e25d85d70aea19740658211025203f4298870d0009032e01180fd0289004600d80130976148c1dd804b284a19ec2eb872f0aea0a3cacf80090e761974016809501be08a4011826f002208446f88161028a03f4011839d028902561dd80130036012c2eb800901c2037ca6e81f9071e4764151404b8026002406f80e10036012c06580950ba253741ea88cc812b0024025801b00260eec25d80cd0452008cab2959f012a03cc016865d016e158c42b40f3807e0384042812502261fa442583ee812b012c00480cb13ce006c00983bb0976033406f80e10452008c256959f0a4602542c98875284a04c404281b30586)) (q (ReplayFast.packedGroup 6 0x11ac90742ab8726085c15542bbaaca006a0ffd1af236e06448e041d78c8a05dea23806f059d01561d583168037006c02a414383fe1af200dc143219e050c1e6942f05760cec19a801b181e32040bb802918b22f1456480ff04020d946a983a503ad0cee00d8c9c866b13740a1433380e61fd2164c2170d8203a40759421010505de164817702850b263bc8142841b53940e9c0430665057eab08ee30d81051e7ec8185203d049e0a3820c820f0cfc0af82170cba0cd42e7856b17b2126cace955d024e041c0e9874b05921be4953833a867f560419a43138cb615bc189433ba88e03ea19ac01b1902343a199c04901d50b1e2509213032248f207ec45b05aa03f2161c5b1076909e62e380c108b60b1a11dc4c3045608ea10bc4bf003612f42568055042e09e45e28d0f19020f34016942f057608041614279805209e2175c0811f9a3f7412d8fd08587351c6a983ed18b109e625f8142842f050c8678177825a006c62c8485258e05dc60782d50172085c64e4155906605543a54103820609e215fc379064508fe80d8e3b20461dec15f4219843208440bf8fd123ea1e048f74227847e17b4ab8806f00824f5411380890efe15ac12082c285730ccc15c82eb04224d72199d373277e06449c942fb85f64c1a197c2051a210cae7d090f904e643b213cc27926d10bee80a819d26250aae1f084d6840b081400d4279a71206748244275a38648ac0c19048833722244584103820605d4104902e82074d74124903c809709d40ba82788043040c01084bf009605e44d885750bc5040e02581790e6a00840258179098a0192041c6bf07ae0422010c021177e3d9c68440218096342401088a31239012e02580831aca012c0418bf30b66274c24a408381060cbc05582ab065e0294059819b0666040c25f85b313a60bec64c86951ab61b541954333814a040c25f810f802203a2081c103041a0f8c0878bf100c9066e25f819b065e2fec360432fa8320cb6a0880648337187c0cd432b81d20b64144807507ae11cca19404b80962a5a0cac03509ee17b40ca8015288d0ca67ea82391fb90c8e1948323049208e48114329a65a407c1389342864b50443484323a03605bc998431f8492483a0d2d1c1049246c208ac5b3022904a6100813d0b8e156c09480ff06ca06940d0837d0f0e1c147ae431181f6549417b430f861e2f8c11892c8861f08bc9648131042e4a5c10c8ff2861b0c34875420783de19cc3d18206861b3e740ce90f0861746c48dd819d1f890a26144938d209606749b64309847209c48254303a762092482942ff847209c482442f785ee0bfc108822920a10bfe81e817127250bde82993bf04324e6a066c249019a4dca179c10f292d0bbe751831516b6196a175c2b926f103e63b9820f01f10a261449361041240ca144c249051102fe65581f11a0602fc68442b18d5207c467d81a7274906562f7840908c106360ca82b1031a05ec7e342b18562442a140c2811fb10a8e7ee82a31fb50b6e2918064846708cc06c42c98592433c29185e3097e344216cd2790ee603aa0f4c1e905b2483c0ba921c85b308e40f392088593148c8678d0e858f069c252408b834e08dc04542c1a6864cb40c89338857f064480e42bb80362d0a15cc26f02fe4e6a0f4d2192416064491440138572004c016828f2aea07a4562802d056a034caba86ef14e2299413682d509310ae6016828f2aea07a41f58a5a802700b4009828e856b1a1c05a860b116107a60f48ac8851f2a6c0168485051e173c458428f890a2ad456188c514b200ec5378905079a50ac56541fb851e07ec0c8826f26290aa61759166854b2c3c0728b0a854709bc7ea429b853643a4877819121ed0a6e14d90e504de43c214dc17f042243aa14ccb5b01ad0a5ead283ad071e21ca14ad03502ea410a148d36f271e067482641db8122076a140d22904e2482a11ec23d05010a2682081752095097612e813a85033f547ee81911fad09ee90a9223032248fa079c7b501e508b61168cf4847b08f4907819d243908f61148271241108b60728ce883b711ec2304145803e104205cc0b924d205147f38171043209cc93581db24c9051605c9269028a499410881e102fe49ac00392630f0212f424280b924d20514932821124d605fc931878103c212ec00341c58b9e39ea0a2c23f017249a431f864924d61c4c93940f3a3220d3205cc1450172388405c926b028a3f9c11480f2828b02e4935814524c6533c38c9270828b02e4935819124ca1ed493980b90e1a49aa079d4d524c902e60e2926501e63f9c05c822d000e05d49318145008615b42b3800100d20222116c0b9044b12fc32e40b98cba03cc7f380b90f02498c116823d044a1ad41f1926d19de11ac0709074817302e411e42258cba089425e802c847b03cc7f381c524ca001c0ba926304f61974112823c84f703cc7f381c524ca001c0ba9263299e49c43f99129028a08b4930831505de29f42b48c95034e3232116c0f31fce0714932822d24c605d4003865d0d661ad425e80e101be49bc9369075218e11ac2508d36845b05e42bb857909f208b4003823d81e63f9ca93924d008607149329501011218ec034926f059a431c86b82b9188d08b63f9912901e63f9c3c0889f1d2211e4299918902f64742079c1c524ca067493187f3225203cc0c691d081e7) (q (ReplayFast.packedGroup 6 0x614032903722b64ce44188769007e03541ee4023822608c40e086ef034e06cc2a788eb107620240f191b724324e3ca60933903321c9c01141e3822608c40e0821903be07461358b951716043403241c383a6044c1ee9501002a17dc0fb942102850436341810d03d5033e01d80cf00d603a20e0c2110226077c10c857483571ba415f411d823a06ac11c8175273d06ae9b081e726f906a6983930b03ce4c120b2c1b30211023e047916282bb079c8d841599f823ef411c8fc4826f415c1849032824b4c4c0c89306823b4ed4105938c820f4e3c9db819126dd02fe05f82a282030e7c03b40d785760c9205fd23104e6483a047d15b0322454a03cd56f0bea03a202dc0c10655015e17682a8808b08941538361044a041c0228335009a10b403c804f00b607b419f837101ad0116080804d009e02fc0e08057288e1924047804506e20d5401d801e8203057405f92a700af013c05f81c100ae049419f837080af013402780e901d6015c03a808d041e0b62047c3ff026a0a9c047854680b70b6402b404d809e03ec0808159001201344c5857f29520d240b2811d157a02fa026c159009e03ec004805b042e04dc18882f7001a1fec024804d0162120431281ab01c6070c94d868f0cce20c41b8834506720b2c2f44137809e03ec0ac80090cde06a405f81c303a23a9417e813683a303eca29805b042e0dc4083833d061d06a686d820482b3013c02d8127842e047e19f8d10823b3a7408e80e28203013c07d834b06e6047c3b782e30579013e027811281f309f4a0840a380120edc74b404f810a013c15394490422164c2c38591000a021c065821701be03841f181210202028c23480f904060a6c58a8b9519f634240f781a7024e06a41078149817246b2093c1491a0602e411581588203038406f82f3024d028e002804f07c6085c06582a704220ada027c005010a013c051944d29aa089c1fa40a3809e04040df852301460014479864905310406214804f86b600141bc804f0226085c3b981d107c604020e8d33b265e064423a410186f21dcc027810103f60744132937083a30de40898217017302e468141018242044a05cc0e50061013e05c804f000a0d6c1f18101034e09a467f835d020e329205cc085010e013c08980e100c604841bc80b903c6085c05884b104ca092c0e892e50c4e1b120f1c04f06f2044c09080b901c2097c15c835b05860744002828b27aa17b42f7862b03c609949ad90a1273e0a1c26c8c068587001400490d100c9074612b826503a1097e1ad8772817307ec98b945304be02e200dc2c300350bce179801a844f089c00d439da84e006a07cc0f900350086010801a822b045400d425184a2006a1cdc3df003505260a4801a838b071400d42b5856a006a02fc05f003504be097801a815b02b400d43938fae006a08cc11900350e3eac7801a8483090400d41f383e6006a1c3c4d3003500ee01d801a870356cc00d416582ca006a1bfc40500350df622f801a856f0adc00d437baaba006a051c0a300350b8e171801a86f3567400d43738a5a006a1b4c6a100350d8624d801a86bf0fac00d405d80ba006a1add4cd00350ab6156801a86b322c400d43578b1a006a17cc2f900350d5630b801a869f578400d434b98be006a1a4c7b300350d1eacf801a868b2e1400d433fa39a006a19dd57b00350cc6a4b801a856352fc00d41fd83fa006a153c5cf003509be2eb801a84db159c00d42318ada006a112c56b003508662d6801a8423174400d41e18972006a0efc5e10035071e2ef801a837f176c00d41a38bb2006a0cdc5b3003505fe2d7801a8243089400d41138bc6006a080c26919e9030e018826b19f5013e00d959d000a013c06180a326720b64090932a8187006c97d84bf01864cac3c09453267a096c93b40c384de197499e404f8036030cace800503c208440bf8101097e037c070804f0cba4cc2027c01b04221dcc258878128a6207c20390e3054e013c84981a92af6564c8d381ef0a362d42080c01b000a028c16c932c8187006cace8005010e044c06191ff02024802061c01b02265674002819b2436030c051922705b205d490640c3803612fc0d18781018506f605895328337006c089959d033612fc0de81a323e21e04132921c837b006c25f82190422068c3c0945304ae47720d1c65d0405066e00d80a305b2066c90c817f2415066e0f081212411044e214801b0bc6006ca6a822728f90406108817f23fa1b3c90140bf837e00140de40b18692002442c407d8cca01f2045c19b00350186030808b209a08e482c408b84e209249db4061a6fe40d40b7936e806f079c114904c8033006419a801b003234241188037051e1bbc2e2812d185a0f2467d81f101621d0c655887f07aa507c1988139011500de00d812d0ba2214c2b686ff006d006600d85d100320a3c4298cab07e604b40308d0928921bd437f82b080c3006c00c8061051d006600d80bf1a1205a46558cfb0b9204b40f88d03185a0f240898d11001200645f38b15075209b4378835f038e16a4080874310fa21fc440878d0e9a15043e281df0132026c01884bb01d6039c03f80bd1bfe068a05fccfb025a07c435481791a06145c2aa80bf06f6069ca248575272902c637a813f19f607c4058808a866b2f6400d41dd8036077411e4317a8223442167d23b20d6) (ReplayFast.packedGroup 6 0x17201ac02302ed007610b833f019602c401a81a3003a17b42fc80588087064416390ba803b085c0658023067e00d40d1826f00da153c05885f7024200c4118826d051e011403f80df0086118400e80ad06760c5c05b8b150b5634441ce822f02ae064a021c03500b6085c118828f04de068c19f8023008501ce00c80b680b704842fb8035042e032c011833f034609bc036804501be09b416984d7016200c4167805b0712376c7399425058e355202dc02304da0b4c13784fb0e3209ea022c02304da0b4c10b8231051e09bc0d1833f0196038c11e8767008701cc00c84f3066202da01ac0450c96535406585ed0242013402d805d081a00d420882ad0086040202ec21701960134147833f004602ac101405b842e0cfc00c4045842e048404882af008a0a3c02d80df00f9016e10b812101220abc022828f019617b401180e300b607340a2805c80b7032c2fb802301c61d9c0908091055e01142f680930c9e03ec20680350822016c03b80f7068205ca049c0cb0bee008c0718767042e048404882af008a0a3c2f6833f05a6016c206801900b9016e1538219098e026a022c217019602c4011804d009e0b4c21180e3008a0e6c06c8093033e016a048c121067e02440658023009a0b4c022821701620e746884091842e032c2f68121051e024406f8081025a029c02ec33f0046085c02e80ab865a02da053c03528a60602048c2cd0103085c040407d80f64372031c26f03460034005846100c6026a036c5f70bda103420884ef001a002c26b84610609016e19f80cb042e00c42568019172a33ec61680fd02c1008e10b865d004609bc153821100da038406e821701f65364477833f172a33ec61681f100b5017615180bf04e205c490640238046148c093402381c2032c01181db00fa17fc2f785f7048202442138957084a0174053409181c201b410b80910cba08f2048c02303b617bc2ff80cb01c201f40908091005a0084053c09f024d024601180e1019601f404880d10272116410b84ad067e029c00c8b95185a05ac67d40a780460cfc048821703e1024607080cb00fa1e240ed866b0122037410b953f03ea0e0ca128d1080b3027c6884023824201642ce859b00da038406e8217038e008c11e853529aa536447782b301030cfc6164023838e01642ce859b00460cd41a78533067e037419d806d01c2032c10b80a68047071c04080590156008c2ce859b019d02ae10b80ab051e0204068c0dd0676085c19f80b7153e0192055c08100b2071c10b80ab0d921cdc08f40ab844a08c403680e101ba032c10b949309a20cec00b9449047a0cfc053cb95015607bc18580a7029102ae18680a701724392053c19104523e6c7de80a583de2e52050c00f003a002454f80ba8103048419f82170102002468840818196071c02c859d00da038406e82170d22029c0508bf12542029405587692b120b4407a802728e6188ca9084d129260894298828f035a07c4068808106ce08fa053c1c70b3a166c0fe81f9014e1cea067c4f110e10286070806d042e032c0589517288e08f4067835b0141033e02c866f0196071c10b86910162545ca2380e100da08f426080cf06f602e406582170062340c2a78099042e12b423885a7101e20b427186d3027603fe58a8d09119e08ba067c217014302dc147405981360164337809b071250941c883e1042e344204dc5a307160aaa039c217067e135c2d181cd039602da036c0cb24f2214410c94210c52008e19f873700c9008606582310099004e0898231004605b4158806d1a9e0ac408982310382008c009806d178200841f1835300762cfc62a8201018235c4aed83e90e0a1e6486783cd0fa23264ad280ff074e0284605406d8562044c11881c101362ed415881130462008c009813d01360704067803b021a433c1e683e1285e0e141d684ed026204a45be835113a201cc03680e8825345fc8ca820105ad043615881130462070401180cf03661bfc20191bf0562044c11881c10046033c8e2820902ea079c15881130462070401180cf00760f8c8e491b51f96070c32e409b8562044c11881c10046033c00981b3034e026c09e917b0402043437f86ef237d04361588113036608c40e08023019e433c1e683e1285e0eb427682d7231d026e08981a7056208c40e08023019e004c0d9809b285e0f34094409b8226069c15882310382008c067803b036604340098129219e026c8d0818302f6404c095913e82531bfc5c3813f0de646fa04dc3cd2b4a026a086c113034e0ac411881c10046033c009803b036648648f8917b178e09ac04d82b52b4a0f34471409b96d20b545ab402380ca026c08982310432077c011810d051e1da415881c1016d026e04d8113046208640ef8023021a0a3c3b488310b820ac40e0854f01ab1bbc1118b15034208ba04dc1130432077c011810d05623422011c1130ed220c400482b1046207040d9854f005a008c67b8235162233b45f18c710b5609ac04d836503264864833819d0526482a011c113046200b43b48831056207042a780231af22e345868ce918da04f4247402382261da4118802d1062002415881c10366069c01180d504d62f845858c6b075204a206ac13d236e48641cf86e522b6063c377933929824e3a011c1a7022608c40e081b30432077c01181d1022608c490c818302f6)))) (q (q (ReplayFast.packedGroup 6 0xfe4112800f01d201b403c80752866020c058406d87f2003c084861b00d209ac1188225045a32042b78403009901a611283f900d2003c074806d00f2007407581750492186c3d7865b1fda19040394069847205d41fc82250372021c034807b001e00243e481b300ef4c5c94b8257267901a60dc83e3010e06bc0da8085046208940de861b0802196c189864100ee01a403d80a301920e341ca82cb042501ee1f18cf280ef066c4e980f9058901a611c8175044a003c03481b9036a0f8c1528ceb18d604141b1914b00f24512034c24902ea089400780eb01d2026423e80690076320404a806d00f200747f6807384864002036c00f010600c2031c00f044a05940018465049205d400780eb0132089403c837d023201a41a483e300c606dc7d74069854a33b467588cf18d5018e34a880505110176007819b03bd0146382804c806700cc0ba8249203900ce80d82092655007600e81750492404a00ed01104124c1200bc00f0115002e00780128007002c001800f0206004c106400b801e000c005903d2092079c829400b801605bc104939a80174ec411493888007003c005800305fe0c0a005c00f29aa18fc001800b04924bac123865b0c42001a005c2531f3e4f1435e865c8007000c00b94d500164bcc1269322801700cc00e800300ba0144aad944d001653940e28479056100cea6a8003002e4de496e86330c42091c946401d8006017400b8051003a4de4aad8f8d001e4da401980cc803b1e9c153801d03e600340059447104617b420684f5070d01767bb8f2d0c3e0a0a019c22500ba00b200bc003205e414c30f863f002e1b0c208401782fe187c6cc80512ab65134153800b082609b40e28479037d000e001902f0042005c13692450ca25354062401780d213fc036905a800705bc0318003004200cc3d38051002e01a4280916502fa109c8e14033800605bc028853b0066005c13a4033a396063200ec1950e95000e0b88651003a000c8c88032800705c40b7801d27560144153800304c24aba00ec16f00a2007400b807304da4914130800680e7014400e801700d213fc9dc806d92ae5882034d449084a17b410d401d805a08c4112875e802f068c1378479003a026c2979449084a005c9f1406382de003c9b4405da36648440c1902e80b7003c0d9405980b2079c11c915080b3457c0ba9156807f079c9b14037806e410c0b7938e8047008c32e803e809f0a44026c295049208249b14023801e008402682250366004c0e982d91066104c011837e807f003c010804d044a06cc00981e9021200fc0da81af01b60cec0278359042a1644a3881310dfe048c08b404f801e340c01880e50262030c9b3404d801e004c01085750702148c6884045801e049498d403f801e039c0348013009a066c08a83312822077c01f815500890136007801306fa0134043804f06fe103a027cd0300422c540da800f072600c4072806c809b01cc14740458d2a076408e4023801e0df401181190c520cba011c019007a1974007801324f200c468880a1153e0e7409a822f1a0604c458a810501ca455a00cc65d001e004c01081090c52008c10283811a2215d400781090c52004c02185ed0be2008400c82df1902076409193a7006e4f3a021d2450c42042201ad013207a0a147f64023843205fc93c4021801e044a00ec21904de13bc04d4019844a1bea007c0cb042e00c419f8cfb08b600645ca85cb0392007434b84ad001e34240d384a31032206ca0f80350a9e0084118828f044623aa010c0311a06169c26187e6801f085c00e80352812085c19f81a30032003c00e80230042032ca0580430162027c0324043842e0cfc00e940b287e016201ac217067e0064007801d004653ac02e40238046075a010c35704da008410b82ad281a0172010c5ed0c3a00d402e400f8196008400783350e95003e10b80cb003a00840078925051e514c19f801900460cc412880b705d5003e0118225009e038c9e2800e8043007401180cb05a60084016800f924a003a010c0cb28a6008419f82171a1200640118237016e0aec19880d702c2472c1464021842e0cfc67d8d09034e008c16991f123ae096c32e921c803b0cfc06582170046048400e80350042514c007828f003233ec02191cb066202dc02283351a12069c02d4045842e048400e80350042003c147833f0032008c065804323960cc405b94530266120417a81608087085c19f8cfb0032048400e80350042003c14780cb00860a9c16d81c6808701ec6848223034e46e49c881cf073e55fa010c04d003a00d4090833f042e00645ca8cfb018200841478063016e08f406f90bd008642fa010c0cb042e00c419f8cfb08b600645ca85cb0392013400e8035008a04842568021044a340c68485a709864e0413c404d803a00d40228121067e032c10b8031010204b4026823d172a33ec03181c903ba116c58a80b7045e16ac0168021044a340c05c8d090daa08ea026c081025a007401a80450a9e0cfc0658217172a33ec2e58063162a013405c8231066a0a3c6848d11016e20c406a404d81be007401a804502420cfc01180cb042e013405b802d036a01b6098821c80c70cfc0118217062d016e8f8921d04b6475a026d2132412128485d400f8046032c0268021044a103420785f10bde003c2688062808b048419f82170032) (ReplayFast.packedGroup 6 0x6bc215803d001601ac29d8025001a145401f81631be210ac020803d03d204bc013400d801a00ec0fb4029835e10ac01e800d02c6010c6f88045005207da022c1af0086058c6f88515085600f42138041007e009431c81e9004f009c4488bcb005d009e0138003067a006e00d804b0472079c9424027831e095c51e81d5004d010e1af81af0856109c0f4812d0a2a00fc020828f031e000c6d288910262012a01fc059011d00e62138108806b05640d2827102de46ba019c28102de0c7a001c00305810076007801d05f500960078025008900c600780e901ce01bc4f64027a10208e483c4025835205d411c93168037096c0254017801e1afc34c86bc802301bc0394003806a05d411c933c8003089411880030022000400b83e3003606d438a824f03ca003c106933707c6009431e92e104964c42012c65b299200c200dc011001e089400b80790462083400080330e22006a00bc001002208c400b8085004a4914a4285ed2a1a0fd2012c22500b600441f180010006089437f81e5007e4dfa00bc00f044a059411880110002003c074804d0bda31847084001804e004400b8003046208940078039009a010c0da81af010e03cc0d4803500a216242c7852302fe51c436086bf004a1a4c000821f013a190c1a64051844a08c40268043035e021c0da800f00a216442cb94710d821afc000809d09520d32000c00f05ca3d841e988c100a6095c0004051801e077a021c2250085013600781d30825010e00781648073009c00b8225059217bc2f68027002e0044001800f0462089420e803905b2189435d86ad04ee0f9a01cc00f035200d4393800f2bea095c9454035a662079c995402780220f8c0018231001e083401381b5035e0c4c30e80319d4618840188765251e4cd412b930e8063148c48c4027801e089403c8231041a0044001801d0066009c18980430061009e0078231041a000c1128079003a004401980eb01d202340ad8151004e011c018c26304ae3faa00bc65d00220f8c0088231001e005c92282d903a61eac01a80eb01d2026405980a9068600c40dd94c52696044201ac231001e074c3d582d9248a08940da85250c720c541178cfb162a340c6848105034e1c8200bc3450022000c112800f002e06d40d780f303d200d406d833102624d6c10e8b11034e2c3201ac131236202948754017844a003c0849191072d00460088231001e005c16c81b9044a00e200dc6ff009900460dc8231001e005c16c8225059201e4008803506d6014430d856f003501461ce8064806b0044118800f002e0b640d881b9044a01e41738289006a0814032403586e2186c2b7865b0c821d940a0838e802308c4007801705b206e407481b1036e08941b782f906da0d54015801100f20b9c14480350c3615bc0284035801e03a4008803b01d6023414b827e805708c400782d901d2089432e810900ea50cc3248034802f003c0dc80eb01d208c405a80af00560dbc1b68221002e1224a7287cb08260d242f68c6100c207640784061801e052a00bc02b001e06e41b78225122e0db411880610366013400b86830d2a1c141444061801e197401ac12300c100ae00781b901d608940159421006a00e632e8164806b00ac34180648057003c0dc80eb015e06dc31c80990462089400b94e500560b24018c225046203fc681402b801e06e407580af0462104c015859106b100ae2f7800f037203a407581b1279a025c14e80750286006200dc1e50099000e00783f90072022c0018039001e006c36080308037000c11282310072016c124817507f2003c00d80eb005606dc7d78069006a0dbc17c806280d30fe4023935512263b9c026828906d613840c34035805606dc0ba8039044a08c402d8003003609241fc803517c2002415d8063077e4fba015c00302ea00e4112805b07f2006c00e8249203a00ac12b8fec8057000c0ba8039044a08c402d801b07c6092480e8ced001e03ac074808d1b12011c01581bb1f7e01a4413831d06664002034c17500720894118805b0006006c00780e901d602341f18ced008e00ac0218312805733ac05e8071029e009c5c581510d02209a00dc1b9035e006c72591a1234a095c125918f115a467200dc1b907c606d4118822502f201a42f885ed0c3a3a8c01588270036445c911825523fd006e0dc83e30cba021c0d78085046208945be8179069a0b844e8801b055e0f4c3b2820702ce230487a402b86361c54621802a80d3197400787ef0cb500ae0158321063a4b9a015c32725a1000e11282310072016c11c817508ca119c0728003243e4e6c85181af01b646f432e833b21e607bc0154039801e08940d9800f00da03ac0348463049205d41fc817900ee0a2403d8faf00720cdc27087f70efa01f40d88fbf01de042c17482f108fa3fb203ecfaf001e03a4075846302f206ec80e8071032e03b414e407b801e01b41fc8077051209240ba81b70e3a407203bc06d049205d41fc800f021201a41128901009a01dc0db8711203901de118822500ee01ecad182e680f719740f2868306d613a203bc00f01d606ec1f1834303c901b60dc806d07c6008a036c069036a089402d8087035e06e411c81750d0619fc34383e30f9201dc118822506260efc2b782ef0eca07949d34069846201a4135806d03720f8c1164073801e55bcaa586be80db)) (q (ReplayFast.packedGroup 5 0x1d4119401d80360a9c1ac401b80420026001801a800b000c04440018002053400b92c70011000600080d31205000e0018023000300ec0108003001e00041f1836f06da0014015865d01d256348829329090d00662ba80208023003c1c04007904a3fca001c00f022608c4112800f000200640dc81af036a021c1f180030a46001c0af802f12322df41738313007a0042003c00f068e028c1ce803905ba1f24003802f001e0f8c00886410489004637f81e5268d000e1128019002208c4007801d05b206e41f18001005200940018b7d007a4d143829346807b1c7438893bc8007000c38e811c805308c4007801d05b200640dc8087036a0004112869502be00f400380290d2a2df42a193470e3a4ef201ec3e300b61a540078765023900960d781b90002003c118822516b60efc20e9507020e079403382670699007600c81b907c6021c04281b5035e00040078231044a0d641bf859107320a74a3893cd0dfe1a543b281e52779006600782250366003c075801d015e08c41128025041a104c13b803f0031009600e800f044a042401f8b7d009d0076007822504620b641648079003a0a240218901009d0076369801d027600f200ec231001e0b6411282c900f20074000871d0e0a054c02781b726aa0094003825905e240a42708c6f1902093a01ec225001e08c416c82c900f200f41b58705049e013a021c2250462003c16c82c901d203ac04681b30002010c1a3871102a606dc5f880bb008e011401c811b0b05011611882e6808708c41df403f801e08940d98001046200fc3828289271a412c1068229031500fe118822503c200fc5ad8425077e04243e580ea807f08c40f0817f0732077a01ec10902a61c741df8288807309741ce403783360e0200fc01f02f600fa019c28100660ca2013c323031206141948146803f07fc013801f235900a602b95b0804f08e40ba91ba804b454c7d8819d22b5007e0ae81fe80130054007803b01ce002431087af0cba196c2fb81428013003c00a80e901ce00f400482bb075a0f8c002800f0226004c1f083dd077e3aa41e693e506e9005600a8941002a5184007865d028617bc32d4015a8c2005400f808d17f2036c06c80250c76009c32e800f0d79009e00482bb075a0a7c1f183e100160dbc1c683bf1d520152012c00f075a3b8c01083e307c20f341ba80010b05005601d801f001e07dc075801500420f741f1401b801615d200cc037276e416410493a0801b0034954800b01d60124209801b284201240a58018803714eca7f85ed0099003601c81af085614540208029005a00340968427004a00fc0f4818f0006369400d8890801b) (q (ReplayFast.packedGroup 3 0x3c006800b002200140018035021200cc009828f0306009c0bd800906d204c47da901729ea04dc0ec90cf060e1dec0034009801e0044010800d006a000c14780270012042407580e9011a06ac1bb81690049004e007810f00230074007800b05b1001600182a7003100060088065003600140108003001e004c2ba82a7018e017c000401b801e004c0018005004215d401b81631cb2017c3b9802d001a1afc00f93c5006100160108003001e0a3c00d800b02c61974153800d00ba3964011803b06d20d641808773003e0014210950928f900462918003002200660058018803f007c0f4400580de010400240258632) (ReplayFast.packedGroup 1 0x8007000a19740638003001218ec32d85ef00ca034c3564009801e03a40758007000a197406383590d7a005c150806529560052003c01b0042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35729 : (runProg 6 (evenMask 217) (s35729,get4 s35729 0) p35729).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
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
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h60 h63 h64 h72 h80 h88 h100 h103 h124 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have u62 := (R u64 (R u63 (R u60 Z3265 60) 63) 64)
  have u56 := (R u64 (R u63 (R u60 Z3269 60) 63) 64)
  have u48 := (R u64 (R u63 (R u60 Z3270 60) 63) 64)
  have u32 := (R u64 (R u63 (R u60 Z3271 60) 63) 64)
  have good : Claims4 f s35729 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,Z6809,(R u1 Z4 1)⟩,⟨Z778,(R (R Z4642 u62 62) u103 103),(R Z7437 u80 80),Z778⟩,⟨Z1734,(R (R Z5484 u56 56) u103 103),Z1734,Z1734⟩,⟨(R u113 Z2516 113),Z6152,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u20 Z161 20),Z3884,Z6953,(R u20 Z161 20)⟩,⟨Z1102,(R Z4989 u62 62),Z7519,Z1102⟩,⟨Z1962,(R (R Z5612 u48 48) u100 100),Z1962,Z1962⟩,⟨Z2773,(R Z6332 u80 80),Z2773,Z2773⟩⟩,⟨⟨Z472,(R Z4222 u103 103),Z7168,Z472⟩,⟨Z1342,(R Z5128 u100 100),(R Z7638 u88 88),Z1342⟩,⟨Z2177,(R (R Z5733 u32 32) u48 48),Z2177,Z2177⟩,⟨(R Z3049 u124 124),Z6500,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z569,(R Z4462 u62 62),(R Z7302 u80 80),Z569⟩,⟨(R (R u29 Z1483 29) u61 61),Z5252,Z7761,(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2302 45),Z5986,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3424,Z6666,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3689,Z6832,(R u65 Z30 65)⟩,⟨(R Z930 u84 84),(R Z4687 u62 62),(R Z7457 u80 80),(R Z930 u84 84)⟩,⟨Z1791,(R Z5527 u48 48),Z1791,Z1791⟩,⟨(R u113 Z2552 113),Z6198,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z270 u8 8),Z4095,Z7003,(R Z270 u8 8)⟩,⟨Z1141,(R Z5014 u100 100),Z7539,Z1141⟩,⟨Z1996,(R (R Z5653 u32 32) u100 100),Z1996,Z1996⟩,⟨Z2817,Z6380,Z2817,Z2817⟩⟩,⟨⟨Z499,(R Z4331 u100 100),(R Z7198 u80 80),Z499⟩,⟨Z1370,(R (R Z5153 u56 56) u100 100),(R Z7669 u88 88),Z1370⟩,⟨Z2209,(R (R (R Z5766 u62 62) u100 100) u103 103),Z2209,Z2209⟩,⟨(R u60 Z3067 60),Z6541,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z588,(R Z4499 u56 56),(R Z7334 u88 88),Z588⟩,⟨(R u93 Z1499 93),(R (R Z5272 u48 48) u100 100),Z7785,(R u93 Z1499 93)⟩,⟨(R u109 Z2326 109),Z6022,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3467,Z6744,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3729,Z6853,(R u65 Z64 65)⟩,⟨Z988,Z4915,(R Z7477 u80 80),Z988⟩,⟨Z1828,(R Z5555 u56 56),Z1828,Z1828⟩,⟨(R u113 Z2605 113),(R Z6248 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z320,(R Z4147 u32 32),(R Z7078 u80 80),Z320⟩,⟨Z1174,(R Z5042 u48 48),(R Z7567 u88 88),Z1174⟩,⟨Z2083,(R Z5676 u56 56),Z2083,Z2083⟩,⟨(R (R Z2892 u88 88) u128 128),Z6426,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z524,(R Z4364 u62 62),(R Z7235 u88 88),Z524⟩,⟨Z1396,(R (R Z5183 u48 48) u56 56),Z7705,Z1396⟩,⟨Z2235,(R Z5800 u62 62),Z2235,Z2235⟩,⟨(R u64 (R u63 Z3216 63) 64),Z6578,(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4536 u32 32) u48 48),Z7371,(R Z616 u80 80)⟩,⟨(R u29 Z1564 29),(R Z5301 u62 62),Z7820,(R u29 Z1564 29)⟩,⟨Z2382,Z6066,Z2382,Z2382⟩,⟨Z3536,Z6771,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3821,Z6906,(R u1 Z101 1)⟩,⟨(R u20 Z1005 20),(R Z4961 u48 48),(R Z7501 u88 88),(R u20 Z1005 20)⟩,⟨(R Z1920 u103 103),(R Z5590 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2682 49),(R Z6294 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z392 72),(R Z4182 u62 62),(R Z7114 u88 88),(R u72 Z392 72)⟩,⟨(R u93 Z1287 93),(R Z5091 u32 32),Z7595,(R u93 Z1287 93)⟩,⟨Z2156,(R (R Z5711 u32 32) u100 100),Z2156,Z2156⟩,⟨(R Z2993 u124 124),(R Z6464 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z550,(R Z4404 u48 48),Z7262,Z550⟩,⟨(R u20 Z1427 20),Z5228,Z7738,(R u20 Z1427 20)⟩,⟨(R u60 Z2258 60),(R (R Z5853 u48 48) u56 56),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3359,Z6618,Z3359,Z3359⟩⟩,⟨⟨Z714,(R (R Z4584 u62 62) u100 100),(R Z7407 u80 80),Z714⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z5455 u32 32),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6118,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3578,(R Z6789 u80 80),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3656,Z6813,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4654 u48 48),(R Z7444 u80 80),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1755,(R Z5495 u56 56),Z1755,Z1755⟩,⟨(R u113 Z2521 113),Z6162,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z4051,(R Z6971 u88 88),(R (R Z191 u84 84) u100 100)⟩,⟨Z1114,(R Z4997 u48 48),Z7524,Z1114⟩,⟨Z1969,(R Z5620 u48 48),Z1969,Z1969⟩,⟨Z2778,(R Z6342 u80 80),Z2778,Z2778⟩⟩,⟨⟨Z482,(R Z4236 u48 48),Z7181,Z482⟩,⟨Z1348,(R (R Z5138 u32 32) u100 100),(R Z7645 u88 88),Z1348⟩,⟨Z2182,(R (R Z5739 u32 32) u56 56),Z2182,Z2182⟩,⟨(R u60 Z3055 60),Z6510,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z573,(R Z4475 u100 100),(R Z7308 u88 88),Z573⟩,⟨(R u93 Z1487 93),(R (R Z5258 u32 32) u100 100),Z7771,(R u93 Z1487 93)⟩,⟨(R u109 Z2314 109),Z5994,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3434,Z6678,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z35,Z3707,Z6840,Z35⟩,⟨Z934,(R (R Z4696 u48 48) u56 56),(R Z7462 u80 80),Z934⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5535 u32 32),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2556 113),Z6206,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z277 72),(R Z4106 u56 56),Z7017,(R u72 Z277 72)⟩,⟨(R Z1145 u88 88),(R (R Z5019 u62 62) u100 100),Z7543,(R Z1145 u88 88)⟩,⟨Z2002,(R (R Z5658 u32 32) u48 48),Z2002,Z2002⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z6402 u88 88),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z503,Z4336,(R Z7203 u88 88),Z503⟩,⟨Z1381,(R Z5160 u48 48),(R Z7680 u88 88),Z1381⟩,⟨Z2213,(R (R Z5772 u62 62) u100 100),Z2213,Z2213⟩,⟨(R u64 (R u60 Z3071 60) 64),Z6548,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨Z593,(R Z4519 u32 32),Z7349,Z593⟩,⟨(R u29 Z1508 29),(R Z5281 u56 56),Z7797,(R u29 Z1508 29)⟩,⟨(R u45 Z2336 45),Z6034,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3496,Z6751,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3738,Z6858,(R u65 Z68 65)⟩,⟨(R u20 Z993 20),Z4922,(R Z7484 u80 80),(R u20 Z993 20)⟩,⟨Z1832,(R (R Z5562 u56 56) u103 103),Z1832,Z1832⟩,⟨(R u113 Z2615 113),Z6256,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z325 u8 8),Z4156,Z7084,(R Z325 u8 8)⟩,⟨(R Z1195 u88 88),(R (R Z5049 u48 48) u62 62),(R Z7572 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2116 109),(R Z5688 u48 48),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2927 113),Z6434,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z534,(R Z4379 u32 32),Z7241,Z534⟩,⟨Z1408,(R Z5211 u32 32),Z7712,Z1408⟩,⟨Z2239,(R (R Z5812 u56 56) u62 62),Z2239,Z2239⟩,⟨Z3319,Z6586,Z3319,Z3319⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4546 u32 32) u62 62),Z7386,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5418,Z7830,(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6074,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3543,Z6775,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,(R Z6939 u80 80),(R u65 Z115 65)⟩,⟨(R u20 Z1009 20),(R Z4969 u100 100),(R Z7505 u88 88),(R u20 Z1009 20)⟩,⟨Z1940,(R (R Z5598 u32 32) u100 100),Z1940,Z1940⟩,⟨(R u113 Z2719 113),(R (R Z6304 u80 80) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4196,Z7130,(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1307,Z5096,Z7606,Z1307⟩,⟨Z2160,(R (R Z5717 u32 32) u103 103),Z2160,Z2160⟩,⟨(R Z2998 u124 124),(R Z6472 u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z557,Z4422,Z7272,Z557⟩,⟨Z1440,(R Z5233 u62 62),Z7743,Z1440⟩,⟨Z2272,Z5954,Z2272,Z2272⟩,⟨Z3376,Z6632,Z3376,Z3376⟩⟩,⟨⟨(R Z721 u80 80),Z4595,(R Z7417 u80 80),(R Z721 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5462 u32 32) u62 62),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2498 49),Z6126,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3593,Z6795,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,(R Z6819 u88 88),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4666 u62 62),(R Z7448 u80 80),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1761 u100 100),(R (R Z5504 u56 56) u62 62),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2525 49),Z6178,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4078 u32 32),(R Z6979 u88 88),(R u65 Z227 65)⟩,⟨Z1119,(R Z5003 u32 32),Z7529,Z1119⟩,⟨Z1974,(R Z5633 u48 48),Z1974,Z1974⟩,⟨Z2784,(R Z6354 u88 88),Z2784,Z2784⟩⟩,⟨⟨Z488,(R Z4247 u62 62),(R (R Z7190 u80 80) u88 88),Z488⟩,⟨Z1355,(R Z5142 u32 32),(R Z7650 u88 88),Z1355⟩,⟨Z2186,(R (R (R Z5748 u32 32) u56 56) u62 62),Z2186,Z2186⟩,⟨(R u64 (R u60 Z3059 60) 64),Z6518,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨Z578,Z4486,Z7312,Z578⟩,⟨(R u93 Z1491 93),(R Z5262 u32 32),Z7776,(R u93 Z1491 93)⟩,⟨(R u109 Z2318 109),Z6004,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3455,Z6692,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3713,Z6844,(R u1 Z40 1)⟩,⟨Z979,(R (R Z4714 u56 56) u62 62),(R Z7468 u80 80),Z979⟩,⟨Z1820,(R Z5542 u100 100),Z1820,Z1820⟩,⟨(R u49 Z2578 49),Z6218,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u72 Z287 72),(R Z4116 u62 62),Z7039,(R u72 Z287 72)⟩,⟨Z1154,(R Z5027 u62 62),Z7548,Z1154⟩,⟨(R (R Z2053 u8 8) u56 56),(R (R Z5664 u100 100) u103 103),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z2869,Z6410,Z2869,Z2869⟩⟩,⟨⟨Z508,Z4346,Z7209,Z508⟩,⟨Z1385,(R (R Z5168 u56 56) u103 103),Z7691,Z1385⟩,⟨Z2218,(R (R (R Z5779 u48 48) u56 56) u100 100),Z2218,Z2218⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6556,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z601,(R (R Z4524 u32 32) u103 103),Z7356,Z601⟩,⟨(R u93 Z1530 93),(R (R Z5287 u48 48) u103 103),Z7803,(R u93 Z1530 93)⟩,⟨(R u109 Z2358 109),Z6046,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3503,Z6756,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z87,Z3763,Z6864,Z87⟩,⟨(R u20 Z997 20),(R Z4927 u100 100),Z7491,(R u20 Z997 20)⟩,⟨Z1836,(R Z5572 u48 48),Z1836,Z1836⟩,⟨Z2628,Z6266,Z2628,Z2628⟩⟩,⟨⟨(R u72 Z332 72),Z4164,Z7088,(R u72 Z332 72)⟩,⟨(R Z1199 u88 88),(R Z5062 u32 32),Z7579,(R Z1199 u88 88)⟩,⟨Z2133,(R Z5694 u56 56),Z2133,Z2133⟩,⟨Z2942,Z6444,Z2942,Z2942⟩⟩,⟨⟨Z541,Z4388,Z7248,Z541⟩,⟨Z1412,Z5216,Z7721,Z1412⟩,⟨Z2244,(R (R (R Z5828 u48 48) u56 56) u103 103),Z2244,Z2244⟩,⟨Z3328,Z6596,Z3328,Z3328⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4556 u100 100),(R (R Z7399 u80 80) u88 88),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1582 93),(R Z5433 u100 100),Z7844,(R u93 Z1582 93)⟩,⟨(R u109 Z2412 109),Z6086,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3564,(R (R Z6781 u80 80) u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3861,(R Z6944 u80 80),(R u65 Z125 65)⟩,⟨(R u93 Z1076 93),(R Z4977 u62 62),(R Z7509 u88 88),(R u93 Z1076 93)⟩,⟨Z1947,(R Z5602 u32 32),Z1947,Z1947⟩,⟨(R Z2757 u56 56),(R Z6312 u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4206,Z7139,(R u65 Z434 65)⟩,⟨Z1327,(R Z5105 u100 100),Z7614,Z1327⟩,⟨Z2165,(R (R Z5721 u32 32) u56 56),Z2165,Z2165⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z6480 u88 88),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z561,(R Z4438 u103 103),Z7288,Z561⟩,⟨(R (R Z1461 u84 84) u124 124),Z5240,Z7748,(R (R Z1461 u84 84) u124 124)⟩,⟨(R Z2290 u100 100),Z5966,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3385,Z6645,Z3385,Z3385⟩⟩,⟨⟨Z747,(R Z4604 u48 48),(R (R Z7425 u80 80) u88 88),Z747⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5468 u48 48) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2508 113),Z6134,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3632,Z6799,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3682,(R Z6826 u88 88),(R u65 Z26 65)⟩,⟨Z908,(R Z4676 u48 48),(R Z7453 u80 80),Z908⟩,⟨Z1770,(R Z5521 u32 32),Z1770,Z1770⟩,⟨(R u49 Z2532 49),Z6190,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z247,(R Z4084 u100 100),Z6994,Z247⟩,⟨Z1128,(R (R Z5007 u32 32) u48 48),Z7534,Z1128⟩,⟨Z1983,(R Z5641 u62 62),Z1983,Z1983⟩,⟨(R u63 Z2801 63),Z6366,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z495,Z4322,(R Z7194 u80 80),Z495⟩,⟨Z1359,(R (R Z5149 u100 100) u103 103),(R Z7656 u88 88),Z1359⟩,⟨Z2197,(R (R Z5759 u62 62) u100 100),Z2197,Z2197⟩,⟨(R u64 (R u60 Z3063 60) 64),Z6534,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨Z582,(R Z4494 u48 48),Z7317,Z582⟩,⟨(R u93 Z1495 93),(R Z5268 u100 100),Z7780,(R u93 Z1495 93)⟩,⟨(R u109 Z2322 109),Z6012,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3462,Z6725,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,Z6849,(R u1 Z44 1)⟩,⟨(R Z983 u84 84),Z4906,(R Z7472 u80 80),(R Z983 u84 84)⟩,⟨Z1824,(R (R Z5546 u48 48) u100 100),Z1824,Z1824⟩,⟨(R u49 Z2591 49),Z6238,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z293,Z4139,(R (R Z7070 u80 80) u88 88),Z293⟩,⟨Z1167,Z5036,Z7554,Z1167⟩,⟨Z2070,(R (R Z5668 u56 56) u100 100),Z2070,Z2070⟩,⟨(R (R Z2888 u88 88) u128 128),Z6418,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z512,(R Z4352 u48 48),Z7220,Z512⟩,⟨Z1392,(R Z5176 u62 62),Z7697,Z1392⟩,⟨Z2223,(R (R Z5792 u56 56) u103 103),Z2223,Z2223⟩,⟨(R Z3206 u128 128),Z6570,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z611,(R Z4532 u32 32),Z7363,Z611⟩,⟨(R u93 Z1534 93),(R Z5293 u48 48),Z7809,(R u93 Z1534 93)⟩,⟨(R u109 Z2362 109),(R Z6056 u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3528,(R Z6764 u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3813,Z6872,(R u1 Z91 1)⟩,⟨(R u20 Z1001 20),(R Z4933 u56 56),Z7495,(R u20 Z1001 20)⟩,⟨Z1871,(R (R Z5579 u48 48) u62 62),Z1871,Z1871⟩,⟨(R (R Z2677 u84 84) u100 100),Z6278,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4172 u48 48),Z7092,(R Z352 u103 103)⟩,⟨Z1254,(R Z5069 u56 56),Z7590,Z1254⟩,⟨Z2150,(R (R Z5703 u56 56) u62 62),Z2150,Z2150⟩,⟨Z2979,(R Z6456 u88 88),Z2979,Z2979⟩⟩,⟨⟨Z545,Z4398,Z7254,Z545⟩,⟨(R u60 Z1417 60),Z5223,Z7734,(R u60 Z1417 60)⟩,⟨Z2251,(R Z5839 u56 56),Z2251,Z2251⟩,⟨Z3339,Z6610,Z3339,Z3339⟩⟩,⟨⟨Z693,(R (R Z4571 u48 48) u100 100),(R Z7403 u80 80),Z693⟩,⟨(R Z1604 u127 127),(R Z5439 u56 56),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2472,Z6108,Z2472,Z2472⟩,⟨Z3572,(R Z6785 u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3880,Z6949,(R u65 Z129 65)⟩,⟨Z1091,(R Z4983 u103 103),Z7514,Z1091⟩,⟨Z1951,(R Z5608 u100 100),Z1951,Z1951⟩,⟨Z2768,(R Z6322 u80 80),Z2768,Z2768⟩⟩,⟨⟨Z455,(R Z4215 u100 100),Z7154,Z455⟩,⟨Z1332,(R Z5122 u48 48),(R Z7633 u88 88),Z1332⟩,⟨Z2173,(R (R (R Z5727 u32 32) u48 48) u103 103),Z2173,Z2173⟩,⟨Z3045,(R Z6488 u88 88),Z3045,Z3045⟩⟩,⟨⟨Z565,(R Z4451 u48 48),(R Z7297 u80 80),Z565⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5248 u100 100),Z7754,(R (R Z1465 u84 84) u124 124)⟩,⟨(R (R Z2294 u100 100) u124 124),Z5978,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3412,Z6658,Z3412,Z3412⟩⟩,⟨⟨(R Z772 u80 80),(R Z4623 u103 103),(R (R Z7430 u80 80) u88 88),(R Z772 u80 80)⟩,⟨Z1712,Z5474,Z1712,Z1712⟩,⟨(R u113 Z2512 113),Z6142,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3639,Z6804,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,Z6810,(R u1 Z5 1)⟩,⟨(R (R Z798 u8 8) u32 32),(R (R Z4643 u62 62) u103 103),(R Z7438 u80 80),(R (R Z798 u8 8) u32 32)⟩,⟨Z1735,(R (R Z5486 u62 62) u103 103),Z1735,Z1735⟩,⟨(R u113 Z2517 113),Z6154,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z163 u8 8),Z3885,Z6955,(R Z163 u8 8)⟩,⟨Z1107,(R Z4991 u32 32),Z7520,Z1107⟩,⟨Z1963,(R (R Z5613 u56 56) u100 100),Z1963,Z1963⟩,⟨Z2774,(R Z6334 u80 80),Z2774,Z2774⟩⟩,⟨⟨Z475,Z4227,(R Z7173 u80 80),Z475⟩,⟨Z1343,Z5132,(R Z7641 u88 88),Z1343⟩,⟨Z2178,(R (R Z5734 u32 32) u56 56),Z2178,Z2178⟩,⟨(R (R Z3050 u124 124) u127 127),Z6502,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z570,(R Z4464 u62 62),(R Z7303 u80 80),Z570⟩,⟨(R u93 Z1484 93),(R Z5253 u48 48),Z7764,(R u93 Z1484 93)⟩,⟨(R u45 Z2306 45),Z5988,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3427,Z6668,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3690,Z6833,(R u65 Z31 65)⟩,⟨(R Z931 u84 84),(R Z4688 u62 62),(R Z7458 u80 80),(R Z931 u84 84)⟩,⟨Z1811,(R Z5528 u56 56),Z1811,Z1811⟩,⟨(R u113 Z2553 113),Z6200,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z273 u8 8),Z4099,Z7004,(R Z273 u8 8)⟩,⟨(R Z1142 u88 88),(R Z5015 u100 100),Z7540,(R Z1142 u88 88)⟩,⟨Z1998,(R Z5654 u32 32),Z1998,Z1998⟩,⟨Z2820,Z6382,Z2820,Z2820⟩⟩,⟨⟨Z500,(R Z4332 u100 100),(R Z7199 u80 80),Z500⟩,⟨Z1374,(R (R Z5155 u62 62) u100 100),(R Z7673 u88 88),Z1374⟩,⟨Z2210,(R Z5768 u100 100),Z2210,Z2210⟩,⟨(R u60 Z3068 60),Z6542,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z589,(R Z4506 u62 62),(R Z7341 u88 88),Z589⟩,⟨Z1500,(R (R Z5273 u56 56) u100 100),Z7789,Z1500⟩,⟨(R u109 Z2328 109),Z6024,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3469,Z6748,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3733,Z6854,(R u65 Z65 65)⟩,⟨(R u20 Z990 20),(R Z4916 u48 48),(R Z7479 u80 80),(R u20 Z990 20)⟩,⟨Z1829,(R Z5559 u103 103),Z1829,Z1829⟩,⟨(R u113 Z2612 113),Z6250,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4148 u32 32),(R Z7080 u80 80),(R Z321 u8 8)⟩,⟨Z1186,(R Z5043 u56 56),(R Z7568 u88 88),Z1186⟩,⟨(R u45 Z2084 45),(R Z5681 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2893,Z6428,Z2893,Z2893⟩⟩,⟨⟨Z529,Z4370,Z7238,Z529⟩,⟨Z1401,(R (R Z5185 u48 48) u62 62),Z7706,Z1401⟩,⟨Z2236,(R Z5803 u56 56),Z2236,Z2236⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6580,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4538 u32 32) u56 56),Z7372,(R Z617 u80 80)⟩,⟨(R u29 Z1565 29),(R (R Z5303 u48 48) u56 56),Z7821,(R u29 Z1565 29)⟩,⟨(R u45 Z2393 45),Z6068,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3538,Z6772,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3823,(R Z6932 u80 80),(R u1 Z102 1)⟩,⟨(R u20 Z1006 20),(R Z4962 u56 56),(R Z7502 u88 88),(R u20 Z1006 20)⟩,⟨Z1924,(R Z5593 u48 48),Z1924,Z1924⟩,⟨(R u113 Z2708 113),(R Z6298 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R Z4183 u62 62),Z7122,(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u93 Z1292 93),Z5093,Z7598,(R u93 Z1292 93)⟩,⟨Z2157,(R (R (R Z5712 u32 32) u48 48) u100 100),Z2157,Z2157⟩,⟨(R Z2994 u124 124),(R Z6466 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z551,(R Z4406 u56 56),Z7266,Z551⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5229,Z7739,(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u60 Z2262 60),(R (R Z5855 u48 48) u62 62),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3372,Z6620,Z3372,Z3372⟩⟩,⟨⟨(R Z718 u80 80),(R Z4590 u103 103),(R Z7408 u80 80),(R Z718 u80 80)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z5458 u32 32),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R (R Z2486 u80 80) u128 128),Z6120,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3579,(R Z6791 u80 80),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3671,Z6815,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4655 u48 48),(R Z7445 u80 80),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1756,(R Z5497 u62 62),Z1756,Z1756⟩,⟨Z2522,Z6164,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z195 1),Z4062,(R Z6975 u88 88),(R u1 Z195 1)⟩,⟨Z1116,(R Z4998 u56 56),Z7525,Z1116⟩,⟨Z1971,(R Z5621 u56 56),Z1971,Z1971⟩,⟨Z2780,(R Z6344 u80 80),Z2780,Z2780⟩⟩,⟨⟨Z483,(R Z4238 u56 56),Z7183,Z483⟩,⟨Z1349,(R Z5139 u32 32),(R Z7646 u88 88),Z1349⟩,⟨Z2183,(R (R Z5741 u32 32) u62 62),Z2183,Z2183⟩,⟨(R u60 Z3056 60),Z6512,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z574,(R Z4476 u100 100),Z7309,Z574⟩,⟨(R u93 Z1488 93),(R Z5259 u32 32),Z7772,(R u93 Z1488 93)⟩,⟨(R u109 Z2315 109),Z5996,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3451,Z6680,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3708,Z6841,(R u1 Z36 1)⟩,⟨Z936,(R (R Z4702 u48 48) u62 62),(R Z7463 u80 80),Z936⟩,⟨(R Z1815 u100 100),(R (R Z5537 u32 32) u48 48),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2557 113),Z6210,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z284 72),(R Z4107 u56 56),Z7025,(R u72 Z284 72)⟩,⟨Z1146,Z5023,Z7544,Z1146⟩,⟨Z2003,(R (R Z5659 u32 32) u56 56),Z2003,Z2003⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z6404 u88 88),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z504,(R Z4338 u103 103),Z7204,Z504⟩,⟨Z1382,(R Z5161 u56 56),Z7688,Z1382⟩,⟨Z2214,(R (R Z5774 u48 48) u100 100),Z2214,Z2214⟩,⟨(R u60 Z3072 60),Z6550,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z594,(R Z4520 u32 32),Z7351,Z594⟩,⟨(R u93 Z1527 93),(R Z5283 u62 62),Z7798,(R u93 Z1527 93)⟩,⟨(R u45 Z2338 45),Z6036,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3498,Z6753,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3739,Z6860,(R u65 Z69 65)⟩,⟨(R u20 Z994 20),Z4923,(R Z7486 u80 80),(R u20 Z994 20)⟩,⟨Z1833,(R Z5567 u48 48),Z1833,Z1833⟩,⟨(R u113 Z2616 113),Z6258,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4158 u103 103),Z7085,(R u72 Z328 72)⟩,⟨(R Z1196 u88 88),(R (R Z5052 u56 56) u62 62),(R Z7575 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2121 109),(R Z5689 u56 56),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2928 113),Z6436,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z536,(R Z4384 u100 100),Z7242,Z536⟩,⟨Z1409,(R Z5212 u100 100),Z7715,Z1409⟩,⟨Z2240,(R (R Z5819 u56 56) u103 103),Z2240,Z2240⟩,⟨Z3320,Z6588,Z3320,Z3320⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4547 u32 32) u62 62),Z7390,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5422,Z7835,(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u45 Z2397 45),Z6078,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3550,Z6777,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,(R Z6940 u80 80),(R u65 Z116 65)⟩,⟨Z1042,(R Z4971 u103 103),(R Z7506 u88 88),Z1042⟩,⟨Z1943,(R Z5599 u32 32),Z1943,Z1943⟩,⟨(R u113 Z2726 113),(R Z6306 u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4198,Z7131,(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1321,(R Z5097 u48 48),Z7607,Z1321⟩,⟨Z2161,(R Z5718 u32 32),Z2161,Z2161⟩,⟨Z2999,(R Z6474 u88 88),Z2999,Z2999⟩⟩,⟨⟨Z558,(R Z4427 u32 32),Z7280,Z558⟩,⟨Z1442,(R Z5236 u32 32),Z7744,Z1442⟩,⟨Z2275,Z5956,Z2275,Z2275⟩,⟨Z3378,Z6634,Z3378,Z3378⟩⟩,⟨⟨Z722,Z4599,(R Z7419 u80 80),Z722⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5464 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2505 49),Z6128,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3596,Z6796,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3677,(R Z6820 u88 88),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4667 u62 62),(R Z7449 u80 80),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1762 u100 100),(R Z5511 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2528 49),Z6182,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4079 u32 32),Z6986,(R u65 Z232 65)⟩,⟨Z1120,(R (R Z5004 u32 32) u103 103),Z7531,Z1120⟩,⟨Z1975,(R Z5636 u62 62),Z1975,Z1975⟩,⟨Z2785,(R Z6356 u88 88),Z2785,Z2785⟩⟩,⟨⟨Z489,Z4314,(R Z7191 u80 80),Z489⟩,⟨Z1356,(R (R Z5143 u32 32) u48 48),(R Z7652 u88 88),Z1356⟩,⟨Z2187,(R (R Z5753 u100 100) u103 103),Z2187,Z2187⟩,⟨(R u60 Z3060 60),Z6520,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z579,Z4487,Z7313,Z579⟩,⟨(R u93 Z1492 93),(R (R Z5263 u32 32) u48 48),Z7777,(R u93 Z1492 93)⟩,⟨(R u109 Z2319 109),Z6006,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3456,Z6693,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3715,Z6845,(R u1 Z41 1)⟩,⟨Z980,(R (R Z4715 u56 56) u62 62),(R Z7469 u80 80),Z980⟩,⟨Z1821,(R (R Z5543 u100 100) u103 103),Z1821,Z1821⟩,⟨(R u49 Z2579 49),Z6224,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z288 72),Z4123,Z7054,(R u72 Z288 72)⟩,⟨Z1155,(R (R Z5031 u48 48) u103 103),Z7550,Z1155⟩,⟨(R (R (R Z2054 u8 8) u48 48) u56 56),(R Z5665 u100 100),(R (R (R Z2054 u8 8) u48 48) u56 56),(R (R (R Z2054 u8 8) u48 48) u56 56)⟩,⟨Z2872,Z6412,Z2872,Z2872⟩⟩,⟨⟨Z509,Z4347,Z7212,Z509⟩,⟨Z1388,(R (R Z5170 u62 62) u103 103),Z7693,Z1388⟩,⟨Z2219,(R (R (R Z5781 u48 48) u62 62) u100 100),Z2219,Z2219⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6560,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z605,(R Z4527 u32 32),Z7357,Z605⟩,⟨(R u93 Z1531 93),(R (R Z5288 u56 56) u103 103),Z7804,(R u93 Z1531 93)⟩,⟨(R u109 Z2359 109),Z6050,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3505,Z6757,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3765,Z6869,Z88⟩,⟨(R u20 Z998 20),(R Z4929 u103 103),Z7492,(R u20 Z998 20)⟩,⟨Z1837,(R Z5573 u56 56),Z1837,Z1837⟩,⟨(R u60 (R u20 Z2648 20) 60),Z6270,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨(R u72 Z334 72),Z4167,Z7089,(R u72 Z334 72)⟩,⟨Z1200,(R Z5063 u100 100),Z7582,Z1200⟩,⟨Z2136,(R Z5696 u62 62),Z2136,Z2136⟩,⟨Z2946,(R Z6450 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z542,(R Z4390 u103 103),Z7249,Z542⟩,⟨Z1413,(R Z5217 u48 48),Z7725,Z1413⟩,⟨(R u60 Z2245 60),(R (R (R Z5830 u48 48) u62 62) u103 103),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3333,Z6604,Z3333,Z3333⟩⟩,⟨⟨Z671,(R (R Z4558 u100 100) u103 103),(R Z7400 u80 80),Z671⟩,⟨(R u93 Z1590 93),Z5434,Z7846,(R u93 Z1590 93)⟩,⟨(R u109 Z2421 109),Z6088,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3566,(R Z6782 u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,Z6946,(R u65 Z126 65)⟩,⟨(R u93 Z1077 93),(R Z4980 u32 32),(R Z7510 u88 88),(R u93 Z1077 93)⟩,⟨Z1948,(R (R Z5603 u32 32) u48 48),Z1948,Z1948⟩,⟨(R (R Z2760 u56 56) u62 62),(R Z6314 u80 80),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R u65 Z440 65),Z4207,Z7140,(R u65 Z440 65)⟩,⟨Z1328,(R Z5110 u48 48),Z7618,Z1328⟩,⟨Z2166,(R (R Z5723 u32 32) u62 62),Z2166,Z2166⟩,⟨(R u60 Z3009 60),(R Z6482 u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z562,Z4443,Z7290,Z562⟩,⟨(R Z1462 u124 124),(R Z5242 u48 48),Z7749,(R Z1462 u124 124)⟩,⟨(R Z2291 u124 124),Z5968,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3386,Z6648,Z3386,Z3386⟩⟩,⟨⟨Z748,(R Z4607 u56 56),(R (R Z7427 u80 80) u88 88),Z748⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5469 u56 56) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2509 113),Z6136,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3633,Z6800,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3683,Z6829,(R u65 Z27 65)⟩,⟨Z926,(R Z4678 u56 56),(R Z7454 u80 80),Z926⟩,⟨Z1787,(R Z5522 u100 100),Z1787,Z1787⟩,⟨(R u113 Z2549 113),Z6192,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z267,Z4087,Z6995,Z267⟩,⟨Z1131,(R (R Z5008 u32 32) u56 56),Z7535,Z1131⟩,⟨Z1984,(R (R Z5643 u48 48) u56 56),Z1984,Z1984⟩,⟨(R u63 Z2804 63),Z6368,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z496,(R Z4326 u32 32),(R Z7195 u80 80),Z496⟩,⟨Z1360,(R Z5150 u100 100),(R Z7661 u88 88),Z1360⟩,⟨Z2198,(R (R Z5762 u100 100) u103 103),Z2198,Z2198⟩,⟨(R u64 (R u60 Z3064 60) 64),Z6536,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨Z583,(R Z4495 u48 48),Z7318,Z583⟩,⟨(R u93 Z1496 93),(R (R Z5269 u100 100) u103 103),Z7782,(R u93 Z1496 93)⟩,⟨(R u109 Z2323 109),Z6014,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3463,Z6738,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3721,Z6850,(R u1 Z45 1)⟩,⟨(R Z984 u84 84),Z4907,(R Z7474 u80 80),(R Z984 u84 84)⟩,⟨Z1825,(R (R Z5547 u56 56) u100 100),Z1825,Z1825⟩,⟨(R u113 Z2602 113),Z6242,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z298,Z4140,(R Z7072 u80 80),Z298⟩,⟨Z1169,(R Z5037 u48 48),Z7555,Z1169⟩,⟨(R u72 Z2071 72),(R (R Z5670 u62 62) u100 100),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R Z2889 u88 88),Z6420,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z518,(R Z4354 u56 56),Z7224,Z518⟩,⟨Z1393,(R Z5178 u48 48),Z7698,Z1393⟩,⟨Z2224,Z5796,Z2224,Z2224⟩,⟨(R Z3207 u128 128),Z6572,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4533 u32 32) u48 48),Z7364,(R Z612 u80 80)⟩,⟨(R u93 Z1535 93),(R Z5294 u56 56),Z7810,(R u93 Z1535 93)⟩,⟨(R u109 Z2363 109),Z6058,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3530,Z6768,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3816,Z6875,(R u1 Z92 1)⟩,⟨(R u20 Z1002 20),(R Z4935 u62 62),Z7496,(R u20 Z1002 20)⟩,⟨(R u45 Z1873 45),(R (R Z5582 u56 56) u62 62),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),Z6282,(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4174 u56 56),Z7093,(R u72 Z380 72)⟩,⟨(R u29 Z1255 29),(R Z5071 u62 62),Z7591,(R u29 Z1255 29)⟩,⟨Z2151,(R (R Z5708 u32 32) u100 100),Z2151,Z2151⟩,⟨Z2989,(R Z6458 u88 88),Z2989,Z2989⟩⟩,⟨⟨Z546,Z4399,Z7257,Z546⟩,⟨(R u20 Z1421 20),(R Z5224 u32 32),Z7735,(R u20 Z1421 20)⟩,⟨(R u60 Z2252 60),(R Z5841 u62 62),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3341,Z6612,Z3341,Z3341⟩⟩,⟨⟨Z694,(R (R Z4572 u48 48) u100 100),(R Z7404 u80 80),Z694⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5444 u100 100),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2482 u128 128),(R Z6110 u80 80),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3574,(R Z6786 u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,Z6950,(R u65 Z130 65)⟩,⟨Z1095,Z4984,Z7515,Z1095⟩,⟨Z1954,(R (R Z5609 u100 100) u103 103),Z1954,Z1954⟩,⟨Z2769,(R Z6326 u80 80),Z2769,Z2769⟩⟩,⟨⟨Z459,(R Z4216 u100 100),Z7161,Z459⟩,⟨Z1333,(R Z5123 u56 56),(R Z7634 u88 88),Z1333⟩,⟨Z2174,(R (R (R Z5728 u32 32) u56 56) u103 103),Z2174,Z2174⟩,⟨(R (R Z3046 u124 124) u127 127),Z6494,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z566,(R Z4452 u48 48),(R Z7298 u80 80),Z566⟩,⟨(R u29 Z1470 29),Z5249,Z7755,(R u29 Z1470 29)⟩,⟨(R u45 Z2297 45),Z5980,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3413,Z6660,Z3413,Z3413⟩⟩,⟨⟨(R Z773 u80 80),(R Z4627 u103 103),(R (R Z7432 u80 80) u88 88),(R Z773 u80 80)⟩,⟨Z1723,Z5475,Z1723,Z1723⟩,⟨(R u113 Z2513 113),Z6146,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3641,(R Z6806 u88 88),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3649,Z6811,(R u1 Z8 1)⟩,⟨(R (R Z799 u8 8) u48 48),(R (R Z4644 u62 62) u103 103),(R Z7440 u80 80),(R (R Z799 u8 8) u48 48)⟩,⟨Z1736,(R Z5489 u48 48),Z1736,Z1736⟩,⟨(R u113 Z2518 113),Z6156,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u72 Z172 72),Z3886,Z6956,(R u72 Z172 72)⟩,⟨Z1108,(R Z4992 u100 100),Z7522,Z1108⟩,⟨Z1966,(R (R Z5615 u62 62) u100 100),Z1966,Z1966⟩,⟨Z2775,(R Z6336 u80 80),Z2775,Z2775⟩⟩,⟨⟨Z478,Z4231,Z7174,Z478⟩,⟨Z1344,(R Z5133 u48 48),(R Z7643 u88 88),Z1344⟩,⟨Z2179,(R (R Z5736 u32 32) u62 62),Z2179,Z2179⟩,⟨(R u64 (R u60 Z3053 60) 64),Z6504,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z571,(R Z4471 u32 32),(R Z7305 u80 80),Z571⟩,⟨(R u93 Z1485 93),(R Z5254 u56 56),Z7769,(R u93 Z1485 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z5990,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3432,Z6674,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3691,Z6835,(R u65 Z32 65)⟩,⟨(R Z932 u84 84),(R (R Z4694 u48 48) u56 56),(R Z7459 u80 80),(R Z932 u84 84)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z5532 u32 32) u100 100),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2554 113),Z6202,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u72 Z275 72),(R Z4103 u48 48),Z7007,(R u72 Z275 72)⟩,⟨(R Z1143 u88 88),(R (R Z5016 u48 48) u100 100),Z7541,(R Z1143 u88 88)⟩,⟨Z1999,(R Z5656 u32 32),Z1999,Z1999⟩,⟨(R (R Z2834 u103 103) u127 127),Z6386,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z501,Z4333,(R Z7200 u80 80),Z501⟩,⟨Z1375,(R Z5157 u103 103),(R Z7674 u88 88),Z1375⟩,⟨Z2211,(R (R Z5769 u48 48) u100 100),Z2211,Z2211⟩,⟨(R u64 (R u60 Z3069 60) 64),Z6544,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨Z590,(R (R Z4515 u32 32) u100 100),Z7344,Z590⟩,⟨(R u29 Z1505 29),(R (R Z5275 u62 62) u100 100),Z7792,(R u29 Z1505 29)⟩,⟨Z2329,Z6030,Z2329,Z2329⟩,⟨Z3472,(R Z6749 u80 80),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3735,Z6856,(R u65 Z66 65)⟩,⟨(R u20 Z991 20),(R Z4917 u56 56),(R Z7481 u80 80),(R u20 Z991 20)⟩,⟨Z1830,(R Z5560 u103 103),Z1830,Z1830⟩,⟨(R u113 Z2613 113),Z6252,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z322 u8 8),(R Z4151 u100 100),Z7082,(R Z322 u8 8)⟩,⟨Z1193,(R Z5045 u62 62),(R Z7570 u88 88),Z1193⟩,⟨(R u45 Z2089 45),(R (R Z5682 u48 48) u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u49 Z2895 49),Z6430,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z531,Z4374,Z7239,Z531⟩,⟨Z1406,(R (R Z5188 u56 56) u62 62),Z7709,Z1406⟩,⟨Z2237,(R (R Z5807 u48 48) u56 56),Z2237,Z2237⟩,⟨Z3317,Z6582,Z3317,Z3317⟩⟩,⟨⟨Z618,(R (R Z4539 u32 32) u56 56),Z7375,Z618⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5305 u48 48) u62 62),Z7825,(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6070,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3540,Z6773,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3824,(R (R Z6934 u80 80) u88 88),(R u1 Z103 1)⟩,⟨(R u20 Z1007 20),(R Z4964 u62 62),(R Z7503 u88 88),(R u20 Z1007 20)⟩,⟨Z1936,(R Z5594 u56 56),Z1936,Z1936⟩,⟨(R u113 Z2713 113),(R Z6300 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R Z4184 u62 62),Z7128,(R (R u72 Z401 72) u80 80)⟩,⟨(R u93 Z1293 93),(R Z5094 u103 103),Z7599,(R u93 Z1293 93)⟩,⟨Z2158,(R (R (R Z5713 u32 32) u56 56) u100 100),Z2158,Z2158⟩,⟨(R Z2995 u124 124),(R Z6468 u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z555,(R Z4414 u62 62),Z7267,Z555⟩,⟨(R u60 Z1429 60),(R Z5230 u48 48),Z7741,(R u60 Z1429 60)⟩,⟨(R Z2264 u48 48),(R (R Z5858 u56 56) u62 62),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3373,Z6624,Z3373,Z3373⟩⟩,⟨⟨(R Z719 u80 80),(R Z4591 u103 103),(R Z7409 u80 80),(R Z719 u80 80)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R Z5459 u32 32) u48 48),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R (R Z2487 u80 80) u128 128),(R Z6122 u88 88),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3589,Z6793,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,Z6816,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4656 u48 48),(R Z7446 u80 80),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1759 u100 100),(R (R Z5499 u48 48) u56 56),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u49 Z2523 49),Z6170,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4066,(R Z6976 u88 88),(R u65 Z221 65)⟩,⟨Z1117,(R Z5000 u62 62),Z7526,Z1117⟩,⟨Z1972,(R (R Z5627 u48 48) u103 103),Z1972,Z1972⟩,⟨Z2781,Z6350,Z2781,Z2781⟩⟩,⟨⟨Z485,(R Z4239 u56 56),(R Z7188 u80 80),Z485⟩,⟨Z1353,(R (R Z5140 u32 32) u103 103),(R Z7648 u88 88),Z1353⟩,⟨Z2184,(R (R (R Z5743 u32 32) u48 48) u56 56),Z2184,Z2184⟩,⟨(R u64 (R u60 Z3057 60) 64),Z6514,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z576,Z4478,Z7310,Z576⟩,⟨(R u93 Z1489 93),(R (R Z5260 u32 32) u103 103),Z7773,(R u93 Z1489 93)⟩,⟨(R u109 Z2316 109),Z6000,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3452,Z6682,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3710,Z6842,(R u1 Z37 1)⟩,⟨(R u20 Z941 20),(R (R Z4703 u48 48) u62 62),(R Z7464 u80 80),(R u20 Z941 20)⟩,⟨(R Z1817 u103 103),(R (R Z5538 u32 32) u56 56),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2558 113),Z6212,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4114 u62 62),Z7029,(R u72 Z285 72)⟩,⟨(R Z1147 u88 88),(R Z5024 u48 48),Z7546,(R Z1147 u88 88)⟩,⟨Z2030,(R (R Z5661 u32 32) u62 62),Z2030,Z2030⟩,⟨(R (R Z2839 u103 103) u127 127),Z6406,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z506,(R Z4340 u103 103),Z7206,Z506⟩,⟨Z1383,(R Z5163 u62 62),Z7689,Z1383⟩,⟨Z2215,(R (R Z5775 u56 56) u100 100),Z2215,Z2215⟩,⟨(R u60 Z3076 60),Z6552,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨Z599,(R (R Z4522 u32 32) u103 103),Z7353,Z599⟩,⟨(R u93 Z1528 93),(R Z5285 u103 103),Z7800,(R u93 Z1528 93)⟩,⟨(R u109 Z2356 109),(R Z6042 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3500,Z6754,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3741,Z6861,(R u65 Z70 65)⟩,⟨(R u20 Z995 20),Z4925,(R Z7489 u88 88),(R u20 Z995 20)⟩,⟨Z1834,(R Z5568 u56 56),Z1834,Z1834⟩,⟨(R u113 Z2617 113),Z6260,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z329 72),(R Z4159 u103 103),Z7086,(R u72 Z329 72)⟩,⟨(R Z1197 u88 88),Z5058,(R Z7576 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2122 109),(R Z5691 u62 62),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2933 113),Z6438,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z538,Z4386,Z7243,Z538⟩,⟨Z1410,Z5213,Z7716,Z1410⟩,⟨Z2241,(R (R Z5824 u56 56) u103 103),Z2241,Z2241⟩,⟨Z3323,Z6592,Z3323,Z3323⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4548 u32 32) u62 62),Z7395,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1580 93),(R Z5423 u103 103),Z7838,(R u93 Z1580 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6080,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3551,(R Z6779 u80 80),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3858,(R Z6941 u80 80),(R u65 Z117 65)⟩,⟨(R u29 Z1044 29),(R Z4974 u48 48),(R Z7507 u88 88),(R u29 Z1044 29)⟩,⟨Z1945,(R (R Z5600 u32 32) u103 103),Z1945,Z1945⟩,⟨Z2731,(R Z6309 u80 80),Z2731,Z2731⟩⟩,⟨⟨Z406,Z4202,Z7133,Z406⟩,⟨Z1322,(R Z5098 u56 56),Z7612,Z1322⟩,⟨Z2162,(R Z5719 u32 32),Z2162,Z2162⟩,⟨(R u60 Z3002 60),(R Z6476 u88 88),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z559,(R Z4431 u100 100),Z7281,Z559⟩,⟨Z1445,(R Z5237 u100 100),Z7745,Z1445⟩,⟨Z2281,Z5958,Z2281,Z2281⟩,⟨Z3382,Z6636,Z3382,Z3382⟩⟩,⟨⟨Z724,(R Z4602 u48 48),(R Z7421 u80 80),Z724⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5466 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2506 113),Z6130,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3613,Z6797,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3679,(R Z6821 u88 88),(R u65 Z24 65)⟩,⟨Z883,(R Z4668 u62 62),(R Z7450 u80 80),Z883⟩,⟨Z1763,(R Z5516 u48 48),Z1763,Z1763⟩,⟨(R u49 Z2530 49),Z6184,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4080 u32 32),Z6987,(R u65 Z233 65)⟩,⟨Z1121,(R Z5005 u32 32),Z7532,Z1121⟩,⟨Z1976,(R Z5638 u48 48),Z1976,Z1976⟩,⟨Z2786,Z6358,Z2786,Z2786⟩⟩,⟨⟨Z491,Z4316,(R Z7192 u80 80),Z491⟩,⟨Z1357,(R (R Z5144 u32 32) u56 56),(R Z7653 u88 88),Z1357⟩,⟨Z2188,(R Z5754 u100 100),Z2188,Z2188⟩,⟨(R u60 Z3061 60),Z6524,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z580,Z4490,Z7314,Z580⟩,⟨(R u93 Z1493 93),(R (R Z5264 u32 32) u56 56),Z7778,(R u93 Z1493 93)⟩,⟨(R u109 Z2320 109),Z6008,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3458,Z6694,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3716,Z6846,(R u1 Z42 1)⟩,⟨Z981,(R (R Z4716 u56 56) u62 62),(R Z7470 u80 80),Z981⟩,⟨Z1822,(R Z5544 u100 100),Z1822,Z1822⟩,⟨(R u49 Z2587 49),(R Z6234 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u72 Z289 72),Z4132,(R Z7068 u80 80),(R u72 Z289 72)⟩,⟨Z1158,(R (R Z5032 u56 56) u103 103),Z7552,Z1158⟩,⟨(R (R (R Z2055 u8 8) u48 48) u56 56),(R Z5666 u100 100),(R (R (R Z2055 u8 8) u48 48) u56 56),(R (R (R Z2055 u8 8) u48 48) u56 56)⟩,⟨Z2878,Z6414,Z2878,Z2878⟩⟩,⟨⟨Z510,(R Z4350 u48 48),Z7213,Z510⟩,⟨Z1390,(R Z5173 u48 48),Z7694,Z1390⟩,⟨Z2220,(R (R (R Z5784 u56 56) u62 62) u100 100),Z2220,Z2220⟩,⟨Z3202,Z6562,Z3202,Z3202⟩⟩,⟨⟨Z606,(R Z4528 u32 32),Z7360,Z606⟩,⟨(R u93 Z1532 93),(R (R Z5290 u62 62) u103 103),Z7805,(R u93 Z1532 93)⟩,⟨(R u109 Z2360 109),Z6052,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3506,Z6758,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3773,Z6870,(R u1 Z89 1)⟩,⟨(R u20 Z999 20),Z4931,Z7493,(R u20 Z999 20)⟩,⟨Z1838,(R Z5575 u62 62),Z1838,Z1838⟩,⟨(R (R Z2675 u100 100) u124 124),Z6272,(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨Z340,(R Z4170 u48 48),Z7090,Z340⟩,⟨(R u20 Z1202 20),Z5067,Z7586,(R u20 Z1202 20)⟩,⟨Z2145,(R (R Z5698 u48 48) u56 56),Z2145,Z2145⟩,⟨(R u60 Z2962 60),(R Z6452 u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z543,(R Z4392 u103 103),Z7250,Z543⟩,⟨(R u20 Z1415 20),(R Z5218 u56 56),Z7730,(R u20 Z1415 20)⟩,⟨Z2246,(R (R (R Z5833 u56 56) u62 62) u103 103),Z2246,Z2246⟩,⟨Z3335,Z6606,Z3335,Z3335⟩⟩,⟨⟨Z682,(R Z4563 u100 100),(R Z7401 u80 80),Z682⟩,⟨(R u93 Z1591 93),Z5436,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6090,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3569,(R Z6783 u80 80),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R Z6947 u88 88),(R u65 Z127 65)⟩,⟨(R u93 Z1082 93),(R Z4981 u100 100),Z7512,(R u93 Z1082 93)⟩,⟨Z1949,(R (R Z5604 u32 32) u56 56),Z1949,Z1949⟩,⟨Z2762,(R Z6316 u80 80),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z441 65),(R Z4211 u32 32),Z7142,(R u65 Z441 65)⟩,⟨Z1329,(R Z5111 u56 56),Z7620,Z1329⟩,⟨Z2170,(R (R Z5725 u32 32) u103 103),Z2170,Z2170⟩,⟨(R u63 Z3018 63),(R Z6484 u88 88),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z563,Z4446,(R Z7293 u80 80),Z563⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5243 u56 56),Z7751,(R (R Z1463 u84 84) u124 124)⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z5970 u80 80),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3388,Z6654,Z3388,Z3388⟩⟩,⟨⟨Z750,(R Z4615 u62 62),(R (R Z7428 u80 80) u88 88),Z750⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5471 u62 62) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2510 113),Z6138,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3635,Z6801,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3684,Z6830,(R u65 Z28 65)⟩,⟨Z927,(R Z4679 u56 56),(R Z7455 u80 80),Z927⟩,⟨Z1788,(R Z5524 u103 103),Z1788,Z1788⟩,⟨(R u113 Z2550 113),Z6194,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z268 u8 8),Z4088,Z6999,(R Z268 u8 8)⟩,⟨Z1139,(R (R Z5010 u32 32) u62 62),Z7536,Z1139⟩,⟨Z1987,(R (R Z5645 u48 48) u62 62),Z1987,Z1987⟩,⟨(R u63 Z2807 63),Z6370,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z497,(R Z4328 u32 32),(R Z7196 u80 80),Z497⟩,⟨Z1368,(R Z5151 u100 100),(R Z7667 u88 88),Z1368⟩,⟨Z2199,(R (R (R Z5763 u48 48) u100 100) u103 103),Z2199,Z2199⟩,⟨(R u64 (R u60 Z3065 60) 64),Z6538,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨Z584,(R Z4496 u48 48),Z7323,Z584⟩,⟨(R u93 Z1497 93),(R Z5270 u100 100),Z7783,(R u93 Z1497 93)⟩,⟨(R u109 Z2324 109),Z6016,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3464,Z6742,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3722,Z6851,(R u65 Z62 65)⟩,⟨(R Z985 u84 84),(R Z4910 u32 32),(R Z7475 u80 80),(R Z985 u84 84)⟩,⟨Z1826,(R (R Z5549 u62 62) u100 100),Z1826,Z1826⟩,⟨(R u113 Z2603 113),Z6244,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z300,Z4142,(R Z7073 u80 80),Z300⟩,⟨Z1170,(R Z5038 u56 56),Z7559,Z1170⟩,⟨(R u72 Z2072 72),Z5673,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R (R Z2890 u88 88) u128 128),Z6422,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z519,(R Z4356 u56 56),Z7225,Z519⟩,⟨Z1394,(R Z5179 u56 56),Z7699,Z1394⟩,⟨Z2225,(R Z5797 u48 48),Z2225,Z2225⟩,⟨(R Z3208 u128 128),Z6574,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4534 u32 32) u48 48),Z7365,(R Z613 u80 80)⟩,⟨(R u93 Z1536 93),(R Z5296 u62 62),Z7815,(R u93 Z1536 93)⟩,⟨(R u109 Z2364 109),Z6062,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3531,Z6769,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3817,Z6876,(R u1 Z99 1)⟩,⟨(R u20 Z1003 20),(R Z4955 u32 32),Z7498,(R u20 Z1003 20)⟩,⟨(R u109 Z1905 109),(R Z5587 u32 32),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R (R Z2679 u84 84) u100 100) u124 124),Z6284,(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R (R Z2679 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u72 Z383 72),(R Z4175 u56 56),Z7100,(R u72 Z383 72)⟩,⟨(R u93 Z1281 93),Z5088,Z7592,(R u93 Z1281 93)⟩,⟨Z2152,(R (R (R Z5709 u32 32) u100 100) u103 103),Z2152,Z2152⟩,⟨Z2990,(R Z6460 u88 88),Z2990,Z2990⟩⟩,⟨⟨Z547,(R Z4402 u48 48),Z7258,Z547⟩,⟨(R u60 (R u20 Z1422 20) 60),(R Z5225 u100 100),Z7736,(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u60 Z2256 60),(R (R Z5845 u48 48) u62 62),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3351,Z6614,Z3351,Z3351⟩⟩,⟨⟨Z695,(R (R Z4576 u56 56) u100 100),(R Z7405 u80 80),Z695⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5449 u48 48),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R Z2483 u80 80),(R Z6112 u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3575,(R Z6787 u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z139,Z3882,Z6951,Z139⟩,⟨Z1096,(R Z4986 u48 48),Z7516,Z1096⟩,⟨Z1956,(R Z5610 u100 100),Z1956,Z1956⟩,⟨Z2771,(R Z6328 u80 80),Z2771,Z2771⟩⟩,⟨⟨Z462,Z4219,Z7163,Z462⟩,⟨Z1335,(R Z5125 u62 62),(R Z7635 u88 88),Z1335⟩,⟨Z2175,(R (R (R Z5730 u32 32) u62 62) u103 103),Z2175,Z2175⟩,⟨(R (R Z3047 u124 124) u127 127),Z6496,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z567,(R Z4454 u56 56),(R Z7300 u80 80),Z567⟩,⟨(R u29 Z1473 29),(R Z5250 u103 103),Z7756,(R u29 Z1473 29)⟩,⟨(R u45 Z2298 45),(R Z5982 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3417,Z6662,Z3417,Z3417⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4631 u48 48) u103 103),(R Z7434 u80 80),(R Z774 u80 80)⟩,⟨Z1729,(R Z5477 u56 56),Z1729,Z1729⟩,⟨(R u113 Z2514 113),Z6148,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3642,Z6807,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3651,Z6812,(R u1 Z12 1)⟩,⟨(R (R (R Z802 u8 8) u32 32) u48 48),Z4651,(R Z7442 u80 80),(R (R (R Z802 u8 8) u32 32) u48 48)⟩,⟨Z1737,(R Z5492 u62 62),Z1737,Z1737⟩,⟨(R u113 Z2519 113),Z6160,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u72 Z178 72),Z3902,Z6957,(R u72 Z178 72)⟩,⟨Z1111,(R Z4994 u103 103),Z7523,Z1111⟩,⟨Z1967,Z5618,Z1967,Z1967⟩,⟨Z2776,(R Z6340 u80 80),Z2776,Z2776⟩⟩,⟨⟨Z481,(R Z4235 u48 48),Z7177,Z481⟩,⟨Z1347,(R Z5134 u56 56),(R Z7644 u88 88),Z1347⟩,⟨Z2180,(R (R Z5738 u32 32) u48 48),Z2180,Z2180⟩,⟨(R u60 Z3054 60),Z6508,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z572,(R Z4474 u100 100),Z7307,Z572⟩,⟨(R u93 Z1486 93),(R Z5256 u62 62),Z7770,(R u93 Z1486 93)⟩,⟨(R u109 Z2313 109),Z5992,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3433,Z6676,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3696,Z6839,(R u65 Z34 65)⟩,⟨(R Z933 u84 84),(R (R Z4695 u48 48) u56 56),(R Z7461 u80 80),(R Z933 u84 84)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5533 u32 32),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2555 113),Z6204,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 Z276 72),(R Z4104 u48 48),Z7016,(R u72 Z276 72)⟩,⟨(R Z1144 u88 88),(R (R Z5017 u56 56) u100 100),Z7542,(R Z1144 u88 88)⟩,⟨Z2001,(R Z5657 u32 32),Z2001,Z2001⟩,⟨(R Z2836 u103 103),Z6394,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z502,Z4334,Z7202,Z502⟩,⟨Z1380,Z5158,(R Z7678 u88 88),Z1380⟩,⟨Z2212,(R (R Z5770 u56 56) u100 100),Z2212,Z2212⟩,⟨(R u64 (R u60 Z3070 60) 64),Z6546,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨Z591,(R (R Z4516 u32 32) u100 100),Z7347,Z591⟩,⟨(R u29 Z1506 29),(R Z5280 u48 48),Z7794,(R u29 Z1506 29)⟩,⟨(R u45 Z2334 45),Z6032,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3495,Z6750,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3737,Z6857,(R u65 Z67 65)⟩,⟨(R u20 Z992 20),(R Z4919 u62 62),(R Z7483 u80 80),(R u20 Z992 20)⟩,⟨Z1831,(R (R Z5561 u48 48) u103 103),Z1831,Z1831⟩,⟨(R u113 Z2614 113),Z6254,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z323 u8 8),Z4155,(R Z7083 u88 88),(R Z323 u8 8)⟩,⟨Z1194,(R (R Z5047 u48 48) u56 56),(R Z7571 u88 88),Z1194⟩,⟨(R u109 Z2110 109),(R (R Z5683 u56 56) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2921 113),Z6432,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z533,(R Z4378 u32 32),Z7240,Z533⟩,⟨Z1407,Z5208,Z7710,Z1407⟩,⟨Z2238,(R (R Z5809 u48 48) u62 62),Z2238,Z2238⟩,⟨Z3318,Z6584,Z3318,Z3318⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4540 u32 32) u56 56),Z7377,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1567 29),(R (R Z5308 u56 56) u62 62),Z7828,(R u29 Z1567 29)⟩,⟨(R u45 Z2395 45),Z6072,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3542,Z6774,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3825,(R Z6938 u80 80),(R u1 Z104 1)⟩,⟨(R u20 Z1008 20),(R Z4968 u32 32),(R Z7504 u88 88),(R u20 Z1008 20)⟩,⟨Z1937,(R Z5596 u62 62),Z1937,Z1937⟩,⟨(R u113 Z2714 113),(R (R Z6302 u80 80) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4194,Z7129,(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1304,Z5095,Z7603,Z1304⟩,⟨Z2159,(R (R (R Z5715 u32 32) u62 62) u100 100),Z2159,Z2159⟩,⟨(R Z2996 u124 124),(R Z6470 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z556,(R Z4415 u62 62),Z7269,Z556⟩,⟨(R u60 (R u20 Z1433 20) 60),(R Z5231 u56 56),Z7742,(R u60 (R u20 Z1433 20) 60)⟩,⟨Z2269,(R (R (R Z5864 u48 48) u56 56) u62 62),Z2269,Z2269⟩,⟨Z3375,Z6630,Z3375,Z3375⟩⟩,⟨⟨(R Z720 u80 80),(R Z4592 u103 103),(R (R Z7411 u80 80) u88 88),(R Z720 u80 80)⟩,⟨Z1659,(R (R Z5460 u32 32) u56 56),Z1659,Z1659⟩,⟨(R u49 Z2490 49),(R Z6124 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3591,(R Z6794 u88 88),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3674,(R Z6818 u88 88),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4659 u56 56),(R Z7447 u80 80),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1760 u100 100),(R (R Z5501 u48 48) u62 62),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2524 49),(R Z6174 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4074,(R Z6978 u88 88),(R u65 Z226 65)⟩,⟨Z1118,(R (R Z5002 u32 32) u100 100),Z7528,Z1118⟩,⟨Z1973,(R (R Z5628 u56 56) u103 103),Z1973,Z1973⟩,⟨Z2783,Z6352,Z2783,Z2783⟩⟩,⟨⟨Z486,(R Z4246 u62 62),(R Z7189 u80 80),Z486⟩,⟨Z1354,(R Z5141 u32 32),(R Z7649 u88 88),Z1354⟩,⟨Z2185,(R (R (R Z5745 u32 32) u48 48) u62 62),Z2185,Z2185⟩,⟨(R u64 (R u60 Z3058 60) 64),Z6516,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨Z577,(R Z4482 u103 103),Z7311,Z577⟩,⟨(R u93 Z1490 93),(R Z5261 u32 32),Z7774,(R u93 Z1490 93)⟩,⟨(R u109 Z2317 109),Z6002,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3454,Z6684,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3712,Z6843,(R u1 Z39 1)⟩,⟨Z962,(R (R Z4704 u48 48) u62 62),(R Z7466 u80 80),Z962⟩,⟨Z1819,(R (R Z5540 u32 32) u62 62),Z1819,Z1819⟩,⟨Z2575,Z6214,Z2575,Z2575⟩⟩,⟨⟨(R u72 Z286 72),(R Z4115 u62 62),Z7032,(R u72 Z286 72)⟩,⟨Z1148,(R Z5025 u56 56),Z7547,Z1148⟩,⟨Z2031,(R Z5663 u100 100),Z2031,Z2031⟩,⟨Z2867,Z6408,Z2867,Z2867⟩⟩,⟨⟨Z507,Z4343,Z7207,Z507⟩,⟨Z1384,(R (R Z5167 u48 48) u103 103),Z7690,Z1384⟩,⟨Z2217,(R (R Z5777 u62 62) u100 100),Z2217,Z2217⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6554,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z600,(R (R Z4523 u32 32) u103 103),Z7354,Z600⟩,⟨(R u93 Z1529 93),(R Z5286 u103 103),Z7801,(R u93 Z1529 93)⟩,⟨(R u109 Z2357 109),(R Z6044 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3501,Z6755,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,Z6863,(R u65 Z71 65)⟩,⟨(R u20 Z996 20),(R Z4926 u32 32),Z7490,(R u20 Z996 20)⟩,⟨Z1835,(R Z5570 u62 62),Z1835,Z1835⟩,⟨Z2626,Z6264,Z2626,Z2626⟩⟩,⟨⟨(R u72 Z331 72),Z4163,Z7087,(R u72 Z331 72)⟩,⟨(R Z1198 u88 88),Z5059,Z7578,(R Z1198 u88 88)⟩,⟨(R u109 Z2128 109),(R Z5693 u48 48),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2934 113),Z6440,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z539,Z4387,Z7246,Z539⟩,⟨Z1411,Z5215,Z7720,Z1411⟩,⟨Z2242,(R (R Z5826 u62 62) u103 103),Z2242,Z2242⟩,⟨Z3325,Z6594,Z3325,Z3325⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4555 u100 100),(R Z7398 u80 80),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1581 93),(R Z5426 u48 48),Z7840,(R u93 Z1581 93)⟩,⟨(R u109 Z2409 109),Z6082,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3563,(R Z6780 u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3860,(R Z6942 u80 80),(R u65 Z118 65)⟩,⟨(R u93 Z1070 93),(R Z4975 u56 56),(R Z7508 u88 88),(R u93 Z1070 93)⟩,⟨Z1946,(R Z5601 u32 32),Z1946,Z1946⟩,⟨Z2734,(R Z6310 u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z408 1),Z4203,Z7138,(R u1 Z408 1)⟩,⟨Z1323,(R Z5100 u62 62),Z7613,Z1323⟩,⟨Z2164,(R (R Z5720 u32 32) u48 48),Z2164,Z2164⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z6478 u88 88),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z560,(R Z4432 u100 100),Z7285,Z560⟩,⟨Z1451,(R Z5239 u103 103),Z7746,Z1451⟩,⟨(R (R Z2289 u100 100) u124 124),Z5964,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3384,Z6644,Z3384,Z3384⟩⟩,⟨⟨Z729,(R Z4603 u48 48),(R (R Z7424 u80 80) u88 88),Z729⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5467 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2507 113),Z6132,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3620,Z6798,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3680,(R Z6823 u88 88),(R u65 Z25 65)⟩,⟨(R u20 Z894 20),(R Z4675 u48 48),(R Z7451 u80 80),(R u20 Z894 20)⟩,⟨Z1765,(R Z5517 u56 56),Z1765,Z1765⟩,⟨(R u49 Z2531 49),(R Z6186 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z244,(R Z4083 u100 100),Z6990,Z244⟩,⟨Z1127,(R Z5006 u32 32),Z7533,Z1127⟩,⟨Z1980,(R Z5639 u56 56),Z1980,Z1980⟩,⟨Z2787,Z6362,Z2787,Z2787⟩⟩,⟨⟨Z492,Z4318,(R Z7193 u80 80),Z492⟩,⟨Z1358,(R (R Z5146 u32 32) u62 62),(R Z7654 u88 88),Z1358⟩,⟨Z2189,(R (R Z5757 u56 56) u100 100),Z2189,Z2189⟩,⟨(R u60 Z3062 60),Z6528,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z581,Z4492,Z7316,Z581⟩,⟨(R u93 Z1494 93),(R (R Z5266 u32 32) u62 62),Z7779,(R u93 Z1494 93)⟩,⟨(R u109 Z2321 109),Z6010,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3460,Z6704,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3718,Z6848,(R u1 Z43 1)⟩,⟨Z982,Z4904,(R Z7471 u80 80),Z982⟩,⟨Z1823,(R Z5545 u100 100),Z1823,Z1823⟩,⟨(R u49 Z2589 49),(R Z6236 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z291,Z4138,(R Z7069 u80 80),Z291⟩,⟨Z1164,(R (R Z5034 u62 62) u103 103),Z7553,Z1164⟩,⟨(R (R (R Z2056 u8 8) u48 48) u56 56),(R (R Z5667 u48 48) u100 100),(R (R (R Z2056 u8 8) u48 48) u56 56),(R (R (R Z2056 u8 8) u48 48) u56 56)⟩,⟨(R Z2887 u128 128),Z6416,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z511,(R Z4351 u48 48),Z7216,Z511⟩,⟨Z1391,(R Z5174 u56 56),Z7695,Z1391⟩,⟨Z2222,(R (R Z5791 u48 48) u103 103),Z2222,Z2222⟩,⟨(R Z3205 u128 128),Z6564,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z607,(R Z4531 u32 32),Z7362,Z607⟩,⟨(R u93 Z1533 93),Z5292,Z7806,(R u93 Z1533 93)⟩,⟨(R u109 Z2361 109),(R Z6054 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3527,Z6759,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3810,Z6871,(R u1 Z90 1)⟩,⟨(R u20 Z1000 20),(R Z4932 u48 48),Z7494,(R u20 Z1000 20)⟩,⟨Z1843,(R (R Z5577 u48 48) u56 56),Z1843,Z1843⟩,⟨(R (R Z2676 u84 84) u124 124),Z6274,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z343,(R Z4171 u48 48),Z7091,Z343⟩,⟨(R (R (R Z1225 u8 8) u32 32) u56 56),(R Z5068 u48 48),Z7589,(R (R (R Z1225 u8 8) u32 32) u56 56)⟩,⟨Z2146,(R (R Z5700 u48 48) u62 62),Z2146,Z2146⟩,⟨Z2978,(R Z6454 u88 88),Z2978,Z2978⟩⟩,⟨⟨Z544,Z4396,Z7251,Z544⟩,⟨Z1416,(R Z5220 u62 62),Z7733,Z1416⟩,⟨(R u60 Z2250 60),(R Z5838 u48 48),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3337,Z6608,Z3337,Z3337⟩⟩,⟨⟨Z692,(R Z4567 u100 100),(R Z7402 u80 80),Z692⟩,⟨(R u93 Z1593 93),(R Z5438 u48 48),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2466,Z6106,Z2466,Z2466⟩,⟨Z3570,(R Z6784 u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,Z6948,(R u65 Z128 65)⟩,⟨(R u93 Z1083 93),Z4982,Z7513,(R u93 Z1083 93)⟩,⟨Z1950,(R (R Z5606 u32 32) u62 62),Z1950,Z1950⟩,⟨Z2764,(R Z6318 u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z447 65),(R Z4212 u32 32),Z7152,(R u65 Z447 65)⟩,⟨Z1330,(R Z5117 u100 100),Z7625,Z1330⟩,⟨Z2171,(R (R Z5726 u32 32) u103 103),Z2171,Z2171⟩,⟨Z3041,(R Z6486 u88 88),Z3041,Z3041⟩⟩,⟨⟨Z564,(R Z4450 u48 48),(R Z7296 u80 80),Z564⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5245 u62 62),Z7752,(R (R Z1464 u84 84) u124 124)⟩,⟨(R (R Z2293 u100 100) u124 124),Z5974,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3390,Z6656,Z3390,Z3390⟩⟩,⟨⟨(R Z771 u80 80),(R Z4616 u62 62),(R (R Z7429 u80 80) u88 88),(R Z771 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5473 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2511 113),Z6140,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3637,Z6803,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3688,Z6831,(R u65 Z29 65)⟩,⟨Z929,(R Z4686 u62 62),(R Z7456 u80 80),Z929⟩,⟨Z1789,Z5526,Z1789,Z1789⟩,⟨(R u113 Z2551 113),Z6196,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4090 u103 103),Z7002,(R Z269 u8 8)⟩,⟨Z1140,(R (R Z5013 u100 100) u103 103),Z7537,Z1140⟩,⟨Z1993,(R (R Z5648 u56 56) u62 62),Z1993,Z1993⟩,⟨(R Z2810 u56 56),Z6378,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z498,(R Z4330 u100 100),(R Z7197 u80 80),Z498⟩,⟨Z1369,(R (R Z5152 u48 48) u100 100),(R Z7668 u88 88),Z1369⟩,⟨Z2205,(R (R (R Z5764 u56 56) u100 100) u103 103),Z2205,Z2205⟩,⟨(R u60 Z3066 60),Z6540,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z585,(R Z4498 u56 56),Z7330,Z585⟩,⟨(R u93 Z1498 93),(R Z5271 u100 100),Z7784,(R u93 Z1498 93)⟩,⟨(R u109 Z2325 109),Z6020,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3465,Z6743,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3724,Z6852,(R u65 Z63 65)⟩,⟨(R Z986 u84 84),(R Z4911 u100 100),(R Z7476 u80 80),(R Z986 u84 84)⟩,⟨Z1827,(R Z5554 u48 48),Z1827,Z1827⟩,⟨(R u113 Z2604 113),(R Z6246 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z315,Z4143,(R Z7076 u80 80),Z315⟩,⟨Z1172,(R Z5040 u62 62),Z7564,Z1172⟩,⟨(R u72 Z2076 72),(R Z5675 u48 48),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R (R Z2891 u88 88) u128 128),Z6424,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z522,(R Z4362 u62 62),(R Z7229 u88 88),Z522⟩,⟨Z1395,(R Z5181 u62 62),Z7703,Z1395⟩,⟨Z2234,(R Z5798 u56 56),Z2234,Z2234⟩,⟨Z3209,Z6576,Z3209,Z3209⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4535 u32 32) u48 48),Z7368,(R Z614 u80 80)⟩,⟨Z1553,(R Z5299 u56 56),Z7818,Z1553⟩,⟨(R u109 Z2365 109),Z6064,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3533,Z6770,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3818,(R Z6902 u80 80),(R u1 Z100 1)⟩,⟨(R u20 Z1004 20),Z4957,Z7499,(R u20 Z1004 20)⟩,⟨(R u109 Z1906 109),(R Z5588 u100 100),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R (R Z2680 u84 84) u100 100) u124 124),Z6286,(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R (R Z2680 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u72 Z386 72),(R Z4176 u56 56),(R Z7111 u88 88),(R u72 Z386 72)⟩,⟨(R u93 Z1286 93),Z5090,Z7593,(R u93 Z1286 93)⟩,⟨Z2154,(R (R Z5710 u32 32) u100 100),Z2154,Z2154⟩,⟨Z2991,(R Z6462 u88 88),Z2991,Z2991⟩⟩,⟨⟨Z548,(R Z4403 u48 48),Z7259,Z548⟩,⟨(R u60 Z1423 60),(R Z5227 u103 103),Z7737,(R u60 Z1423 60)⟩,⟨Z2257,(R (R Z5848 u56 56) u62 62),Z2257,Z2257⟩,⟨Z3352,Z6616,Z3352,Z3352⟩⟩,⟨⟨Z696,(R (R Z4583 u62 62) u100 100),(R Z7406 u80 80),Z696⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5454 u32 32) u100 100),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6114,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3577,(R Z6788 u80 80),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z141,Z3883,Z6952,Z141⟩,⟨Z1099,(R Z4987 u56 56),Z7517,Z1099⟩,⟨Z1960,(R Z5611 u100 100),Z1960,Z1960⟩,⟨Z2772,(R Z6330 u80 80),Z2772,Z2772⟩⟩,⟨⟨Z471,Z4220,Z7165,Z471⟩,⟨Z1337,(R Z5127 u32 32),(R Z7637 u88 88),Z1337⟩,⟨Z2176,(R Z5732 u32 32),Z2176,Z2176⟩,⟨(R (R Z3048 u124 124) u127 127),Z6498,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z568,(R Z4455 u56 56),(R Z7301 u80 80),Z568⟩,⟨(R u29 Z1477 29),Z5251,Z7757,(R u29 Z1477 29)⟩,⟨(R u45 Z2299 45),(R Z5984 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3422,Z6664,Z3422,Z3422⟩⟩,⟨⟨Z776,(R (R Z4634 u56 56) u103 103),(R Z7435 u80 80),Z776⟩,⟨Z1730,(R (R Z5483 u48 48) u103 103),Z1730,Z1730⟩,⟨(R u113 Z2515 113),Z6150,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3644,Z6808,Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35729 ok35729)
