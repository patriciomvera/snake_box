import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s39317 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2023543) (lf 134154915053656) (lf 57349)) (node (lf 119307280507029) (lf 85772107743256) (lf 119307280507029) (lf 119307280507029)) (node (lf 101717107974297) (lf 1130494775062216712) (lf 101717107974297) (lf 101717107974297)) (node (lf 1549291054346960920) (lf 1130531063107223622) (lf 1549291054346960920) (lf 1549291054346960920))) (node (node (lf 10268778629) (lf 3227913) (lf 9445669811227397324848) (lf 10268778629)) (node (lf 3825606695) (lf 8855220867485170778140) (lf 3825606695) (lf 3825606695)) (node (lf 96718788228421268288241712) (lf 882790748645785614) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1843297) (lf 8707601867903835865096) (lf 1843297) (lf 1843297))) (node (node (lf 10671480967) (lf 3342661) (lf 10671480967) (lf 10671480967)) (node (lf 97318524510351) (lf 131951999451166) (lf 97318524510351) (lf 97318524510351)) (node (lf 1044949476048404616) (lf 11006861348) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16577798375) (lf 6051207674188580175886) (lf 16577798375) (lf 16577798375))) (node (node (lf 117110136283283) (lf 3383707) (lf 117110136283283) (lf 117110136283283)) (node (lf 1089971177462849682) (lf 1474612) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 123709085556881) (lf 1130537658029604902) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856946225) (lf 8707610882799672016918) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 1409359877) (lf 16577896633) (lf 7231871364596804927524) (lf 1409359877)) (node (lf 1269899) (lf 8855220865286147522584) (lf 1269899) (lf 1269899)) (node (lf 417835) (lf 1071941932593037320) (lf 417835) (lf 417835)) (node (lf 15101272217) (lf 1130531064315183192) (lf 15101272217) (lf 15101272217))) (node (node (lf 42333143965709) (lf 3162391) (lf 8781713156148537688168) (lf 42333143965709)) (node (lf 10920940892388130586632) (lf 112160655638556) (lf 10920940892388130586632) (lf 10920940892388130586632)) (node (lf 1459212463857246212) (lf 747682760227078164) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1153045214430691536) (lf 8560117987306438590472) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 10035389090457605750796) (lf 3359063) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8781442908838841073806) (lf 105564659515436) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928551661581) (lf 13959651408) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175145189) (lf 7969732108252646506510) (lf 16175145189) (lf 16175145189))) (node (node (lf 7822230220957885309060) (lf 7822122127965194256400) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134702591025317) (lf 1490998) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610181) (lf 1130531061630828592) (lf 64327403610181) (lf 64327403610181)) (node (lf 111225898279995991998988336) (lf 135250937036836) (lf 111225898279995991998988336) (lf 111225898279995991998988336)))) (node (node (node (lf 11074183301) (lf 15638143161) (lf 8707745998485074772004) (lf 11074183301)) (node (lf 105014031999119) (lf 112160387203096) (lf 105014031999119) (lf 105014031999119)) (node (lf 2056347) (lf 792718755963994124) (lf 2056347) (lf 2056347)) (node (lf 2056415) (lf 1130537662727225452) (lf 2056415) (lf 2056415))) (node (node (lf 112710479126669) (lf 3195173) (lf 112710479126669) (lf 112710479126669)) (node (lf 90673421238059478307651596) (lf 8855211861385427648542) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 179227241013254) (lf 1071941933398343700) (lf 179227241013254) (lf 179227241013254)) (node (lf 7315726437) (lf 82472767504396) (lf 7315726437) (lf 7315726437))) (node (node (lf 936845489248256140) (lf 3539297) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 7583703085) (lf 7896026214343152943150) (lf 7583703085) (lf 7583703085)) (node (lf 16040681671) (lf 747687708499165220) (lf 16040681671) (lf 16040681671)) (node (lf 13429734148749316948012) (lf 96766955749396) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 118209782161559) (lf 8855211853688846254096) (lf 118209782161559) (lf 118209782161559)) (node (lf 93694038668630720082395158) (lf 116561923440716) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002018649834406036) (lf 972878684984377400) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057660081) (lf 129754184122416) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 13355786375) (lf 3162371) (lf 8560118003799113007142) (lf 13355786375)) (node (lf 125356406513796) (lf 6420178592157042720796) (lf 125356406513796) (lf 125356406513796)) (node (lf 4362592311) (lf 1130534357749841932) (lf 4362592311) (lf 4362592311)) (node (lf 15101305037) (lf 101164197019656) (lf 15101305037) (lf 15101305037))) (node (node (lf 9961376916589078724614) (lf 3424567) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 6936768500368374268044) (lf 100066161770526) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027382921) (lf 891797948437413910) (lf 14027382921) (lf 14027382921)) (node (lf 15906676901) (lf 8560027917512914272268) (lf 15906676901) (lf 15906676901))) (node (node (lf 46731190509587) (lf 3285391) (lf 46731190509587) (lf 46731190509587)) (node (lf 132503030833297) (lf 123156980039726) (lf 132503030833297) (lf 132503030833297)) (node (lf 1513262256791060496) (lf 1130500274633703462) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 1957999) (lf 91269531746326) (lf 1957999) (lf 1957999))) (node (node (lf 31337759301653) (lf 105562780467216) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653869361651925142) (lf 131955757547606) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164759) (lf 1130517868833275972) (lf 135804116164759) (lf 135804116164759)) (node (lf 16309182643) (lf 135253084520516) (lf 16309182643) (lf 16309182643))))) (node (node (node (node (lf 155655) (lf 13798700558169410289718) (lf 130857453863016) (lf 155655)) (node (lf 119309428007049) (lf 86871619387416) (lf 119309428007049) (lf 119309428007049)) (node (lf 12416639129) (lf 1130504670667014152) (lf 12416639129) (lf 12416639129)) (node (lf 15101272279) (lf 1130537660177088582) (lf 15101272279) (lf 15101272279))) (node (node (lf 1006739467) (lf 3244301) (lf 8781695110963702595632) (lf 1006739467)) (node (lf 7046897703) (lf 98966515908636) (lf 7046897703) (lf 7046897703)) (node (lf 11806492703664571351088) (lf 1130522263255973902) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 106390194929471084095537232) (lf 6789149491433807593480) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 1187857) (lf 3260743) (lf 1187857) (lf 1187857)) (node (lf 131403519221927) (lf 7527055302971760164908) (lf 131403519221927) (lf 131403519221927)) (node (lf 1663051) (lf 16845684774) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 107761669537806) (lf 16040911047) (lf 16040911047))) (node (node (lf 99516071190661) (lf 6641512492847125954576) (lf 99516071190661) (lf 99516071190661)) (node (lf 64325255864341) (lf 8855355989767643299894) (lf 64325255864341) (lf 64325255864341)) (node (lf 16174948497) (lf 1153059504457252902) (lf 16174948497) (lf 16174948497)) (node (lf 70926084202577) (lf 8707836062781040951318) (lf 70926084202577) (lf 70926084202577)))) (node (node (node (lf 2483134469) (lf 16577798361) (lf 9002758795676143108132) (lf 2483134469)) (node (lf 10478164998020038606860) (lf 98966247473176) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548459) (lf 1107970729612066824) (lf 1548459) (lf 1548459)) (node (lf 761931) (lf 1098997066737025112) (lf 761931) (lf 761931))) (node (node (lf 81000833945388945089052676) (lf 3424537) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11611234443) (lf 116558702215196) (lf 11611234443) (lf 11611234443)) (node (lf 14295867589) (lf 828747553519894548) (lf 14295867589) (lf 14295867589)) (node (lf 876647) (lf 7969876220142187741192) (lf 876647) (lf 876647))) (node (node (lf 97316511015053) (lf 3211609) (lf 97316511015053) (lf 97316511015053)) (node (lf 1450033) (lf 112161729380396) (lf 1450033) (lf 1450033)) (node (lf 130306960629957) (lf 15570526312) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976939) (lf 9445471634152094990350) (lf 7449976939) (lf 7449976939))) (node (node (lf 47832447000599) (lf 6420178585559972954128) (lf 47832447000599) (lf 47832447000599)) (node (lf 134702322458773) (lf 7896161332227578953792) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632900) (lf 1098975076504469552) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419363565) (lf 107763280150566) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 1006706695) (lf 1108019664322756792) (lf 9445705833427346587684) (lf 1006706695)) (node (lf 999903581552459918) (lf 8855392002071987912728) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362575917) (lf 882790748511567884) (lf 4362575917) (lf 4362575917)) (node (lf 1728667) (lf 1153059509289091182) (lf 1728667) (lf 1728667))) (node (node (lf 112711552835717) (lf 3375401) (lf 112711552835717) (lf 112711552835717)) (node (lf 95119232770189) (lf 7084333437505344225310) (lf 95119232770189) (lf 95119232770189)) (node (lf 1892551) (lf 1107970730417373204) (lf 1892551) (lf 1892551)) (node (lf 7852630117) (lf 101164465455116) (lf 7852630117) (lf 7852630117))) (node (node (lf 1543675923) (lf 3211625) (lf 1543675923) (lf 1543675923)) (node (lf 4362477585) (lf 8855301942174068244526) (lf 4362477585) (lf 4362477585)) (node (lf 1071978771065159878) (lf 882795697320525860) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 132507057873069) (lf 118757188632596) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 100615985488007) (lf 7527055287578597376016) (lf 100615985488007) (lf 100615985488007)) (node (lf 105015777091751) (lf 131955086458956) (lf 105015777091751) (lf 105015777091751)) (node (lf 1761367) (lf 1130533261190987832) (lf 1761367) (lf 1761367)) (node (lf 141303419117745) (lf 107764488110136) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 11208417415) (lf 3227907) (lf 7969930279830390702118) (lf 11208417415)) (node (lf 10847144912193109417990) (lf 7526983236581629083676) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 4228309023) (lf 1153006726154289164) (lf 4228309023) (lf 4228309023)) (node (lf 14832738461) (lf 118756383326216) (lf 14832738461) (lf 14832738461))) (node (node (lf 96216999387275) (lf 3375425) (lf 96216999387275) (lf 96216999387275)) (node (lf 8707709974640019669132) (lf 105563719991326) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564335813) (lf 1130522263792844822) (lf 14564335813) (lf 14564335813)) (node (lf 9003074085041038983332) (lf 7969741114352389636108) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 29139004465157) (lf 3228021) (lf 29139004465157) (lf 29139004465157)) (node (lf 1080961229026328720) (lf 100067638165556) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 15101206733) (lf 1130511269750145062) (lf 15101206733) (lf 15101206733)) (node (lf 1648378493627318318) (lf 114359276273686) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 48932092846103) (lf 112159850332176) (lf 48932092846103) (lf 48932092846103)) (node (lf 1515577) (lf 698134917183275016) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571222) (lf 1130531062973005892) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1675403390463279156) (lf 135253218738246) (lf 1675403390463279156) (lf 1675403390463279156))))) (node (node (node (node (lf 1138821) (lf 16577880247) (lf 140753327095916) (lf 1138821)) (node (lf 7969822186296669536392) (lf 7895981166252251250712) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953526425) (lf 1130512367248523272) (lf 12953526425) (lf 12953526425)) (node (lf 14564384921) (lf 1130531063778312272) (lf 14564384921) (lf 14564384921))) (node (node (lf 13624254603) (lf 3408145) (lf 8560262128882793775160) (lf 13624254603)) (node (lf 7046832165) (lf 7527136358968959959068) (lf 7046832165) (lf 7046832165)) (node (lf 869299194305118384) (lf 1071941932995690510) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 12987084341976450662480) (lf 8707610875103090622472) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 26939175854089) (lf 3391821) (lf 26939175854089) (lf 26939175854089)) (node (lf 96218744414351) (lf 7822230229749414133804) (lf 96218744414351) (lf 96218744414351)) (node (lf 13758980235) (lf 12349300792) (lf 13758980235) (lf 13758980235)) (node (lf 15503777959) (lf 127552879132686) (lf 15503777959) (lf 15503777959))) (node (node (lf 117108525670533) (lf 7822104113566684741648) (lf 117108525670533) (lf 117108525670533)) (node (lf 93091568025198314593337364) (lf 116560447045686) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150867) (lf 1130511270421233712) (lf 14430150867) (lf 14430150867)) (node (lf 62129722695761) (lf 107763145932836) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 4630814725) (lf 17248985305) (lf 7969786163542802956324) (lf 4630814725)) (node (lf 990878240020267148) (lf 100065759117336) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564843) (lf 1130481581190922252) (lf 1564843) (lf 1564843)) (node (lf 104576584825608356753915930) (lf 1130533264412213352) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 112709673787531) (lf 3473693) (lf 112709673787531) (lf 112709673787531)) (node (lf 1053937981860438154) (lf 131951865233436) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14295801989) (lf 891797948303196180) (lf 14295801989) (lf 14295801989)) (node (lf 1892581) (lf 8707836055084459556872) (lf 1892581) (lf 1892581))) (node (node (lf 114910844559503) (lf 3391835) (lf 114910844559503) (lf 114910844559503)) (node (lf 62125695688749) (lf 117659287601196) (lf 62125695688749) (lf 62125695688749)) (node (lf 8117504253868195217548) (lf 15973179502) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943819) (lf 7231952417295469838350) (lf 16040943819) (lf 16040943819))) (node (node (lf 87421443301523) (lf 7822131135164449013776) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002839869819446395028) (lf 117660629778496) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470319301) (lf 1153018272033013808) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507192074417) (lf 129753513033766) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 1543626759) (lf 2056427) (lf 9445795905419894161444) (lf 1543626759)) (node (lf 10773348927599370608644) (lf 8855401009271242670104) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 4094009373) (lf 1130517865075179532) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 78074452492296) (lf 1810525) (lf 1810525))) (node (node (lf 7527046280383705464964) (lf 3457325) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 6715425577628246376478) (lf 97318390243469) (lf 97318390243469)) (node (lf 15503909063) (lf 747682760361295894) (lf 15503909063) (lf 15503909063)) (node (lf 7852564517) (lf 118756651761676) (lf 7852564517) (lf 7852564517))) (node (node (lf 12013723795) (lf 3178861) (lf 12013723795) (lf 12013723795)) (node (lf 106114751783085) (lf 8855355985369596788782) (lf 106114751783085) (lf 106114751783085)) (node (lf 1071978771065127054) (lf 1044925283906158628) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 132507057627309) (lf 140747421515796) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 6715326495144419672198) (lf 98965710602256) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 100617327796375) (lf 117661971955796) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254295) (lf 1130537659237564472) (lf 65426915254295) (lf 65426915254295)) (node (lf 9445818464107209818288) (lf 129754720993336) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 1122313) (lf 3326211) (lf 9445777892120896274470) (lf 1122313)) (node (lf 126456052433063) (lf 6641602571436743295004) (lf 126456052433063) (lf 126456052433063)) (node (lf 12953575583) (lf 1130485979371716622) (lf 12953575583) (lf 12953575583)) (node (lf 6510338079) (lf 135249057988616) (lf 6510338079) (lf 6510338079))) (node (node (lf 9731956871) (lf 3506497) (lf 9731956871) (lf 9731956871)) (node (lf 61026184060967) (lf 112160789856286) (lf 61026184060967) (lf 61026184060967)) (node (lf 14564237449) (lf 1130534358420930582) (lf 14564237449) (lf 14564237449)) (node (lf 7047274567) (lf 7969822179145682452492) (lf 7047274567) (lf 7047274567))) (node (node (lf 83418980840616371656237074) (lf 3211639) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1466419) (lf 112162266251316) (lf 1466419) (lf 1466419)) (node (lf 1974481) (lf 1130517866820010022) (lf 1974481) (lf 1974481)) (node (lf 132507192058031) (lf 134150485868566) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 48932092846089) (lf 116557896908816) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362543159) (lf 698139315229851656) (lf 4362543159) (lf 4362543159)) (node (lf 1777753) (lf 1098986071620747332) (lf 1777753) (lf 1777753)) (node (lf 16443662549) (lf 129756331606096) (lf 16443662549) (lf 16443662549))))) (node (node (node (node (lf 1204363) (lf 1112522164304265398) (lf 140753863966836) (lf 1204363)) (node (lf 253979) (lf 7084333434206809341976) (lf 253979) (lf 253979)) (node (lf 499755) (lf 1130522262853320712) (lf 499755) (lf 499755)) (node (lf 1777877) (lf 1107999867945271376) (lf 1777877) (lf 1777877))) (node (node (lf 1155085) (lf 3522833) (lf 8707836094666878156880) (lf 1155085)) (node (lf 3825606665) (lf 105563585773596) (lf 3825606665) (lf 3825606665)) (node (lf 1153027620231119024) (lf 698140415546802196) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1013431976714764496) (lf 7969786148149640167432) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 44531361882121) (lf 3244369) (lf 44531361882121) (lf 44531361882121)) (node (lf 131403384938639) (lf 7896026213243641315372) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388921925) (lf 13288824902) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175145191) (lf 6125057700878335901710) (lf 16175145191) (lf 16175145191))) (node (node (lf 7822122132367603810436) (lf 5829873768000938803216) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702322573477) (lf 117659958689846) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430134419) (lf 1130517867491098672) (lf 14430134419) (lf 14430134419)) (node (lf 70926084153425) (lf 127554355527716) (lf 70926084153425) (lf 70926084153425)))) (node (node (node (lf 13221568645) (lf 16443449529) (lf 8560118002699601379364) (lf 13221568645)) (node (lf 1302559) (lf 8265006119719660945432) (lf 1302559) (lf 1302559)) (node (lf 1466523) (lf 10403020812) (lf 1466523) (lf 1466523)) (node (lf 2056413) (lf 1108013062084804712) (lf 2056413) (lf 2056413))) (node (node (lf 86321394720901) (lf 3408159) (lf 86321394720901) (lf 86321394720901)) (node (lf 59926672416781) (lf 6641602572536254922782) (lf 59926672416781) (lf 59926672416781)) (node (lf 1026937276964839556) (lf 1130522263658627092) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1990887) (lf 78074720927756) (lf 1990887) (lf 1990887))) (node (node (lf 114910844559497) (lf 3440993) (lf 114910844559497) (lf 114910844559497)) (node (lf 62126769446959) (lf 1409068) (lf 62126769446959) (lf 62126769446959)) (node (lf 8707854109071898083468) (lf 16510050422) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129722466349) (lf 82473304375316) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 100615985504407) (lf 6641602564839673528336) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339772698647) (lf 131954281152576) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510330671253) (lf 891813891691561016) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507057856721) (lf 107763951239216) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 4765048839) (lf 17248952545) (lf 8560081975002093977638) (lf 4765048839)) (node (lf 125906229436549) (lf 131951596797976) (lf 125906229436549) (lf 125906229436549)) (node (lf 12685058221) (lf 1130531059214909452) (lf 12685058221) (lf 12685058221)) (node (lf 6241820749) (lf 8707538817509052563464) (lf 6241820749) (lf 6241820749))) (node (node (lf 1171471) (lf 3391797) (lf 1171471) (lf 1171471)) (node (lf 103915460010125) (lf 98966650126366) (lf 103915460010125) (lf 103915460010125)) (node (lf 15637995717) (lf 828747553654112278) (lf 15637995717) (lf 15637995717)) (node (lf 15638241477) (lf 140746884644876) (lf 15638241477) (lf 15638241477))) (node (node (lf 1220629) (lf 3342701) (lf 1220629) (lf 1220629)) (node (lf 132504104607919) (lf 116559910174766) (lf 132504104607919) (lf 132504104607919)) (node (lf 53331750395921) (lf 1098968479434702884) (lf 53331750395921) (lf 53331750395921)) (node (lf 8855504637150434525356) (lf 8707601874500905631764) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7896026205551489900678) (lf 100065222246416) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135802505322663) (lf 1736788) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215151126) (lf 1153059505665212472) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986913395) (lf 118760409858116) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 9731907719) (lf 3514795) (lf 9445624775231123537968) (lf 9731907719)) (node (lf 3288653861) (lf 94568469331996) (lf 3288653861) (lf 3288653861)) (node (lf 864796144030826654) (lf 792718756098211854) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101321375) (lf 6789140484234552836104) (lf 15101321375) (lf 15101321375))) (node (node (lf 96217938911371) (lf 3195205) (lf 96217938911371) (lf 96217938911371)) (node (lf 91277957880799342247591950) (lf 8265105202209998159902) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 15638077577) (lf 1130538756467507222) (lf 15638077577) (lf 15638077577)) (node (lf 7986798663) (lf 7969930265536739541004) (lf 7986798663) (lf 7986798663))) (node (node (lf 99516071190675) (lf 3449251) (lf 99516071190675) (lf 99516071190675)) (node (lf 16308936883) (lf 117659824472116) (lf 16308936883) (lf 16308936883)) (node (lf 16174948497) (lf 1130531060959739942) (lf 16174948497) (lf 16174948497)) (node (lf 1080995317913796782) (lf 7969732112650693017622) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10330573028832560988168) (lf 131951059927056) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953542169) (lf 10402988040) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287332377) (lf 1153059506470518852) (lf 53332287332377) (lf 53332287332377)) (node (lf 16443547829) (lf 140751448047696) (lf 16443547829) (lf 16443547829)))))) (node (node (node (node (node (lf 90117) (lf 1684411689229664342) (lf 135254426697816) (lf 90117)) (node (lf 101715094462601) (lf 7895918115857467949080) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416639157) (lf 792718755695558664) (lf 12416639157) (lf 12416639157)) (node (lf 14564384981) (lf 1130533262130511942) (lf 14564384981) (lf 14564384981))) (node (node (lf 10268844169) (lf 3260681) (lf 8560262124484747264048) (lf 10268844169)) (node (lf 3288653833) (lf 95667980976156) (lf 3288653833) (lf 3288653833)) (node (lf 11806492703664705601592) (lf 1130511268139532302) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 53332690018385) (lf 9002749773083725561864) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 11745222791) (lf 3162439) (lf 11745222791) (lf 11745222791)) (node (lf 131403519221931) (lf 131951999451166) (lf 131403519221931) (lf 131403519221931)) (node (lf 1044953874094915720) (lf 16845668388) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 15638257863) (lf 90169483231246) (lf 15638257863) (lf 15638257863))) (node (node (lf 86321931657349) (lf 3277185) (lf 86321931657349) (lf 86321931657349)) (node (lf 1482805) (lf 8265006136212335362102) (lf 1482805) (lf 1482805)) (node (lf 132505178579089) (lf 1107976778201088038) (lf 132505178579089) (lf 132505178579089)) (node (lf 70926084202601) (lf 7969786155846221561878) (lf 70926084202601) (lf 70926084202601)))) (node (node (node (lf 2483101701) (lf 17249001705) (lf 7969741127546529169444) (lf 2483101701)) (node (lf 1286173) (lf 95667712540696) (lf 1286173) (lf 1286173)) (node (lf 94905178124558540946620442) (lf 1130534357481406472) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101272217) (lf 1130533263338471512) (lf 15101272217) (lf 15101272217))) (node (node (lf 42334217707533) (lf 3277079) (lf 42334217707533) (lf 42334217707533)) (node (lf 10920940896786848186376) (lf 112160655638556) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 1459221259950268420) (lf 1130494775867523092) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 843877) (lf 8707691939896383438856) (lf 843877) (lf 843877))) (node (node (lf 10035389090457605750792) (lf 3408215) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 8781505959783715651726) (lf 7822338316140471222316) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114947084) (lf 16846028880) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1908965) (lf 8560027918612425900046) (lf 1908965) (lf 1908965))) (node (node (lf 1237015) (lf 85771570872336) (lf 1237015) (lf 1237015)) (node (lf 134702591025301) (lf 7822338327135587500096) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972254741) (lf 1130533260654116912) (lf 48933972254741) (lf 48933972254741)) (node (lf 111225898279995991730552880) (lf 140748495257636) (lf 111225898279995991730552880) (lf 111225898279995991730552880)))) (node (node (node (lf 13221666949) (lf 1153056760913527000) (lf 8781532974780047196196) (lf 13221666949)) (node (lf 855771350710796430) (lf 112160387203096) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9224227824150015983770) (lf 1130500272888872972) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826971) (lf 1153059509154873452) (lf 1826971) (lf 1826971))) (node (node (lf 112711552868493) (lf 3309861) (lf 112711552868493) (lf 112711552868493)) (node (lf 90673421238059478307602444) (lf 94568603549726) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1468229559387742214) (lf 1130534358286712852) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 7852597349) (lf 90169349013516) (lf 7852597349) (lf 7852597349))) (node (node (lf 936845489248256136) (lf 3162467) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 35737416605713) (lf 100067235512366) (lf 35737416605713) (lf 35737416605713)) (node (lf 13624729743) (lf 747687706351681572) (lf 13624729743) (lf 13624729743)) (node (lf 13429720636300764741676) (lf 101165002326036) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 100615985488019) (lf 94567664025616) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104730989123407855654) (lf 117661435084876) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9002984002601856041108) (lf 1130522266074546232) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419314385) (lf 130853695766576) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 10134610055) (lf 3187075) (lf 8707691956389057855526) (lf 10134610055)) (node (lf 1026919682631049348) (lf 6641539521041959993372) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 4362592303) (lf 1098963530625744908) (lf 4362592303) (lf 4362592303)) (node (lf 15101304989) (lf 107761266884616) (lf 15101304989) (lf 15101304989))) (node (node (lf 9961448974183116652550) (lf 3359035) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8707709976289488486564) (lf 7527136360068471586846) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15638143175) (lf 936833944711200790) (lf 15638143175) (lf 15638143175)) (node (lf 16443547845) (lf 9445471633052583362572) (lf 16443547845) (lf 16443547845))) (node (node (lf 29139004497941) (lf 3457393) (lf 29139004497941) (lf 29139004497941)) (node (lf 132504104607889) (lf 131953073193006) (lf 132504104607889) (lf 132504104607889)) (node (lf 1513271052884082704) (lf 828753601303609382) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 62129856929839) (lf 96767089967126) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 48929945346069) (lf 7822338300747308433424) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076626847213796245654) (lf 1753174) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 972885282054144068) (lf 135804116066455) (lf 135804116066455)) (node (lf 9224480056519836713138) (lf 140750642741316) (lf 9224480056519836713138) (lf 9224480056519836713138))))) (node (node (node (node (lf 155659) (lf 1684411688424226870) (lf 135255500439656) (lf 155659)) (node (lf 828746454143238280) (lf 7084324427007554584600) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288703129) (lf 882790748243132424) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101272279) (lf 972891879123910736) (lf 15101272279) (lf 15101272279))) (node (node (lf 5033287691) (lf 3162383) (lf 8781713125362212110384) (lf 5033287691)) (node (lf 7046750217) (lf 98966515908636) (lf 7046750217) (lf 7046750217)) (node (lf 106115691389105) (lf 1044920335231418382) (lf 106115691389105) (lf 106115691389105)) (node (lf 12986944728738600517712) (lf 7231871349203642138632) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9346855575561) (lf 3293511) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015240155279) (lf 8855220876281263800364) (lf 105015240155279) (lf 105015240155279)) (node (lf 1486246156249423882) (lf 11812429872) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 16040911015) (lf 108861181181966) (lf 16040911015) (lf 16040911015))) (node (node (lf 117108257235077) (lf 6715299469142098378768) (lf 117108257235077) (lf 117108257235077)) (node (lf 64324987297813) (lf 112162400469046) (lf 64324987297813) (lf 64324987297813)) (node (lf 132506252353681) (lf 828759098861748272) (lf 132506252353681) (lf 132506252353681)) (node (lf 70926084202545) (lf 91270471270436) (lf 70926084202545) (lf 70926084202545)))) (node (node (node (lf 4630618117) (lf 16577798329) (lf 9445480653445977653284) (lf 4630618117)) (node (lf 85837127663780156267462668) (lf 7822239225953552613400) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548443) (lf 1130538755527983112) (lf 1548443) (lf 1548443)) (node (lf 778315) (lf 1130537661385048152) (lf 778315) (lf 778315))) (node (node (lf 81000834017446539126980612) (lf 3375389) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15772000427) (lf 8855401011470265925660) (lf 15772000427) (lf 15772000427)) (node (lf 15369609413) (lf 1130504671472320532) (lf 15369609413) (lf 15369609413)) (node (lf 942183) (lf 7969885227341442498568) (lf 942183) (lf 942183))) (node (node (lf 114908697059469) (lf 3277145) (lf 114908697059469) (lf 114908697059469)) (node (lf 3288719405) (lf 112161729380396) (lf 3288719405) (lf 3288719405)) (node (lf 121509793800333) (lf 16846225512) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040960235) (lf 7231871352502177021966) (lf 16040960235) (lf 16040960235))) (node (node (lf 30238650327059) (lf 6641539514444890226704) (lf 30238650327059) (lf 30238650327059)) (node (lf 6936804533563976614036) (lf 116561118134336) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762089264516544363790356) (lf 1130537658700693552) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107217) (lf 114360350015526) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 1543577607) (lf 1153056760108089528) (lf 8781695104366632828964) (lf 1543577607)) (node (lf 8191210140077751713934) (lf 116558433779736) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575901) (lf 891797947766325260) (lf 4362575901) (lf 4362575901)) (node (lf 2056395) (lf 1153059509691744372) (lf 2056395) (lf 2056395))) (node (node (lf 112711552966797) (lf 3506473) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739125925) (lf 7822203200455068467230) (lf 130303739125925) (lf 130303739125925)) (node (lf 1630343) (lf 1153059503249293332) (lf 1630343) (lf 1630343)) (node (lf 7315693637) (lf 107761535320076) (lf 7315693637) (lf 7315693637))) (node (node (lf 10134659219) (lf 3228009) (lf 10134659219) (lf 10134659219)) (node (lf 7583834161) (lf 105564793733166) (lf 7583834161) (lf 7583834161)) (node (lf 999913480043151502) (lf 891802896575283236) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 130307900154029) (lf 129752305074196) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118208171532423) (lf 8855220860888101011472) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107859607) (lf 1671244) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106587159) (lf 1071957876786708536) (lf 48934106587159) (lf 48934106587159)) (node (lf 9445818464107210014928) (lf 114361557975096) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 13355901063) (lf 3260675) (lf 9445669805729839185958) (lf 13355901063)) (node (lf 100617059360903) (lf 8855148809891132719132) (lf 100617059360903) (lf 100617059360903)) (node (lf 4228243487) (lf 1153059502712422412) (lf 4228243487) (lf 4228243487)) (node (lf 1008927826794610844) (lf 127552476479496) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 9731956875) (lf 3408193) (lf 9731956875) (lf 9731956875)) (node (lf 8707709976289488437388) (lf 7896125284738862252062) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15638077637) (lf 1044920335768289302) (lf 15638077637) (lf 15638077637)) (node (lf 1892455) (lf 9002758782482003574796) (lf 1892455) (lf 1892455))) (node (node (lf 46731190509573) (lf 3277173) (lf 46731190509573) (lf 46731190509573)) (node (lf 8855301943827497320592) (lf 100067638165556) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16174948557) (lf 891803996086911014) (lf 16174948557) (lf 16174948557)) (node (lf 16175194347) (lf 118757322850326) (lf 16175194347) (lf 16175194347))) (node (node (lf 31337759285257) (lf 112159850332176) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558581) (lf 1130480481410842632) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076770979996205891734) (lf 1130533261996294212) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1675403390463148084) (lf 140750776959046) (lf 1675403390463148084) (lf 1675403390463148084))))) (node (node (node (node (lf 1204357) (lf 16577781975) (lf 135255903092846) (lf 1204357)) (node (lf 972878684850667656) (lf 8855211858086892765208) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 864792845495992472) (lf 936833943771676680) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101272277) (lf 1130533262801600592) (lf 15101272277) (lf 15101272277))) (node (node (lf 11476787339) (lf 3440913) (lf 9445777902016500924472) (lf 11476787339)) (node (lf 3825508361) (lf 7822284264148849655836) (lf 3825508361) (lf 3825508361)) (node (lf 9445602264933595545776) (lf 1130534357884059662) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 12987084341976316444752) (lf 9002758780282980319240) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 44531361898505) (lf 3490125) (lf 44531361898505) (lf 44531361898505)) (node (lf 131403384971431) (lf 8855247897879028072492) (lf 131403384971431) (lf 131403384971431)) (node (lf 1925323) (lf 16845832248) (lf 1925323) (lf 1925323)) (node (lf 9076870068535266164902) (lf 129751902421006) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117110136348821) (lf 7895891089861657165840) (lf 117110136348821) (lf 117110136348821)) (node (lf 101716973740197) (lf 116560447045686) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309199059) (lf 891809493645049904) (lf 16309199059) (lf 16309199059)) (node (lf 62129722695729) (lf 108862657576996) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 9463472261) (lf 17248985273) (lf 8560081973902582349860) (lf 9463472261)) (node (lf 990895282651873428) (lf 100065759117336) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564827) (lf 698139315498287116) (lf 1564827) (lf 1564827)) (node (lf 1827037) (lf 1071984265065775208) (lf 1827037) (lf 1827037))) (node (node (lf 95118293049483) (lf 3490077) (lf 95118293049483) (lf 95118293049483)) (node (lf 1417261) (lf 131951865233436) (lf 1417261) (lf 1417261)) (node (lf 15369543813) (lf 1130512368053829652) (lf 15369543813) (lf 15369543813)) (node (lf 1925349) (lf 9002983960264349253640) (lf 1925349) (lf 1925349))) (node (node (lf 97316510998665) (lf 3318163) (lf 97316510998665) (lf 97316510998665)) (node (lf 4362477615) (lf 117659287601196) (lf 4362477615) (lf 4362477615)) (node (lf 8707800064226900869260) (lf 16846274670) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943787) (lf 7969822180245194080270) (lf 16040943787) (lf 16040943787))) (node (node (lf 100615582834835) (lf 86871082516496) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857884217955877012) (lf 117660629778496) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 117112149942421) (lf 1153059505128341552) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303419363537) (lf 135251071254566) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 2617368583) (lf 2105473) (lf 6789194543922755797030) (lf 2617368583)) (node (lf 99517413499013) (lf 117657945423896) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559221) (lf 972862741059141644) (lf 12953559221) (lf 12953559221)) (node (lf 6510321749) (lf 81372987424776) (lf 6510321749) (lf 6510321749))) (node (node (lf 7527046286980976582794) (lf 3506477) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130304007577765) (lf 7527082316872943042590) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430036103) (lf 1130494776001740822) (lf 14430036103) (lf 14430036103)) (node (lf 6778560549) (lf 127552744914956) (lf 6778560549) (lf 6778560549))) (node (node (lf 14161207443) (lf 3195245) (lf 14161207443) (lf 14161207443)) (node (lf 97318524526737) (lf 112161863598126) (lf 97318524526737) (lf 97318524526737)) (node (lf 1071978770662473870) (lf 1062939682415673380) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 130307497500845) (lf 6789140490831622602772) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7895918115861830975622) (lf 7084369458605781860368) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135801968418983) (lf 117661971955796) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426780905495) (lf 1107986673805738040) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445818464106941382832) (lf 135252279214136) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 1677860873) (lf 3350935) (lf 7969822198936891752496) (lf 1677860873)) (node (lf 126455515504774) (lf 7527046286976412385308) (lf 126455515504774) (lf 126455515504774)) (node (lf 12819292335) (lf 10403037198) (lf 12819292335) (lf 12819292335)) (node (lf 6376054815) (lf 140746616209416) (lf 6376054815) (lf 6376054815))) (node (node (lf 96217938927759) (lf 3522881) (lf 96217938927759) (lf 96217938927759)) (node (lf 61026184060943) (lf 7896161313535881281566) (lf 61026184060943) (lf 61026184060943)) (node (lf 15637979273) (lf 1098963531296833558) (lf 15637979273) (lf 15637979273)) (node (lf 7047274535) (lf 9002839847275296391180) (lf 7047274535) (lf 7047274535))) (node (node (lf 83418980840614172431630340) (lf 3252619) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3691421747) (lf 112162266251316) (lf 3691421747) (lf 3691421747)) (node (lf 1712273) (lf 972868789379727398) (lf 1712273) (lf 1712273)) (node (lf 16175194287) (lf 135249997512726) (lf 16175194287) (lf 16175194287))) (node (node (lf 10330428896601853558792) (lf 117657408552976) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953558553) (lf 1130484879457419272) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287348821) (lf 1130537660042870852) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443662517) (lf 130855843250256) (lf 16443662517) (lf 16443662517))))) (node (node (node (node (lf 80273610948740) (lf 17249001717) (lf 140753998184566) (lf 80273610948740)) (node (lf 1286299) (lf 7527055291976643887128) (lf 1286299) (lf 1286299)) (node (lf 1007677) (lf 1044920334828765192) (lf 1007677) (lf 1007677)) (node (lf 14564368537) (lf 1130538760359821392) (lf 14564368537) (lf 14564368537))) (node (node (lf 15944059559947) (lf 3178773) (lf 8707908152260916215888) (lf 15944059559947)) (node (lf 7046897713) (lf 7822338307344378200092) (lf 7046897713) (lf 7046897713)) (node (lf 1153027620096901296) (lf 1130485979774369812) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1153045214564942040) (lf 8560081958509419560968) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 44533509398541) (lf 3391829) (lf 44533509398541) (lf 44533509398541)) (node (lf 131404458745999) (lf 100067101294636) (lf 131404458745999) (lf 131404458745999)) (node (lf 59928820162629) (lf 16845946950) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175145191) (lf 6789140487533087719438) (lf 16175145191) (lf 16175145191))) (node (node (lf 7822230220957885309074) (lf 6346382602065745772560) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 103916265447589) (lf 123157516910646) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309182611) (lf 972874286937866288) (lf 16309182611) (lf 16309182611)) (node (lf 70926084153393) (lf 129753378816036) (lf 70926084153393) (lf 70926084153393)))) (node (node (node (lf 10000375941) (lf 17248887001) (lf 8707691955289546227748) (lf 10000375941)) (node (lf 10551960965571011592206) (lf 8855301930079440338968) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 2056371) (lf 738675560435449868) (lf 2056371) (lf 2056371)) (node (lf 1810587) (lf 1130538761970434152) (lf 1810587) (lf 1810587))) (node (node (lf 95117487743109) (lf 3440927) (lf 95117487743109) (lf 95117487743109)) (node (lf 90671650296583557193433100) (lf 6715389548831227346974) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1630279) (lf 1044920335634071572) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 6051171644292049518604) (lf 1990891) (lf 1990891))) (node (node (lf 792713258540826760) (lf 3473761) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 62125695688721) (lf 98967723868206) (lf 62125695688721) (lf 62125695688721)) (node (lf 16040730823) (lf 16846340214) (lf 16040730823) (lf 16040730823)) (node (lf 13429734148749317144652) (lf 8707538824106122330132) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 118208171548823) (lf 7084324422609508073488) (lf 118208171548823) (lf 118208171548823)) (node (lf 65424767508519) (lf 1572928) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470204565) (lf 1130512370469748792) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057856689) (lf 114361021104176) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 9597689991) (lf 17248952513) (lf 9445525690541763067942) (lf 9597689991)) (node (lf 98967590576260) (lf 131951596797976) (lf 98967590576260) (lf 98967590576260)) (node (lf 12685058205) (lf 1062934733606715404) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 90169080578056) (lf 6241820701) (lf 6241820701))) (node (node (lf 25840603766799) (lf 3424565) (lf 25840603766799) (lf 25840603766799)) (node (lf 130304812884133) (lf 8264961087021922041886) (lf 130304812884133) (lf 130304812884133)) (node (lf 13356277897) (lf 1130504671606538262) (lf 13356277897) (lf 13356277897)) (node (lf 15638241445) (lf 6789140486433576091660) (lf 15638241445) (lf 15638241445))) (node (node (lf 15944596496403) (lf 3162479) (lf 15944596496403) (lf 15944596496403)) (node (lf 132503030849681) (lf 116559910174766) (lf 132503030849681) (lf 132503030849681)) (node (lf 62127843418129) (lf 1107975678689460260) (lf 62127843418129) (lf 62127843418129)) (node (lf 1080994218401956012) (lf 9002749779680795328532) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 7896026205551422750854) (lf 7822284257551779889168) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135801968320663) (lf 8855446079352376918102) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215052822) (lf 891820488761327684) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577896691) (lf 127556503011396) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 10268778631) (lf 3547567) (lf 8560226095687728234544) (lf 10268778631)) (node (lf 3825524773) (lf 94568469331996) (lf 3825524773) (lf 3825524773)) (node (lf 1581121) (lf 1130500273023090702) (lf 1581121) (lf 1581121)) (node (lf 1827031) (lf 7231862342004387381256) (lf 1827031) (lf 1827031))) (node (node (lf 10671480971) (lf 3227973) (lf 10671480971) (lf 10671480971)) (node (lf 91277957943850287122169870) (lf 8855401012569777553438) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15638143113) (lf 1153059503383511062) (lf 15638143113) (lf 15638143113)) (node (lf 7986798631) (lf 8707836057283482812428) (lf 7986798631) (lf 7986798631))) (node (node (lf 117108257235091) (lf 3187075) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282388627) (lf 117659824472116) (lf 12282388627) (lf 12282388627)) (node (lf 15101206733) (lf 1130533259983028262) (lf 15101206733) (lf 15101206733)) (node (lf 1974385) (lf 8707601875600417259542) (lf 1974385) (lf 1974385))) (node (node (lf 10330573028832560971784) (lf 1179664) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 3825639449) (lf 16845438984) (lf 3825639449) (lf 3825639449)) (node (lf 1549291054346977364) (lf 1130517868967493702) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16443416757) (lf 127557845188696) (lf 16443416757) (lf 16443416757)))))) (node (node (node (node (node (lf 155653) (lf 1684411689229664310) (lf 140751984918616) (lf 155653)) (node (lf 119307280507017) (lf 8264852997332330070040) (lf 119307280507017) (lf 119307280507017)) (node (lf 106115288719513) (lf 1130500272620437512) (lf 106115288719513) (lf 106115288719513)) (node (lf 14564384981) (lf 1071965573368102982) (lf 14564384981) (lf 14564384981))) (node (node (lf 684626317392527492) (lf 3326217) (lf 9445705840024416354352) (lf 684626317392527492)) (node (lf 7046832167) (lf 95667980976156) (lf 7046832167) (lf 7046832167)) (node (lf 11806492703664705601584) (lf 1130512367651176462) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 70925010329689) (lf 9445471630853560107016) (lf 70925010329689) (lf 70925010329689))) (node (node (lf 11745353871) (lf 3211591) (lf 11745353871) (lf 11745353871)) (node (lf 105015240155303) (lf 1294366) (lf 105015240155303) (lf 105015240155303)) (node (lf 1044953874766020744) (lf 11141341222) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 15638257831) (lf 91268994875406) (lf 15638257831) (lf 15638257831))) (node (node (lf 99516339658901) (lf 5756068777307456864272) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339638464533) (lf 105565330604086) (lf 31339638464533) (lf 31339638464533)) (node (lf 16175079633) (lf 1130538757541249062) (lf 16175079633) (lf 16175079633)) (node (lf 62129856913489) (lf 9445525681745670045718) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 4630585349) (lf 17249001689) (lf 8560036937906308562980) (lf 4630585349)) (node (lf 10478164980977407000588) (lf 95667712540696) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564861) (lf 1098963530357309448) (lf 1564861) (lf 1564861)) (node (lf 1777817) (lf 1071975468972752984) (lf 1777817) (lf 1777817))) (node (node (lf 24740957888517) (lf 3375385) (lf 24740957888517) (lf 24740957888517)) (node (lf 3154485291) (lf 8855392004271011168284) (lf 3154485291) (lf 3154485291)) (node (lf 1459221260487139332) (lf 792718756500865044) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 876645) (lf 9002839845076273135624) (lf 876645) (lf 876645))) (node (node (lf 10035389090457605734408) (lf 3424599) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 8781505959783715618958) (lf 7896125292435443646508) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912724033677) (lf 14496784472) (lf 114912724033677) (lf 114912724033677)) (node (lf 1974505) (lf 8707601871202370748430) (lf 1974505) (lf 1974505))) (node (node (lf 30238650343447) (lf 85771570872336) (lf 30238650343447) (lf 30238650343447)) (node (lf 103915996881045) (lf 112163071557696) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327403610133) (lf 1071953478740197424) (lf 64327403610133) (lf 64327403610133)) (node (lf 111225898279994892218925104) (lf 96768163708966) (lf 111225898279994892218925104) (lf 111225898279994892218925104)))) (node (node (node (lf 13221798021) (lf 1153056760913526968) (lf 8560181053094384680996) (lf 13221798021)) (node (lf 999886538786652302) (lf 7896161310237346398232) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1548349) (lf 828747552983023628) (lf 1548349) (lf 1548349)) (node (lf 1728715) (lf 1130537662861443182) (lf 1728715) (lf 1728715))) (node (node (lf 95118293049477) (lf 3326245) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292645) (lf 94568603549726) (lf 97318390292645) (lf 97318390292645)) (node (lf 1468229559387742214) (lf 1098963531162615828) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 7047258181) (lf 91268860657676) (lf 7047258181) (lf 7047258181))) (node (node (lf 936845489248239752) (lf 3195235) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 62126769446957) (lf 100067235512366) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966907023) (lf 792723704772952100) (lf 14966907023) (lf 14966907023)) (node (lf 13429734148748914294828) (lf 107762072190996) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 118208171532435) (lf 94567664025616) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730989123407855638) (lf 8855446073854818779212) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002017000365523092) (lf 1044936279022436408) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419314353) (lf 135251742343216) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 11208351879) (lf 3195139) (lf 9002839861568947552294) (lf 11208351879)) (node (lf 1368103) (lf 6715326497336932417564) (lf 1368103) (lf 1368103)) (node (lf 4362592287) (lf 1130537656284774412) (lf 4362592287) (lf 4362592287)) (node (lf 14832804045) (lf 108860778528776) (lf 14832804045) (lf 14832804045))) (node (node (lf 9961448981879765196806) (lf 3391803) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 8707655931444491223180) (lf 8855301933377975222302) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564253833) (lf 1130517865746268182) (lf 14564253833) (lf 14564253833)) (node (lf 16443547813) (lf 6789149493632830849036) (lf 16443547813) (lf 16443547813))) (node (node (lf 46731190542357) (lf 3482023) (lf 46731190542357) (lf 46731190542357)) (node (lf 864788446912544912) (lf 131953073193006) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1513271053890756624) (lf 1130504672680280102) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 13503521126143666995246) (lf 101165136543766) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 31337759301641) (lf 7896125277042280857616) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653869361651826838) (lf 1835104) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571270) (lf 1130522266879852612) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007157) (lf 118760544075846) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1161938600137375748) (lf 13798700558169410289718) (lf 140753058660456) (lf 1161938600137375748)) (node (lf 972861642219094152) (lf 7527046284777389129752) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953526453) (lf 1130511267736879112) (lf 12953526453) (lf 12953526453)) (node (lf 1777879) (lf 1130522267685158992) (lf 1777879) (lf 1777879))) (node (node (lf 9597722763) (lf 3244303) (lf 9445840948013237714992) (lf 9597722763)) (node (lf 3825606693) (lf 100066027552796) (lf 3825606693) (lf 3825606693)) (node (lf 141300197744817) (lf 1130531059349127182) (lf 141300197744817) (lf 141300197744817)) (node (lf 12987084341976450695256) (lf 7969741112153366380552) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 26939175854093) (lf 3342663) (lf 26939175854093) (lf 26939175854093)) (node (lf 131404458762415) (lf 95669054717996) (lf 131404458762415) (lf 131404458762415)) (node (lf 1679563) (lf 11812167728) (lf 1679563) (lf 1679563)) (node (lf 16577781959) (lf 114358739402766) (lf 16577781959) (lf 16577781959))) (node (node (lf 117110136316053) (lf 7084234350616960499728) (lf 117110136316053) (lf 117110136316053)) (node (lf 93089501971846011145191444) (lf 112162400469046) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1728595) (lf 1130504673351368752) (lf 1728595) (lf 1728595)) (node (lf 62129856716849) (lf 96768029491236) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 2483200005) (lf 16577667257) (lf 6789194542823244169252) (lf 2483200005)) (node (lf 103914386137229) (lf 7896026202248525037592) (lf 103914386137229) (lf 103914386137229)) (node (lf 2056381) (lf 1153006725885853704) (lf 2056381) (lf 2056381)) (node (lf 680011) (lf 1130538760896692312) (lf 680011) (lf 680011))) (node (node (lf 86321394720907) (lf 3391773) (lf 86321394720907) (lf 86321394720907)) (node (lf 11745452171) (lf 117658213859356) (lf 11745452171) (lf 11745452171)) (node (lf 13758931077) (lf 882790749048438804) (lf 13758931077) (lf 13758931077)) (node (lf 942187) (lf 7969930263337716285448) (lf 942187) (lf 942187))) (node (node (lf 97316511015049) (lf 3293529) (lf 97316511015049) (lf 97316511015049)) (node (lf 35737416622125) (lf 116559775957036) (lf 35737416622125) (lf 35737416622125)) (node (lf 130305886822541) (lf 15838961772) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726091) (lf 7969741115451901263886) (lf 15906726091) (lf 15906726091))) (node (node (lf 47832447049751) (lf 7084261372214724771856) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424759972) (lf 116561118134336) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400632852) (lf 1107982275759226928) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107185) (lf 118758396592166) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 2617319431) (lf 1153055660596461752) (lf 9445777891021384646692) (lf 2617319431)) (node (lf 1351717) (lf 116558433779736) (lf 1351717) (lf 1351717)) (node (lf 4094074925) (lf 1130512367516958732) (lf 4094074925) (lf 4094074925)) (node (lf 1663131) (lf 76974940848136) (lf 1663131) (lf 1663131))) (node (node (lf 6346382602072256233604) (lf 3375405) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739125901) (lf 95668115193886) (lf 130303739125901) (lf 130303739125901)) (node (lf 15503909063) (lf 10403102742) (lf 15503909063) (lf 15503909063)) (node (lf 7315693605) (lf 108861046964236) (lf 7315693605) (lf 7315693605))) (node (node (lf 12013707411) (lf 3260777) (lf 12013707411) (lf 12013707411)) (node (lf 7583703057) (lf 7822338317239982850094) (lf 7583703057) (lf 7583703057)) (node (lf 1071971074081079438) (lf 1130512369127571492) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 132507057823949) (lf 134150351650836) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 118209782210711) (lf 95667175669776) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669479) (lf 8265105231896812109908) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254343) (lf 1130534360702631992) (lf 65426915254343) (lf 65426915254343)) (node (lf 9445818464107210014896) (lf 118759604551736) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 13356032135) (lf 3285391) (lf 8560262118987189125158) (lf 13356032135)) (node (lf 127005875364007) (lf 86871887822876) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575607) (lf 698139315632504846) (lf 12953575607) (lf 12953575607)) (node (lf 1826911) (lf 129751499767816) (lf 1826911) (lf 1826911))) (node (node (lf 87420906365063) (lf 3440961) (lf 87420906365063) (lf 87420906365063)) (node (lf 1433647) (lf 8855355976573503766558) (lf 1433647) (lf 1433647)) (node (lf 14027366537) (lf 1130533258909286422) (lf 14027366537) (lf 14027366537)) (node (lf 7449944167) (lf 9445480640251838119948) (lf 7449944167) (lf 7449944167))) (node (node (lf 46732801187861) (lf 3309941) (lf 46732801187861) (lf 46732801187861)) (node (lf 1080969475564880016) (lf 105565196386356) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14027432081) (lf 1130512369261789222) (lf 14027432081) (lf 14027432081)) (node (lf 132507192090799) (lf 127553416003606) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 48929945329673) (lf 8855391997673941401616) (lf 48929945329673) (lf 48929945329673)) (node (lf 3825655861) (lf 698136016694919176) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061472918) (lf 1071964473856475204) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13724904574675183108148) (lf 118761215164496) (lf 13724904574675183108148) (lf 13724904574675183108148))))) (node (node (node (node (lf 1138823) (lf 16577781943) (lf 140753461313646) (lf 1138823)) (node (lf 972878684850651272) (lf 94568200896536) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 516157) (lf 1130517864806744072) (lf 516157) (lf 516157)) (node (lf 15101272277) (lf 1130534362313244752) (lf 15101272277) (lf 15101272277))) (node (node (lf 13624270987) (lf 3457297) (lf 7969930296323065118788) (lf 13624270987)) (node (lf 7046897701) (lf 7896071240443822080028) (lf 7046897701) (lf 7046897701)) (node (lf 1153027620231151800) (lf 1098963530759962638) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345441489) (lf 9445480638052814864392) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 44533509398543) (lf 3178833) (lf 44533509398543) (lf 44533509398543)) (node (lf 105015105872015) (lf 98967589650476) (lf 105015105872015) (lf 105015105872015)) (node (lf 1663115) (lf 13154607172) (lf 1663115) (lf 1663115)) (node (lf 1908841) (lf 135249460641806) (lf 1908841) (lf 1908841))) (node (node (lf 117110136283269) (lf 83572547584016) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973740181) (lf 8265105215404137693238) (lf 101716973740181) (lf 101716973740181)) (node (lf 14295916691) (lf 1130512369932877872) (lf 14295916691) (lf 14295916691)) (node (lf 70926084186193) (lf 114360215797796) (lf 70926084186193) (lf 70926084186193)))) (node (node (node (lf 10000343173) (lf 16443580633) (lf 7231952429390097743908) (lf 10000343173)) (node (lf 990895282651873420) (lf 7822284261949826400280) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2056383) (lf 1130484879725854732) (lf 2056383) (lf 2056383)) (node (lf 1810643) (lf 1130534363923857512) (lf 1810643) (lf 1810643))) (node (node (lf 112710479093899) (lf 3522845) (lf 112710479093899) (lf 112710479093899)) (node (lf 26941055082509) (lf 1277980) (lf 26941055082509) (lf 26941055082509)) (node (lf 125908377247941) (lf 1130517865612050452) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990885) (lf 9445705818034183798792) (lf 1990885) (lf 1990885))) (node (node (lf 114908697043081) (lf 3375457) (lf 114908697043081) (lf 114908697043081)) (node (lf 3288719377) (lf 131952938975276) (lf 3288719377) (lf 3288719377)) (node (lf 8707854109071898132620) (lf 16375832692) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224444023324234301610) (lf 9002839848374808018958) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 118207768879251) (lf 86871082516496) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424645268) (lf 8855446067257749012544) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307415701) (lf 882806692436803640) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303419363505) (lf 140748629475366) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 4764852231) (lf 70926084087873) (lf 7674638259462424887334) (lf 4764852231)) (node (lf 125906229502117) (lf 117657945423896) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559213) (lf 1130522263121756172) (lf 12953559213) (lf 12953559213)) (node (lf 6510321741) (lf 82472499068936) (lf 6510321741) (lf 6510321741))) (node (node (lf 7527046286980775231620) (lf 3359023) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103915728511117) (lf 8855247890182446678046) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027382981) (lf 792718756635082774) (lf 14027382981) (lf 14027382981)) (node (lf 15906709733) (lf 129751768203276) (lf 15906709733) (lf 15906709733))) (node (node (lf 14161436819) (lf 3244397) (lf 14161436819) (lf 14161436819)) (node (lf 132503030849709) (lf 112161863598126) (lf 132503030849709) (lf 132503030849709)) (node (lf 1712209) (lf 1062939680268189732) (lf 1712209) (lf 1712209)) (node (lf 1080994218402152652) (lf 7231862348601457147924) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 7896026205551489900690) (lf 7896026197850478526480) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135801968418967) (lf 131955623329876) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038939215151174) (lf 1130538758749208632) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445818463007429755056) (lf 140749837434936) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 9739988966106397196292) (lf 3449251) (lf 8560118009296671146032) (lf 9739988966106397196292)) (node (lf 126456052375686) (lf 7895981168451274506268) (lf 126456052375686) (lf 126456052375686)) (node (lf 12819292319) (lf 738675560569667598) (lf 12819292319) (lf 12819292319)) (node (lf 15101321431) (lf 6125057697579801018376) (lf 15101321431) (lf 15101321431))) (node (node (lf 10671497359) (lf 3547567) (lf 10671497359) (lf 10671497359)) (node (lf 61026049777679) (lf 116558836432926) (lf 61026049777679) (lf 61026049777679)) (node (lf 15638143185) (lf 1130537656955863062) (lf 15638143185) (lf 15638143185)) (node (lf 7986864231) (lf 9445561705045130936332) (lf 7986864231) (lf 7986864231))) (node (node (lf 83418980840616371656237060) (lf 3277175) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12282405043) (lf 116560312827956) (lf 12282405043) (lf 12282405043)) (node (lf 16175079633) (lf 1130522264866586662) (lf 16175079633) (lf 16175079633)) (node (lf 16040943791) (lf 140747555733526) (lf 16040943791) (lf 16040943791))) (node (node (lf 10330573011789929414664) (lf 117657408552976) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 3825655833) (lf 698140414741495816) (lf 3825655833) (lf 3825655833)) (node (lf 48934106603545) (lf 1107993270875504708) (lf 48934106603545) (lf 48934106603545)) (node (lf 134706483601589) (lf 134154378182736) (lf 134706483601589) (lf 134706483601589))))) (node (node (node (node (lf 1089541) (lf 16577896681) (lf 6494001601647080685604) (lf 1089541)) (node (lf 1302683) (lf 7895990173451506008088) (lf 1302683) (lf 1302683)) (node (lf 516139) (lf 1130531058946473992) (lf 516139) (lf 516139)) (node (lf 14564368537) (lf 1153059507275825232) (lf 14564368537) (lf 14564368537))) (node (node (lf 24740957888523) (lf 3195157) (lf 8781695128555888640080) (lf 24740957888523)) (node (lf 7046832137) (lf 7896125283639350624284) (lf 7046832137) (lf 7046832137)) (node (lf 1613893) (lf 10403086356) (lf 1613893) (lf 1613893)) (node (lf 1153045214564942032) (lf 7231952413996934955016) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 44533509398537) (lf 3424597) (lf 44533509398537) (lf 44533509398537)) (node (lf 7010555477762724118670) (lf 100067101294636) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535388872717) (lf 13959299099) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908967) (lf 7231862345302922264590) (lf 1908967) (lf 1908967))) (node (node (lf 7822230218758660702340) (lf 6641530507245635469328) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103916265447573) (lf 131953610063926) (lf 103916265447573) (lf 103916265447573)) (node (lf 1089988771796639890) (lf 1130522265537675312) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 62129454063665) (lf 130852890460196) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 11074117765) (lf 17248886969) (lf 9002839860469435924516) (lf 11074117765)) (node (lf 10551960982613777399830) (lf 105563317338136) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1400987) (lf 747682759690207244) (lf 1400987) (lf 1400987)) (node (lf 1827027) (lf 1153059508886437992) (lf 1827027) (lf 1827027))) (node (node (lf 112709673787525) (lf 3473695) (lf 112709673787525) (lf 112709673787525)) (node (lf 90673421238059478307651620) (lf 7084324430306089467934) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 179227241136199) (lf 1130531059751780372) (lf 179227241136199) (lf 179227241136199)) (node (lf 133056612319460) (lf 81373255860236) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 936828446616682632) (lf 3490145) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4362477613) (lf 98967723868206) (lf 4362477613) (lf 4362477613)) (node (lf 14027382927) (lf 17181139072) (lf 14027382927) (lf 14027382927)) (node (lf 13429734148749317144620) (lf 90169885884436) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 100615582834823) (lf 7527046280379342618640) (lf 100615582834823) (lf 100615582834823)) (node (lf 65424767508503) (lf 8855392030659290234956) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002018649834406084) (lf 936849887965347896) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419347153) (lf 118759067680816) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 10134560903) (lf 17248821441) (lf 7231952430489609371686) (lf 10134560903)) (node (lf 125356406571173) (lf 1245208) (lf 125356406571173) (lf 125356406571173)) (node (lf 12684992669) (lf 1130533258238197772) (lf 12684992669) (lf 12684992669)) (node (lf 6241755165) (lf 91268592222216) (lf 6241755165) (lf 6241755165))) (node (node (lf 25840603750411) (lf 3359031) (lf 25840603750411) (lf 25840603750411)) (node (lf 130303739076749) (lf 8855256897381701435422) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564335815) (lf 882790749182656534) (lf 14564335815) (lf 14564335815)) (node (lf 16443613413) (lf 7231862344203410636812) (lf 16443613413) (lf 16443613413))) (node (node (lf 46730922074131) (lf 3211631) (lf 46730922074131) (lf 46730922074131)) (node (lf 106114751766673) (lf 117659421818926) (lf 106114751766673) (lf 106114751766673)) (node (lf 62128917192721) (lf 1153011674963247140) (lf 62128917192721) (lf 62128917192721)) (node (lf 1067481769849749676) (lf 9076536755975767752724) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1253401) (lf 8855301925681393827856) (lf 1253401) (lf 1253401)) (node (lf 7010591510958326464662) (lf 123159664394326) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415303) (lf 1130512371275055172) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880275) (lf 129755526299716) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 84122371432581) (lf 3178761) (lf 8707800048277673082928) (lf 84122371432581)) (node (lf 2617548809) (lf 7527055294175667142684) (lf 2617548809) (lf 2617548809)) (node (lf 70922862534705) (lf 828747553117241358) (lf 70922862534705) (lf 70922862534705)) (node (lf 14967038111) (lf 7969732104954111623176) (lf 14967038111) (lf 14967038111))) (node (node (lf 11745222795) (lf 3260741) (lf 11745222795) (lf 11745222795)) (node (lf 91277957943850287122137102) (lf 117658348077086) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1044953874766020804) (lf 11006148635) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 6912794663) (lf 9445777877827245113356) (lf 6912794663) (lf 6912794663))) (node (node (lf 99516339626131) (lf 3219847) (lf 99516339626131) (lf 99516339626131)) (node (lf 16308953267) (lf 131953475846196) (lf 16308953267) (lf 16308953267)) (node (lf 16174948557) (lf 1130534359494672422) (lf 16174948557) (lf 16174948557)) (node (lf 62129856946281) (lf 6789149499130388987926) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 84122774184073) (lf 8855139800492854706200) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543129) (lf 738675560167014408) (lf 4362543129) (lf 4362543129)) (node (lf 1549287205854937112) (lf 1130522267014070342) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 134705544077493) (lf 129756868477016) (lf 134705544077493) (lf 134705544077493)))))) (node (node (node (node (node (lf 90119) (lf 1684411689229533238) (lf 129757942218856) (lf 90119)) (node (lf 101715094446217) (lf 86871619387416) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526455) (lf 828747552714588168) (lf 12953526455) (lf 12953526455)) (node (lf 119311441764505) (lf 1130534361642156102) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 1138699) (lf 3195149) (lf 8707908134668730171440) (lf 1138699)) (node (lf 3825524745) (lf 8855247889082935050268) (lf 3825524745) (lf 3825524745)) (node (lf 11806492703664705568816) (lf 972862741193359374) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 70925010280529) (lf 6494001586253917896712) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 6420178585566483398790) (lf 3227975) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318524477583) (lf 7084333445201925619756) (lf 97318524477583) (lf 97318524477583)) (node (lf 1044953874766004360) (lf 11141079078) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 16577847527) (lf 96766553096206) (lf 16577847527) (lf 16577847527))) (node (node (lf 117108525703317) (lf 5829855753602429288464) (lf 117108525703317) (lf 117108525703317)) (node (lf 64325255864357) (lf 105565330604086) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101206673) (lf 1153012774474874918) (lf 15101206673) (lf 15101206673)) (node (lf 62129856913457) (lf 8707691947592964833302) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 1409392645) (lf 17249001657) (lf 8707610890496253411364) (lf 1409392645)) (node (lf 10478164998020038606868) (lf 7822230218754297856024) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548467) (lf 1130537656016338952) (lf 1548467) (lf 1548467)) (node (lf 778333) (lf 1130534362850115672) (lf 778333) (lf 778333))) (node (node (lf 42334217805837) (lf 3408153) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745468587) (lf 116558702215196) (lf 11745468587) (lf 11745468587)) (node (lf 11953940565911115702276) (lf 1130500273425743892) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 942181) (lf 9445561702846107680776) (lf 942181) (lf 942181))) (node (node (lf 79724190736521) (lf 3178841) (lf 79724190736521) (lf 79724190736521)) (node (lf 8781505959233624260750) (lf 8855355984270085161004) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323533) (lf 16846094424) (lf 130306155323533) (lf 130306155323533)) (node (lf 1925227) (lf 9076536752677232869390) (lf 1925227) (lf 1925227))) (node (node (lf 47830836387863) (lf 6346391609265000529936) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702859460757) (lf 112163071557696) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327135043605) (lf 1130534360165761072) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107241) (lf 101166210285606) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 1105927) (lf 1153056760913395896) (lf 8560262117887677497380) (lf 1105927)) (node (lf 999903581552459926) (lf 8265096191712208519192) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575925) (lf 1130504670935449612) (lf 4362575925) (lf 4362575925)) (node (lf 2056403) (lf 1108016360619688046) (lf 2056403) (lf 2056403))) (node (node (lf 112710479093893) (lf 3326247) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292621) (lf 6715398556030482104350) (lf 97318390292621) (lf 97318390292621)) (node (lf 1761479) (lf 1130537656821645332) (lf 1761479) (lf 1761479)) (node (lf 7047258149) (lf 96766418878476) (lf 7047258149) (lf 7047258149))) (node (node (lf 1204243) (lf 3178857) (lf 1204243) (lf 1204243)) (node (lf 62125695672337) (lf 7896071250339426730030) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040648847) (lf 828752501791981604) (lf 16040648847) (lf 16040648847)) (node (lf 132507057873101) (lf 114359142055956) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 118209782145171) (lf 7084333429808762830864) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107957927) (lf 131955086458956) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834291348) (lf 1130531062167699512) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132506789224625) (lf 140749300564016) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 13355835527) (lf 3219847) (lf 9445561719338782097446) (lf 13355835527)) (node (lf 3691372583) (lf 7084261378811794538524) (lf 3691372583) (lf 3691372583)) (node (lf 4228309039) (lf 1107970729880502284) (lf 4228309039) (lf 4228309039)) (node (lf 14832803997) (lf 114358336749576) (lf 14832803997) (lf 14832803997))) (node (node (lf 87420906365067) (lf 3350935) (lf 87420906365067) (lf 87420906365067)) (node (lf 8707709976289488486540) (lf 105563719991326) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15637995657) (lf 972862741730230294) (lf 15637995657) (lf 15637995657)) (node (lf 15369543845) (lf 7231871351402665394188) (lf 15369543845) (lf 15369543845))) (node (node (lf 46732801155093) (lf 3195253) (lf 46732801155093) (lf 46732801155093)) (node (lf 1080969475564880044) (lf 1425454) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1712333) (lf 882796796832153638) (lf 1712333) (lf 1712333)) (node (lf 13503521126143666995246) (lf 108861718052886) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 48929945346057) (lf 8855355968876922372112) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653868811560468630) (lf 1966192) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191327264458147414166) (lf 1044942876092203076) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1675403390463279188) (lf 129755660517446) (lf 1675403390463279188) (lf 1675403390463279188))))) (node (node (node (node (lf 1106053) (lf 16577880279) (lf 135255768875116) (lf 1106053)) (node (lf 972878684850667668) (lf 7822194189957278826520) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12416622745) (lf 891797947497889800) (lf 12416622745) (lf 12416622745)) (node (lf 14564384921) (lf 1044949473161969744) (lf 14564384921) (lf 14564384921))) (node (node (lf 11476770955) (lf 3375377) (lf 7969930289725995352120) (lf 11476770955)) (node (lf 3288637449) (lf 100066027552796) (lf 3288637449) (lf 3288637449)) (node (lf 141300197695665) (lf 1130533258372415502) (lf 141300197695665) (lf 141300197695665)) (node (lf 12987084341976450695248) (lf 8560036922513145774088) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 44531361898509) (lf 3162443) (lf 44531361898509) (lf 44531361898509)) (node (lf 131403519221903) (lf 95669054717996) (lf 131403519221903) (lf 131403519221903)) (node (lf 15772262603) (lf 16845766704) (lf 15772262603) (lf 15772262603)) (node (lf 16577781927) (lf 118756785979406) (lf 16577781927) (lf 16577781927))) (node (node (lf 99516339626117) (lf 7526956208386795044880) (lf 99516339626117) (lf 99516339626117)) (node (lf 93091568025198314593337380) (lf 7896161326730020814902) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839167571) (lf 882802294390292528) (lf 5839167571) (lf 5839167571)) (node (lf 70926084186217) (lf 101166076067876) (lf 70926084186217) (lf 70926084186217)))) (node (node (node (lf 4630683653) (lf 17248985321) (lf 7305703376888051138596) (lf 4630683653)) (node (lf 846763051944411276) (lf 8264961083723387158552) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564851) (lf 1153059502443986952) (lf 1564851) (lf 1564851)) (node (lf 1007691) (lf 1153059507812696152) (lf 1007691) (lf 1007691))) (node (node (lf 95117487743115) (lf 3440925) (lf 95117487743115) (lf 95117487743115)) (node (lf 15772016811) (lf 117658213859356) (lf 15772016811) (lf 15772016811)) (node (lf 15369674949) (lf 1130511268542185492) (lf 15369674949) (lf 15369674949)) (node (lf 1594336947366314084) (lf 8560262102494514708488) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 114908697059465) (lf 3359067) (lf 114908697059465) (lf 114908697059465)) (node (lf 26941189365777) (lf 116559775957036) (lf 26941189365777) (lf 26941189365777)) (node (lf 8707854109071898132676) (lf 16846258284) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726059) (lf 9002758783581515202574) (lf 15906726059) (lf 15906726059))) (node (node (lf 84023517546404981246148614) (lf 7526983229984559317008) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857885867424759956) (lf 8855401031261475225664) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311307530437) (lf 1130538758212337712) (lf 119311307530437) (lf 119311307530437)) (node (lf 141303419363561) (lf 127554489745446) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 4764803079) (lf 2056435) (lf 9003074047650059616292) (lf 4764803079)) (node (lf 3557138469) (lf 8265105198911463276568) (lf 3557138469) (lf 3557138469)) (node (lf 4094074909) (lf 936833944040112140) (lf 4094074909) (lf 4094074909)) (node (lf 9224371956932425629850) (lf 7969624018563054534664) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 7526974222789667537028) (lf 3391789) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915728511141) (lf 95668115193886) (lf 103915728511141) (lf 103915728511141)) (node (lf 14430036103) (lf 738675561106538518) (lf 14430036103) (lf 14430036103)) (node (lf 7852564549) (lf 114358605185036) (lf 7852564549) (lf 7852564549))) (node (node (lf 14161191059) (lf 3309929) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446929) (lf 7896125293534955274286) (lf 62126769446929) (lf 62126769446929)) (node (lf 1071978771065159822) (lf 972867689868099620) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 132507057823917) (lf 135249863294996) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 118209782145159) (lf 98965710602256) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802102669463) (lf 8855401042256591503444) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106488855) (lf 1098979474550980664) (lf 48934106488855) (lf 48934106488855)) (node (lf 8892402629997261095088) (lf 127555697705016) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 7305658333200028598407) (lf 3318163) (lf 9445705834526858215462) (lf 7305658333200028598407)) (node (lf 100067236438150) (lf 86871887822876) (lf 100067236438150) (lf 100067236438150)) (node (lf 12953575599) (lf 698140415144149006) (lf 12953575599) (lf 12953575599)) (node (lf 6510338135) (lf 134149546344456) (lf 6510338135) (lf 6510338135))) (node (node (lf 96216999387271) (lf 3473729) (lf 96216999387271) (lf 96216999387271)) (node (lf 26941189316623) (lf 112160789856286) (lf 26941189316623) (lf 26941189316623)) (node (lf 15638143173) (lf 1071941933532561430) (lf 15638143173) (lf 15638143173)) (node (lf 7986815079) (lf 7231952416195958210572) (lf 7986815079) (lf 7986815079))) (node (node (lf 83418980732527781374738436) (lf 3162487) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1080969475564863632) (lf 8855355988668131672116) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1843409) (lf 936839992360697894) (lf 1843409) (lf 1843409)) (node (lf 16175194343) (lf 129752439291926) (lf 16175194343) (lf 16175194343))) (node (node (lf 48932092846101) (lf 116557896908816) (lf 48932092846101) (lf 48932092846101)) (node (lf 31339772813337) (lf 1130481580922486792) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798001593970114710) (lf 1130534361507938372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1675403389523623988) (lf 127557308317776) (lf 1675403389523623988) (lf 1675403389523623988))))) (node (node (node (node (lf 1204359) (lf 16577650871) (lf 135256305746036) (lf 1204359)) (node (lf 237595) (lf 94568200896536) (lf 237595) (lf 237595)) (node (lf 499763) (lf 972862740790706184) (lf 499763) (lf 499763)) (node (lf 123709622493337) (lf 1130537660848177232) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 7453250302387237781643) (lf 3490065) (lf 8707836088069808390212) (lf 7453250302387237781643)) (node (lf 7046733833) (lf 105563585773596) (lf 7046733833) (lf 7046733833)) (node (lf 1153027620231151792) (lf 1153059502846640142) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 9445746397716005191888) (lf 6789194527430081380360) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 26939175837705) (lf 3211601) (lf 26939175837705) (lf 26939175837705)) (node (lf 131404458746023) (lf 98967589650476) (lf 131404458746023) (lf 131404458746023)) (node (lf 1679437) (lf 16845930564) (lf 1679437) (lf 1679437)) (node (lf 1621357445551800420) (lf 140747018862606) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 6641530511650192507012) (lf 83572547584016) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 99517816152213) (lf 8855401025763917086774) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309215443) (lf 936845489918836784) (lf 16309215443) (lf 16309215443)) (node (lf 62129722499121) (lf 118758262374436) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 11074084997) (lf 16443580601) (lf 7969822192339821985828) (lf 11074084997)) (node (lf 8117414155484147122316) (lf 7896071238244798824472) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1466539) (lf 698140415009931276) (lf 1466539) (lf 1466539)) (node (lf 1810635) (lf 1130537662458789992) (lf 1810635) (lf 1810635))) (node (node (lf 112711552835723) (lf 3359007) (lf 112711552835723) (lf 112711552835723)) (node (lf 59926672416805) (lf 6420241643651337650206) (lf 59926672416805) (lf 59926672416805)) (node (lf 117111747289221) (lf 972862741596012564) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925351) (lf 9445777875628221857800) (lf 1925351) (lf 1925351))) (node (node (lf 114910844559501) (lf 3408225) (lf 114910844559501) (lf 114910844559501)) (node (lf 35737416622097) (lf 131952938975276) (lf 35737416622097) (lf 35737416622097)) (node (lf 8707854107422429315212) (lf 16846323828) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941613) (lf 9445669792535699652622) (lf 1941613) (lf 1941613))) (node (node (lf 87421443301511) (lf 6420241635954756255760) (lf 87421443301511) (lf 87421443301511)) (node (lf 1499191) (lf 131954281152576) (lf 1499191) (lf 1499191)) (node (lf 134705007206597) (lf 1130511270958104632) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419347177) (lf 101166881374256) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 4764917767) (lf 211114890494016) (lf 7969786164642314584102) (lf 4764917767)) (node (lf 125905692565637) (lf 123155503644696) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953559197) (lf 1044920335097200652) (lf 12953559197) (lf 12953559197)) (node (lf 6510321693) (lf 7969669054559328321544) (lf 6510321693) (lf 6510321693))) (node (node (lf 7527046286980976582788) (lf 3457327) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 130304007577741) (lf 98966650126366) (lf 130304007577741) (lf 130304007577741)) (node (lf 14564253893) (lf 1130500273559961622) (lf 14564253893) (lf 14564253893)) (node (lf 16443580645) (lf 135249326424076) (lf 16443580645) (lf 16443580645))) (node (node (lf 7748434236364146507923) (lf 3309933) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751783057) (lf 7896161322331974303790) (lf 106114751783057) (lf 106114751783057)) (node (lf 62128917192781) (lf 1071946881670430756) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080994218402152620) (lf 8560027921910960783380) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7896026202252887867526) (lf 100065222246416) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015642742935) (lf 131955623329876) (lf 105015642742935) (lf 105015642742935)) (node (lf 103366625961301253300994070) (lf 1153022670079524920) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1990771) (lf 114362363281476) (lf 1990771) (lf 1990771)))) (node (node (node (lf 84122371432583) (lf 3482023) (lf 9445561724836340236336) (lf 84122371432583)) (node (lf 1035927981531652230) (lf 8855211860285916020764) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12819226783) (lf 1130494775464869902) (lf 12819226783) (lf 12819226783)) (node (lf 1843423) (lf 6493992579054663139336) (lf 1843423) (lf 1843423))) (node (node (lf 11745239183) (lf 3178821) (lf 11745239183) (lf 11745239183)) (node (lf 91277957943850287122169894) (lf 116558836432926) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14564335753) (lf 1107970730551590934) (lf 14564335753) (lf 14564335753)) (node (lf 7449927751) (lf 7969876222341210996748) (lf 7449927751) (lf 7449927751))) (node (node (lf 86321931657363) (lf 3309943) (lf 86321931657363) (lf 86321931657363)) (node (lf 12148170899) (lf 116560312827956) (lf 12148170899) (lf 12148170899)) (node (lf 15101206673) (lf 1044926383417786406) (lf 15101206673) (lf 15101206673)) (node (lf 16040911023) (lf 6493992586751244533782) (lf 16040911023) (lf 16040911023))) (node (node (lf 10330573028832560988180) (lf 131951059927056) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362543157) (lf 1130485978969063432) (lf 4362543157) (lf 4362543157)) (node (lf 53332287348761) (lf 1130538759554515012) (lf 53332287348761) (lf 53332287348761)) (node (lf 16443547861) (lf 135253889826896) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 872488965) (lf 16577896665) (lf 6789149506826970382372) (lf 872488965)) (node (lf 1269907) (lf 8264925054926368129048) (lf 1269907) (lf 1269907)) (node (lf 1007679) (lf 1130533257969762312) (lf 1007679) (lf 1007679)) (node (lf 1843417) (lf 1044953871208480856) (lf 1843417) (lf 1843417))) (node (node (lf 24740957921293) (lf 3277077) (lf 8781713142954398154832) (lf 24740957921293)) (node (lf 7046897673) (lf 8855355975473992138780) (lf 7046897673) (lf 7046897673)) (node (lf 1459221260487196741) (lf 738675560972320788) (lf 1459221260487196741) (lf 1459221260487196741)) (node (lf 1153045214564909264) (lf 7969822176946659196936) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 10035244958226898321416) (lf 3539285) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 8781505959783715651750) (lf 8855301941074556616748) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928820162573) (lf 13959913552) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175145189) (lf 7305649321597894688782) (lf 16175145189) (lf 16175145189))) (node (node (lf 7822230220957683957892) (lf 7084252365015470014480) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101716973625493) (lf 131953610063926) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 1044931880975925296) (lf 1744981) (lf 1744981)) (node (lf 70926083956785) (lf 134151425392676) (lf 70926083956785) (lf 70926083956785)))) (node (node (node (lf 13221601413) (lf 17248755897) (lf 9445561718239270469668) (lf 13221601413)) (node (lf 10551960982613777399822) (lf 105563317338136) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 2056363) (lf 1130494775330652172) (lf 2056363) (lf 2056363)) (node (lf 1827019) (lf 1130534364192292972) (lf 1827019) (lf 1827019))) (node (node (lf 95118293082253) (lf 3522847) (lf 95118293082253) (lf 95118293082253)) (node (lf 90673421184014633310388236) (lf 7527046288075924013086) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 179226167271430) (lf 1130533258775068692) (lf 179226167271430) (lf 179226167271430)) (node (lf 1876069) (lf 6051198665889813790732) (lf 1876069) (lf 1876069))) (node (node (lf 7674638247921714299016) (lf 3514795) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 3288702993) (lf 7822239238048180518958) (lf 3288702993) (lf 3288702993)) (node (lf 16040730767) (lf 17181925504) (lf 16040730767) (lf 16040730767)) (node (lf 110016382146554406048989228) (lf 91269397528596) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 118207768879239) (lf 7895981161854204739600) (lf 118207768879239) (lf 118207768879239)) (node (lf 65424633159703) (lf 116561923440716) (lf 65424633159703) (lf 65424633159703)) (node (lf 8117540287063797563540) (lf 1130517868027969592) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419347121) (lf 127555160834096) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 11208302727) (lf 141303352131776) (lf 7969822193439333613606) (lf 11208302727)) (node (lf 125355869642884) (lf 6346391615862070296604) (lf 125355869642884) (lf 125355869642884)) (node (lf 1564735) (lf 1071941932861472780) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 96766150443016) (lf 15101305045) (lf 15101305045))) (node (node (lf 25840603750407) (lf 3408183) (lf 25840603750407) (lf 25840603750407)) (node (lf 130304812884109) (lf 100066161770526) (lf 130304812884109) (lf 130304812884109)) (node (lf 15638077639) (lf 1130511268676403222) (lf 15638077639) (lf 15638077639)) (node (lf 15906676933) (lf 7969732107153134878732) (lf 15906676933) (lf 15906676933))) (node (node (lf 29139004465171) (lf 3244399) (lf 29139004465171) (lf 29139004465171)) (node (lf 132504104607917) (lf 117659421818926) (lf 132504104607917) (lf 132504104607917)) (node (lf 1513271053890756684) (lf 792724804284579878) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 1080994217999302828) (lf 90170020102166) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 13745439023113) (lf 105562780467216) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925158) (lf 131955757547606) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415255) (lf 936856485035114564) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577880243) (lf 134153572876356) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 9731907717) (lf 3211529) (lf 8781587024572645507120) (lf 9731907717)) (node (lf 7046750245) (lf 7895990175650529263644) (lf 7046750245) (lf 7046750245)) (node (lf 11806208975238779568176) (lf 1130504671069667342) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1826975) (lf 8560027915313891016712) (lf 1826975) (lf 1826975))) (node (node (lf 96217938911367) (lf 3293509) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318524510375) (lf 117658348077086) (lf 97318524510375) (lf 97318524510375)) (node (lf 972891882010476680) (lf 11007123492) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 16040927463) (lf 81373390077966) (lf 16040927463) (lf 16040927463))) (node (node (lf 117108525670547) (lf 3416479) (lf 117108525670547) (lf 117108525670547)) (node (lf 16308920467) (lf 131953475846196) (lf 16308920467) (lf 16308920467)) (node (lf 14027432081) (lf 1098969578946330662) (lf 14027432081) (lf 14027432081)) (node (lf 62129856946257) (lf 7969741119849947774998) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 101715094462613) (lf 85772107743256) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719541) (lf 747682759421771784) (lf 106115288719541) (lf 106115288719541)) (node (lf 1549291054346977304) (lf 1044943975603830854) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 1103514964915290292) (lf 130856380121176) (lf 1103514964915290292) (lf 1103514964915290292)))))))
set_option maxRecDepth 524288 in
private def p39317 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc1c89151e58dee1d9a8f1c6f70981478604982b091ff013c26043d9809e47421e9c3d307b2110a406c6f922e6174c485880d126625da437c86f11fd25be4bd896e9017202c03a51df920a45b28e9d1d300e947761e68274a23307fc88c51db912e22e28ecc2af088545762a381429017457447c480790161aac40351d7804a17b28eac7050b6d474e44288e7121a45b28e8c6f90b9a130a8e7c309224547363ec880885ab0b541638442a39743bc48251c59216471438b486390c623da8e4c6bb0ef1471e16b852d01a14716499894e8bdb1b3c2d084a48bd717ac31e85eca38716442f451c18b4612928b9c6f90ba6130a1f2c03b0032023c8b9844287c70f8c21783e4a37f00cc093907c911b25cc44651bd8026003c0e851bb801e074a451c96111450ed62bb913e87630ed421383b0a37319ec26385e4a1db01b48764971837619f42f449458cee1a72357c6af100625144be897096db2db48dbc44708922c528dac033010a005406841d983b23d0c0f68fcc83b307ac0f88f4883ab076400b81d4a36746cc8da8f9905263f3a8dac297053e3e3a8d9ce6b1cc20a5472d51b1807a096a8d7c4650ce244c28d6c50d0a953ce679c8f491f9a07847b54f39a35a3d0c0f48f38a35b07bc0f18f64a357052c0cb51a98c3e21722c2c5850c3e216434f46138cbe184c34c475f803202d4861475b8ebe1acc3ad51a78d3613dc34e48d192ca234204ac5510a92025408351a5854a0bea131c6e704c516ce2d9864ea3471cac3bc51a1811a03328cfc0fb0035467623a847704ed466e23983dca333052c0e951978d621acc3bc485d90ba1a7a8cac6df0a5a1d7a8c9c6410a95464610e80d7048d463e0a5819ca31b0234083507f8cf6193a83ec08d01a141ee83e907f0efa41ea868c21d21a2193a8c1c17f2305462e3878276a30f18cc8c351898cee1a648c3c6370a911a8632f86610971091e33f82468d3f1a84319869e91c325e447051858dc612e433385bb0911460e3338488a3030b8c17582a9019d43e623b90f8846b086c11a517f8cf21a628bec08d019d45ee2c987e2a2f345d44825177929245d64be8966a2e70e540cb51718552006a8b7c46f0921240e078814290c7218c48184c0a2db1bf4260516b80b2130a4b5c96112d545a61ba8442a2cf010c0cc51658e161af28b1c6770a954586385805f04e5457e02d913ca2bb25f443f515ba29e24528acc90312f621f28abc2a7063924764bc891c8fbb1af442787dd0c9d455601486c704a1230e4618250a2a7118c24051518896120a8a7c97b120545368a6914f1f5e09e47cc514f85220a147c5514d9f1a3efc13f8fa4a29718ec3268530a293016c8a3c0610a95262e4c9898b035a261a8a2c06d0a95450e36284a2a2831434298513f8cee1a6289ec2a70126041a06bc14b0331034e069801101ad44ee2ac8120a17f11d485f5131a2621a3289cc665095214c289bc21908d2069411e51358e4a15f43ea51338d1e44c6242912f927a24fc478512d843a091a2ecc5d910ea22ea124c63b0c6609220d0c3590f99066e0cd8013034144ae01b88678dca126e1d082608933126c212849890cb00344338864a1b70d4486d5129927222a64bc88a8a22300048885127a21e220a892c71104e516de1e582748b6316c42db864ea2471c14139512181260c44083511f86fa110a88ec7fb1091446e1ba83de9257010c0ce486d90da24ac2fe51198296075a88bc0450035324e2b384b88a531b7c29484b892db1994327489d92fa22724adc97b12b521be437896c9923324c648864ea22b24cc47f47c78f8e0db2460c97d118123162e485fc90e721cc46240978442025a889c30505fe110a888c5fd21c61292887c961125522fe29e853b064521ee45f868f10f62502886c2750e0a1c4428151018032076a45bd101116d442e3878274a21305440e8510782960742882c1050645440e22e8232a203260449a50ff832205fc00d50fd82f6062c00d4d979b2e14f46c942338cce08ca87dc6650b7d43e633f821d020a0922874c21b21d143de3888276a1eb115c24b457b8cc215ec29850f391f622264b98888a1cf086c87350f191fa227e4b0889e92ab25cc4aa50ef92fa23e2876c71104e943ae4aa897311f524864c08920924b225c49b48cf92fe233a43ac875124943a633490e788ae08d2461c8ff1266230a872c45521a9438e47c897d125142be33490aea1631abc85888f6a1c323e44be8948a1bf1cac3ab50dd854e0c7a4b1c24f1f1d21de43b8962a1b7115424850d9881642ca86bc0c70469435615382e6a1a721dc44a8120915b23ac44bc97f115921e643c8896a1a3054c12348d992fe2362867c58f0bb14336064825305d1432e1ba90c9854e116422150c788b6061424450c586da0b9a861c2350462116c0ce50c1831a085285fc21d0372091a479c87b11e5250e43189430d5d235e4b288d691ab260446a50bd8296006a85dc21d049142e62c885c0a16f23a485ac981116d42ce2298490a16325ec4a150af8436032c22e82349167118c2258217065a121404f88f1045221e445950ad842e027c11490ab824242a6456897f112108ce10d81870465122610d8232890f122420a84868d27085c32b844b044d1a4610c867108ca08f2313c6930c4e1a42853c3f308c2121a852c735087a193a851c5130a91) (ReplayFast.packedGroup 6 0x20fc77140dda1de014c11c81d303aa46640a383b704d203744328f551dba00bc75f4f55a4b6009c7aa527d891e0dba907c4f11f2d228e4518f02a38f47442e6927c91473e2c04585f109fa411434188a31f313d5e02e89331dc20224070823903a646640a38f57004e21c2827c2ed06d9228e4518f95209e00e4084925f010a3e4c00a916d238e453c7cd894719f9413e7ca88a3209e00e42f891cd1f2645b4483890911ca443c2b285610f22145c9368f9b241e17ea8e6c5f11f2a3e4c343926d1ebe45b47d18909121e4732923c8970d25473641388331f4247347cf504f80ba24cc92f8f9322da2414483888d248d3d662cf84b90dbe1b8c7ac85a5209d491e0298ec30112038411c81d32332051c9238f3ca4c310a411a520f8dbe167c25c48a38406081c4514d018d861c5a451c1dd00a617c47ca8f931e7a49b47af916d1212228c887920f0bfe0efc3438fa1104e3e8a67ec6c10f221c5a045cf8b1e0613943418f9700c23e5494a808b1266497c7cc80531d86022492d802b0a3a23dc47d888b1112239407180ab0ac2158c17682b30d0e1dec1b38861891e3e8a2e5c3a30b7905be93080848117080c1038f9900a607747ca85cb01323d7c6808cfd1e7a00bc91085a3029223dc47e8861113e443c045816e8b973e547af8ec30b963cf294ac4db1f211a0e94b8f988b9700bc044851d252905be905816f0c0217f4227865704521a0c2e5863111554a5e1448f8ea52b05242d1929390c223dc25052918d02217a947d1df24b54a368a7916ca5173cf47c781ef1f2d4a260c08156a4b700ac92d51cd877e4732943c6cf09494a1643480e2a50704547c650458de61bf4822528188ae122293fc471048549f6484910f0bfd49ee23a824281230244067527986ee055a93bc70b04ea006c93ac37b02ad42968529039203e0a148164869911a21a2939c63f0d31218e3788862a4e30c248b0526f91ca23ea936cf931f2e173c7af526b8dbe48d2934c511012d35366a58d4d0c9d499e33f8244a4cb14742515201a402128a931c05d12f54986009897aa4bf3c0c0878ec2a4bb14542a7515b8de21e74260915b0ac9412e3ce878d2095496e28e9142a4ab21343ed884a874f0e9c2de5251804e168c28e84a0a48f009c4325239829625ea8f7c63d0c8a152a8f4c5150035435e8bb87ec8e77154439d50c3815a006a856c67921754296852903305024092852c289053640724c1d13f0cee49324c0c54d12ff0c244bec70b04e5003644f800c92f7074c0eb847512f319fc85d4975a27e19dc91c497383c647ba1f2c22107c92596034925492c3086c861493f88a242b2406c057101924f642890a4926700cc928493180b6491a497c78123d1089e10b8226847f086411f48f58cd2435a114c217045108ae10b822a844b085c112423d843208f211dc219047522d647a88b4913323d444c4913927e24f2473c93f122521c64738870910b239c442490b9266242a44ac9651129236e4bc88da90d725fc435442392fe108a488c97f122118c64c0863091bb260446e491992c2260a487c96112e923964b98918910f25f4443450b92f6142a430c97b10c118c6497863090d724c4318450b921e142a211c8e508450036435800c90d321a4006486190c20032438c871001947ce10d91f2a3c701548f1517b909e45ea8b6c05922d909262388248a1b711bc86d45b780d216da890c0652241055e10f81568fc7213c3f1422f843608ba118c21b046108de10d82368e6b214439a4245843a0912125c21d0495090e10e8242a21701a488551d580d247528f3c06523cd43de03690f6a4b3015402c8f18a4af10dc21883dea4ab0754079826ea4a706c400d525182660212927c0e700350bae02f830704e50b96172842905d5493631b854ea4971dcc3e752498bda438c3005247825a0212922c12d020d490e3be8716a483205c2f45221805e488291fc03909f948f631992398c6e152a865c47321950c5e02f91610e160c4c18b9238a477017c8ee48c791ce231a91cc275078f0f1c2215237820e0d948c6836d01261efc17452358a1a14d2919c72b2145442e1ed910aa4632194482522f8c8a17ba916c2ed01c548ae1e692298e1e09c2913c67f0a1a1522912c27504e60f1c889475f8cd21d7a911c937123725fc48d52218d8a47028cac8ad08fd16e616b91948b6716e42d9521f80d20f6c8c5521d8de2130290dc0fd0035130e2e784c2a4330f348765217879643b290ac0910c9d477638791dca4271cb432752118e561d52907c14903c606ba4b3c5450c9d1f9e4be89670fcd002e00580e292a7205c876455192fa254a2a6c54d0c7e1542906c6cf0b4e1fb2445c97b1115257e4b9895ea3d30ae4365852123d1238e4c088e30845482e0a481e32413168c0178172a40f07b42d285fca40b032c0cc5203a3ea478a4bbc97700e91d6636a872b0f4e1d62900c6a3098125de44288e7121a12fa496c1ef11f1171e40b83e28b87170c31a85c691f3168c01785fd125224b44be893311f225dc25286a7101147fe40886bca3fb21bc3f651fb902e17aa8fcd1cb0bd947de26091f581c6223448351f38cce08c28f8c6450c7e17928efc8f912fa01648ef51ef805e168c0a484a5035e23dc450c97b114147b61768766a3d714342a751e98e521cfa858c7292161091e123918ca3cf)) (q (ReplayFast.packedGroup 6 0x1f3a7aed1410a1a18cc2a44f5b86321c2c13b4f598296493c8cc497d863225f27abc47507c1130e02b84c29eab1f642f68809121e23f2794c4050921022e0458f029e4f11b42494f2580561474791486b8d1a21ac49b4f238ac6245c48a90ef229e4802790c05523c60bcc8fa4f1f86ea0eaa78ec70f04e53c6e15786bc9e3318f4322854e9303055c00d455f92921c5a0a3c7fb0ff212e2045c14700aa3e54045805f0abe260491d8f971f4213ec27882090df23e647c884c10d8a24148a790ef128e496c38b8ec30f3a24cc7c64f01a38a130275dc6430c9a152a528d1cb23c526062af814700aa3e54045805f1f1e3e5c27d84f11f323e4437886c509820a6c8a78f8d128e25fc5288716900f1b5490847338c4a02122ddc05f130115962dd84b88abf051c25d808b00be17c42af849d09fa1c1413a83b70aca48ec3998fa08acb022c0a384bb1f2a017c2f8855f093a13f4382827504e601544038ebb0aca3e8275dcf8f0be2471c0ee81e9251648e47af480780be1c1413a83b70d0e3e8c39988231f411cce02a91d10b9a242448788068acb15343ba872323fd157e2af8f9109e63e622afc5f1028e01547ca84bb0116017c38a86f109fa130401c89071212453c472910f128e33f4399923b0abe042492f80851f363e8429681dd040e17347ac85fc8abf3e54378855f0e2e159436186871f3e20cc7d1455f8116017c7ca879d0abe12ec2a647338de20154260914f128e33f4484910f007217c402f873302124a0c92f80851f3614b416b80d303ba1b7c25c81870b3e083c2fe910b0b9a3e82399c73305363e3a399c6f100aa13048a7894719fa241c4af88e500be1ccc3c287170ac6159435286bf0a2e1a1c8f28f9b1f1a3e8c17687bf04e6253635b87548e67017c7ce855f92fe3e321e9c6ed1e35051e0a383d31f250bfe399808f0561051e7808f931f2a0bfc3ce81150116136c2af81470aca23944a5829b1f221b1438b86ef1f1e48ec7d0414789b61c4402f90ed04e611cc1db879d022a0ca434086871f223e8c0a3877305363e3c203885e828f1b141768f191f3a0c8c01986ed055a1c5c00d8949128e051c877888b1142488479e92391ebe01440718003094a17e478e455f81160bfc876829b08123e3a17fc2ff0116017c1e98981205d0f4e2728f9685ff022c02f8f951d760424941925f19fe340c7c9897f1266139c26d871121da3e740ee8f991f2209cc1db86ed0f0a1b1417682ff0e2e25244a3894b129a43bc4ad88e5221e48843b38f3d0e5207f47cd8f5f05ae014478f855f0bfe145c2e880d31f4208b41e94f1f8ab21b144a4894721de22848a1849f000a3c762f981ae9d773e3475d8f010116017c4998f950116017c4bf8f189e372454472895b12961d9c35287169e333e4c26d8f9d1f223b0c3c28ebfa4b614743004ebb8116017c4bf8ebb1d7e1532780cf931d7f139c7cc4ebb8116017c4bf8ebb1d7e01447c984db1f3a3e447af86ed0d8a07f479e8ee3a4423b7687087169d7f3e54045805f12fe3aec040808300be3e4c26d87111f3a3e4413986ed0d8a0bb438b8949128e252c877888b11ca496c91080e30ac63b0c79e80870a2e006c0bb80ce9d773e54528c7851f39275623884968117022c78140dd8ff616f2045cf8b1f2a022c94180dd13aa13ec2798f8d1f223e5c02a916d05de241c44680e30006241487785ed05023e3c41b8f9e93ab27541428f9893ab022c7c648618d96022401582b9015643cc25140dd81ba21824bcc47112f12186045914c8f33146c8a14683a286180693785628117022c78142f58b46078c2fe416f8c02438c250408b9f16022c0b782f48747168c250416f89f63e5c7ca805322da2424887868310c2241444390ef09ce13ec1d1816f00fe04cc7618799011200ac28e80a910ca128411181470b3e06621d1d25f006624cc00b805d1ebe49b44ea85ff0bf607a40f1859f0b423e3c79e819d07463e7a4eac6870aba3e8c3e28a5103d220f47c7416f9f2a45b448388e50d06218437e84e709f605bc2b085170a3a146c7618f9b11470b5c8da416f82de47347af926d1f1e07a44c9486189f63e5c8b68909221e241487781dd10c207f47af85cf0bfa17fc2d086871f3e20bc7d1486190c218042ff85a10b4617347ad881d1eb921863438f3d1f4600bc2f6882f1f3d1e6679e92511d851a0e2798f9082df01740b742f5811603762738f9281173e5404588a301ba3c647918f211e3e411492c84f11e3a189417a8133251e3aea17ac6c523be496c75d82f5128e453c262893300ba3c0414485d31e3620b479342f599fa1c5c792877b0f320a2416b8f2924fa3c6a072c6c50e2d0376451808b1f2a483c27e8f8b208a3e4c8b6914f128e1a0c06e810924be3e647c88cfd0d8a3e6c38b82d70ef61e64430836e81bb41148b68905121a241c446914f128e03747cc820922da453c4a38907111a24148778053208a33f475f813313aa039407082ed05ea000c76e86c522861c5c28b877b0f3246d41b682d7091e414276ed04120860b5c3d6836893ab04cc8b6914f128e082448688c700a63b747c88f5f0d8a069c0d2871713aa09a43bd8407209d3b764c9882d1ebe174c7d04ebfa2da453c4a3890521de41147c8925b1d7d037610488c700a60174499925f1eae037407080891dba3afe36287170f32) (q (ReplayFast.packedGroup 6 0x25644ad911510e61d9c25382510dd61bd40b6827519520f3466453c9887a10cc5f48c0f023622fc60953c3a786011401c8bfca787302c01b8d489bb7376c29e93bc9aa7087c10e81dd03d6077c6a38ccf07960742366cd530d9a4f0c9e453cd8ce24e229e5c043193d4f265fe93bb053a09cc3828d50a7871b346a993bb051e0a44139870518351b3661c863b0c9a4edc01c8537085610f41738d531a620adc01c87810d9a35242908b09164e0bc419a8d41278626f2366c039052209e436685211bce448c6b346cd84f21b3401a87810e52007410d8b0914e61cfc593833512b226f4439807d2786094450681631941354e6988221043e445c9db8037003a354c5f48283187a09cc382829d18ad354e6a993c78a421b2c9e2c92f12ae445425153c384e61c142bc87ce9aa7302c1418d6704e61c1414e8de698b7088410e8573020d0ade6a982b718b5354e15a82b91aa54f0613e8c02a77f119424153bda77a147c28d8c48a77b313c2908ddea7774eec13c828f17fd4eee6a0828317f94ee69dc8291050a35029dccd5104f235da9dbc21f0442006a15bc2b718754ed60d3823a90db173443691d0a59f1c4403692cea7670e8412e53b1814e08a29d7c7470e9a1af29d6c6df0dba16f29d5c8510e62193a9d4c65726014e9e2be84ad0a0d4e960e281cb00354e8e2c886030b7d4e8619f807302494e7e23a867d039a44b29cec657270d4e6e23a81b904854e6633e81bb04894e5e33e81bb22594e5623a81c904854e4e32b9387124a1a329c8c657270e4e3e492868ea71b189c0908899913225029c5c0c7046d4e2611f82c3916e1a3215fc2c308320afa917c67b245e154a8f5c56b23d54e1e228809f04514e163388ae8a707026406c8140a70319d43058698a677163c2fa85ac8c5b18cc31b933a8a3311241969378864b18b428c85aa86430c942188320a6ff19ec0da86110bd14df60c391f2a6bb116c9ae537b81ee1dcc1ad8322a6f30a941605377837e084a9bac0c104614dce311858aa6e319d434d536f813208ba9b6c59902ad4dae26991aca69310449a4536988a6102c24a536780ca09ba9b2c331054a1ce405382c0a6c743b42a653618a2a025a9afc46f06ae12429aec185045d4d6e370825ea68711bc9a151c98d7247229acc66307694b7615292dc91c71f7c0a648cd91c6233415e49458cc625129abc46f26ab103424a5353882e0f029a8c06904dd4d3e370825ca69b115c981534b90b64c0a315c6230d3d1086291862b0d110e3e210838ea693115c24a5347818243a29a2c46f06b2125a9a1c35721b14d06152833105814cfe286852ea67b15e40a1533b8af21dcc07b854ea6671454999519b84d6466a99cc74f0e921af2794c46d1e514c1e42d9306a66b02ec99a533790a64c4299ac0af00354cce0758096a6630dd41d7458b90b2162a997c18d0b814cb647088baa6571c2c138532980ca0c8a2bac6770aea1a62979c45d25e54c9e2ca8156923f09f482c48b5916a247a2c5c58b0d3d4bce33192f2a64b10442485321817e08bc99082e6a6470b9c98f82e08f4b0d343d2532185c2060c98fc6e104c1196622a83510cb14c762c885e6a63715e40a2531989a21af21e1c26707854c5e05f822ea62b216c989c41109314c462bb869e928b15dc4a2530f831a0eba986c06500354bbe35a92eea61719dc34d53098ea2030c1735307881a1262982c06b220d4c0e2368407092942b623b90aca603058c11352ff87664bf621b82e2a5f7064c24452f98cea182c34d52f786ae196623784968457113432c80a702da08aa856c0f321594bd60798322a5e702fc11a52f185c20aac3aa52ef8d761d52859c46d07fe42ca976c04104b54bae36d825ca5d3097412d86b1001e09ca973c46d080a125289dc0a301b60cbc11f913b25cb225445e52e383fa4662970c6db25bf00dc12f50bd80c642f20a6c14d07013d6e0328f5aa50f169c943497d80ca25f296ec8e3119a0b0296dc02123814b6601e825ea5af1b9412e52d5891a110a95dc04125754b4e33e90baa5a3003c13052cf8dce011492f52cd84e6432c13a52cb80820e9412d845d23554b2602086e507520982963c6e7008a12e2962c3810d6a0982958c30725614b0e0a5839f03394b0687084a2a57f011493649678a86259a95ec8e511014aee36d92b9873e098295bc6d3094549963699264a56b143c39a52b386ea0f82958c13106d14a36946887ca55f01a493652ada5564894358826104be0e4c162911308860f2413752ab859e0e6c12d52a9858a110a3e3c30b09161f1a953c6f7009e007c08c92a309814a9602491e32547456403a42d987360b62950c6e504c14a7e1ba847307c14a7631985e8a5371ac412f529988b2435294bc1b502ad4a5601b805f24d94a3e36d825ea0ff164483f528b8cca48d2941c63d0d3149f602e8084a4df07f404242d985b2096a936c7050db6497e13a827304c2432c12f52598dce0982928c455092210c4173520f8dce097a771c6c51dc547fe168825ea39b078c8e3c4c30b9e21b64368908a1c70524044802721c543ce02e82030109438e91884c2a0a300dc12d504f805e0524006920aa087017c04250418cf61792817c3e303d20ee45164f9f80b602127cec1850a73116c33484888a6714cc31b8538874700bc1d14f938e2203dc1394f918ea2) (ReplayFast.packedGroup 6 0x304c6058bf52792305c614851d0ba227924acc7251a161e2c9ed84e30c9a18ec26c85310856190c219895909261a5c5da82991b7a372c6da8dd71b8214743c6868717892ed631d86430d2e313c62f8c4518a631a43c6847d0d0e2ed24acd3db1a16256414c8c4492b34f6c3c58d0b12b20a646de49599a161e2c9ed84e30c9a18ec26c853112b20a646da49599a16256428e8d0b1b9e1e3414c8dca9b9f342c31d8649105e16f414c8bbd0b42373a9edc64d0f1618ec26c853113c6342c5f48c131842302c08d878d0a3a1c944f38f93027d278e4f18bff0f16304c5f48c5b0e060adc685864d087a087c219863b0c92088414093bb180e445c95d88410a62302c5f885bf182e14742d193d3063e30841788b4ca7a71b5421c86490e561af441b882b0fc5278e62d878b1a16193410f863b0c9208848f2828305324eec61e8d6f1ac6445c95d88410a62359c2df8ca11ae614742d1814513c5316e9e78d0b18360a0c6bb4b57853237123c5d3cf1a524f4c68582b7087a10ac3dc93dd05c24f945f48b5709be303c61086f70442087c88b8c0b005610f4215843309ea3c8460b8bed18b60c7c13a83b727b630a488588231056205c5fa8c2d0926301c2e7878b08fa2eba9edc5cd1eaa309441b92c9180e24b45f84b579842088410f9117087a10cc38287030e024edc5ff831f00820bc45ab884110764f6a5abcbf11852303c60586430c76192460b85e50b7e168c2e68b56a7cb4f949e984df13b94f9e00f802518914f96110821f085610f49ee82e1222e4f4c6858d15004a4f9448290ef0532344441b884125764f8469a53e59a6214f468c86f711fd4f8e2d1886c93bb193432185529397272c4e089bb066227724e0c32d067227024e5c9b713960d144e353e1a50e475c65b53df851e0a646a353dd856e1ee42b3875aa7b7301c2158433185a124c3c5847d16914f66215843925d64edc02083aea7ab100c1d753d3856e1cac3d593d327aa1b543ab53d78046007c61d53d5a79e34a24acc29912b147de04491f6a7a70adc39587ab085610f417093d18dc2159c3aa53cf9a160a745fc53c7a22e14029dec6bb0eb9479608e8117189d445632686430a913c86044810d1e41377e02a91f69bb7013c2624d7f843e086c0208198964f1cac8b24b238ae60512584c3cb03b6485c2f245cb843e086c31d86490332172c0cb4a73809e01340258d931abe485c66a4a0d853e0a5c6c592b91a8926f62d0886c92af1e9c908492f8d6e1d7215bc2b71a15230e24e892f10e7230c25146cd823614744de42b79a5a4edc215843d05ce193431d86cd10e60adc15c8957007214dc03f8a0d278629cc6ef93bd023626f2539c4f90522379a506c2b90a4226f419a834d16121dcc59349bf811204340554957a76e21cc215843d05ce0adc4ab864d0c76283424e85210a6e26fa506d3c3181613ac1488c1a937f4edc3668873085610f417382b712ae0ae429f8bed021a04ec4de4957857210ac21e82e70c9a18ec29a8c130a3e046c50642b78c9a18ec5f48039006e00d429b82b718760a4462b895709f24ef441a8c33189218ec3248c530b7e168c5914957986630ec624842b0c7610e43248c63076617144ab487398721b349db8873137e29cc14e853f191529ce14e8a731bce0114588c28f1aa129ce08b88609423148425149bf8c9a18ec29a8873022e0ae4038842b087a0b9c4df8a0d828a26f24dfc51f053a383a439c28f10e5256641e8dc0925f086c539863b0c9205b40b18b23141a186c2df487390e601c49dd82b9276e10ac21e82e70c9a087c31d86490442445c02086db0a6e0a6449793b30b8a0a0c6b38ca11afe14842d38b22925f0a0c6b1487385321b3437f8117057210ac21e82e7043e08844be827510e6445c975840318fa36d4430c52110c121ce37f8275085610f417386430c92351c8ea91dd199e356c4208d4f0bd217440f3840914211b36215843d05ce193432184330c7610e4324893d0d9a0c7c439828f053a0a644df892f1aae38cc4ac8dca937f10e43248c3b18ae31144acc6db0e0a4774588492f8c7619349db86430c9224f421e84330d9a0c7c439828f053a0a644ac85370646007421582e7022e24bc4df85211bb526fe15c80f7137924be49793c71bcd24be37b82b90e521c144df8d471b6a1b6c365892f0d7a25443eb8942937f1c1421c864923aa47744df86db16231af49d987e2937f190c25d86490bde35246678d5b0a42174c5924959887219240228d51137e351a439c43d08661b3418f863b0c861934324893d276e10e44398959093a4f0c148828d1836301c4dfc7050db2477435e88370fc525664398be9057210ac21e82e708661b341918d310f021ca4176864d0c7614dc605892f0a4225444ad80f7137a47949e44873887a10cc366832301ee4edc01b82b70c76193401c8537085610f417384330d9a0c7c698821b0c86192443993c318920a441468de71b6a48ec8ea84fb1bea33746f185e90ba229d459280a1137d21ce21e84330d9a4edc01b82b70c76193401c8537006a1e04394831f05da007421582e70c8619244398c3b125e14844a889bd12b6046c3b38f950dee22fc6a648738f0210ac31d84390c920a4414688730a42315c6198c45106e13ec63185c10766255e2d3838b162121ce3658729043629cc39f895112ae)))) (q (q (ReplayFast.packedGroup 6 0x327c6b58d4b148a353c13f8e1e9a9737fc13f8d4a9ad7352413f8de6993f32ec13f8c9e9acf0b4c9ad4ca18c9218ec2df86430346179c6b98d6b1ace3284522c5cf0b46078c5224db98c9a190c8f391cf0aa5361e10f822100da006a6b7c97f0a9d354e326864304420874083830f0a91338e326821b0c76088406980cd007e14ba634c0d90a9530f630c850494fb0c1c032897f14f9126e24d8261073e170215bc221043a016c92282b694fb19343218ce292af19343218a7d12ae30f43e08c69060e338e61d854899631c5c870925a98d3255c61e87bb189e34a46828bf900b61a8c13f8cfe98b72fe4627cd290516341261ec95714fa30f2625d0b7090530f625080670c9a190c2b8854892af15c44ab4c3b80da44925dac8d111dd255e4ab8a7d94fa1e9c3d587ad094219343218bb517f245144f14bb58c9a190c8a34b259a1634a41428d0494fb1eb43d384a100ca016c62d49e393c6357c14e8d7693c70a0c1458d9e92af1934321854e91870a646b1478b8dfe4f4a366c72b0e1610cc21c86d527a6459440883e08d0712846858c39021a045c639805b17f1128625093b70d06230c68546839a521a0c27c84a08d070adc4ab86830f161b344ac8e0e8d9b12844ab878b0d061c2c68582b704ea1b34370803704c20a6c2018dbc8d9b1e2c3668d0a8f17342c3c584a1043e088400d88c3806e0a4467f478b856e255c326863b09422a44298868312b2342c3c5843d043e10ac1108de70a3a00ac00d8037006a0b846a88cbb056a1b4c461495992fa193432189588f17255c34182b70c9a190c4be878b18ae25664f1854a8f17342c250821f04421e2c1488c3a8d072c942508d0b043e08843418e0f003600dc366c2911f291a0e250821f04421e2c68584a112ae2c94341864d0c762a44298843d085610cc1709115224a0c8c5da895901ee1b324accde705223522341c6a314fa2a444ac821f0442006c00e8bb502360ad428e8d5120961a0a5dacc3b0522315a592c64d0942190c273854894fb313c15a8f9492b3256462440ab8a3a02aa4f3ccff051a34424abc4a11a16255c4f3911509ce4ee24f3ca7d13ce151c68c4a7d894229f4548c21f044200e400d4a7d9a1610f4215895705c20adc32686430c7614c49dc87590a9d279e25d89571a1644549dc82b70e5610ac21e895705c21b546584959856a35224abc6a309411e2e01b801a8d4700dc9db44a18f16128460989591a16193432185490a960a0c4be8d6e89430adc68593cf0f1625644f3864d087a087c21586430442128428b86a323ca29f42a4854b0eb20b8488b897d12ae14741418d6692af312c61e86fd12ad29f610f822127ae445c9f34957809e1304141828f0532243461e8c3b188a221495d91d500ea30cc0ef8c368d47128428b8d0b279e1e2c4ac89e7056e193421e821f0856190c1108be90a3a302c88b82e11521128615b8d0b279e1e2c4ac89e70daa193410f863b044212843518bfd222e14c44ab9114815700ac2b18f25122e001c44380aa8d4725643c5864d0c861524215843d049a0b8468582b7279e1e2c4ac89e70daa338a250cd0b0f164f3c4ac89e7043e0884250828f053230ec5da8c448943342c1478a7d003e342c3c591e5279e25644f3864d087a087c21586430c76192411084a105c23534027829927764f7c63491d523ba243466785ef1ab622142e98075164a354c00d93cb22951286685878b279e25644f384a10442087c88b82990d4636e2250c78b1a1647949e7895913ce128448388e505060a642b1879f0c9a190c2a4854b12fa358c41e8d8689431e2c53e8d0b23ca4f3c4ac89e705321284110821f176b445c351c84109fd12860278221043e445c00f8db50506358c5da887f122e01d425088fb111226fc63e897d1bae372a250c1dd0442087c88b8db5043a128c25086a30b3e376c6bf85c91952074c0ef8cd8976b43bc9004a7d9a161e2c15b93cf12b2279c15a8a7d10fa453c6e78bb518d1375e3c6856298d31934321863b0c9235346a3804f18d247548ee8ccf22e6356a6e7c2991a15338e3958cb18f4e1d5a634d16d1a812ed6159864d043e190c31d8221222e14c4548c7590a9129f6685878b279e25644f38a7d009e01340258d6b19c2475414c8db894fb342c15a801f0f1647949e7895913ce01d4141829914fa35ac6a58db923aa4aec67081df196129f66858341067a0cac14c82b50f1647949e7895913ce0adc10f82210ac624548a784c10dd61bdc53e91171aae4f4c6a34a7d9a160ad415993cf0f1625644f382b70c9a18ec29887591bda29f46ab8dcb2576330253ec01f087a10ac10d843303be2ed453e8a91153e1edc3d38493063e2f168ea8cee976b02740b2815b25252196877886502c212824f3cc1b043e088414793c71aa125669e78d290f160adc4ac89e38daa1cac3d3864d0c761364298875492b3088410f89e30036007425d878b1a16193421e8643086618ec32484d90a62256490b912521da21048ee83230bd23e4c5da91e513ce382c6718e190ba2079c204899293cf190c32485e913ce378c6fa8c6919b9279e32186490bd22f146298e250a3a279a5e2cbc518ce391c67b851d0f1a012c0f38563257a01d25e2cbc50a3a30dc634c5d113e92f164f285d119de279e3c6872513cd2ed632186490bd2193431d853117d2) (q (ReplayFast.packedGroup 6 0x30942e085a507162dd2438c0451acd0f662bd8bf112ae305c60583d9106e327c6b3800f103a301c5ff821f086610e410e83df1852076c1dd86fb0b9224b21ecc57b12ae305c5f8802f17fe1eec36a8c250d9e17b447b88fd12d60f644158c290df61f64906894307161c9c64e8bfc87b315ec2158439193e0ebc0d5c2d325d5002e69689570af6087c10e88f9001609343708d6705a601049d9800f003a09741c181ab189e4f0c60d8c1717e2309436291c10b4623f444f910f12d6482c9068bf50fb230a41e781d103b6077446241ab9a5a002c37082d304ba0e0c47c93b312ae359c0228041003a003c01e824d0af6190c3248a91026247742f483d910e606ac6438c6d192a320443891d690e733ac66e8c9919ce33dc67986c525b6168c3ec91fc835701240d58de318a632dc714810b03be202c9f041ab8356174471c8df519921b1496d8871a1e2482a0d5c1ab199221cc63341ab8092170c10e88a1197633146568c330dde475c2d08f550112240457981ab10e122864398c631892475c3ec886e90e7079c024810b0112413c6f89207224e01d21ecc01d2786305c5f88be917ea2fb4905814901120144006400b80163332098ca7d00ca04c20d7c06510e5002e2bd8a4713ce002c007806518ea06bc084810b1052315a0d7c95711f215ec5238a911a16279c70f800b00da37fc2e78d510046079c02589768017255c47c857b148e2a4468589e71aa2008c70f81e70096477471c8b09001621f403a400b8ba2079c025914f111622841ec8dff187643b41768307076e31d400581ae961315ec52389e7043604244398c750216044c62b8e0f05ae149c0694a91843e190c324821d00d2442c5844131826221ca4f3c29719fd23e62bd8a9113ce23e463c49e7980e279c60d4a918af629144ab8d6705a6010401e800f003a01144bf8a910f824ac45fc857b148a31f468f80491872387c6e28c5703e202240858075254a21f46ff888b245a30ea61cc049053e32a46228db51b8207b4910810b10152a46522800f12fe30e24abc57b085610e454889571a321b846b382d3008209741d78835148a29f46944a45948a306c5ff8289180d34a63268a911a32359c00786431add347e6e5829f1c6531f6645829f18f934664ab8a910af619343218c9f14fa347c60389e71a32306a68fca910af6255c64f8a7d0c9a190c68f8d1918f1347e548857b12ae327c53e864d0c8623e468cc4e30a95327e64f8bfd17fe09ec6034957952215ec4ab88411a31255e326863b1ace0b4c01e80450a62255a68cc64d0c86291c53e8d6f0c8619348a28a469053086c110882892af255c3ad4c398c86193453e854e948f30e45238c1a9a2300ec09e4a918ae62a42437c86f241931d6645829718e9342e6758297199d33362bd8bf8993b0b4c3ab4a918af62fe43e08c9d0dc2359c169804104ba0dbc206842b08720ebc41a8d11053e34a2522ca451521327627a8c9c993f327c14982871a81327e6b1827d1a8d327667f82971a5131e66e282971a8d23e614f88f8987330e46bb827d1aa130e614582971a812a466e2828b1ac5291e5ff827f17f9291614f82871aed279e14a829f17f923e660d82931aa121ce110821d060e041a414c2d701991a8e37082dd04bd15ee3518c390af6017410f821d148a442c3829271152234e413a8d311a2a1bd41db84fb09ce21cc6928d1903a64b8c2e681dd11f232722bdcc390d46279c2bd8829148b291c6824829932200d410f842b043610cc31d84390c92017c3828a9104ea0f8440e8829075a16f40cf49e78af610cc21c8c39199a291c682805f0e0a2a4413a83e11052139c1078a448d47291c682805f0af6342c35189e6948f15ec688828104f6291a639cca50b46363a61cc57b1a2234a414a829b148f33fc4c88d0a8af715ec523821f0442020400d4a4780b6017c0308a47164a327c4c88cfe948f190c3268c388af71934321857b148e31e402d805f00c201746688cd5050a31ca63cca47094200cc9db4c7399d630e63c58552949304b42a54a47932215ec10f821d199a01740e981d1079e0f2c67f8873193d264601b8d6690e7190c32484e709f617922bdcc79003a00e401b8033006a15ec35d86b313220acc61c8cff1a2a1b4c6b58d1f0a3a21cc64e863b0c920e0c1c58d350ffe20e42df499198f200cc4c8457b98f200cc2bd899192ae193401c863b006600d46b585310eb515ee63c800f0066128401a80370072190c31d8d4b1ae615ec1af848f0cb2469c1398cff132213ec64f457b801e00cc2508035006e00e44ab836d05da30e42bd899109ca13ec27b8d191a52354c68f80570de231cc08791f69323327468a863b0c9216fc5228d2509c2168c0f18d1f132229242ae8a468af7327468a8cff12ae1934215863b087219242bd87550dba0ecc2e28d350716169c30f8a2703c634926b9cc790066255c3588c79006600d401c8755229635ae27b84e1148b190c32481a30bce18ec2df8d19148a34926a5c07f18f1327e682827f1a5131e663c93b70c9a190c8a44c7998f204d409c80790941291664e8a451a2931e627681a30c8618ec324808509ee13e4270804700b6017c2f385cb0b7e328464f86e11ace097c16e8c791bce32ec6ff8a451c3d31e6379828518f231046cd8d9321c6329264fc6490c7616fc32181a30bce) (ReplayFast.packedGroup 6 0xddc41a49e7817e4d724f1c66f0cae1a324eecc5518a6193a4dec1cd24f517662ec823c933b0fc42434989847e4b94091498588b608ca4acc673034e08f24abc0f5027924b62fb862691f30d7424b48c58cfe230e07a90ba914317cc86748818ff64cba439c1b908ea0f7241ac31f06460234986482988b24bf41d6455b8ab60482406c06523151ee633482348f1715ac91a4769814208a23b2c7f30d791bee0be91708deb1ca43b246cda33a44b2357c5a5071605ca351c6e105b6097a2b2c0430ac91a0e36092428c871994286907e8ba701740a581fd03ad16e610f8221003d15ee2b391ac8873018c0ed43d98f721d52098c131131205944ce413182da059c4c2401f807a006a005cd2d001604c466689e307b20e24250806d026233341ec83890942278c032801e87b30f646cf82971a890f6614e8b10803f333432686430aa61cac09884390c92278c38583d90b6e15ec14e828f1bfe322c6758d51009e044437083890942315c007801f01124594130839f074232ec3f181df24560bb4071888d110201d22bdc13107b233546c98d9f14e60a5c3788d4509821b841c4890d09421a0c6208885001e007c03a8a0d03be32921ecc3d9053e0a746c543d996ae367a098c57b0c9a190c36a8131071212845fc83d90b7201b403285d30e561e9c3aa85670a95174e0988389094215ec5fc83d90b72019403689dc87b320ac2e981310712128400786d504c215ec5fc83d91b5a0a641418dd31b061e2c38284030d45174e2bd813107122fe425080690b721e2c250806b0c9a190c03185528b97100c20781d487b315ec098838917f212841ec8cd5186e0a641418cd919a21e2c036806519de33847908c6e87b31c7409883890942003c94786d504c215ec5fc86430c7610e432483d90bd2172c95d878b074217043f186bd0e964b1c201840f0d461abc0338ca105060efc6c985d317311abe25084cb00dd1a8e21e843300ca0c8c13845cb8daa04c41c484a1001e09842bd8bf9087a10cc21c864907c216e4032827106461cac35e87f30fc516e62dc88c31abd16e614182871b15149e26584fe87b304c41c484a1001e1b541308841085610e441a83af0c3218946bf4389807a1a8a098c57b02620e246018bfd051a301c8ea857b051a301c41e8c2d17ea190c31d8649108220dc41585e9182e309461485d107b21ee460986970d0e2f721ecc57b182e17441468c07107a30b4321863b0a4e0f64609452789be13ac6078c0b00ae45cc01891f8871315ec098864d0c8618ec32483891a8a4f7c8ea8ccf009620f44208837105617a46a78d591ab6079c2e887250a4e137c2758d4d137a3522293cd4f1aba190c31d8f9507b31a5c3cf868717b50e26149828f1b16149c1ec883d07110f6621e843324564ca48ee43898a4e36948ea8cd50e0a1b5421c86491b5a0e2441b86f51b2636a43f185d30fb21b441ec45278e0a4f4a1ecc6af0e4e1af21c4cdb10866190c41b8dad23aa3354382843d0c76192425d806d187621046c393d309420c8c6cd85e9117e00fc01d8d9718e6174434386970b7a2f32098d3bb1abe4f046a2400b9a5a002c1c4813107b233fc13e8d0487b30b4c6b38871007a1eec3ad8567229504c6326864302621b341ec85b90a4d0f6636685cb07122004415881d07b2359c169800f27b1149e2e586cd1c0a15ec4ab85271c4a1934098863b0c86192464883890df64f5c6ab87690526079c5e28dca8d9b1c144bf830900d21b3413847698092317c723810b2546474237dc6d50e0a04c432686430c7619246b382d3008221c4007825d239e09d42018c911c4a38147238cc11bda372c02481f127c5172e3218761026219342dc81310b95149e10d822105ae149c09b84ff007e14b406a45cb8c9a190c3b085528a4f086c16b882901a600fc29384fe87b3355c72382931056372a1c4c6d50af610e432483d902621c145f683891056475441b8c2917ea1f8c02885cb076e43b41388c0f0f160bb437c91730d7a3084483872712be1da22e5c57b071220ac61483d9106e30943ec91d517ea04c42e5806d101a303a1c4c3d90af604c41c48bf500d2172e8e78db90c9a190c2dcc4df0a9d0e261ec8705026219343218389076e172a1c4c3d90e0a15ec09889570c9a190c1c485b90b9743b413883090aa516e62bd86fb17fa068c6038957182e087c215821b086610e41f0881d184a0eb41c385b9033e010c60585a116e916e61ec89570f761934321863b0c9216f426c84eb0b7225642a44389980e305c0f481a3085610cc31d84390c922fc410885cb07c2207461285c1075e16941c48a268b97068c60b86430c9243b460785e70b9e28b21ecc57b12ae305c219863b087219245ff83d917ea172c5f881e310e6301c64f83dd042209ec1dc8d6710e24f0c2df85a3145521ce5fa8bf1182e078c5ff8643086610e4324882b0bd20f9c61483bf0ba2083451645cb8af60f645fa8bff12ae305c32184330872192437d8c9f105617a41f38c29077e17445cc43d98af62ffc1ec85cb193e1bee0208d668b9715ec4ab8c17043e087441592bb03fe30a45fe86fb10e60edc4508c0b0b9600c400781d30b9220dc7aa8c249143087c10d80430806065a439c6430c92087488381d500d617921ecc57b12ae305c215863b087219245f883d910e2327c5fe88370766))) (q (ReplayFast.packedGroup 6 0x1cd435e53d98b1e17621ddcfb507763f529ebc63918914f5630885eaa7a70dd41ee53cf8596110a9e5c67f279344b403190baa78f11640c780c5045d4f0e04293c1006a08ba123c21d048e090a9e0c03301094eee6fa8242a7734ecc604829b18394ed631986370aa54ece6028d8d053e36829d8c05d03a14e2e6c68d61050e30129bfd13d231a0b9a9b7c4c7265f19ec2a4519fa33e3a526a4c67b1a914ca66ec8e3d053e30ba986c70f00ca09ca984c05b010a0044083530180b6091a97dd1bd24f94b962ce864ea5c74b8c14982871f154b8e72e827b1cb54af695e8289050e39aa95ecfaf053e3972892d1c922494ade1cb8442a563237445552878c224702439c1b9250e21ca954c15904214a8e8338e95052640aa875c67f225a43ac85d5293852a3e2a943c3e10e1e09cc0328242a4f71164129818f0755075e02e81d6a4d700cc170526580d225fa929c01303ad4916191831d0e16490e02f8274a45b4dbc092522b91ba229290dc5f1109144161aa82a72209483e23b90c898731d3c61c51478806451a882c4772209483606282e0a19f17d48675207902e07341f05205834a0f12901c1a3225932b63338caca4034cac8d351ffa4564cac87b826f26ce47f6034922ea3f3032c8fbc669246947968f785e6a38348a487b826f00d217aa8d3d0f726ce15328cfce8504fe3ada8a3c3751c3e432c4279146a33b11841f98482a31745cc0eb4b9b97360fc4517517386ee052c1d54b9b87e62e6a5b0cb611735456e21b83b2a20b1dcc8824745885e0ddc3a0cdf521751a963a286a50e81452639287d4a28f0dd4865847310a231ba8a2c40f22771c94312884ca24f1fec0c683b0a24b1c1c40c47659c161d941d851158c4a0852636c45918da0eaa878c7250a0943ae0d88df4a1c71d4417250e1855e1cd239ec5510e7935266a485e68a332ed428c50d3898e13fa827cd8f0ed1412e225876896c3099c5b04fb7807e16fa7c9c4c70a9928360df8175899e17aa0b8c42f086e2832002c175000a05c2781c67f0ee63c0a7abc6350c8a14da7aac62504213c4644b83431e0b23ac2424f03820a47aa723c26d21b938e669e8d3f219538ce0d183e09c5319448634e2590a20aac2214e1f88b209543fc83ac9c3319ec8f54e0f836e494a6a6c0cb1a99379e04c8de69c1709543fc83b09c0b434c45e4dff83624c9a6fac101233d37c61f88dc49bdb11ac11f4de788b606146a64de38206486a6edc21f06ee43226e9c60f0425358e07f8d629b9f094c0c483b09b97063c9c54ca581b611ac6524dc584ce3e9a6e0c8d1116136f62be87510f9536e62be8f909b6b094c8be4dada31a003c83e4da985d21efc1704da588b21d3c12a82e89b3f01a41394d9b8cd6193a326c2210c9a15242a784cb020d365e875873e9b2705f40c7801a9b1f22b42424d8b837228aa6c1c665198935fe85b84849aef42dc11f4d7380e639b26b7d3a5225930ce3068c32949f00ec9024a05949e06b45024d6b886e10a41d64d6381f2006a6afc43708520ab41d783ad008235760bc801a972b351421b84291ab12b6e5178b95034e2b6a6adc3790fc521be4378bfc9ab30eb41d7804104bd355e1f88fb68e6b144c39a4d5386ee006a6a8c7f91089353e85a823e9a9b19a411b4d4b82fa006a6a4c6450a91351e01e83b29a8b0c7c68c832299c718ec3268ce30a6935067f78f9504fe3eaa69acf051e0609fc7884d31807e141a685c4891a1608d2694cf1b0885347e01e928e9a33019413a4d0b80760342682c235091200ec83e4cff915a121a67bc1191d8d33ce1bc844299df31b41d94ceb88860aac35e4ce7989644da670c947229e478a66ed0b708fd336622c83932551335601f84b899a300640eb4ccf81320492666c05f04dd33261b58fc6998b12a42974cc1895232ee30d85c2996f0e4c2214cad832608da63ac7fb18e92c263338b0899530aac95a4c758c3231d2652c673047d32862b39138993f159c91a4c9d88ba032c1734c9986da3f1a64ac4750885324601e91fe97eb116c5fa4c8b835a19cc11e4c87831a170a640c619032631d263ecbe904be00dc2834c7989561ba263ac4a90b8531ce1fe848698df1af4631826d07bd31b621b82e898cf0e5c1744c639022205435e4c5f85f623544744c578ed61dbc35e4c4f86ea3d5a624c45b091131162b887d2988319ec2a74c3988b20d5412a82a705c530de05193a09867131c2f5476d8eda1dc435e4c2d88d644ea357c02d0d5d18a608a915a864b18a41924c2980aa480a3afc0110ebd29f63fd8a7c944f143451348f988e223e2450c66f11411a0e376868293830cdc4e04c258b324dfa610c6732769218608688609837113c9804c1786c24c22609c06d1f25303e0149264981700bc8e04c0788a22f32601c031256d2ffe37293b297fb00bc9434bf980ba4b8a5fac66725f52fc636d826085b300f416c46f580ae45ca179c7810dee0bcc37a48f5843623d25f6c457046528ae33f8a2a8acb1b8c2b24be9808a483a131c04504c52f76238939697b719542ab868e871f0e3c15d4bcd8cba4ec25e2c65d232a4ec25abc6790c2e1a6a588c65d090622b49d84b09891208d404690fe9523064411b4a7d86ea064c9ea4a73902220549d74a4788920d0c23f4a2d8cb64e1a3b4c65d0ed128ae23b81050495289e9358530941b) (q (ReplayFast.packedGroup 6 0x478622d821b0d7647846794ac787e22b1aa9fcc4b047d54f623593ccaa77118ca278ac28787119c1e155398caa194c5df55378c6a055a9c4c67108ca4e22a9ac6450aa526de199833d136d54ce22489c28bab19bc2ea4f339e663a7c0858ef099a3005466849bb866a0cac4dd553181ea4e62a97c017001e067aa96c0f52735527e3f8949e915b301c456944eaa5711d44624bcd814e1ce45e6552988d62562a93c32b2a4d0af646782bca63f0b9c020931eaa4f0a9417b552597d24d3c8d88532aa47187487e8214aa43101c24c54a982da52a4a5948c38cfe11c4461551f86e6108a56dd1b125da08ba502ca0515b548162349204aa3b199c11a543180d209da21cd51508712be6a8a9430940b2be4502551b818a0f560c1822e82a30f540a855199d8e397c0858f06a94f3894a538260aa2f00dc04255158032005c08355138a8e14fc27e47df8dc61ffa0a8c1510fbe0e02996c37308d24cb2a88c14b0485543e31a91b8a0b70ee482d54fd8cd2060ca7e550d8ff64c3aa85c1bf00b6084a6b7c67d1add353622e8d4c9523199c22e80c51521542622a93029b8b0fb46e24537a5ae4d3c8d8826325da14daa83c24f1f19124e2368492aa0b3b248d88f8eaa0709b41f1550181b2524aa7fc8e9289d53f60638230839b073451554fb89a601baa7cd25705d153ce40794f2a9ef203c2cb85e4a9eb203c4099338a9e7204c9d74e779bea39dc00d47dd8e1a1f72902c8bb11c24812211c2a5089a108aa78c45713a932763a88c9ca40b0dcc1f79204a92719eca4950dfa1be1caca6954ef902e181442354ed87d63372a75c53f246953a63708754a9cf0fbc1e254e58fc216641c054e386fa0f7a3e6c7730f994936319924c8b37166c3f154e1904a20c43f154df8032033a2adc33b0ab5413e225904ea9bb131c28254db8faa14fc3e647e78fce2522a6cc485115a52caa6bc3f92816306aa6ac611102e212a249c40709254c962389324a9a71ac43bc54d188e2115424b54cf834e07daa66c7030d792f369a08dc11799532e85b8c8aa897512c45754a78fbe529aa64c461148d531e30c884ca98b1b8417e54c384d60c72a60c3d1063952fe01e8bf0a97b0df4a5dc7f122f50bf601b826085f30bf420e82f8a973205c0e085c718764f52a5bd4730c8a44e29f0c77327c152d63fb884ca967113c32d816d044d52c62308482a95f00d40cb4c8b88d2322a380c701103152b644b8226a957011492c54a9915e236c1c6532d835a19cc1e2932d0479529e0098380a94b0d642378492a94711bc1a88492a943004c00b8084a93f1fdc35e549d87da419aa4dc03d2541500ea018fcea93300f401d83aaa92f476c60347ef8226397a3f5c7ef0d4e1faaa4ac4490579494ea45925301a1524e26385528583112416054918e5a154aa47c00f033152361d780410759522e00a800f01a1521623b94848a6f199429b86450b89522622d8b82a90f18942835485a78603fc02e8242a9070ff45234b9ba8d600dc1d54b83830a4b649ae4a3997362e0c1fa8a38a9031dcc8f54e9585123a52a3fc5670cfa131c08291aca8fb0ab405a9268a8f7118423f547981b250aaa3bc4c723cb19ec8f24af98352069457c5363a6c60c826a3c03b1a8d51d6301859128e712a487d54718dba1d5a12cc18f04b20ec2a06c719281951be1569360a8db4cb41e0546b8756511c12f54698dc21d5a878c62521e1519e1ba87f90fe631ba8ecc85123b151963ba87770d79518ea2c91a0a8c316443018665095216f2a2fc1c90386006aa2ed3fb00d20c72a2dc09926c133ce4278cf2a8b300ec01e83b0a7f74fec19154579cd6397413f8e5a9d8b3b14769828b1c99342e31b85151a1551569e08033002a033228cc519289d372e334845b1b95514e44b9386a8a3166432747418cfe1d02a27c4490909513645d944b915207daa24cbf508b6086c3348f9d11ea1d7c6a58c48a633153c2a685132631481e23a920683271fec3338192a5b3511c96c83aaa88f0eac37283aea88b1d6c7e047458cfe1d12a21c45b031e0ec401e822ea8834d8400d4c9586ea3252a1fc7e510022112a1ed0b518414f6633985f527b1064e0c990b8a8770eb43708d58a87301cc09154378afa1f2aa1ac8e70a4550ce6e082c0a51715ac945543180c60742a17c181075d50b615282baa173181485c542b8cfa092aa14c7251099509e28d8c02a84b11c485d54238cca14baa10c7f90fe6315aa0fc67f23d5507633f90bea837370415d5419852a4162a0bc57121e150563e090a29ceb3a2473a82951d1d504e9e98f1d07c1504632386390b7d4b0629092c0a57b4af47308fa705163f3aa07c215041618440ed540d8e1e2112a05c8ad090517662c786730bb150167fa85a11fad40ce32d9404a03b4634007917c9cef06dc933491f9cee40cc48f8e9a9cef39dc1458297203950264aa894aa80f196c225940582ca089aa01c27f1f4d500626893daa7ff0b441d553fd80b6017c18e53fb8eee09d418e53f9837a466a9e7c45907264f3a73bce7704fe3a1a9fbc16526754fd625c92c7007e0b82906c45904a64832935c45904a649aa9f9c47109294fc63858778a7df18fc9f6c0b3012d4fae14c829d050641829f4c7fb19254f9e6fa9266a7cb13242a653e38e32212a9f0c56b0fa14f7e2cb880f27bb1fcc6ad53dba672) (ReplayFast.packedGroup 6 0x27144e6832d13c1293e32b86550ca62a6a180c5710602461ca0b87250c4a20fc41885011a8211646dc87bf06aa2adc68c850d0a6a1524168867f076254545274d19a58e12e41d686b106ea346473a4ab7808a2ada6dcc4590f9e3e4436f93f5258e35aa6a0c3010ae21c942809417107e28ce5f491b293eb0c1c95e498788d62d12326c451067a2f12271c9b527122782180c4e30f8a261c1aa8c3b1466138c4c38355187627d418087c50992019c2a285430ae21a04283864d1a071f1495e464d86aa116442d8571081e100c41388331a063d2489e864d08f20954aa44d0388b2087407d8d5315920ecc8c88199029e10c421a864f1b5214ac3354ac984aa0b1488b859b27b5261e42d84e30f8a0d941838a3313ea138c42d836506020c1c8d087c5098e15c428395591d8a4af45f4840f130d27d618084e30f8a1efc26385450a8615c434089f508b20d54129956b043a2b2441f883128b235ac1744ac9a87a141a4fac85b09c61f141b2830713ea28ce41f92bc93eb216c2718365060e1f1426385710a0e00fc02180452ab228cc76289879a820c2a35dc9870bf226c2185c9f50bee265a180c4e30f8a1efc26480670ae2116c42d859d06020c2c28388251062562c049808d01f603f439a82351e920d9431a82551ab61af2185c85b0f8a1efc1858355060e2fa473a430b88b60d9435d91f923090c062b887c500ce167442d87bf106620fc28386bb01fa0c2c1aa830117d22b246958d03052e2fea35dc45b06ca47e4963923701f6364c3a283b28b3b116c0c7859d045e141c01e883f10620ec22cec45b031e00fc11744e38a8a150c2b8868109c61aec3128725081e141c3e786df0e6e002c2ce84b91b72097c8d94cf79d2e33da6a2d03120ae09f474c49a9a7d626a4142829b1d1126a69f58e8f05023a8235dc85b09c6131c26485450a8615c406c88530d021c943e787370016167435d85070be220fc412883113524b9421286a3229a0ec487680d707c126a6217843706ea0de43a28d4526724ebc4d452e5a8760ebc70f87490332166c35e46bb8ae21c943e78737001613242a286df0a5212e46dc874704be453461d90ed062a378c9d7955506ea100ca33859a8b3b131c264857100261aec26b883f104a20c4a2c92e5291a10b422c859d22824ebc31a8d5a8b3b19ac327859d0d6a4ef2972c01306f24b949d7866a8d77004c3928507274e1b7c335943d085a116435d864ea87b004c39293a70cd64b940228043287a562641983b2a87b004c9d38043008a19ac1d592e588760de497244e389c60614519c625081e0852271c45b098e019c06c8853287a56242f884e310b620fc41288312b16006404680fb01fa074c61d8e87046a0f8caa386511465562e22d8d531b260ebaac4d43d08b615c439287cf0a0e14a436f84b90a5a08d2ac3d5871d1a09e473e5587851e0a0c811558588b6086c033822f046a0e5431c84430126364aac1d13d2a9150f6a1e883f1062510aa1ecdcb031e116c2b887250f9e141c66a822e946719c49e6868d08d224d45cc943d1465560690f85e49433068c16149af88c244c24d6c9af134d26a6069957514322b9c4d6906d1d8e3eec72f8119135126be4cc8c07135d55fe0508a5e968f19c443d823a95c7526406a4a198ce24f349c4846b0d1a2d1c50c943d1269299e49b8941112e23cc2438ae3157a301c533557d817a006a944c37725114b7e37092dea52f0ddc94b492f8d6224ba7dbc0d5032a3edaabdc1d502ad55e62328484aaef1fbc08881151ccd55d632b8655154155ce4d3833d2a811fd63fa917aa807500c7c74d419a820464a2b55718a0e12a4257875caadf141c26485b327b61fd41d7556d9f1a3efc14b8e5eaad700440078106aad30b944db8f8d1f4a09f472f5567936e3a1a675c45919d5559648d85a8aac70854109817903b5558632b8653154d557e5c28c8b176155767fd8fad05123f326aec03b1ab9556e44b8c06aab33fec734828b1f594bfe22c92feaaaf3fec3788fe499ab1b7c66a46bb8eba1aec2ce518182220434726506d889641662248a78a08f54cc4d4d1af135226bc4cc89a708c622b2783cf07208e3b3c0858e66a08f043c0898e4ca04b22dc11e4f079e1a3ae408c8e508fdf3c1c3f78fba858719c4161823c94d3028c04f8a689fb311946bb4cb7873632da7a4d23708b20d9273fcf49200221bc7ec4e7997d2545c2834e759cfe409473c827f052e39d2812ce7f053e0a2473a4e799cf20a2c80f4e7f9cfe409413d82931ce94096830827d1d4139fe81c9025050e39fa74dc18902f237d2677ccef1d3609fc14b8e8c9d3739f4145902299df411c757827d20d92ade22c803f008633ba4d6cab713593a5e74b8ecf022e399a74bc11b023a393267bcfbb19ee397a743ce9720a6416414f8e869d2f460474d82891d2d4606145828720e9456e8c082e505c600ec8ad55558a861f72aa9c1bb0c1e179a9e9c06300ca4f4aaa8c4fd13771b7c3ae49b7936e26eaaa7c65517492b2622d821b138f354c22149ad957a2b2419789ac937726ec583833f138d26de1a489b6aa9b1d442b591f8aa97018c02d8210aa9333cc9ed5547aa920d24aa3554993520ccc4d65547866a2b223dcc0c10f712adeaa38ab7066e269aaa3c32d068626a2aa2c67108ca550e34788b7047d550655e833f1359))))) (q (q (q (ReplayFast.packedGroup 6 0x1ef60f3898a8e8b515c0898d348df715348769363060116ce88585e48a8b1fbcabb8e51023a3c322a0c0d3258e30ecab4452b8a56186429589bb0f6a1ecc3d787a90f7a19fc049883f106220943128541235a27d22a0c82904a6095422c84cb0a82315c1cb859b0332006c8b880b305cd150622c8829075e09546d2452b93761ef404987b508b21ea43b587b30f5e19fc10e94170a0e131c265854128422adc37d88491052095462b87dd109e0de41d785b30a8a14ac17384312a2245c237dc7b50f525084413840f0df61514257892f18ad1bee55b84ab18ae499c3a2859b12f5151655b8459258e151417186fb25fd26ee3de867f012626ec418883b104a3a843df87c90a9e19146ad90738a9a4f9426b918517293a863de89bb0cfe024c7504ce199c21a0a750c83b0ae24f942a787cf267219141bc94e09377024c4dd87bc9d333a848418e99053e41ca8c2c7f923094a5e6ad8b94a30b09543744b958d7a0aac9ed49bb8cfe47ac22c857127ca1c94a0b854f0a0e131c26586450a2614544dd92c7172a1efc8c2883308062adc6a983b3223209125cac7cf23f21d924ddc7fb13762e523b2c74f258e12e40218764a3f320cc4138d5b267144f62259132972b191431b85c0937706340c0897b24cd1ef60498b950f5219fc3de854f0a2647ac3db91f91376141c418875d0dc244f28fcc7a90cfe1ef42a7851323d61edc41f875d0dbe141a5cac0930cfe47e45ca528988a2089a8fcd42521f20d928c2d2c7230a1fcc3fc86bca30b19fc89e4b958ae22e528bdc33d069227128b7c42f2175456e28a854a972b2e5404987250f9e492c3b78db5135144f685d8e87885e10941d64db5a6564e541394da586f2315a62dc18504292e5633f8093284a43e41b280930cfe509487c8c5b0f5e1ecc201883f26562e5262dc83d0ae21f3a5cac9b70a0e2fa448f4ac98c4e44bc2434a278032004c068492f86f245ea185c5211d9d024e049830b0a8e1ecc3d78c3c89c7053c0cc430b81261ea43da830b08b21dac3b785470ee61ecc3d7892f144e138ca8a956b284220a412a86bd06f20ebc2a1819889c724bc04987b50f5e0c2c3d4876b0ede151c3d985050a0227d44128831156e138c3a2859b1be9289e04987b5125e1ebc18587a90a8e1ecc8fc89f58a0a140441892c7105124be0498547107e505a2d7c45905c636d4173454588b2456a2a1c6250a09138e28084ab0d790c2e04987b50ee61ebc42d897d060326dc72f4171923e32dc6d08c0505163582082d35b2765024e2b883010c320c04564830b012604145fa81710f6e1cdc005874918720a9c22c850518b6150c2a2842f086a55ba0b8cc39054e0d543fd929924964a5c064871910464f6c0b8917a81270c0456480930f6e1efc30c911d261a26a2049c301012614346c140938602024c0338619282d024e180830b1592041442d89e50f8a186489e87352ad62fd48be8da5020e088422c911d18c611e4743809287a719043258548861715c4564916f06161f144fa430b95920c043fd810522de040c07e8bf528c633dc271850d0cca14c45138535096e1d1c6a9892f0616187430285b50b5e07541d89289222d0c2e3db851705da1dec860911d07a653cc18543d387a63ef2497c47318c645ec63744e386022b24082885b22de1fec5fa946319ee0364429957509c617c48608725249644741858817125e17c45ca86b32ae12e565ca842f084a35628b7c85b06ca45ba049c5050992019c40c8107012633ca8b7c10510b627943db918493cb1c943e746cd88a645ba0cac6571345041656483010ff6041422c86cd075a0ec40ca87448d9b116408080fb04a637d46a9942e820b15c41808ac910b6041439286190a0a141c26484b106ca1b324c7c98f0bee2792366c1050d9a559a656c45b1959435e067825325fa5262564c85b1591316e2828067099244f467986bc959315c45648403277a0c0441e883f21ae0d5423c936708b2209ca0b8507277212bc62d80672b05435e86b8364a77b20f41808ac917ea1f3c9f58f9108b220fc41e88270ff6505c28384b100ce13248be913d1b520e4c9de53eb907a1f3c41f83011592461486bd4170a0e12c42638de30b963e962ca92889593103c2b88403020a4d9c1808bf510b620fc41e88270ff6040407d8fa515920d927facff11fe63fbc7fb8ff50d921a0c3ec90d69593116428393b9096212a46a9917d159236a41d9818122e13e969b38fa50f9e141c9dc84b11aa64ef68bd93389f4b26dc73c956c9cbf397c7df828b1f491fd61bc87f4a77313243894c95843a3252588c45116214e9e6dc8ceea6b74ee414c829d1b8d4b966c984889d0f19ec22c913d012a33cca0049a993523a1a94bc45901fa0a9c94c82e3007a033a91bc0992343112c1145191aa820d24ab94fff890a118c5874dd78dc21d724edcfef1f560a2c73343d39fda39a47ff8ffb023a0f4c6eb498d931a17e44ed5185aad626dc9ad956ca123461c11b50318b324a5a7a4c463289d3abe9b38f1d25653a86750829905363aba750ce9f053a424274bcfbd1f5a0a147fd4e8f8ca62eaa744d0b7289d2ea654c8ba70142278251bc46316cd28d651b8a350bee2ea251bc5f90be628da6dccdb9149617dc5e84db98bf217cc5294d4194ba34662fc8bd88d9b151403281051bea1b340e190f69537) (q (ReplayFast.packedGroup 6 0x16743af8579107e0f9407a80f101d6469caac94dd0a0e07546dc84b11f4a006a1f2c08f0af20bfc3da835b234e167442d875f107e209c41987c50f7e493478c87bd027a1edc23c874507ca143499f8c41095236e21f2c3e529ba36e21f2c5c11f6e0e741f247b78af219fc6b588c50a9e10bc21285151a8e035217fc08f0af228cc17f4545975a17e451f452d8896151217fc08f0af205142ce814301d62b8c2f8883d0a5a1674047857910b6050c07b840326ce11e441e80eb01e205143e782ff229a0e6c3db4ae3811e15e40a180f70b3a100c41f883d26ce3a5a55bd14d164a397c1648cb717f60a746954a67ab0e3512481c46916891ede1c98be9007a4edc22180d50c724cfa2cec59d011e0d842bc8903011e16741b087b70f5e1dbc3b98ab6946703d40a147b78e4a1674047857906c205143e782dd23651d261b0933c8b3b16743da87af011e15e40a1897d135116763db808f15c604a407580f101ea0d8c1ad87c50f7e0ca43af857914661d2422d859d1a9608ba519c579146614ca3a4c7492aea214c28285010be220c4412860d17d23a1c1d88a6723324aca571c08f0af215343db835b1876340a0ccc19901a92796231846116891ede0478579028603ac07881450f6e116c05c80c11aa62b8c96c47b7811e15e40a180eb028a2d744f287b70a5b34c406a852d0a0d35ae33f80f523d52b8e6c98ae2833300640cc4b5d96ba1edc0478579028a0e248d94b5d811e15e441d87ce958f1144114475f96ba1d7c3d7808f0af22b1c69ac5470a0934960e091fa9a174c6c0474b5d907e2b1c3af897d0f6a1ebc4d44ac78ebe1ed4685475f811e103c56380f101d6189410a81790ebd2b1e0478b5d06b61f142bc854d1876103c95e4a67819a1a3449a8941216a23cc6928a6715d22b1c8368f491ffd3496aaf906d235d342e99e808e96bb1c945ae808f081e15e43e7814521821aec2834c498312094c1d54b5d811e103c2bc883110761f3c0a180f701e205141c483b11d0e080475789a8956f09cc4d447b3881e449a3b2c015001e03523afc2150dd3062400d4545a81608a2295c1792061033633880938cde2bfa047c093019a15143da87bf0f921534926808f09ae4cfa047c0930a8a1ed43e48f19019a1efc2a6885b104a20c46ad883f0f7a49343e2852b0436116c11a8c492886132483984d701a2023c39a86bd0dd20e5c2218365060a4af2295c0930a8a1ed43e48f19019a1efc2a6885b104a20c46ad883f0a561f1419485f110a61d7c839957501a63c1c82389de8ebf55d41aa80d3257a3c1c18290ed0eca4acc34681a3126a24dc85a8897135a1a444ef45458ebe1ecc049854513f51b8e37184b88f87036ca9e47658ce226d23afc0cd012620c441f87c316ba086c5fa94430eca15ac3af854d0996562a3b2c0cd106220fc5ae845b28862fd4295885b0f8620943b285f10126214ca9c85710a9a493478c87cf0a8a31246ad817d0602132499c8d0b0a9e19b43468935216a277c55b89b296bb033441288310eca024c2b8854d1e321f3c6ad8b5d19ab13249d74b5d819a024c2b8852b10b61f0c2a285f110a618344d995750ce21a3449a90b513be2ade4ca89f3146b11944ac49f580d246623e1c62501991ea623291508ed7036c6f6476590760332180cc4109a647a2066c85b019a0c041aa87b501261f243e287a90a9a1d2661d92bc86031ea418087af01261dac3b98c3b13510c062b880930a5603343d487c30f9e0c047c887650a990c063e7873700161d3c3a48f91223a318c180936308f11d9606687490f5213243b285068f871f0c2a08f190e061c7c411882f252d1ea6207852b019a1ea41af835501261ed43e487bd0a9a30ec78c87c51066100c41384791ab627d43da87c90a9a1f1426484c70a0e36e42578b9493eb349466c8cee8f7b1904325854e8f531ea4049876a8f53216c3de87b30a56033422c87a90ee620f426585071066100c4138ab7187611e48a68b2504aa0e4c62b8cf30b3645c23dec83d019a024c2b884c91e3247e43e745418f8615023b5c5710a0a15063d7854c875319ec2f3430188b24f94283933906f233cc16583ab0aca35aa066c57110b61ef41808215030a14ac06687b50ed61dcc3d48725042643042828507098e132c2a09563095627d442487f30752459473a49f587b626a2066c0930e4a1ef4180852b042615340358f19249a08540c28179031243049f28507098e558c4fa87bf019a4b1c06985651ad65102066c50d095614d4066808f0e6a1af463193dc93eb1f3c36f84b9275e29cc9ee49db8c7a54d24ddc015001e03324c7d0250d1d262e38886bc92f72d642f98b5c925f2eac2f98bb090532bf42f98af48fdf19c44558897216a24dc11f81150d1d1ef618087ef0f5e1ecc3de94168fdf15c4049854d06021c943dec4cb1cf246ca37dd5192302394408b8eb88d7714b466a430190b6100c41e83010ae21aec2cf852b10b620f441384031066024c1c1854d0df643b43df87451fea100c8768bf5081e131c28385cb0952034c7838ec5131e147c7b787bd1cd91aee2b8885b107a100c35d83018ee61ed499583008d7714ac42d840f107a100c1f4809310a61bec19486ba8e8b0e0c677900120060e7c5f487d91cfd1aee2a690ed098e132c73c8cef13b628d424388e9216a1d1435d869128ae) (ReplayFast.packedGroup 6 0x325c65c8bfd21de252438b878f0f36388c3e08d9c992f1a541cf92ed0dc2140c9de8c61806e0e7c1038c2fa94206723f3c6c50fb21f9c38b412b9c4632449ed401d8ae2318400e883f09ee04ac9eb8c97185e34ca64bc01d18c220fc27b93d7257931ee6b482891b6d31865f3801d02564f5c25d8e211c4e140c6308c7b1aea15bc42f8285091e367263dc85124e236743c9856729d2388a630cdc318ab0a6c1448d9d18d635d2617cc6b0209007600e942e93bb35e41438dc6803b007409586f910a227747138def0d8a30bc71f83890dc21f043aa8c611b4e145c015879b27b930be36286f90f1e1c5c4a3914f09ee23fc61149dd8df214fc674890b129e325c4ee879b0e2e1b0466549dd8a7e33a464b890b129e1be44ee8c7b0e2e0a2c3c78c2f18aa368a674d21d009e015464484f717dd332e6478deb00aa1b147804c9790a24f4263dc85113ba325c6c88c7b00aa4874482890b21de253c38b878f1b460e2437087551886145c97e4c978f8231ac63b8d7b00aa1e3c7804c6b90a20c249f84c558f8213dc7114c2f983e1f0460249dd8d8a1b049ad401d82561be49eb8e3d1c5e39246fc86c513ba390c00e8db30f261c5c4a3914f0a7e487402a8c96803b27747218851003a1ac43bc83091b120a2c27b8c2e803b00746488c6b0a42450c47b914f0dea33ec62a8ccb24ca3622665c28905163764617813921e53156428884f006e4594617828b1b11007600e802b04be0b4463549dd8d8a21441c486e10f821d54a348c6b1b66145c159802b094623ec44489bf0a7e325a095d42f02562f9c3c3877d0f0636cc3e08e428e27392c6fc8bfd19951a5602092b8825750bc400876127ae12ec9f587130d621be432086470d2a37942f286c502562774711877d0e2e25244a390ef229e1bd467480690796446465c8bfd106638aa4eec6c510a2192c32086390c8e2772095d42f0d2a370c09587c112870a6c6ce412b8d2a20049eb88490d2a50bc7118683128e453c8f18c89129243bc6f286c527d61ac4427842d0c7210ec9648cb9282200bc3ff84a30a2e148462a92d9011a04ac168848921ad1a56a1786951062217c41f93c528761be48a88717128e13dca1e872928820a7c4a18dd0a8831ca437c91510e2e251c61389438fb2250aa1ecdc9053e307aa1dc77d1a5d50be9eb8d2aa78b10b421a93c4a7d7214442793eb0d7950063e08d2ea7d74f5c3708be71a5e1df469553e589ee309a4eec3890f821d544ee8d9d0a2e00ac3c393dd9dba128a9edc52113b90f662b383d8a77b10fc21693bca7af1b6c428884f0e3a1af21ecc85107b114be32586390a620e2429753c58f8212429dec13502720b9a9dcc43f085a096c13086e105cd4ece96886e72753262c9d3cd790506368229ac64b0c7221c47d38534a6b737ac990c7c11b21231e6008285180909a64638268a5a31b6c9684799804a1e624c5c851109e262a98dc51b178d4c3e2e684bca5fb00ac8a145df8bbe4bf297fc05724394bf6427870f07b62062961c04125854b46428884f29994a8e01e82d1249304a483e47c18f82492294bc2891af5492642882d328d1484e3be86a4a3f3204c2f251e983de17f28d3c60d0bc94606428884f0dce1af28b5c6c90b42146c24f51518d8a1b0c6f9512790b61034a5250e193ee1ce44f4508388ae08ba839c5cd0df22022831c3970299411e28d86cb09820004251503d873e46c281dd457052e0a2c7c54d11806a3442818c4372981409e0b2944b2065400622a835f092d3ffe2318339090a106417d4ff588ca19c4899496d834a44dc1f7944c8da314344b6402d805a1b441284fb78742526a742d2a3050e09ec7424fa785a22fa27c8c1e70b9e17f268fc2d11a3d3d6637e916a9e93208c4158fd49d8b148401593c49d734b8c7c78fa704fa3982757c03104a13a9681e90350b4240da6c7cd8f0d253a8e2f989e29d3b3a742d08ea49d43093c1fd902c9d23115ca8e4e818c8a18dc2de4e7fa7e6126422a83689cf339e47408ea304f63a4273cce7905260a1c8134e79a07609f48314e518cca16f26ffc5a1249137b600b948e9b4b114c74384949adf24943454d6b8ca619bc99d92230d15352e2388d6e9a8f11b420384909a8b069423482c29a6b104442d913a90bb188c42e4d0ba75a1d5442892129a07476c11e4c819836476c4ac4bfb8ade44fa5e2c345289d2d761ba8401261d1f1689786268ebf093c7ca459d889e089a1d9c06522450c06138826f0d624b4217fc25b04ba003c3588274811f0bfc047875f0b3a15e41d9848f0f8a0d6c3da8403107e2d7405c812908b64934244817d073e15345fa91a706024e9a5aec45b027a08d407a918708f256121d9c08f0af2167441e883f076634d499e43b38b3a20f4419808f0af20bfc3e78d0b017202b41c4814301e20eca5abc7fb190118a602a8628964b115c9f94ae382f637fa53ec45b14f92ade32f8b5691f3115447c47bf889e4ea22cdc0fd28dd0dfe1bf859a88571dd4870400b887a002c39b842b05cd0e3e226838e8f6f1174990474980c63d623a2c45117890f9610d839f27ae32da1d9c45b1b26354c1d942ff8b3a100c04785790b3a0f9441f82ff0f5e34d217fc08f0af2167442d82ff06c20f9407b80f508f2051441e91a7156d0f9617f8749011d0bfe2ce8403011e0bfc1ad87c50f6a))) (q (ReplayFast.packedGroup 6 0x10d463b8c3105160a241688bef18fe46c409983e501a531a625d864b0c8231a2638c4bb0c96190462c8c35807a0b44924854a8b8b1dec4b286f5000212ec32586410b8a17ec61a8e311af21b2c62ad1df025d30d661a86f48b8b1bd43bd8af312ca000429786e10eba30d46d085c5191a25f46bc45c58dea000429786390c8e0a0c1408c1d1b8e44ac34a8e370b8a32f42d38bbe986b1bc45fbc6c519612e3e08d8d0e95e701540878f2494232144a7446f58dea259625d800107a51bd637a8de90db6250e428884f12531bfc35e4927800223fe25d88638c96464a37ac0011bc214bc37886f519061c4c485894f10c636443ae8cfd1bd51d7642886e105a61d72431c29b053a1e746db8c0d2256454438b46f58de200046f088631b220a6c14e82850f3a36dc6068d69006e016c89591dd22a237dc38b8947229e12f437a85c90b9a337c6f2820521e621b61e5896490c7000425d886d1b6e0a24431486d8e2a000425d881f181a0a2c431cd6912fa0f4a40fc03712621e6e10484fc8e27015490e45fb92fa152a2efc6ff07a50f9e8b283d2877f0b4409991b4877b061406942f5885a18e41cf820718c2066c099823485d70004691412f8056284200ec949128e43bc8a79046800300742f893d7097600042814009874250443ff4001a7ae00dc00086e5259244ac12f8d2b025e1b140048cab05120a6c6518ca70f8249c41688cbf198630d4341802b258104be9eb801d000244ac69586f11b6e23fc144829b1ad236449388def0d06251c8a784c319be442c9878df680134f5c00e8001225634ac37886c5244223dc877914f1292130c38b8009025e177c40d8d651bb20a143c785fb1b1904be9878dd480134f5c00e803700024a841c18d2b244223dc8a788fd113e07bc9048009243900069eb8d2b003a17c432386390b7a00dc21f84350de245440008df305ea130c67a82eb025e43cc6c08139050a36aa175c001003a1bc42f886470c7216f48a88df305ea130c67a80371ba20a2414d8d811b56442c3e0813924e2390482182eb1c890bd6482890b21de253c6058cc705ea3744144829b1b0236ac3e092711c821a0c72242f58d2a0e7c63086e1277a4bb2000d1510de200742f886470c7216f425d8641077a00041df81a30b9e130c2f3890b129e1c5c1f3882705ea1c4c142879b1b111c4e6c885a117a10bd68a886f1003a130c485894f0e2e2424887890521de173c2f886470c7216f43e0813918c21c4c3c78deb05ea32fa1f3c01d0de2130c485894f0c8e12ec32085f10346179c427843508760f7440c870707ce0a241428dcd1b1a1a0c2fdc7c11b910f9e6b28d690b4204aa1dfc3bd003a17c432386390b7a0efc68482891a250efe01b801d077e0f9c6698059050a335c09c8c611936218c91043e7806e15cc87943bf99be35a4879828502723642000c3bd003a17c432386390b7a0efc00085a10b4a337c6578c7b04064b0a000c3bd077e00742f8803727ae486c40f88430002337c4a190f2800317341f38929124e43bc8a785ed000247421f3c3e70bf5207e67c8d8521e60a1409c8dae8f0717346c245fb806e17c443685fc87cf17c402e8cf919a60a142e68cd70bf6210c340848f0f92217a1dfc641097600742f886470bca1bc431c85bd006e4f5c21a843b0346173c26183e71212243c1df85a1238e2fdc5c781a5002e4f9c57943bf9bee35a43ec83bf20e50ef600e91510de217c432386390b7a4f5c02f8783103e130c484890f17ee16842d28df7195e1f6483983b7077a490c6db86b10d292fde2f88037238e2124436cbf71085207e00e85f10c8e18e42de91510f06017c01b93d7087e10d440f812f19f2337c2d0884310da2fde0ee8085128704e44a1486d8b9a44444364943806e16242c3813510be10349dc412f80be43cc1e5812f02724fec666481f803a17c432386390b7a45443c193d710910bae8a88037085a10ec341877d23c61ca44a48551103e07f41d7826104b61ac415982d105d61cfc61885211905207e21a843b07c231c41838ccc8f071bc400e923b0e1e442c3c184c319b60a6c66b927105d633c48f18c708f07191c25d8641003a17c488585e724761bc4485894f0e2e177c40f88ff0b421e0a47fcdb71bd60a6c990481f8de21df43c9881f0b4237bc9388d90903f04ac68945dfa21648ec66d829b0bbe335c3be927119e11e0e2e78bd08bbf335c3e08cec825707a48e3401d803a325ca17812b1b8638b414f8289053630646ba8d9d0e1e1f0493882eb1c46389c6708c8882571e0c27b812b285e1b0c37887e5192e4f5c4229329020a1f04a1e878f0e2e251c8a7881f18120a2460085df25fe2fda40fc8ff285d1e0ea178c97003a20946ea829f09ee30aa095c01d27ae04ac7108e37103e38ea095c01d02561b148a88de5103e37da095cc970f062524877812b128634da47fc6f111fd250e00e881f1a7504ae6f28dc31c561b949648cb9005e128c4a1864b0c8218e432387c102551e0e3788c97003a37e46e18e2d1c56206c38b8e2f0ef61e0c62a8e269bf3325c6fc8c97003a390c40f8dd49c870a7c27b881f185537e66e8829f27c9325e00e8c971a7533ee3c78716992f20b464b4ce9a2a21bc48e24c97803a4f5c25d8e211c5a1bc464b4ccba3be2ff264bc8211c56191c31c85bd1bca388436288271c5e) (q (ReplayFast.packedGroup 6 0x319466387ab0266318217acdc305ea32e215cc257000621444278c1d1846303436087910e12146c35e86e5184e0ae45f5855f19fa25244a5917511ca1cec35685c518020a1460282d123620e0c3f445c580da25fc4be8c0517de04542b1455f983a1bcc3778c01185601b44bf91dd02090ae628d87910d82496c47d90ef12aa252438b86a90de61cfc60082b900da25fc60242578006095c60e8c0d0dda157c60285c517d60bac92d45c580061d842aa852f25461ef22afc00304ae303428d877f0ec21cdc2aa852f06521f3c5e342579a2e095c2af800285d743bc175455f8a361b043bf87290d061cec4a442eb929233f212bc03700061dfc39487371bd21b2c28d82571b42157c12f8c9105660bac62c455f8dca139471b80031bd2146c2aa852f0c72191c2e28e2084af37a43b080030aaa14bc31c864706521f3c2728e2104ae1b9471b85bd09bb16845de42578006155429783290ec210d44c58c7d1af243741788b508007000c000825727ae380212bd2d11a56000e12b84dd000514ee02e926e89bb000468d853b1a65095e00187150d561e3c3cd810500061aac3cd83bd0f1e1bb412b877d0abe1bd4877873d09ba0a7c3d5cdb71b86374491092c919551cf600182570d560ef43cd877d0dda1e3c2af86f521de1cf414f8db723ae370a39ec00309ba0ef237ac6ed0efa1ca44ae828b053e1f9c6b2455f84ae1b042af8c0d04ae1b048779175025e2fac1688c9123621b9437a83830e7a309a3cdc3bd0f1e1bb412b877d0e521b043cd8949128e43bc4ad8d0f00121f9c3e08c0d184e04bc5fe8beb0f562fca3f3d1ed18751f0600490ef04ae1b041458d691b0204bc5fe8c3f19461eae168903c8013213c37292c900111e6e12b86c10e2d1e3e12b86c1000213846ee8d9509ee37f4341894921de45d40979221189a32cc16892c9236238241c1873d8b421faa355c003077a1384355829d18191aae00183bd04ae1df43608ec50d560a745f58fb7184e1bb437a85a10fce30ac142921918011bd626e8c188d570ca41dfc71502090ef60008d1a84af000412b8ddd1c061b843e08d95077a38043558c11006e09841c186f51c0e1e1c14d8dbb22560e7c70483bf19651bd63558c1125be0acc1c48c4d00560ef470087c11b2a1eac5088517228623ec44489bf190a25f41428d6c8d570ef470087c107b30a746ca43bd8dc20f6212bd2d104ae38c437087c1131636846bc828309c2307212bd401087e10d412b8d0f050a342212bc8bf1875000e000852f1bf64b4470880031c261b843ae898b1b320a146b8400380060acc6f080011bf64b4470886c5103e095c6df80011bf64b443c78e1084af00046fd92d11c220ef470b80030566378436282571ae243b40369217076e0f346728e1b0fb21bbc3558e1512fe36643c98717128e25bc40485d11c1a139414e8c148d571b1439e4257800237ec9688e11077a385c00182b31bc21b1435586b104ae1bd43cd881f9c2a1cf6394877d0d061cf44a4479ba5a23844362879b129243bc0978c5105a20a146cc479b8de6214438b877b0f260a2c3bc8d99182a0d4c030820701091bd635582570d624b4470886f30d8a214421f864b0876191c65a8bfd21de252438b86830ef61e4c70a828b0ef2366460a854706a60b44030809721e62602355d2d11c221bcc36288510c96213c22086410c721f7434a86bd1c3632d438487d917fa42c470a43bd800237ec9688e11109e1b94964898b077a002641c8008877b35c41448dbe800700046fd92d11c2214bc1de8c510e66384c35580031c2d1aae6f085210dea1aac6df478f85360a7c1448d99182a49c46b846ab8d560a7c2728c148e6721446eb46f59bc21b14290812f21de2524355882d107e386c70e86ef19f51aae3f28de10c72191c70685c58b7a0f962d08bbe877b00046fd92d11c2237841c4803d2362384c12f83830dca385c1de839f196a21bc1df87d90f1e386c4138e1c877b00046fd92d11c2214bc1de43bf8d8a2ff443790ef0d56157a1dec03d04be46c4216843b1b7e511c14f829b182a36641df813307790bae6cb812e8003000417540038dca097c5ff80371b7e0a7c60a400190a2213c4b280010db624a2000c6f50006146c28e80011c620e2462c40018002259437a80030a3a311a000c9650dea000c28d851d07ca1dec000852f0eba38c462e8c9125461b946478ce90e250f96000852f0976192c3208a111c62317461a8c468007259437a80010a5e000c50883e51c6217146d08797178d17165088e310d9631ac6bc88ff2546315462c43e5800212ec1f284fd0a0200dc493805b025a1cca1f2c0010a5e000c50889650dea12ec431897d103e496c47b88fb229e23945c7916d0ac61e446bd400392ca000429785c500060e243ae8c5918d2207c61840038b8a1dec4b286f5000212ec1f287b518e238c46d08c59000632344be8d7905060a0460e879b1b8d000e3658055022a158c7918917122a000c2a890ef229e222c82380e30d520cac39f4c7192ca0f943da85c5188f000425d864b0c82152c40fc001097625f42fd881f1ac20a7414d8c010f36359240fc00109760a2c1428289180a36343cdc05b024e1e6ca8b45fb98860a1461f43e58b8a2594000852f0976192c32087d50bf631c463483e5254630fc145828917d6207c62343e5887e) (ReplayFast.packedGroup 6 0x1a92001c001001213c4000918100061c342aa82f4800705c400182570e2a000488e94aa857313342f241718006002400086e70c72191c8958170800700242aa80010dce214442784db07ce1554000800909b60f4c2aa8001258e14d400484f104ae000c6ce82851ae9000e00086e7001213c48c087070aaa4b1c29a82570e2a000c1de83bf25921a5442440038c820004373800909b613c432391810e0e17942aa92c70a6a095c00186eb29560e0c5f4884f063e44ac1ec8c5705710ef600080090aaa4b1c29a82570b4a0ef489583cd07b336341448d60879b0a1414d8d64877f329c1428ca2877b36ac1428d80863f0c7c7208dab0ea20ae218fc6c3063e1e7415c87170ea2251c7018d7b201e453c02c91d0863f36546b08daf00b20bc63ec91d122f21fb215cc79d179e0a143c18d6c84af002400084f31a5504163fd83ae8013000c000800905e2041412b92d1276621c47184257800246047018e0110e21c146ca82831ad9041617880010012000c0828e0310e20f62082c2b90aaa0004082853509ae095c9634105800252ac17886e713161c5408242f18002002400186e7183e3044438831e8573002400086e705720bc4608831fa5a20f32178c2b90012000417893b31b2a0a646dd42f1877e0ae6004800300021b9c4388e031b924b444c592971c61002615c84bb0aaa2144000884f0dce0f9c00180012302002418f82f11b4636841c486ff1886369c953938b2576329c0f684ef1b390bc6000918100120c7c1de86ff05e10ef60018001050635e46bd8d7d07120a6461f8d65254e4aec65181ed09de35d218fc4bb0aaa177c60e40098e2a0004a558105118d000e2aa800123021b9c325864100120ae41de8003183a30141e685490e160c7a1e6cc05183a262c18f400380022fa439b843f085a0ae4173855500060f3400091812956011432586410876191c2a5877700b6049c0468107010a445c74d83e59c1e055a001c003079b136c00043bd800215541de918085731554000918105720ef696885de857300042aa8535258e192c32082b9077a18645248504877b0ae400094ab0aaa14d49638045085a10ec30c82570a0a54348218d131a560a2468442f58e0e0f4a15cc0010aaa14d496394ab0dce214432584410c8218e43ee84d704ae4472004c00900e21554000918105720bd49d983bd0a090bd600480010aaa14d496382570572460437382f525a20ef637f800285eb01c4282898b13b90ae638a800900e2155400091810992141212bc0010dce011431c8647093505c634a85c0801301c42aa800109de135c0048535187a4b1a004c0012302002438584ef29560414000918100121c2c27793a6820b01c421f8441086a041414e81708013000426b80038aaa0f4a000c0030aaa0ef40048c3b00da17141de800913161afc12b92d10002000c15c8de91b42009428d84a3023a1e5c30042b9877a00244c586bf21da095c968800100e2000c3c88d170f3243bc4a4829d020a0f346d786ef0e2d002600083bd25a200249d3828b1a11002612b83bd25a2000400180091bd235e401286cb0a36128c47d88e505720a1c6e385610ac61a043bd87951c7a123c42f42b9877a4b4400080030aaa14bc0898119191a4a8c62c4009800200241458d688013000c12b80010aaa14bc28d879921de2524145829f1aca002467e86ef1b0a20b41f24257877a4b4400082b91c62095c1458d7a84af0ae41de82f51c7e01b44bf825685eb095c15c8003077a0bd46bd8c3b0ec215542af42f585720ef49688e310516000215cc2b9077a4b4400185550a5e0e24370875d13160bd428e85fb18b10bd61de86e11316000c2aa852f0eba4b4417a8de88573000c2aa852f057237ac3ae825685730ef496880010006155429782b91c621b843ae93a885e30a0c6bc42b98002009403883bd25a2000c2aa85070d8a450c8778949077a000400185550a5e095c14f828b0eba37246bd882d00da25fc8078e3f0dde1e1438b425784ae0ef496880011b42368c14586e11316358212bc3bd25a2000400185550a5e213c14e82831c6235e450887330e224ce2000c0030aaa000436d92d112860f4a000c0011a36095c17882b8863f0a1460042f185e234bc00185550a5e214442786e10eba262c35e8709093d0bc600185550a5e0bc46f586e10eba262c17acd91050a35a2178c6ed00061e143628717129243bc92d85550a5e34bc1c486e10eba262c2fd42b984ae000c2aa852f10a210fc42784350c72191c7188de9183a0e24370875d18b2262c35e8da10a3a35e4384811b1c6a0c7c17889c909ca133404182811c422d3c50d8dc70bea00242de8b4c84af095c15c8d2b1a2e000c030855505ea30ec27284dd0b8b25fc2afc3070f79137617a84dd13161b9469b44dd85ea262c37286470c7216f4001851b0f221cdc2aa852f0abe1f3c26e8e268abf157c2d08d268abf30ec3b98bbc85eb000c28d87910d821cdc2aa852f10a2213c31c864705ea127c38486bd0dca157c6b08d8109ca35d42de916b0b420bac47d8bbd0d5225543ea885b0e7e0cf45d1455f8de60a146d582eb09ca3672175c2eb22d5127e6be82851b4d0bd669980030a361e4436082f51a110f966c086390c8e16f41f28d7485eb1bcc144884f10a21c2435e86e527ba00bc01584e51dba127c2cf82f50b42)))) (q (q (ReplayFast.packedGroup 6 0x36aa6d7c44f0ed132be2638cae9b57338406d8e049b4f1024a5c4da38be60b0a6d0cd7f107a3ae23c1c58f0f05367607a89838aee260a6ccc81723710eee1dd901a9b2f19c489b4d95865a11fa6c8c44b2816501a6c6c6710cae120c29688e911e2026485a8913047e1a3c06c8555027d321e2fc8c86998b15f46624d898d1a24945634d8784ce3df26c2c56f235136062c391a8928b21644a24d7fa076515c7d7827d1f310e463f283909afb113ca6b4d7b9f9a3f543438fca9af3042c7394d759fb2121a6b8c37329cd35b61f5932c9ad3028c0508a7a9acb018c035923c9ac343844e14b2786462c9c18e4d4f824634de44c868e9a67358c1914d31802a003c0674d2f8cf6131c2bd4c4b989608f2695c37508020eba693c463065a22b2691c465066e35fc3b54d1b8ada48d268bc6550ab23fd2689c1a70bee0b0a688c0f524cd343e23b80f30485342642f8fc699ff0cb48a94cfb9132048a67cc5f70d1933d630691b899e342ec9e48b0899d319bc64345e98b3207142f44ce58bee278a670c6710ed5337e04f94332739336e225809f1e222b1a66bc4c70751334e2f9858f0d16488c2d645b9854e0c7486a85b905c1331e15380b301fa4d82661c40f041d32fe85a8690997b16448dc4cb988ca32d6a26823c8ebb1d7411347838cb605b43c14757834e4f621e5c3cb19990b6e16582db08851b5627986ff0daa13e4273872b0ef21d5c187923c9967020403d801a8eaf1d543ab82d7228132be8f791b899571a1c7cb4ca7902e07049ea40e58de20392252c02b0949328e046803b2179326e85d8c97884a08d2649c6b708060dd435c86b118dd323e1a18cff270d095e36985a304ad323639587090d7932267fb8f15022639c208fc11f215208a2643c6530d19321625680c70a61320e2c7866f0bad10ee21d842d00020eac3ff469d8cc2160434e4c7f836606f46264c7d8ce240943454c7b8e160c241e3827098ef100c88d4c71808249b2120c06904820f5c8834c6b91e631a61f594b08847108c475414f829e434421284888fdf119422586570452225c3f78f0498cb0fe445f422582ca0892630c34f0aba44ca62ec473054e0dd48658ddb0442002ca4c801b27a6530a62cc4d1245d315621b8429075531460228be925324962614c08918510afe12782be989b02c4abe4c478172430a621cd11003602b40cb45b98dc22c9a250c5b9094130fe00991ba8fb71f6ca714521987e148477c851b1ded148628f8521212930fe84c8efb0a3a425a61ac5730a0d30c672f8c311cd60a0c7d74c31853a0a1472e4c2b87ee0cf42434c27926a03646a74c2382b21a4a60fc401253d30761a4848698330d0ca274bff854e2ffa60ac0f327352b262ae834f1591304640088a0981b15743134c09a48e24da602c2a706a60c8a600c44707f2120a5ffc47725e92fce33e856297df0d441704beb869a50e2524c46d14912f361ff911a977b11c48004ba3817e0b825c7c58913012d3e0d285a6969b11448194a4987fe4aca50dd19f04fa0a5c83846c18d823e8a508d453126d18c68528631051a0a4413c90608c6318c413d941893bb216c392884a93933ecc4c7c27b1fa5262e7428fd493031c943e9496f88de0d6424849658d963b124aec00105c118c6829827f20e90c962c78165064a18c24a5c40521b5250e66e8a348e67114c39949298d861efa2b1c0f30ac5249e28e851b1da9245e2328bc4922b118c242430b9fae0c2c7f8490d8106050a134c269121923fe2288bcc91cb000421f842d06a20b8a2fdc3510bf5231e22b84908fcf195c3f348bf946a42dc9df48b78896409a45ac65708963fd2437c469035a176241cc5f70f9e28d2416c33d289d207e89784829013556c49b47ed8cae24fa3f4c16712d91f9e34589250f7d1f3e45b868a8f8311ac64047bd8352409a3d5c16303ed1e6e000925e8f331fec30e8c868f2b02fc0a0478f849e0cf48164783a9661d7645a85ac8e7f0d8c983473d84ce3ec239dd1db29651cce1ff8f268ddf114c377470f8cd24dd2386c67d2aa51bd604182148ddf0dd41ff83ae87bb0dd41ff846d07b91bae23893548d87249431346c19ce609f47da46ada00a3f8c2d18f508d57020c62d45698cc215a489f46a986a2439234dc7ff1099190623892d28c03102c36645fb88de455a2efc36326291746331869a8b9f18cc24445c590be40122d3c67108d2263a2b1c4772175158622991268abf114c24b45358a3e3f72253c5a7094d14be0198d3087931bbc77143c787920f1a09ac13527811376395872f0645135e8868473224513567cb8fbd051e39a224fc4572689126e7de8e6902223c3a097c6cb025d0f9e7b58f690d0e3dd21ecc3d91ece17447f443d98b9e17347b943d3879a3d142d08f4c879b16942d18fde877f3fec7de829b1f990ef64928688863f197c34c42f5a3be509a178c72b29a61d5212bc0310949000e02280011b0e4b3a000c0031a460004a5582570dce01149f442578002095c17886e70d2a18e432385c1008a324a178c00105e201143738c9285e3095c000918129560e0c2cf84ed09d6135417a8c091b8e370c6e88dbb0d86013c1788dd50e1e0a2c6b242f5800213ac276918105ea1c3c695829f0512300217ac00109d652ac88e825784ae000c691425789d200020b8d1770fd5002636087172812) (q (ReplayFast.packedGroup 6 0xc28f85b509d2400c1458fb30d8e3fa437886e710da1a5496380691fa6167c0958f728b6b147c1458fb30d8e1c5403880030a0a0a5c2da92c71f41147e00184ab052e3e8434a851e90db21b414e8fc490db000c0218d39053e0a5c7e98deb1f411b1e69c8e11022b0a5c7d040098dce1a52001c0031fa6002408a900b09e21542179c6f10d8e3fa2001c00900063f147a78d391a760bcc7d984f11ce221b40108fa1008a1b9c9558e111bd6324412f8fe900ca01a476b82c51e2a3dcc63d810b03be38ba436c00909e239c408a829720151f1e13f8fa085e7002408a900b051613c47384009822a402c69c80091ce20bcc7f487c71f4238441458fb28f8f045480580090e2f0a5c73846c78de61bb47d9901300da25fa179c0091ce2045480582f30a3f0a7c7e942f3822a402c3788f4f2006002473880031f8a34e414b8fa1008a219c80b85a5239a0a2c7b98fb300d237aa004d00300123e8426d8fe9022a402c37886c700063f1414a8fd305e6242c4a7871704fe3ecc93890130f0a21f2179c11520161bc401c80031f8a130c7b990f3025a1c4c78a400992b6000c7e28991201e1b9c6488ed705e600e412f82b3022a402c2768ff70f221bc400442f38a3e21f2001c11520160bcc7d087c712be3fa437880030b9213b47fb879d12aa12f2001c7c709e2257c3e382f31f4201140018f15022a13b47fb900b0f3a3fa480186f110da3dcc26189559216253c680901722562552436d00b10da43cc4aa486d90da255614d8fd290db080c436895492bf136c3e3c7c71ce10bce08a82912015000e08a900b00060a447d040038dce011408a900b1a721f1c738896900be000c3cd8fe90e160154809921d1e42241c76b895f07120bcc8074969822a402c4aac2851f6521f62768ff68f8f045414e900a822b252471887c71e2a01547158fc51e9e045443e46a58fd61a944aa896890fb12ec69c84f309de39c48018021050607b47d9807510fa453c25f83d900d247547038fd3051a3e82715c4ef1c5538be95290129c5738ac2798e709c57400c3e38f4f004207b471584eb1e2a01c464489491c5b012403a887d229e45b49528fb3239e404a715cf4f200607b401087c71e2a01240388e2b1ee601ac0348fe91f6613ac64491d29c573d3c80181ed00421f1c0d180712006389c26c806e9c4f3c54024807100da13ac7f483d912ef32244bb4cd980e2400c78a8d1f1dae042c26c85eb07b2264c275813c8f8f3d3c66c800f00c6016c03380651ee639c47f48fb303be00847158fa105063f149478bf109de400c71387c722b23d6266cce2f1a7238b47d084d91fd2381c7d980451e9e13cc738802103da38ec7e2928f17e24a343e3cd1f1dae013469c828700ea3f4c084811919b21f1c7fb4e3b9c5a3e842798e711a72381c71bc2831f6538b67168fb323ce3f14279828f1ce138d64be90129c6313ac7fb47678ece3f4a717c4ef200538b613f900b1c5713cc13e8e7092b7136c7f4494989b23fa23b3c84120051a0e27c8ff68aa30a7c73840e5a4e2404c3768fd3052a3e844c8900f0efa154427884e509ee3f847f48ff7003b00740724551852a3e844c8900f24e2404c39484ed1f4e2fa43418ff71dae0acc4a4851f0aa2484a394d0030e2a3f843948fe909fa1bc409c87671f6649c4809895b1fa60a547d08991201e1a0c4a4894721de453c91084c31e9e14ec7b9495ba4e2404c378895b006a3d3c91088f7229e130c8f18f731e2a0c1c1e5495ba08643cc0ee82071ee6471c2d18f4e8ecf1bc413f82891f423f4c01b8991225643cc80790171ee6168426191c7120a078c8778f4f025e0e7c76b82d120a11ca62708ff70e523ecc379827f05123e847e989912256403c17590168e53018436292711876404c17687850dda32c438b8ed71292251c49990ef12b648843b38f4f0e52081c8078fd307120a547d04e2780c6019c1ec46d190220df41f045938b261b42711c723296938861aa90d4992f09141218633192d38763df8e1b924a339270bd4ab0a65385606c81a323c9384e22591309bf31554a3b4cc5889623a447590b5112e1a440f18226964f11cc21b837d164d279e2018df88a330cb428c47b793ce1eda641c665198910ee427843a8f5b17cc64142db80020b6a36ac7ad0da932163348c8498cb111c6324e1180024b3a112c65b044931c60008c708dd7114c3754e0d843a483a253c02f094d382621790309b6b25f46da4c2d8ce230b2703c001257d381600092ae9c0700049364dcd86c2373229dc0350a7517a633e85e89c031154a514bcd88da2f326fec6d31d5d00b61c5802c9bf7000494a46db8db60bf2654c74b195131be2398c6e90cb00bc4324cd199a2494a6fcc47328cd37de33d93188a33118c28c4df388b64b926dac70b1b692e5662b8b949bdf00049e74cd9800233626f5c0012559220630e8880996f000465b4de9881e54326f2c40929a937862b686431d76088410f84d3189a006c25b914a988314342b68c408fc70df43f14ddd8b22180c66b4dd98cf652026ebc1871a9937562328c18993b0a9c64e4dab865e36aa6e8c7b317d21e6240fc81f0d19373606190e29b9310944624ba388ba2e8a32ec65d0a59371e23294ed191535de22584650ce222d4242810f1aed370e225816d1b1d36fe0508daa9b77112c6c74db7866e) (ReplayFast.packedGroup 6 0x2104801825711fa25ac2d18837202e0e2c3f5402594a2404a011c0051ce204540028e7109ce3fa40048fb300063f8401192bb225600c47a74023804617c40028e7109ce3fa497080091f66000c7f08fd3004a17242f58f59120a2424877910f005e3d3c964814b0a76405c99a86cf0b42129476b402f8b4647a2012c0051ce213e40048fb309ce3fa40018fe1004a3d3c01780319996405a017cfd303de3fdc0048fb3005e0a047e2402f80063f842d1802f000a39c468f8991124e05bc343882f203500967e980091f66001473884e71fd21bf497086db08b2000c7f08d3b2592405c2d0812b1ee6174c5fc92571929008e0028e710be2139c7f486db070600247d980031fc2017403d8f7307b217ac8b68905113a482c7a792bb205e3f4a002c023000a3f12011c0091c6d00160048fb300623f4c00292bb04fa3e82002c0091f6601240018fe1000a403c3658f4f25b623dc8a7804d04fa3e8468f8ed7004a07b4480888500ea042c78a811900463fda002c0490be200c47e980091f6601340018fe1004a09f41418fa11f8a4aec1c487bb03560b4c7a78ed707060e842d181ed202e170c5fe88fd1202227c442800500ea027c0848a0f08160dba024c7670063002428f40238a7a45b47f44009804639c40248fa100120a4c7e9400980923e8401880231ce200247a791d5060a210441b8f7311fa400c80b8149113e1aba024c049004639c469c804b1f8a045c0888ed71e2a00f40328e02809701240118e7123ce347c78a810b1dad01260258031004639c40018fe100123d3c01780a923ce3c5402480751106443c27a84df20063fa42d18f91254a3dcc9329012815300c40118e7100063f840048f4f005e3f140558f150092202c0548fc48157012c01880231ce2000c7f080091e9e00bc29e8fe9009e01d443f90ef0153008c738830505323f4a025c0231ce202ac0258fd309d200247a780031fc2008c7388ff70156012c7e982931f4200c401791e71a3e3c5476b80490112147403a887f110e219405440ab9fee39c408e8c8923ce3f12025c0231ce247547b9804b00063f8401880091e9e00bc03a887f21de2ff41cb4031804639c40048f4f03d6077c7e991d51ee5008e0018fe100123d3c0178d391bf6017c7d0912305da008c76b80311e2a13e47fb810f01563f14938901309ce30a47f440ab9e2a3b5c7fb80031fc2147415a89bf111223ec607403180463b5c69c8dfb1f42479c4be8fc520261a0c15a80031fc2046c3c680ab0409008e0018fe11a7237ec7d086d300be448c382924308e60edc0048f4f0066008c8f3897d0622049c41a84e7010a3fa427d81b320063dcc02b803080473c5401181e5040b139c7f441e59ee601440018fe11a7237ec7d086d30e0a490c1db80091e9e12ec018811589f6400a018c3d912e5008e0018fe11a7237ec7d086d300be00247a791d51fa6139c7f48023040a400c0188c0a804724cc011403191ee0a348a78fc523c649c480940098e0a000c69c8d3b0012172412080311ce213ec02f9243006a139c801912308e60f640a581fd0a762fe41e8801b0e9242ec156863d0c6618fc2218097045a310c1d380d6806309047fb80031fc234e4038802500623dcc02581151f424aec63892c91fa6019480b81e519121b3c03a887f21de128c28d851d201e0e2476b411584823fdc14981151fa500c638280308483002438284f91ce213d426f900307b200c68ea82411b3d00260048031098613e473844c380063f848ea8f73060a23f48878841106e400c80b81e70b4217f2182c0031fc2210441b900323ae405a018c0031fc2002495d8fa1006247547b983051ce213ec80184e71fd2015c25f890521de17b41cbc837202d0c1600492bb1f423fdc08ac0031fc200c48ea8f73107a210480d883720061a1c80b81e71bfd00260048e711fa60c147f4811518750c160018fe1001239c40128fd30e0a12ec02783050766448c6cf82711e2a3dcc9ca81e512ee13d410985eb143a280c06d857313250c160048e7104833f4c08acd391a760a4c14c8fa11f8a01049478bf1060a0e5c864400980be00d489182ed0012052c29d84e7003604240748fe9010e3c5402a91f5097d002602f912305da1c1492184731a7237ec7d084fb200600d47e98f7307c207a41bd801b010e13e42738ff71fd2015c0048f1523ce008e1468fc48013000c7f084bf120a241c48490ef111a443c60180e30ab217fa001c0231ce2000c279900a8007008c73884ed022a000c0048fa105223f1412085bb1f65090600487c6800700247d080231ce20a447e280030086016c13f812d1f66021410380e48013000c00492c9202d002608a8fe90de2008c73884f1200600247b984c31216253c2768ff71a0233f43ce900f10e23f12004c6e7004639c408a8fe90de2000c0218d391a76052c02e81fd222e021c0048fb3010a097c13092cb021245c41cb844307ae09046668f1505da377a004c003051200247e941158046136c73840238006045480580231f424aec7e98d39008613bc7b98e050a3f0a1c7d944ef8006045480584ef2006008c7d092bb1fa607c40388d390346084c1438fb318e2019466c84e985323f12011c115201625240118115201613bc8018071051e09f41498fc51f663f4c8f391d51e2a13ac7b98c8903ce389c7164115822a))) (q (ReplayFast.packedGroup 6 0x15fc74085308f8b372411947af996608523cdc1850a564d7462381bf00ee0832157c2af2732060c0bb86b28f2b19f42c886670436091485d8c9b274a10d490a477da9ee13f43b3c4ab18ad053e07d814e8e53117498b42af83764e5c9cc82af085e109407684892a6e311a38bcca322591c4e9e38df48e23216c1af94f08ddb0d843ca46e7837618440c28cc28da716640e2817d24f11b2e3e28c008b67190c6f08221043e345407885b28d8f215460646c58c4a2772361c1b3037a311a35bcc970d6703b492746afa736191492746a388e243aa34cc4771ac6090a341c64508ea199c12190bb038618fc62382570c79191607693948c7b43fc8f945b781da16da2ffc45708e233c22e9d45f0ba517b642d86ea8b9f11c414e92808b9b100c95945bf86c643d22ddc58122fd16de07390ff0e1d16d6286907f0b22088410f85b5037e134c98e45b5a1fa006c25b85be8b6712dc00d457582ee39da2a8c44b07f2465460d4535869e413a28fc4c7237213ee411850489eb0dd490344ef898e0ea46a491e50b2e16643d7951318ae12cc6fa44e982b20264a5b44e18a2a13f428280392749137e47989168987198c34c44a7866e413a252c083027910fe0418210887b144487e442d8cfa4c721ecc07307af0fec0fd43d186ea100ca238c6325650f2e313889927410f1e8498eb7050e41c200fc2a7084e0dec171801f1c410e9e4928dae8743306c9588d7087371c942be850684af311c930809683cb079412b43978ce22bda0a7c67f0a1a19a46fa814f086a10b489690bd0911053e10d814f0c9d0e4e2fc86c287170cdc8994317855a025a18ac3151d3e09f481b431584f60a1c73e4311a0460a4c82f43058036065c0ce80b32a390bd60208bf085e7117411a426980b209a48b642eb8aba4e4216cc72b29210b2e09393c084bf0b6c12f42b5831a186c158cc830c8a51ca157c22f0462109414ec63322590a66272923c852f173483c428d8afe051213fc45b0f7109762238dc684af249c7654241849e506a104c3f70c99081e06086690cfe03d464d42058ada03048fb41e58616249c29a41ab904632ba0b7d00d04fe3ed2095c61f0d3d047613d9070822f424c833827f207d0456837904904fa3ad2036ca1b233e40ac145904c809b187c5fd404b8e4a164430291b9009a01b43028773101e209c2b8804b0f95044678b8d791db101363b9804d00da1814054880f0222388c2b88df682231f247c941038b2218148e189530bcd01b6263806c81cb2fa402085c280db040c07e804d0c0a43e405585910cf653dc2f2931d102e01b4072949f0d7a12bc2e140e58ee65054215406da1fa441a026c773015619ec03680f7009901b62c88605064201b48768031263901b61908605102e11cc8e183230b6e3824214843d087e01b2055c5910c0a19ec26891f88153181465e4075986220f47e38e7305063ed2036c2af297634a4a4f871f109101362b8804c80cb197c2ba404d8ee61644302867b098e46e43928c3d263a461c3e9853b103642e2025c591249a4eb46fb404997961da455a403d88d22e82018d0ed0b6500be3e9872b0fa900961298d5280470f5c1e88442803b006c1569171253609ca004c05101124a12002c5cf2259000e002900b00060024807801d2026008c73880250f0e1e147e28ff709ee1ca2011c0231f6600148058d391a760a7414f82971f8a3f4c0178fa0804b002480780231f66001480580031fc2017c0128fa105220a547e28fd30e52139427b82091fd23fdc4998ed7181e2bcc47b8f15229e0c1c90e83cb00ae3dca012c009201e008c7d9805f003a404c002900b1a7234ec4c883890dc200dc96f8fc51dae09843cd86a305960a6c3888fd31fd237bc1e38f21199a0c5478a4023800a402c145827f050a39c47d089911f890076002900b003a3f140118fb3051609fc73889911f41008e00e8fc5000a402c69c8d3b006200bc93887171f410076002900b1a7234ec14e828505220a6c7388fb31f423f4c01b86a3062d0026002900b00063f840118fc5053a0a14148829b0f2639c47d98fa11fa6002476b886112ca38d478a4009a256405c02f80052016000c7f08d391a760b6418b90130dda00747f484e109ca00247fb401d800a402c37680031fc200747fb84f7026a400c0ee82030b42471c7b9401d800a402c3768003003a3f82011c0031fc2001480586c500463ecc145827f051239c47d08fd30e5200dc895820909ca13dc49890171fd23fdc78a87910a361c4c57989051dae43bc16891b1094e0e7c7a7402380063f84002900b0d8a00c401280231f420a5c738872900be49c4104893309ee404c76b8ff70efa32c2012c03100063f84002900b0d8a34e4012897f20261bb43be8deb007a3b5c76e812e806300148058fd301ca1542012c0052016000c7f08d391a760054007806500be01b478a8e711fd20a7c7e992ab00620b441628ed718f600940974031a556096c12f83930d621acc889827105620f1a017c6e105a6359c12e8011001e0e6c1c9922522261adc15883c704dd008e00282f3201500261759002800b00247d980231f4209e47e280051ce200bc7a78031040e000c7f084f909ce3fdc7f4916d120a0bd4877900f1806303c28b8ed70266228a018c0231f4200244e4402f80123ecc0118fa1131e008c7d080031fc2) (q (ReplayFast.packedGroup 6 0x43bc35f84b318163f8a401c6f9097a241448490ef121e1a9c40141119a62018c02e81108fb335e478b46a78d4e1f6460590190fbe3f8a73ec1311ce3217c7a84e6ba31a53aa702ce05016e006a048c0910a9504c609889ee9cbf3bfc729810b1d79397628284ff1ca31b6425c4e4b85560b9a724c45d0036238c0c182369c6f19c4aa14ceb8a7613fa495d4f712560e0471b4a21866e0d3c5104cb9834a32e24b8c9712775319e6338cea9a3f15c42638d1e9c8b15742ac8bc689eb100c27a4307860e27ea721ccb3042139062638ca69c7f26542fc89ee9a2b17ac71e84cf1a2a0bca71ec6352539319e21b8c669c771d4c3a586bc9c0b381400d4e379c4a38b271ac51121fd38c65f894ab0a05310e62183c699f733ec3134e2f9c3e33aa6fbc001256d36a63bc82f11bed315642f8da9086e562462a4e038166380a4b3cdf50b32259c1d4492b925600d42814e2d8e3a1c8c35e4e2b89a2204c2f54e2787e60fe45b548998c4e22640924e21899e13f441185ea9c234eac6544e098b22527c43f8e07896a3942702d17124d1380e06293a49bff191c8d34c1d87fa30726fdc637012d37de15582e89bc3276c1d44d39898e32cca0b499d8692267260fc1c1183d0e2e223838a98d3111c6344ccb8b22335a4a4c1bf1a71238e0598cca860f0c1c85788e3177637845fa8a5d129236fe32a8bca929318142c886710cf602a46df8801102e1a3c2ac8b7312922e326f0c30711c62eec33890af2a7229746f08935216a1a4489b8deb8c1a37aa62cd3df1bde204c3b78c589bdf4ce45ca871f230937ae0d184c723f62e826f0cc870d1e15645e04dbf88ca19c449a8941216a23cc34891371802068c9208b6a9b6f117431a859905e61224062819c9ac7068c61948e3860e2eec66190af17022f2c22383491a2d1516699801a860f36dc1838b048777183480243078d020644183877b10be43e41dd834f19310eee3bd868110be18342a29004860f2eec18383bb278e2e021ddc71317010c1e0c8939f0cfa42bc22e821b0d020e0c6f08477054e358c85d80c5045e0bcc020863905c236fc2218307173a217c4718413077537864f28a5d17b2300447889130bf2189c6efc5591795376e2098fd49b930fe42fc881e9b7f0a9c1aa82e08e2719f436985e927ce36fc3894dc780b609126dfc431279245c26b1c67d08ee42ec89681c51ac536de0468b049aef099c1e04d7184ce52726b3c41905ed22062c88665110134ee00d8611141a209c6944d39836a006a699c1b502ee083a661d3c7198534a6307801b19664dda68fc095037e352268dc82b0a05330e0c2852b26ba02cc00d81bf0c22330a0c8c45d0cce18141798191091134560598df292e337d40e593a522e227d2389c9f5274917a63698712811b31ec68a40678c2231ec9cc81bb27aa17a44b880670c6a006c04682f29a2b4e5c2179399037603ec73b857526d913be2b884ee90f719c443d8ce099e7005c007819c985f00d46174cf1a2520f62673cee902163cb266cc76d0fa126ee76c82d71f8d10f60508db685634a2c64182b1137610f2665c0c5003524062ca89009963100c94f4ca180e631ae1fd81f88d3325042238c6a800b11dc153845d18f6001434c8d631c1e4fbc85d4005836205dc0024c9d88e2325e42d93489923113c1144c898ab236fa44ec7230ea61fe444e46178c2e0c7a63dc45d2a3531e620890da98e343ac2b384ad0102141a1f2c0b30c6a0f9473b460186a21802138c2710d721ac43ff940c924f19fca7e8669029e499c4938c9a87a3116410e8375037211d49cd8e251d360f4262fd1db2739310e14f8e94859f0b141678442987b06141074c29830603148414c0f969a2f42606c737267d2bce331804c94a3213c88f4a4788ca2bfa50ec2a928bd286e3a893e0913f0d7c4b9452f8c3e50a2185c455113d07960f2830a81a314bc068907d24b9280e30f930a8b5312742d4439b895218641cd49bf86aa327207fc46316bd03e61aa82a708ba11dc10e8c3919e648343b683231a6603fc07c89bf1bb527d628a93ec93930cdc23182a518be291a4dfc6391be5264e87488f5230602d4a2f869893234f2ca24498f90b60d7c2af497d8cae2ab24bbc3f319cd04363f78d77021a046caa245b9a1aa0b842dc837d05b525ce3a8913492d7036c2358073066a26224b4c0cb0c0d259622b861492bf13942a6495ba6ce09bc034927e92ab200452489f51799007e99c801e853b4f1c863935d030a18d40598e0f053a10bc0ab8e7692a7099c1f8833320a5252690291369267103c7054927816a383a383c85b13ba1c943ea92550fa61c1c99c425b88de216c87a40e584b64b5c072490182fe51ca47dc429092520264048bda91470d4420686cc913f0d7c30ac85b0925019630a806487ab311c1ea489d84aa31e2444c4c71fd5221e3fd94608e431c843ea48858ff61bba3f1c7e30d79220ea4f88450e3e52f435e487f9026203c35e487d81321cdc68d4871902e2922303c50d194116d630385b4894f118c25345b58cca16d2436c4c70a1a159c99747178cd215fc10d850d0cf634bc642864f01d603c42cc801a845b11c433e87170c81064611681910f2a328c584806708592196a2f824290c3159c6c148358b2234bc2869473194644e2405c4a907351fae26980c7816a031c00d47c78952) (ReplayFast.packedGroup 6 0x3fac90f81e31f6a24248878c550bf9072e08680911c7e4012048c02d0d02024440981cb10be4f7c25384af1bdd072e0488827102600b49ef83072522023c5ca8def2942459c7054091997a072c18392910e4a19ec263857123e232bc27e85492ad61ed404841cb805a04342e4939f03964014216877b1c7e1fec80c91c11f6a1c9480686f31a02251c8a78f59111110b66a481cb200a4e7c08685c9098e3fac0f18909221e38fc2cf842d0bfa487c7da8c5598aa0ff47a44c55a01a0a1464c41cb805a1a04948808f0cfa31540e58dc69a9304346a490052372164471f4d49805a4a443928d2498ab116404293c12a2e00d462a4d25898e023c499c571247e09da3fec8430e3e129a29ac7fd1c0d129e0558b94821b24cc0168d790d020c1c6a48933005a3494253957510be34f48a38ab5021a2bc451085351605129e6a48307094d3526499802d1a9235e69ef80ab1bde12bc5ca4d49a1f20c1c01684f51266349455a844b2aea279430287fb0b2235246c7848502b223ac66b85c3112e07140e584b1234245c400d8df528b53496443802c9697195c0868b049443118457049339696195c0868b05126644145104d1f893a14ca510c933005a13d44f28b4b0dee112c68f88eb06930d242424933a1f200b427a89e51696112c4998d49090924ce69288eb112e2d2c34981590cae468404c802d27be11645108611037624cc7158e3b0d7a0aac8624a218d02217c6bc9407144232626bccd790aba2f526bcc5671ff1349601684f513ca2d2c2258d491a4a12126a4c34f066e2d92692cb4b11d6347e44b904b17952a061ba881708e6100c7194a6b94d633845404b4b860e2ad248ac33712290ae6328867d043a1834ab095750b2251847088b4b0572527a605c65702192ff632b8a96969718144098e0895d32e045ec94b315691c3635c86b110261ffc42143cf8a1a15ac2a4416f866e44c2064c60f1a3d00b601686f702de00b41e7830701921c320b7c02d0dee0f3c0168ae90c22131c2b887250a0a13f46538081258e12e47d186b1248605ba574c3cf005a131c2b8860d0e4a141427e8039258e3e8c821816e8def183437b49d3833604c47a8477d912e01221e7c02d060e0f3c302877d0dee1c36025870d13c255d45748ba716961f7e2ac887a8e1b1c343b3c04b0c0a19ec26385710e4a347ca7b84fd095e315a253d575156a043457884a7159d1c36aba8767136a11943864767809655d430285910ece2ad452e8d7d1b3227923b3c76715151df61e784ef00591d9e5b984a716791c364cb89a51afa2742277c605098e15c43928277096213f21e7c02d079e184427786f78ad619ec26387250efa21b2277c30709de0f3c01685a58c2219ec26385710e4a505c27e808101220d543da8d1e89df0f3c308802d037613ba1e7c60d005a19ec18384c70ae21c94a7b941709fa00e413b83cf01221d9c4364091a58e12e43a78090879f1ed40428d4900c61532048d24b05ca407404842778ae2131c33d84ef274a03ec8ad42698962140a08dc4c71fd60edc8dc8cd7079e0f6c7ea8fb50dfa09a41768281193100b601685910b3e0c1c2e486052522131c8dc8cd7102e03248028feb03c6242488785fd03ba46f408d91ab1ea1078e25f916d097a01547da86f71e2e3d6c80a411b9212443c2fe81ef1bb503262c886052372205c66b84c70156167c2e4870d038a072c80290f91fd609dc7da916d1212443c2fe8ddb03de07c47a894af1ce500b601689fa80af19c434785a7126a32fc4e9402d83c6184408d9291005a078c0ee867b060e38ac26394f70bd6179c71d8599200a3dd47f58057033e3d4410788211056406480685a50de2471a02bc0c900ae3d5a08dd29103c606fc0da802d0fbe252470280b701fa3b642b38ff906da046c7e347df83c600b42638567095a020427f41ff843e514202bc03900860832016c1e3098e349494884c703c60c1c15985c903fe335c619859903ba40147f58f7500ae12fc4828909221e17f401690191042084c1078081033d00b601685a11ea23f8c021819e83ff19ec94881e3060e1a0469e8d3f03fe17846cd81b5098e19eca7b85130a2a21fc7168cb3129212cc28141ff83c64a4418381bb098e3fac80281bf036a19eca7b8a4f03ba17248dc80030df212f4484910f0bfa39140ff42038aba2f220ffcfeb00061be40d18ff917fa080c4ed8de301021f7c39184eb0ffe1ab40ff88468fbf210c3ef8502840751943bb872304ea212c8068fb504060a2c7394bfd84de0db47da8fc72a8e169c5a380db04d11a9e5c985a715ed078e1838681033639f430681e2805b43bc4608bfd005a3f8c9638fa283c70c1c34081e3098e066c33d85c9102e53dc7388003076e4a448028feb0df212f4482890921de243c3539072900734c4031805d09573b44787810b1cd10e8e7858ecd021639920f1c4c70cf61a0418394f70336217c8028f511fd6078c28b886d1a5e159c7ad8ff91f6a15748b6890521de0e8c7f184ab0ffe40642d28bd483c70c1c340885f03363d4480288031eea078c52e4803860e1a0433584c710be34f469f90050cf653dc0888803237a07442cc85e50c9e144c71684132216021495e4803860e1a0433584c710be3fac69e8d3f03363d4433d85c921f2200c80d921f0bc23ed4327916d0a261454482887f274a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ae43ed8d9f0da116be711851310fd01b612a802908aa01b43088411185234cc8e08fd51f6a34a40598235210618d40f181fd050e39ca036c67b04aa086c03685af0b22181433380a91a16388c43f82ab27561cd22d7c25500da00a422a8fd51b6e183466b91c11f6a0a1c739805d2785165e6d49197294e1de2036c59723fe01b42d2c5911b6d01b6263860d0cf6179c8dc91bd105643cc718806c8b2f086c01484550cfa11c45ee85ff225a4e7c70181c50c1a420c4b884c71255095685782548aa7294471d4525a3921de471d8e4a84ab086c014845504aa0a9c1a8846f21b6351c413883f098b0c8c8dc443d84d6073c2e343238c8e5394221430d8c964dba12ac02904aa11548c1866721ce238c3028ccb015201a402e8823104e4af2183c65516a50c0615489f484ab0c8c1e1802904aa54e410d84550cf60c046a38817080e369c1948acd1b6e19c4347893b112a1314183883b23710c1e95e91b31876000416280230bdd0c0633d8029043611541808611082230a469984c71a7653dc05982a913ea0e0411a90830c6a18e40f191b9088607f4411880d091a30c2180c67b06460f0c01482552a7211545668db70ce21a3c49a893b216a225421e83010922117c11e81a3098e129a180c455065213141808307061a3ae2180d2bd060246ca262c071185e48b2253c5ef104a179a21ec827107e46e2216c59729ca389435e43c38aba15645a8430d90460c345f843239c8a0954a9c887b16090c6e0008455058a4b52186d1bd18650c1e87b883b10461c14a1885ea860b0e5c3478935216a338457b42558052115433e847117ba44b49e48e03038a420c182804104aa0a9c5f74255805211c433e912d1c06420c22a93c917ba07141828041006a17fc85d939f0436095424793671d71095601a845519ee124429e883f125500a601489fa83c7183c66b41cb889e2a5a0c8c7730ae22602014c029177502de0b385f919e21a2a033c8a907b100a605b86f7005202dc4298067160a06445c08465179615640e5819300962ad421e8b66839711643388bcb0caa15645ec81cb18fa1a2c0d18935216a08fc67080d916ce31641538c3906aa4fd20e5c5f10bf2072c2078a5c832300a40338b05016e214c2238191009222ac85a81e31ac61a420c8c02900ce2c1405b8bcb0caa156442981e3032202a45ec41e3888e205ca7a8813101e2e845ca83eb0e3e033c5b383550f990646232867103c62e8412a8b67054e331c1aa877308e606441918c270d150956223825187ee033a0f1c44708ca0fac0678b67198e064463e81a3034a29743088c2527aa38f42698e48832317c42fc8a5d184a34e2067c465019d019e0148bcb016e214c8828b67066e118c0338b8109ea2e840c88ab50896412c44b88eb08fe0fa41f981cb0c2229720c8c71327be1164062818f046e06440f184d10bd24ed20f1cdef09662e520c8c76f18ae12cc6f74067a20a2d9c2318337179615642238067156a012405088b1112e2254475812108fe03641f589bd1741019e223910516ce118c19b80671002205c5d083eb06e611fc47488dd0785019e8828b6708c60cdc0338a5d03c606445ec41e3888e0fe423f88ed115217e40b381fb021b01c4263860d282d033e19b80ce81fb02445dd40b7816e2eea067ccdd19c102de014809190aa2f9a043c55d176d00a60148bba80af1d84a80405589fa00e4282402d86aa286a014c42d012200b401493df18721db41aa8b950e323112014c029012200b49ef805700520154048802d27be0a9c22c808705c501560148091005a4f7c02a80578ea6015a02ac029012200b49ef8055010f095402bd46510d901560168091054e00a402a842d08b20acc7d182e9016e21b433d8d3f1a7a0e0c2e4830f061a0c244e38fb5008e134c7f591ad0dfa13142928905094e3f8a02ac459219900a6048842d005a4f7c69f8d3d21960a9c1768307021a065422c83830b921a0430684c70cf643e47f581e3120a241c48588c1111a253c0148055010e033c2c8931d1a16068c31b80570aaa4dbc91e8d6501fa0c6c4e340cf854e021c33d8d3f08b20e0c33580cf04aa1d5439685a505b1033e1598fa305c237f435d8fe2810f3f1c129926b1f460a3c739405588b20b8c17385af04a6033c78b808700aa038a014cfeb05660ca42a982d313763e8c01491551bfa09448068fe30d7e38b427594652145154e808842b1c5a40343788cfd134a22d44da442d81224a44016830718724f7c3b68355054e1a0433d804b011e10b45ca866b24d6183440984d11bfe47c42a985a583fe378a06bc375102e11cc2018c1f25660ebca4680d6894f23046fe40918c1a0242216c67b172a315c26883ce8397046c9ef84a70859046e3fc871f10990246340802d0122072c37b840f10be046a0e5c0910dee0244086868110be34f48028d3f0c8638fa0b8d1bd01ad0246048802d27be103c0b881cb0e4a44ec42587f9094f204c5ca442d908e212c3fc87191729072e016817101220c1c3928d250ece1c9469285a482e300b4048840f2522046e7ea84c7194e05c41b69229023505c67ea884b141a448c1b6811b9f6a0a047e3405780ae26d2048c02d070602440e5859f0b221fec80c811b0ef610b440b92291f6a1c9480686f302e23402216c7fb27be1ff208dd0050b92131c8dc811b19ae) (q (ReplayFast.packedGroup 6 0x14549b0854b0132155469b8124879b19c458241cf806e369c014848d091e11541098215037e470433d84c729ee4af475c8e2d0082418c9db8e24806f00a4247885b08aa00dc0e78817098e34bc61991b900ba276c9e0897f2a2e0bc4a7c41cf806e00a4320848d091e216c429806d102e19ec2638d2f186646e465794f7039e16444ed855512fe0c148cb911b257a3ae4a5582f50ffe0f4c7e68e69050e3eb201bc3cd238200a4320848f10b6214c03684550cf6131c697858d006e545c02e85eb07524c74a3b881b09c64b1c2aa830507a63f3441184a6860b55d41828b588b1b165c698805d0b19165ea5093c103a216361d48e2b1b52276a1e6d1c100521904247885300da131c6979575257a3ae44178823058a0b442f591b9195e4d840d191bd0b321644271855509d6006c72f86a7079a200a2a2c6b1129913767e58e67050e3eaa269c4911a8e11c457c44abaad64af475c882317e217ac5e68af8894f3fec1448fac886b10d483d449b88de0a9c22a86a90bce13743aa4435877e426c3c3909e877f1e043c9909c86034bc417242d7a3963d62036c02900da0d7c42d82d58cf618343928571098e1f4c3ea94f70ede4ce2137d0f726ce4cac137922923f9053633887cf19c101be92a869a80db42bc037806d10a600a4206849900da214c014806f081a2c940c988a308aa330c9e39303092a10bc2188e1f0c1a12e40a68af91866335c43f863521ce0b4416b8da505aa1cd20a6c02908aa01bc206806d10a61254217830102b2228c9818cc314ba18348e08329032654e4592821b02a215541df809905a236940a687e500e214ec0928cd7112222542c6891b127634642d683970d150efe0148455046a18d466b853b17b217e42554301a7fe08ba16ac81d2a25053652e8bd90bf201cc062c3151d1901be857806e811b11542e3406f80da214c10d802908aa19ec03793130926125c24c865908621834263814d0166031404685910cce342c98e82e321e638c2046c02900da214c03793130cb2126422a8493029a19ec24b8431098e02cc0628db701190546263860d23de0efa059c5e705ce0b643aa408da3fe131c3068a5d2372335c41590f31c6202342fc8cee811b2d6419a891e80df01b4429802908aa0ca41a8806f0aaa18342639303238202cc06c814d011a10446148b05269219c422f898900e238c475c414d898e183433d814d15f20ea498e8db6829b131c306867b0436115423880fb225a17fc6a58e03038a24ac84140b38052183418080b3082230a42a240b3805219eca1283510c1a214c22a93032382131c10d80b3086a122c0a685910cce41fc2d791b8829b19eca7b8db7075246f48c7822f09120b449da91970ffe213427c8eb8816719eca1284c70c1a53dc1a8821b08aa02cc2c886670156460c873819d07020532059c4c70c1a19ec10d8db701660ea48fc91b9058e05442218e250c961de4a49414da926192c16a40b38cf6131c30694f7043602cc11b8cf3029a441c71283a91c561de44ed40b3898e183433d8635276a47e42cb91b880df00a41a8806d10a6115403780c501660b1c9818d4b09364634306806309a619ec10d845507524c741918db70916542a24dc60d043601b403782c7005202cc0628d4b0936129c2a2cd331a51129e014806f016603146a58351043616941df449b80520d4442984552606122c20883230c1a0efe33d84c70bca15348fc819da7561de2037c02906a201b4429845500de08d484186350c6e199c1df8b25033a18448dc8813098e4dbc0f18ceb258e36a21dfc02906a210440ce8c2f01f6352c021860d21a501be0148455046a420c78383010cce48f4617803509a61844208854480db01bc014806d081a1264857806f005201b42068193114611549e384910e2610bc2188e1f27ea129c30684c7077e46342f4805b1046140a1dfc6950c1a00a403688a300de11546a3840d092210bc21885551c3e064c9fa93c70e26330ca9c849b09f217bc2fe85f9077d126e263860d278e1c4c66181932a72140c24d88231a2a068c2f785f90d4d1a56306802900da01bc2068455092210bc70f819308624fd466190d32786017471044a788aa10349e387131a8e330c33d88a324a208d417886350c6e524c57c84a709a614f49e18cf68bfb0c1459f86a7034a2b2a2f7ca0910f628922f4d18d00c605d22f2c635098e335c8dc923d102e2be2037d0af0c1a01bc014806d081a228c22a85e505a24c0c7ea8fa3238209ec7da45e5805201b4206806f164a228c22a8cc326063b6411a90830c6a335c57c853b0fb101be306802900da4f1c3898cc3091a064ca9c840d08aa17a405982d10bca364c269806f039e47ea037c2d1013200a4194840d11464704037805b1d7101be26985ef00de479403885551132049444a893b0d1e19c41cb85f9141117be02e8eb88bcb19ec24483ab076218d46a9881b09a617922f4c02908aa08d431a8d990052115411a86390c6e18d484193c70e26330c33d93df1146086c2f488130bde134c2538af929260bc48cb8c668bdf330c9e387130052115411a90830c6a441c66b45e98c6a38f498285e48b8f0a9c1a88e0105c2179c34a406da15e01b212ac8170b8d0676a8a956b033901b612a80290cb201b22f3c2e70dc20b82036c25500521154981806c8b8f211c42586d70ffe) (ReplayFast.packedGroup 6 0x3ac474682d7025d0bf673185a11cdd0ba614382e905fa168467342fd9dd6042c79742e99e56042c77342b99e663a7415c85a11e6a042c77942b99dde042c798427b85720ba406282fd04f63a2c2d08e9285fb3a0c2d08e7a85d30a4c14390292046168481042b99d4a0ae418a827d1d390ae6832905f0b42417214ac8471d724b240e7c21500f6297204ac04500ea045c33d8029006e131c38e94f703fe073c2b38d2f1c76025412ac4f300b6463429940958ace00dc04a898a84430a1c83581191dd90256168809483b334bc8dc85e90c6a327a0e7c029006e011403a81170e3a07fc391867b098e53dc35e871506be01b422a81d9039d07fe1378d9f102e11b4524825483b300a4036835f008a0f3403a87230cf6131ca7b871d0d7a144cab0832900e213e42a580d903b1073e1e6851305565584194898b020e0b4c2aa87350d1e1d8449a893b216a21dc2d7411780521154203840d091620ac391871d2372192421640758cf6011401b80751096213440b88132382131c0e787fb293e4c74428851303fe4bec04092a1098e19ec0e7803700ea21344258813293e144c428931d0052205c8e0811703fe011497d808108aa125422f894900e2068c15583292806129c3438685044203644c48b0484434d8404c8125111e42d411e8b0483ff140c52285b0839f045c01b80751096205c8e08045039e159c6bd848d0d0e129a0e7c4c7006e212c409881724aa213433d806d0d0219ac0e2800105a60b1416886e525924b1c35e85030a261cd40ff951326c232cc9d88f3914b90716a0181c505124a4a0e2cf9904f63eba0d7c0390dc5045e01b80751096205c8e0884d022e388c3fd81ab05fa040208bc03700ea212c40b91c1022e159c6bd900d05123ed208bc075006e212c40b91c100da0114080884d2592131c96384fd0aaa1ab41824101822e04041448295205506ae1e38c431d4e0a2c83340758cf601140148037080e103420891c1098e06ac98e91bd21e601d46bf41ab8cf600a426394f70822103402280370e1a06ac43685671a5e38ec2f2850500b639aa0d5c029080e4704263841109161034022835f00da115408e94a12762335c3248323058a457c2c6411d898e140c9638d7e820f4dbc86982f109724b1c01f82e8820304748264045805211c401b8455092a00a433e8471225a19040228591020214ec87980390b8620848dc41018cfa44b40e28591098e37d48dc84b11a3501160368029080e0ae433e8471225a07140d1864101b210341f48bdd043a0ca422a804500e243cc01c84c729ee0e047128e2d09fa155409188911126225c4548a5d03f217e45bb8c1b154d0116014840d080e19f4238912d038a190401b8455008902567398ed902323fe203ac8671c62178c42140458cfa08742638df529ee0e047128e2d0e1a140c25986bc806f1834014803708de228c153845521b6101c41391b90c92131201bc02910b6214c0368455006e036408380452ad619ec26394f700ea01c402d937f010a10446d391c1012a159c3a58e2d0b8d0256aba83cd05e202542aa8d4f069a2f9a03ac037008a131c083802910b6115403a886d0ace1414411871d0bd2149203ac037008a131c08380d90052216c429806d08aa55d41e6901d00ea10446d391c113521c544118723141a46e4619830126fe16440d192c70e6e434c2aa868f168e24ec43b87a5160101d64298d47238201d4255404580522f7433e8107006e216c22a84c7020253dc02282cb2a2e02141708039055638b427e856706021ac4139914c808b11c40d780fb098e2f7410e885b08aa06ac26983a9186618d4323882312ce140c02281ce8357131c42d8455104e20f48dc85031a96164496381ce820f00dc083805b00e200a419480d910b6214c03681ab17ba4634110886d0ace17ac27986d50a6517ae014848f0356369c8e0806d10a6216c01b80d90652041c0388bdd0442159c2e3c48d0b4b15745f3448d9fde3f2c1448faa844355d41e681d99c8a353a0d5c037020e016c014848d091e1154a8b80852ad600e401a821d273e47040d5882f10461c8c38e83b1085a46e20d5d403094e06ac40d85c307620f4c52683fb16ed06ae8dc85911a81041e014848f006e19ec26394f703562f746d3950b042a47040838eb90442418c18d41af898e19eca7b886d0ace434c28284ad10461c748dc8c331c7618d42cc80630e8239aa0d5c4c70cf600a4247803708aa06ac25581af23824c3489091fb1bfe008a0d5c029098e19eca7b848d091e00dc22a821d273e44b40e291c11bea4af44118e2d23720aac19182531d7101ee0ec8e531cc207bc7344037806e00a442d885300da16945ee84111b4e47040d5859700f506ae4298d2f079a55d426381ab1352155438a88230d1e46e449a893b13b642d443b87610b2e16be3d18a6b178e2d8c6448b008b4b34bc26380370052216c03684551a8e16bca5085a50b1a4ec4a8b83a9186634c44ed882705e249422d7c02908aa01b401b8d47238234bc42985a500ea30c475c84910df620bc411842f1a6252fc6199107075d169632080288b2f0d3419a8b62839f00fc25983008357131c0d58504806f00a4429806d0652190401b81cf00f7020403d8071098e34bcaba83cd0b2e0ea4a3b85990aaa32cc8b8868f1276225466793608b2f19ec0da894922e2))) (q (ReplayFast.packedGroup 6 0x195408682610aaa131c30683e7079a10b41d48a5d160a34649c48e15058510b62ab8be687cf18342aa81d90ab2155416980f5035d0f362318465159d0f1e23189cc84c3131c08685550b9228f430682610ef61c94a0b83a909fa080c35f83c30bf22eaa1e1cfe52aae3fec8e284bc84c32ee42ab8ba683b318342638725282e0ea40ec826109fa015449882030dbe536a1cccd451709076633e84c70c1a1c942a584e128ed04365b38399021a076407e8bcb160a29741e185f10bf20ea45ec43c38caa118c63e81a51bd50ee6231833304ce359c23f41d98732043451e954f01fa2b9c0ec85f10bf22eac1d4c5910cf6131c2b88725237253dc27e84af10fe315c85141d988d631f40d281a303b22e121ccc39916cd0e8e1a58c72873336fc5dd8a5d021a2c1433883110d1d0df6225869303c24efa188c94111e60bd213bd1371709063e2b98f92821b063c08641d9902e30ca0c7c1d901ea26f407e85791776279452e8ba117962d9c1f9865504ee2ce4224832d062211fc55a88eb031e2e046908d1d2a3d09de0ec80fd10a60d8416a41d983b2043608689fa83b32d9c52e81d91776118c07a827716720a065e58d27156909de0c782810745076652e8bbb01ea26f41cc857906c209dc2c8860503b213bc1be427788c609dc1d1cbd9170217e4365439994ba2eec07a89bd17ce0ce45d090a711e2244c31385f917b215cc055819c84ef15e407a8f9327be0d842bc876f18ae4ce438f87d50c1a09da1becf3720d60bbc840410da73e0432191c1651b750c561968a1286231d142a883f305f90c162258463128223cc199847e860311248ce42fd970213d45d042f5866631ca174c463065a513a16cc58922910b5e2248cfe85a706744098cae8503199c33e87950172326a0c7c67d0da6063c05c80ad0d664e94122418f8cfa1b4c0c786b7274a1acc151418f88b6063c1174277898e15e407a82770a820152086cbbb050200a44f28bcb167229745d083430892028c1f9847f11de22540868124857300a459c428180520a0415c82b706d603f47e342b981fa00a414082a119910ade15b8b49068e2c1a15bc33b065e2c7a151d0bb086237ec64d42a1869e27041a18b0a852b4c24a3b4287a32e3232140c4c725221834a0b857104c24c2430692fb23c909ee83681cb16d9098630687251266505a12ac46f06a20a9c22a88e505c64b14221401f854e007a0ecc67b21ee07641d442219b4e4a1a081c67b0156040a101c039097107fe7de8fad050639a2081cd9f020500a601489fa83b343dcac0419d898e3aec0ce41d1935652cc4cc419d898e19ec7c9803723de06720d7c9f902a3155c4f5412f9ce63f541438fb4823b05344818c7c822f25240f1401f84d6007c250844280c7018c884401f86fa09b400f41119f5a3ef41408fcc820f32dc1704095935230ec28240858f0e3fca03acbcb1b5e2e02036c05d00c24c72022c67b0b6900de263923c805300a401b86590c1a011202cc9fd0bf22a92022c059006e011416a4059806e00a402280590931011e023884c80b301d40148411081a00dc22a8045092601b433d8059092e10c42638567012a02cc0428d31263a46f4a6f81d0812b4074ab59322810b19ec014806d006e1034208807508aa011424b84c729ee159c2188493238202cc69893c1023a38b4a5f82d905c501d60148411081a00dc22a8045092619ec03a84c710da34bca7b919729a2125cab58af9086209847158e3b05c501d60148411008a00dc036845500b2125c21981512ad645f47cf8cf680b300a401b8455008a2752023c4fd035e1412022c0450b9201d408b80590b2246e440b881d0e4621fc8e082ab098e335c04284f909d6170c0a58eb905a60b4417a87350f3214fc0e88a5d0746011c03984bf1cc639b4726890521de04ba042c02900da0d7c03a8045022e01642c891b9103a51840428cd7098e1c8c43f8513102e4704055867b08aa4dbc2a5956b22fa2be46d48bf10f3213cc08382031c8a3ab2042c0590b2200a41af8075006e011408b91b919ae2074a30872310fe144c40b91c101561c54194806d1e92021427c84eb1316170c17a814b0f3204440e84085805201b41e69575098e19ec01b845526de152c06c956b22fa36a4110824d1a9e09ec2ae855907860a841338b8880b3011403a81170cf600a401b82b30b92025426387230e3a53dc35e81ff0e4e021428b85671a5e38ec12a81d9103a0a5406282d104063acc7558eb11d1a1b243a18059097e453c4a840c5818a0c5418842958ace041a101c203050e41a408c8ee88407423c08c8ef0820f1a1c26e408580ea1c8c33d84c729ee1c7435e851310a2025438a804500520d7c194803700da1154340866b17b2041c03884f909e64dbc2a582f101b255ac8be805b056e36a4042864f049a369c101881d0bc209ec15182a1052a14841f383b917150a56343940484f7232446590b510f2048c2ae85590786338457642038052041c02280750e4619ec26394f70e3a1af428984f90a9655ac1af936f08aa01b48be8da90db60bc415b80d909e601c41558851022e0ca401b88470732110c0f2845f15e219c41018988820f00a41af8bd900ea1c8c33d84c729ee1c7435e8513055600dc08b81ff08aa172408384eb052a207413d82d305a21cd429f82b905d20bf47278ea91d56) (q (ReplayFast.packedGroup 6 0x2b0a025c0b30caa19c41be868d0d1e156402a804b1c7d0df61be80b3005201544a088f30a8227ec59c85cd9baa2eea2a0c671126a42d489b835910b6115c2498ba0892f11cc8b4437d8166195402a837d092e0e5e1cb855913650e5e313868f0bf2012c1cb449786fa02cc01486ba86fb02cc32a80550ce20df43468c870d1e156424b8541091a012c4d0454180aa012c4c644978ac2216c02589d286fb0154059802906fa144c4fd8bbb0fde2ad21bec671126a42d489b865506b2158442d84970932101c54640b38d7e02ca190c7710a810b563b9835b01ee1ab2059c0b3160909de1ad84730436117415380bf21aa179c52893390eda391a0c7c0e901de006a059c2d50caa0154338818f0d7202cc346868f17b615545ce9137034a11a445d88e117720fcc4bb8417078a20042e640b38d72063c338837d0caa015449a8941216a23cc89b8b9d0aae09dc48b95451636117405f835321aa0a9c2f380d90eaa1cac190867b21da02ca13bc6b905aa19c449a90b504ed1ae6338865500aa1b2c346868f0aaa1ae22e6c5f10b991b2e3658465031e19c41be8055126a250485a88f30d2208fc60081a301b216e440b8cb1105a0e8c58945b988e6086c22e82a7017e0d4c2dc8c048d970b545dd401f8002007a364c04b17590df61be86bf85aa063c07e46bb926e225c29f437d86fa2c121e1c40307850df60c782d500aa19c432a837d17b61a3434785550d722ee455984650ce2112c4bb8b9e8d7317c440b85cc891b112c35c848d277e22ac0f48cbe8b9b03dc657437d86fa205c2e6437d8ce224d449b8941216a225c4799137170a1a441be8a8c8d731a4c225848d03de4efa2e6c473126a24dc4a090b5112e23cc5dd84650d2230040d1837d0b9a2a2a335ca71122e2a1a0c7c18f00a90b5602a846f06ae0b5487a88c7107e209c07b8573195d0eee1ab82a70c95041e05f810685ab01541dd82d5160a2ad41ab867108de214c2af8be71702155c3df87e7115617e485a8bd9226e2e8420394ef1c024b5c59c83411d411906338866a85ab0eec32082d5077701541dd8b05156a19c432a8be710122f6c59c89371146225c60d8b8087772c1402a8ab50ac219543388b810f7e22ac44b90b5126e44dc34683bb17411ab62bc9362892f24dcaad84968b1b24d449b90b5112e44dc2c646a79836301c55c418f81ee1dcc0c7469b9836301c58b4695926a24dc85a8897226e306c5b5468588de400224bc937112e306c58b43ff87fe125a339c099020d108639c82958aae0a544699340856f119c1339526852b195448988e7084101565b38dbf00a9018e39c8ab080ab2f2c0318029056e214c02a829513f617fc5828b390ce62ad41b494f08ce723fc5f345ff985a2ce214ac06305290eee2f885fe84df301c59c419d8ce206742ab8b7f173e058c4b6419d8ce231f43f381a516d5018e0318bca820b16fc21893070c95018e02a85e500aa0adc1dd885300c61d6c5f38b3911fe1ce455a845726062e84137873c80db301c053943280c711ac338823914ba214c22a835d09262f9c5d08557226e069463e88b90bf2225c5ec85731bba02ac0ce806d237a018c0758ab5217a1efc0828b808bfb115ca788ad915b60caca8343bb80aa0adc42983bb056617f21ddc363077519ae2fc87e8852b015430685ff03b20a52036c67b08ae18147489183188e03c403681428c97115c05f8ba3263e420a14ac4c70c1a15c4a0b92fb0529190642985fd86c615e42fe42d590a61724165835d05a90ade15b8bca83b315c40ec45ff902e17fa082c40d0209148656d914c856f148415b86038ab227ea2ffc40713b91486290842d056d148602a83630a420acc15b855510b617f6263860d0e4a0b6401795508a430adc2ac852100522712290c2b70aae2f9c02a836310b60eee16a8b38856f2d9c15b85210caa01544fd887b057229745f38b0511fe19f455a83bb0bfe34621ddc0a3065e195443d938d01b2190458242b796ce148432a83bb056e21ec2b881d916090ade15b8e3e8777015442d83ba8bdf15c476745eb814655fa290c0550bca17ac32a86710d1e24d485a85210bde28943389137168917be3068817144617e465e8b588a43183429045eb8caa19c43478935216a11ac71b823d01b2068c30685e98ae651da2f2c8c31609164e2c98a088b8f29742dacd45174116c65478d45140116be39c8ac28b4335145ce459394de24a456c458d951e301c58e457594b617e45eb45418e361f4a29fcac5180e29ba0d7c559035d14be06c94248a4315cc7f645139ad2269405389c489f30cbc19d8b3689df2d146a28ace80ab01545e541e183c23022275c60d05a51386301883489bb215456444d38cca1f1a1eac01307a913160c1857484bf1b8412f448d8cae33121d4c66f0919015628b8054856f18141d442a1856e04241504287a3920a1a1dfc797077d0e961d28df6897f102c61e44bd90b6227a259c5f319d112be42c852e8957213c2c944a781fa2f920e5c447039512862328a20859700a45f1405b80b60b2a24bc3510d9912562398c92820f436c153846f06a2002c22a8106891b194c669448b88ca312a219c5f71ad50f9e2288cde8787116462e42618ce620e2086c6570d150156130810d0d0e155c2aa85c9098e18341f387250752015427e84b90d7e0f0a1f3c0fd04c3) (ReplayFast.packedGroup 6 0x173a2c9c66f0bee164a2e7c48307e62e82246c48d17c6195433785f70d1a24d485a8a350b262c1410e914716cd173622c82a712ba38322c9c3110d191236246865517c619bc2fb868d126e225c2e686bb06a624d485a8a350b9e2ffc2c985570d4d173e5378c1b15b1164e24686550cde17dc3468937112e173449a90b5146a25044798593074644142e746bb93a21efc4d246a78ee6173e5bf87bf1565173659e87bf1509123632a8463091a19bc2fb868d128223cc6008b80891b2dec6be8aae8877287462743bb865231ca1bec94111e630720e4c667017e11741b085cc803300645dd407589761eb200ec47508060dd470f8459043a389463192b3038607240d1911b00e607d40ac933107561fec21d8253003a325200cc48d072e2f8c2fb801913f6156403a875b06fa3fc47fe84f71ae50b262ac8655186e0b1605b8b2e80eb19541cb807517c617dc33789fb0ab21a2c49c88a908ae216c16286eb260614ea162c39700ea2f8c22b85f70caa2c141dd8d4506b218545d042498352069c5704019872e01d45f1865513f61a9c12488a30032156432a866f0bee1a3449c88a9127622542cb8b9f168a2fac21e80d912f22b8200cc8a3081a0e5c3538457043611b41ba8a7d058a49ec70f8e2518c629245e6806927e246640e986ef07560064a8a843b138e30ec16493b5046d092632a866f0bee1a3449c88a9049214ee03985970b9e0c6c1fd8b6a8493101c2ac86550cde17dc346893b112a115c03986bb1a8e436c194853b19f6026406c824921cd1aee03986550cde17dc346893911522c140d381f907f62e02353cbe30cde17dc346893911520c2c38886a7131e117c689859715c11a9e185866f0bee1a3449c88a90b9f01cc2cb8ae116d6069c63545b587ea35da2cbc1a90a1101d61cb8075156a09be5f18ce5126e225c13744ef90b63b6203ac9fb0ab21954165866f0bee1a2c49d889509de01d455a88a3014214ee0398597024901d649b889700ea2ad2277c65513f60b2c2fb85590cde1a2c49c88a9126e225c1af84ef08e20c2c42d898f09320fa403981f903522a3c6d78b6a89df0d7c4fd82cb0bee19bc2ac830b260e13bc2c9450388e2263a18dc5b503f50b1622b8d472606101c238821b17ea0dd416293c71c4a387c18d8c6309720eb46278bcd105e20c429d8c3b0a0516d60fc81590346173a29fc45726950ebe4d18897180e270a162c375080e387c22a83af110a0eac21d82c519291236246853f1776230c32a83970d4e1aec2ab86c9160a19542fb85b48d932bfc5a78b988d772e7c5f08b030bee3512353c4570d761a9a35fc5f7299d1a9e5f183bb8caa1a9c582434186820afa083c10707751a5649b889718361a5456c45c78b8e2c12339cb9f19162c0a29fc53f0b63230c5dd453f891a0e5c35f8bbb019a14fc58284ef8caa17dc3468937112e344c21e85b10b1a1a5420a84ef0ce608a229fc655019a17dc3468937112e1b24581853f0aae0d7485985928d9319542fb868d126e225c21e86c9156a19544048c1b07ff2e045b383ff16711b265b28ab306ae306c8598b7e8d7f033432a8be117662abc57f8bdb101224d449b8b33216a225c1ae913718362e648598b7a8d770d5c6a346b997ea2eaa01ac4752176090c31980348d5b1dbc3e9452181e65174687448d891a1ab429040358c8a1a0c0e18c4712c204ec01a82308d5b2eec12dc35b04b51486246852117751736548823702fe173487f917126651736078854180f204fa290c655072e0d8c42d8457260e43d4a7886150862117c0ea864b1eea2b6c7d185211a2606a455d824f15a1148642d836308ae53c430a86550a820d8c42d930721ea10c432584570c2a079c7398725199a148215cc0f1057112362468347177512361cb85cd091a230c54c448d8caa123455745cd872e173432a8be319ca24dc44b8bbb10b61bac47c869a8b9b19542e68be30bee13bc21e8b048b9b19545f18ce5126e1734353c43d16cd173644b8ae706c6216c18587330d4d15065cc8d4515fd12365428a6f087b11ac68943c3a28e11041e1425988c22e320e3c81708e6086c22d8403092a0dd49ef8cb1087a476435e81c713ce511c12c801b075a0ab41d241e18896195c3388465091a1a3440f81e10585148e232844912ed142603983f503f10e5e0258bca869b0294004434790b60d64237937b11f60b52036ca110c4d015639c834500d9012e02a90f9009501b622488ad083a01b215cc0790285012e0258a5c8167285460389fe81530d0c2248d1680af0cfc15f404b960a012c34080a9094e02cc0548057057201542ac86710caa30dc44a88ef12761a2c2fc86c908ca520a054c0570ab202cc0148b39015230dc338888f216a44dc5d040a9816600a40258b390ab2214c61b8891112e301c9a68ab480af02cc4fd404b960a012c05981af0ce2012c05980290caa1a3c4a088f313f6015c2e68b3707462c8202bc05513f61954338868f127621dc44a8937122202a4051805717cd02a601486550ce21a3c4fd8935216a44dc59b8b1d080e10f440b846f0caa1a3c49d889500520d3403981250132144c2cd821b08ae02a459780b7162e4f7c1ba8d9323b2511c63740578e720d1c29181210f42142402b437d96721ce45f3404b8166195402a804b072e012c0598029127622544d98559186e)))) (q (q (ReplayFast.packedGroup 6 0xc6e42988f917c619bc2fb82c990a62c941f4865504aa27ec3458073127222a418d42c5802e0064429839717c619bc2fb8255156a1f9c3758b8084ab15640cec8c313f5047622b92f6802f041400b410782c6512a00bc397019a00644298681094e2c145f185f7034e005c22b8107023a15542ab855913f64c0c97b81d5173a48047b0826716c5047634084a710a619543458c7d1276117c235889516ce04744fd835721e9047661b8b38820f005c00c8681094e214c083855913f60d7487a849908621034325410780321a042538017160a0e5c5f181a70bee033442986550d1631f449c846b11522d9c0838351114627eca90853a802f0064582839717c617dc0668017023a06742ab8ab10ce6525c59b419d8caa1634345411d8d02129c429811d02bb114c981411d8bee10b432a868b0d2a24da00bc019160a0e5c5f181a70bee1a0425380cd10a61954a848017114610b434084a708aa2c14429815d023a0d744fd4017960a069c2fb8681094e19542da85550aae15644fd8017033a2ac200bc35d08aa11bc07b82a7180a126c2fd87750eee02ec876827510c63aec00b844304aa0e0435a8754833b17dc32a819d08d62d920aecc7d08be124c2af85b4809f0dcc137402183ee07e4010815d009e48c4260425ba93e18644214249865650b2082c1050492096c1628bba857b0a941b9844d049e09bc19582bd11bd039e322868301ce2c2431e90ff084e02e4623945f264d0b1600c8853072e11c459284570b7e1bac98183e917c6171c30185f70cde1954345893b1272225445482c5059217f40b381f703522e822fecc3713a10b265bb82c913e10b1658b82c51389173e12782671f15171e22b84710cce3a446828cd10485096e082824904b62eea246c32b03523dda12dc39700322f8c066825b091a1cfc2e7451387ea361a246c56110a611b4246425b872e00645f180cd0a2607542e785f708ae214c12d836309322b6c2e381a71ec63dac7af884105223db22e3c853159a17f4562451388ae214c203846d294a12362df86030bee19543458935127642d444a848d186e26d4a9489cc891b2b144e28b0f01b63082124c105049212345dd4325923a085c192448d872e230c5f1866f0bee1a1432a8897126e180c3454249820a2eec00c8853072e12342898be301a6171c229930303aa092476045c797c617dc06685c71d82069c53789b315b215643f345c783aa30fc20391ab1d923af40f5927d1c991236066836317c6171c2b08733160a123445c88970d0b2ce46038ab48b8f2c1432a85c70d0a22e434ac8970d362ad2342c2d50919171e1b186550c2a11b42148ab50d3622ac85a895908d64dec5b343ff8ab235ba082c397003204141ff8bba88770e949008e96874b116410e847508060dd4998948d075a389470f83a518c610ea1ffc8530caa23e4388830b08e22f8c4c7866f0bee0ffc4d185c7151d0ffe30186550bee19bc34587e71272273c2dc8b68820b0e5c00c83ff17c62eec429830b020a173e2fb8655160a2e844fd81a708d2156463e45c78ab21a2c49c85b99152165a1ffc39717c62eec2fb83970032033415988530caa0d7c1858685160a2ad45b3848d034e0ffc3e088bb0aaa15645c0887513f610343928b8f0e0e1864a108bd918222112082c35f020916d63458c7d0d2a11a4547448da26e261c4ac44778ff6531a1ffcc7d0fce11ac23483ff17410eee3378cf88747155c1a28ff485430a844e5430188c63002137c4670b69095e21e8ae6806b0fe426e4019803200d41cb8be30ab20df449640f9879a300201ac26f003219541cb803501f22f8c33785f70d1a24d44a090b511e628d412b90f9158a0c0457042578cde17dc346894111e6279417983f304ad0bce58e82e91689095e33785f7103e070e2248b3881f3195407c89fb08ba02fc5f1866f0bee1a3449c88a90b8e4f1c117815902fa1adc0d183fd03ed03e60e18e2701f1070e22f846113ca12844ec82a706a6148207cc65517c619bc2fb881f088e2e0201ac26f003219541cb80f9006a0bcc12b866f0bee1a3449a90b5146a27ec0e18b0484af27cc599848d03860e8c478891314fa321c5e941c381e6158c3228d0f0c6618fc0e182571be50e8e523882c85e703e432a8be30cde17dc346894111e62d9c1748b38806b0e5c00c826f01f219545f1866f0bee1a3449a8941216a23cc51a803513a230ac4e2403585e62c1407983bb00690bcea958ac504ef0ba456740f98caa09dc33785f70d1a24d44a090b511e628d423b82f3136a0bd41d189cd01f227e2179c21b05e6451c2dc42f3817e11749e382f3045e191431c817d22e232522dcc2f5159d11de13b86550cde17dc3468935216a28d423b89fb0b7203cc582447784ee195433785f70d1a24d485a8a35128223cc23b89d1078e300223bc477146e300223bd52b15b109de4f980bf091a173c23b8b7b195a2f4c643894111e60bd41d18b5f04ee2f822e7c0ff148e03cc2dc448daa56033223bcc0111e2244c32a8c870d1e2f6c5e9855503922f82137c019072e09bc2ac8be3125a24dc44b904b156909be55a8019072e09bc32a848d17c619bc2fb868d126a250485a88dd11e628d42c985cf134a29bc5428a8f054e11dc079835307e611840d4831d296209949a945cf8896173c353c4611741173e346894111e6) (q (ReplayFast.packedGroup 6 0xcdc231885308ea23a447588ed11aa225c454851917b2194ca03868b156a116caa68b390e4a175c3b09421234a4cc406c811302b207d612581f48baf5534286856b0cfe1524a0f87cb099247849d7451997ea1fec55a83a5273a2ce21bec2bd06fa2cec2b585d7062214342598ce516ea2a243038d8312d2026439b85191629175e38d82bc86fb0af427a8be30bae0df42598ce516b22d5c54145d7862212cc672872880eb27ec03a8be68b731d84436407596ce16e45c085d71272250445488f300ea17dc369c597174101d61658b3900ea2e822ebc2bd066e118c3698ba10bae195c32987288baf06a41f985f70cde214c10e868b0aaa19fc286871317b2163c2eb8b392a9a22dc55a45d78aaa06a41f9802111d223b449088a90bae07e425d8113244e1d844e447138e4a18643fd86650952360c42184fd0e8e1d343ee46d397c60b2c9ef867d16722e8422483f308fe23ac44b939d156a1b4c6e5856b1bea1c4c8f591ad0e9a32322dcc2bd17020cdc38d83110bee12cc6728727214e16e4476472997b22d5c55a4727951a2d5c5c8471b8dee2f8a38ac88717b11c4e334867d0a1a37d43c587eb0a951c462c180c30ea2385c6e6470d88ca250a383c589290d1b5e63f86d718991c1622b8ada8e07160ca9246858d0a40b438a905125d226a237ec37304ce322c0d6946c8df71864287c4a90a1e44e237cc0c30c0d17ee2b693330bf604f2379c61d08120842287c50f0a6651c426946f18b12150a007c013001e076a376c4f303c918fe03581d280f301fc03c801a89d718fc89640e18ae613aa029c05310d20382374c083164509161ae8f2882770d8409d4157a73214ac35940ed9c1e18d4319912d048a10bc07686b31aba055a371c07d1c1d1b865cd820a8daf0dec0bd93268d5b15e435646d580e20512368c51b1f711b362aa813c8b8f10242e346cb88a24d92364c33125b91aee23a88648d6f196c1ba8f1f075a05643f2875c8d372054a81469587da258a342d07525d640b2341c4b70a6119cea4a887d0575199e1b38d0c8c9b05240b580088c973d2428244238892108a09dc5cd00fa04ea322c0831ba518f62b28c348c07235415b45fd88ea21ca2fdc0f1003517a603b82128bb315cc48645cd918a344421881b1036e383c99a93328b8f07046e9413b9a2203d40d881b7266a04ea1dcc44b0771170685e8212826f04a409b924c841f18749be81870d86083a2dfc61d0de916d6154801b01e212922d6c077003516361ba94888aa3020c3128c5a857315cc15c453b9002068c2ec452781064452284c6250a4d05e60bc86e8894b15cc25244c183464aa2154c2a92665126e30785e888fb532c48b443b8ade131c8c393808847108c9a0431588760c5451d443b86720cc45054423976a0b5a20fc65f0b810f0638c87ca877352cc1fb91948743029ca0d8c0686e3118c1f5837308460082192c57701ea050218dc78d20110c16283870309fd041e0d3810685930fec08342c587de041e0838c1a857b001c5e54091a456142200cc8bb1152328200bd4210f95001e00c8017000e0242141c1d50c323daa12ac3f3197106661fc844708fd041601d819880eb0fcc010c44908c63652003c1050032005c1cb8be30bee001c58280210aaa15644fd867f0ac603d4a9588c516ce1bb412589e5084a2ce41fe8449065a11fc47488ed124222a40fb81590912199c91e807517b1008600c8017020a0e5c5f18007160a00840e4d0f916cd008600b8019072e04145f18007160a008459c84490bee1954337868b128223cc49d8895126e233c231832d054a11fc1f98ba12a5627ec051812501bf0a4c15d402197c617dc32a866f0d1624e445483fd220a2d9c0108ba1035207dc0ac87290b2e27ea010c46307fa25044798939115217dca9589fb066e11fc223801d1701001e429865508ca28d413090b50aaa156447489fb000e2ce422483fd08fe0ca41968b8f0ee62d9a003c9fb146a42d447488bb10ea22a445e88d7034e17dc42981c906c22f645c782d90f5a22843b0876f0ee64ce437c8b670fae001c484890f100a0fcc1dc4007898245b400380df004211f417c41058032005c1cb88530caa2f8c55a866f0bee041412a8b39180e22ac4578897124222a448e89370d1615644fd87250cfe03d4125828317020af423b8bd90b1e05942d6943f11410af61f4840317421184326428387f21eaa125c1a30352092c23a8ba084ab2ad422585f70cde19541418bd90b1e501c0b288af112e247449b85ad0d161f9412a910516ce0af41d28ba107e61ef215ec41f17020ccc2a842838bee214c32a82830aaa15644fd87250c3244141b087d30faa00bc5b3876f0e9e527c12d846318c620045d081a9074210ec5c04283889617dc33786550d161f9c49a8937127225045c088dd112e22a447987fb23421da41d2809913f62e841b083f308c206a423f830503f20a0c5b383c106e21732082cbe30bee2ad44298655160a119451a81a7190222e45c088970e4a501c5ec861908ee172c7b540178032041400b80fc84ab22ac19288ae802f005c0828019072e0b144298b2506362f8c12a86eb080e19bc2fb82c916722e045d0811d0e7206a415e8b6684ab214c59283e929e211c432a8be304aa101c33785f70d162e741648939035222a40fb81592502420c31981292175) (ReplayFast.packedGroup 6 0x103c07680f50cfe23142bc8d110756092c21784250bae526406a92d90a2a07f4100854f011e046ca108d58867700741c9847126d2103c19d86a30022004c0c48dcf10621eba1c9c01717750cee2f6847106d2436211ad5651245007600b801d04690aee32986b8846b2eec229840d057627fc116823508e2231c229867f284a44b49e480fb1b26420c9518f1f23150aee15e847113222ad211ac471132108b61cb82238cd24a04116823483eb221c5d8410b912e2f6404dcb4d1671007600e80170b6100ae4618b20803b005c015801d07fd01d61978074803b27ec52e801d05962f8c37b84f91672169432b8113127d007628b88530cae17dc00e877b01362ce422882a5273a027c19788b1115e234448e82bb021607d42f68baa83eb05942c785ab1806215c48c88fc821715ac286867f043a1c4a04dc01d0a062eea00ec5f70cde195c00e8b39273a225c49b85a50d1500762fb866f0cae2f9c2ae868b127222a42cb801d174100ae00b802b057a0e5c4cb8a43147e29542ac84710cde4e4450b898f057a265c521839714aa19bc32b85590d1e24ec44a80a10cfe296c297855a8057180c111867f0a2e0e4c1d28be313f62f9c52e833b0aba278c49c88a9126e246c44b893511aa19bc32b821717b2163c0b28225206610cc2d5802b0136106420a841b10d60f5417d80d9021607d21eac6cf0ec6142c47b84a2874b2974111839317c6278c49c88a907aa27ec59c87fb074a1b4a1c9cbe30bee2972111c4e10052088c4fd8be714ba0de45ec855d072513862b384e11bb9180e00b86f70c062f8c2b5865714ba2ce43218ce50ea224dc44b891b0ce62f642c78165044a16ac04c8d1e8ce7143464146438bee28f42818a148c072f8c1eac66f13f629742fb9392836f15ac32183d1061906c607a867f118a344421281b1036e311c1ea82a31ced175e46284311a22255c99986e2802f005c5c044b5810643c21f9cdd1056b116415a4017802e2d9a1e8c76f0a1a12ac62b93af096a508a17bc85514b1094e225848511d6225c6dc837d0cde2cc46078a5282b70cb40ad405388920cb4a164017802e11ec029825310a603f41b082f707fe103c1e88ba10666355a17bc36112e5094e029801704a60bda1d5c459118a17342178c4884a7116446285cd085e0624129840f07550f9e1f88b9e85ef014c17b83ff215e2ad217bc3ff00a6118c00b80c314ba0bdc17ec60717b10bdea038d91112e0fcc49b82fd19ca2f8a125c0f51a2206c40db83e680a7005c0298b390386092c207952d1a222e849a88df082af18440ab424b802e297415e824b04fe2ad2140c5f70bf21c545f1424b802e11ec07e8a5d057a03d433f941f0ec20a042eb8be304960a94196846307fa008481388e911d623b45ec88d5119e22a433282f703f209f433945d781ea507c3b082fd07e6008430188e8850317dc38d4053802e014c14080eda18e4d7405c80ad01d90a0600b828100a5055e0ab818902ae06ec03e820c85032ce407a8d11036206dc1f382808b53349c5e543e7989a1292029c01700a6116c3dc83fe80a7005c55a906d07ce014c1ffc2bd14b9014e33f80f508c6042411c850d0ada153c3b0805307fe056e19c8b3680a7195c231832d054a0ba46dd88e911d623540ad8897234a4684044802700a50f9e08480f507ce2ce21ffc657090a36ec47588972342026450b81650c0e2cba1f3c65708c608e419682a51a4e0ba46dd88e911d6235444b91a1004e02740ad80530ec2507c1e0c2bd1481014e17b805305f5056e0ad8a5c832b06541be91310892266a14ec7e50b5101d615283e6802f01d400b8b8107820b2c014845907a20a74337877b08f61a0442f89e5056a55844fd885518c2112c55a43c18ef611ec150836b10aa1a046844379956a2ce49ce89fa802f2d9c00b8b80856b103c30e87fb1bd22d74426884706f21c0200bc9fb00ea005c15a8be710a60a7422c82cb0cde00a455a8657089614645ec85f307822f2c1ff804887831d44429856b228a1fe43f9942107822e5228cc40f0c3a1fec6f48b5d108e21341bc871910310ad603a8017053a0b2c5f3833708c60ad455a904f17950ad619b866f08c61d4455a837d0be60ad45ec401793f62e0403a833708f61a0400b80fd05270dac6844017881e0cdc0e1851916720a9400b8bcb0caa15640518293030a1b9c22d8be30466431c3378bd90c6617cc34589371276233c44a82bb0242093406c916f07550a4e59c8bcb0146156415281c3066e118c55a80490e8a0e8445888950526049200bc2a510a6103c7ce8ab507ce1cdc2b58725002e44ea28cc1c3066e118c28c85d70dce116c5f182332a7219bc89991310ab21ca62f98bc08baf41b448a877d11d514667ce906d122a23ac478889712261bdc5f184b3156a195c4598693165e13d60ac8c7480eb01d452e43118892285203ac07513f5044e06c8d2e80eb01d408986810ef611ec42f834f10aa3322089c2cb0bee0ff426e407594ba27ec03a847b0d02044c253807502262df45b184f508c60cdc5f1866f0bee0df45588a7d17aa0c44643437d8cae384a089c3b706fa0bf45c082bd17c6044c49b88970a322f64a038ab5128223cc3948b6682272d9c19b82bd0226175c394d54d0e4f2ce41fe80208baf2d9c2318ab508960ff423f41138cfe17dc337840316ce))) (q (ReplayFast.packedGroup 6 0x4cec1f487e50e4a211206ec0dd08c605444ac90b511d20bd20a8c0dd02a22fd41b5859282a3037415e8503077624dc4a0889711e605448578af5280e29b20a8c4d301bb2b9c21e82bb17f903260558b67002e032452e80fd0bee0af40a880dd02b610f40f08a352ac242d45588935125a1b1c2aa89a30a1a030c89c415b8bee19bc580846306720df4536415181ba2ff412b40dda15e0af2064c0ab16ce005c52e80dd01fa032432b836b17fa29e40ad846b1d1228d2064c43d0191037606e820317ea03f40a8420384060b4e17b8a3c84070c5406e846b147a080c5fa8a4a840719bc32985f3062244c20a8c46b12b242d449a88e9087a12cc74782e91659037650380dd01922fd428140dd9602215457340c986620eec4a088f32a762b9a055cbe30097054405580dd0192145c2ef804a8193005c5b38b050a2e012c205852f10a64f7c308811b0a2e032402540dd82a202ac28b804b08162d9c2ad820310a60b4c28580dd156a08841d78b350816126419482a508a20e8412682fb81063ae2169c2fb0051080e5b3855b02a202ac28b804b08a6005c101802906ba43642178de905a5080e28b804b0816080c06e8be7156a0ebe47f8b388407145c3ad86550fbe19c4025840b1ac20ebc8638bed030a4d7431b8f4b1b5a524c8cb86111ffa08541018fdd0b4627c21d7c029075e24dc5ed89f684872f2c7ce8ab4815702ac2ad815104862d9a149caa30ce210644f5424384860a4c5e544198ed622e444b939d16550a4e01486711f3a27ec3b58b391172225c9ce8ab484870a4c5e541138106084a085c937112e24d485a8451158e089c04c824281bb14ac0c2935d015a02e4623894900ee082a055c151072e156c2dc80ab06c6160c06e885327be153c62b871f0e9a1f5206ec55b0b720e5c0a880ab0b060d8c9a38b6708d6138406e85f1081a4f7c42d811b18ae153a06ec3972ac24f3406c840d10b6110204dcbd901362ad2055c39716ce02ac268810a8157164433293df0c0a03740558535093a1af442885b282172f641cb9347021611acab0840d14ba214c3388ab510da1d8408985251172225c20c4525847a44dc0d18871173910665a68b3505f70d7424c4113822611ac338823f117222f485a889711ae24d4819868b08321e7c17d44d185022972085ca5d08a60e5c4438281072e15b433d93470ce217fc06c8c41235a5584268868d126e2ad452e810b06ba030c29245ff88d655849e645b98b722d9a220d3df0ad619ec70c91ad0882315a2f6d4f30f95178637b83968b7300a41cb846b0ce227ec3b580db167222f4152832f11ae16e417d45dd8ca62f622e9c7190f621eec95a86bc8b8301f42d645b79946084a2adc0171609153e3e887d30e324eba0a8c15117c514562f886aa8947349c5564151894605445b38017072e103c5e58bbb160a14541508da7156a2e842a78b3906c208844a9454f88c60cb41f887448a5f19543ef89fa8a2b00a4285c5ff13f510ce3088432832b11ac3388a9b0329128e2518be288831c7c6a885dd023506de286867b27be16443028665015614d49d786bd18ae24f2022c67b036e1104022428d81860d8414644a38dee05421b5c65714d9054607e8be302a22f9a186c8e9216a0816089823e82eb194c5ea415196ce005c5dd833902ea0e5c3088b0502a255d4256830d086608141698396840b55d4102855717950c36014836b1ac25112102c339116a41647fa4151960a0e5c19c82a1032600a4a9c84ad2a6605447fa417582ea19c42514175840a14ac308830d0d02217c286867b11021844207852b067200a41b5850b1b6636c483b845b0cd206140ba864f046e205c2f080c704223e1402f905b15c1142e281802909a623ac44b906d14da08a4191cac3013e26ca0bac52b08b619a46e58185046e02d4063894902e9081619c84630d02217c2858205110e0c8c57b450b80523322191ca07064629b2281c65315e9134e1748ac285a719ec308840f0a564f7c263857305a6020c269854301e2434c2b28e2d266a4b1c9198c6c89a7131c2b982d3010613fc07880eb258e05e41d843938c220c362b68392840b4f7c1028717061a38ec323881319e912b62ae887a894711ac697886d01b21d8411f88bd216a235c4748ffe8867164433d84c70ae6020c27f84b1022e145420dc0eb0a950e4e26380831a5e13fc07880eb0725105633d856d26d50c362b68717040a437c186433186620ce41968ac086632b941988abc87ab06b463e43cf9afe20f4360428d81060a32121c1590485032633d8c5701910eae229840f030a325c841842f25b10e961ba845b030a4d7436186e08677195c2328671126a24dc85a889706750e4e256801a86771a4411f833b0d250e067288504867719348d042a18c221e6a149c08308160a4c697860f031203ac2e042938c1e1bd2121c40b08a608f411f81a301b2082c370807700fa10dc9348d5283af0a841494017802e2d9a0bfc9252739039e07385b702fe090c0eb813c852b1f841c04247a31e33cc1234017802e2e020a7c67f08ae23d40a794248403174c238821d260249fa0abc63120a226a2076c67f187636d41e7408f926e12ca015c5f109a500762be8720802f005c00e833b118603b42078157011e2a645d98bb90756092c0158dd1174e11440538739175a17cc07e8294811f) (q (ReplayFast.packedGroup 6 0x21e13080870ac219c4135c5a52721021eab09387112e19c49c889370ab2302c1408be304d6021a140cea3175909ae37b8ba684c343e4582425586861284a274253902e307a112c99f08ca20b20ffc65714f107e60408cb30b36378c69780d281af00ac0c2840b218e3e7484180d70eb646fc6b08ffd09ee0a620fad4cb1ba906de2f58a69157d064e3e4836e82b706b424540ef867e24fa06ec70b265d035e229896e80b3275c06e9391163500ae52e801b857a006c015885307060324016802b01fa00ac429801b07061964064402b857a006c22c838301920a9c11288a300560d5460b89bf07860b2c01485f703aa137c0d382531eea3dac41f83fd1ec900ae00d83830192228c340885f1c721a041c180c90036228c42f822509be00ac2e481a703aa3dd2015c4df0d020e0c064801b11460af442f82cb018603bc02c8bf50ff600ac802815b0c0a25f202cc0ef00360af41c180c906a6137c45180d703c21a0442f95611f8e056c1a5805882b7078418c40ef80360e0c06482bd0186137c45180ef17ea1fec015825281df006c1c180c909be228c268401b80360ffa059c0b31481006e00d8a5c81af03a429c80c11b2603bc24b409b83fe3ef200dc2810036064c42982250706032404d8bf50a72056458280d7036e11945ec815b17c506de1c180c90ac22eea06bc671038e035c12a8ba081af19c42b08b8508d206941fa8cb48137006c1c180c909be026c0db8ab501ae195c2328be312b2069c13088b91176155444b88a906f246841ad83fd01321b540fc40d780360e0c06485610326214c26f809b036e089406b840302a31c9423b40d79762069c141409b89be006c0c983830192035c0a88be3146a22e444b809a82a30e0c064801b0326137c06b856103ea069cab0867110a62ad459c8bab02ca2d3445588af124222a448e8151219d07d61c180c90ac22ec206bcb3901ae026c45590b51b2e1a445408ba081af214c2b08ab527be55843388bab169a22ac44b90b5126e365c3458555170a100c24a8321102e4ebc06b884508521c7c2e98cd883270e0c064826b0bee17e40c9849117ea07d43388465165a2f4422481c712ee2e420fac5f90bee089457a888715f9064e0c9826b0bee17e40fa8baa84d7137c13581e10706032455a8bf50a7217740f08ab508ca35149c482c301b2068ca3e8d9317420dd4201919a84d7064c5dd425397fa0e620d5d3af286d064e00d817d87061584064401b87fe006c07e801b04a6214c22d838326ae032200dca5d0576094c0c9853902fa2fd426f8dcb08b6086c6dc801b077610542d0401b844a0e0c064868108e60dd420191d913ce0cc4156801b04d6466c63b8bf910be318c39181aa882b0eec6a28b8509a62e4215dc253032614e40be8bf509be372c1c180c9038e19c415d8bb7173a148c59a42bb857603a400d80ef08290eee33886531d1e2cb42918b9083272974129819317c6137c5ab85dd034e17dc1c180c908de116c10d82250776351449a892117420dd48ec8bd913ce22844aa86ee8327094c9a384df070603240c981c7057605d45ce85751a890aee2ee8ba1034a35142d3855d1c7d094e1c180c904a6214c07e845326ad094e1298a5904a60aec27a8ab103c22eda27ac2251601094e15d82250922140c5038a3d13fe285423283451b7613d4129450389220aec11283830192281c51e89ff181611044ca449189be12440f08ab489232eec15dca5d1672124426f8503156a2f8c14086570776351449b8ba1112e0aec4424503956a2f8c70d809a8577056415d4491881a114c1c180c908de0c3c24844df844a2c12269c4650ce2194c6438d131282137c58c44d1970e19c46cb90b5126a321c5d644978afe1502074c2ad01d2144405880968633351454641ff9f5a3a5c0ff827925c23e5a189c319062649140a1444181ee34ba20cc50d10c10df62708be2861f34bc187886c82ff05fc086433186ea125c00083ac864312543fc87f313ce3c6c9d7876d25690c56a5689368623141428390ed17d2299a17bd1d913cd0bd633f857a803b15f419093af003a3362148cfbb05223fba15dc4510cae089a14bd085052e4232112c38321f20322101c6b50d622062064ca5d0192114c10188532606005c06482bd16ce02ac10182250b92075420682bb0ad648040d38f611eca1c941448f6c85770af411285c903aa103456f81a90ad62b7c9008512844b17240ea82bd081a214c2fb866f160a11ac0d38959117621d415d9347156a195c63e8555044a1fec7d282f505ee186442342f78b9220042ed84bb224a153217ac6650a1a03c40758c4d0d06006a112c1a70bee195c63e855512b222ec43a88b91236225c15e885317b2163c3ab87ad27ee0594112880109761f942d58099108a127438e8f5d234614ca15dcb0508d6256445d88a90bee19bc4fd896b0b2e0372101c0ab16ce156c21e86530cae2f645fa8ab481bb2e742ae89d681932974064877b015617245b38017057a145c06e8bbb08c6080c2cf8bf50ff60aec15984590ea22c140d389591172225c17a85cb03aa4cc46118ab485eb3dc43528f6e8577005c5b380ab1776118c5828959216a23a4393420388c62c144ac88b9112e080c55a8257a80e2f62101c463160a0af4429853902b22f640adc65312b222ec45488b912361d5c0a8c8010d7e) (ReplayFast.packedGroup 6 0x3fc46180170496044c5d641b981fe2aa2089cb2f17262f0423083eb162103fe87c8017041652cc227889711d624dc2d884b3002e194c12680ff0492120c85f81b907d219b434685f1022509369cf801718d20bca124cc6916820ba458c420b918643e4329824b2a6254ac1058a9514fe29d42518a9c8417021c68881a30415014e1278052841717cc3378aa314f62a3c54c8a8507d60b5c47488f11242244c3d68689097615542ab84b51565071e3928c7083874e7c5f14195849e092203ec1b9042621cc03e837b0d5d02f605e857f00fe04f20c6cb010aae2bba068c18d0b7d031600787652202035205cca67091e0312056c37527f247644f38d5f0661021e87c8016808f103c2a84031808e0e0c018855a808f00ac0688e29010e06541c1802b01a2103c01880ab16ce011c05c8515015902e63d98cad049a02640e18bba815b17cc2e489ef194a42d447482e9125d011e0438195070600ac068803116ce02ac33785c90f861a344a088f305d2277c4c28283008d021e0438383006202ac2f9820b0055021e01580d1030a116c0188b6708d6103c3e182c30346270c9ae86e1015a02e404383770b5906561c1802b01a200c45b3840f01562fb42c681c708d60b0c0d68ba081a300ac0688dd12ac1034659c838300622d9c05580d1032a09542f98261005637445534261870600c405585f116ce11ac015840f0cde098419682e91b7623a40ac90b5047a068c21f4261870600c4055802b0b92374449742558cde1a344a088f305d22eea0cac0d116720e0c0188b67005602ac0ca8dd10be611ac4f78ca502ea0cbc85a94ff152506563e1819513bd03461c180310156034412a85f30056114c1ba8de917b109562298b6708d600ac20787c30586068c52483dd13f64b9c41285e91e3903461c18031015603442f9802b1ba22f62068c38300622d9c23580ab00561f0c16181ad01a2177c4eb40d1870600c4055866f0d1a24dc44b8b6708d60b0c0d68b39005603445468c0702162f2a105cdd1165907d6714956083870ba45da805282eb317c652403180563744018416b80023c7a068c059151900c687c80311609021e10a820b0be22862023c16b176100c60158087008e00c431690c6808f021c0158e29010e00c401583ab01ae03445f1804721f205ac0ba81c7089246bc1a189d882eb119464581ad216a0b0c47485f304aa27c20b5cb8508d206b46d18bac81a300ac0188087030a116c308805f8e4a1dcc33d86f70ae2131c0689090808f021c015804717c6035c02f846502d62c6c0d682ad0585017e15d80478056021c0c280310a56103c1d58b210c224f7c22d80471b9619a4a358237085e10dc05a80c71292552c10893fd00be0c9c3da811b0ed9011e0e189c5165645ec68b40318056021c2078031008e035c0ba90c70ca207d41508bdf0a2a0982150c4490056431c32883450a2a46ba0facb31163600ac863865108ca06b428a82c282eb00ac04380d7008e00c45f182a103ea194c0ba847d172107d6232867104c217cc17b8b9d03ea27b217bc44918c227ba130c44908ca0b0c8d781ad04c10a86043802b0062035c0238be302d60a6423282c3035a2c6a0e3c5f317b1035e0c2845b04360dd423982f71a55011e018847b0d0200ac043840f05424f7c308885f01ae071ca9c8046838f14ac0c2845b1b9619a4a35823706de071a023c449008e3fd41a1834513ed035e018802b010e0a84232867102d6035a023c5550eb6131c2158e2d008d035e0e189c518c22cda018c02b010e103c0c2845b00624d7405680b91706354c03b9114806300ac04390f91c5200c406b8bba8577021c87c802b1642035e207818521063e74a458a270b1a076c31284be8063035c0188bba838f10bc21b80b5018e25249fe8210806300ac3088087038e14ac207818508b643e486390831f3a11bc25f86350c664b64a45940f034600c421b91bf064e4f7ca3280370ff2155427685a707a62e4a06bc087177600ac0e3852b081e061487c90831f3a11bc86c80992916503c194807101ae2f2c0d78898850710041d24261868a2e720b5c6531659038e02a8b02814b269424d8aae813b302c32b84650ce20d145e28dbb11d223ac85a88970d2208fc56380510292029404e817301c6222c44d416181060aea043cb3904c20584043956102d600ac4d19343152e112418c416baac20584228816b05060c6619e91ae850700ac9a18bba82d755840b086710d1a05ac04382ed13de158419d89de82d70584ab0808713f619c4346802b268625044798bbb122e2f9a0b0d0f902c229b40b0808721f200ac14189b315ea17cc0b58afc8577131c878428382c2021c87c802b160226cc57a93430be62b9c57e80550a560e4c5774161956a2f6404381610be627ec141846506b600ac22880831b1a2f8c12983f117410a0e2b0802b176205ae3928083098e1bc20b0c671010e5584176828302c22eac5ea8465122e0d1447488eb1b7642d444b8691047e2b1c0a4834c82c319c417685f317ce202415d8465122e0d1447488eb1b7642d444b816b02c21a4411f8009158d0aee5d28bb10882277a141c0870ce217c4015934313de27dc2f9880913e627a49ef852b098e159c1414087810e2ce2156cbe3053317cc5964087810e2ad2141c1f910da13fc28286d928c90a065f185f3154d))))) (q (q (q (ReplayFast.packedGroup 6 0x116008802700b2002406c8031008a014455f8ab9134e02846d78559116222548c8812080a3004402c8027008a195c00480310112225c47580d900a102269c389ac80a330ac4d58ad3068615643f6404580222b0c01380590cae00440188051013a23ac478889712261a4c8d0938703a2056404c89b1008a1a34044868e808b0114066409d8022009c02c800901b200c4615844b0cae26ac04f938718320d0c647811f1162107446880de80a30044013805900a226ca013c0590012009c33880d908ca08fc22580f708ca42d4474848506662d9a013c0270022016404e800901ee2b346938aee813b01640048011158a06ec07b8657002209dc4758897234252cc04c860715e9016600480d9006201640d7867108ca08fc85a88e9013a266c5388447069102766ea822480b300240d7867101b2119411f90b511d203dc53c82e9150501562ac81d680132eec55a8009181600440188ac51816195c64783f715b101466058657013e4e1c1a18cdb191e22c444b846107d2225449b8b0105d61574363866f024a17c45f180710426070456f400993f6014400480830af200c4392870721e2098c26484cb04e635fa028c00906b6078a006c1a3091500265dd8055166a0164006800900aa2ac40288b651a4e2f22028c5f10ada020c2548607083213fc05882871e32014202ac1b1001a016455a809d00aa17c404184a90afe13fc30384cb016231342ca8050813b06c40048ab50cae0d1448b88b511d6225c8d080990aaa0932044c5550be252da004c1b1001202740448b37006202942328209179102962328b6f049622b204ec089001206c40068059013a195c23285f10afe143c04c83f70a5902760188b7c811300245584055810615cc59586570ce2155c5ed88b5126e0ca402a400985da06c402c8ab503ba2ce432b84650ce2167c084809d068a245c6dd88e911d605a40af90b5112e1a4411f80092341015644b9237027d009e0088ac2801b009c02c9575001a00440d780551582038c576405580222b0c0d78031002208cc02a8c2b11e2244c4f1843315d5009e02c81b1001a009c32b8ab0804f00340ff800d0cae03fc2328345178a09244748627216a155434881a3004d0146a3984cb21f9009e08480a504ba020c254861b0c0e2a3c27f84cb0dad00362cf86710d1a25044798937112e1194161938903ba062c02880310cd61a4c8d08027029205cc044800c80b301645dd4269987633ba12ac22b1b821b2a02cc05916722ad41308bd908ca0952130c031170109661ad8c3a82b70fac0ad425582da0cf46dd424d81060d9c09f424b867a0d2c5894249928223cc615423395aa2ae4569805514c50166008805900222b145378af72966225c4758c2a841700c458a41e381064cf20ddc01100b106c60088b04835f0044537418b88ca19c422383f7103d055e1fb93be81ff00c4545405980622b62019cf5721f5004600880ff17c606ec6ee401182ae03fc0c581b126fa522c119842715c610940c38bed00b219fc87c87412176004401f80330c3a548c65d88370fe21fdc4198821136e0d9462b82970a7a1f4a0c5c92702af06c40d78157031607264e285591655062e0e4865702ae06c40d780d300b2062c04f855903c613bc5d341e39166336c5aa8d8b04b1062e0d881af0392016401889eb13a2062c4f08c071a4e225c4e688eb1b1631a44ec41c9836206bc0ab89a50ab22a8a0abc1c902ae06bc33781b10cae00c44e28b2b162e075e1d3868e8393055c53c41af835e2ce20e3c67f0a1a12ac1e88cd50a9106be02c81570aaa06c40d780fe83731cdc04041af843a19fc28684ab07a2152466a808082af055c33793911569062e2388411262a216c1ac93f3139a109c43989d912b635c2040c61b0561016607f868100b2062c5f6885f02ae02040d78bc70ab23fe20d7c55d1ff102061198425030e19fc875861b0962020485d85c3042a14f441b82688317055c02c866f036243e400b8ab503162f2459b81af2721062e32b855d05d61a3c1d38b2a82af06c44fd4059924e055c337818b283a06c402c418b82ae50745474157a1f20edc07f81b1006206e420886a303160da44ad8e7f105e055a0dcc68103ad062e0c584b7197501f660a807c836306c407f861d03920bb403e8ba083632ce407f81c9049606c40dc85df0b522eea0dcc2ed002e11341b98467049606e44618657042e2e9c5dc80a70e72155c36586c911a618bca1a41b9842e0bb423d832d0cce0dc20d8c7c5156901f6204807c82271874041880a81ff2f640d8820b036206e408980ff17c617cc87c89fb002e2eec5b38b39179611c464b844d014610845f341b18372044c07f81b117c64e640dd9397084a341431a81e28363044c2f9866f0ca650740d841b9924e03fa0d8c031236e2ce44fd8ba1068626ba089c1b101ff044c0dc8657038e2f7487c80ff049a2eb20e3c1b90226092407f8bad08e22f4c597866f27224e4c17585590be22f5c0e38bc0849306e432b8113049203fc126cb2f11662d6a124c1b9022603fc32b8b2f19b611846c58b9281ff044c07f89f083732aa4089c0ff156a06e40188113112e24dc2598be304172f745dd41b9956a03fc87c80172966225c475816d089606e448a8b66837311ec1e38a9b1b75044ea5989d1145a2c5a03ec47500f903fea9581b921f2) (q (ReplayFast.packedGroup 6 0x19c432b881f07d2045a04acbcb02f606bc21681af0aaa00241b081a1010618943928094835f061c33886570d1e250447987a907d206ba0d8c3f716fd06be49a8937216a225c3488693034605640418f54834311940c3844b0ce2195c1f4953f270614b20bdcb0502f600220cfc3391b85045e32b804109820b0a009c013022d064e2e680bb0bad06362bc8361054e1dcc07b937b08e64d8a0c5c35d21ea10c43db41178b32045a0c3cab5001202fc22e822f02ee31ec2da800882f703d42e680bb094905ce22794a882d3119423f416188ca08220afc4510741056e37b81d882af0b4c52b41558cb64fda076cf0301d9052622b822c8003000416741218e221c0a08fc5771465012e2e4804a8223115c111410188aa091200dc1dd003503261c180c881570e0c05540ff82aa0a52003c517000d02be05782a881c3077415e40df8896363205bc653016d033642a8c60803b29e46d78b1480132ce400480cd001a34d43f8885b01be06c433880e1273a4e444558559216a33845b3801d1795038600480cd0bbe27ea066c1b101be0334338826b13f503360d880df00121044006861b0ce2020c2df821302f603345e5880917cd00761ac801c81bf00340048bed156903362bf84a90df613fc0358c4c815315649c7400d801a2ce2037c44f019900461278b74801b2f640708009006210443628d350c4a216c392806f0dca003422b849f25ce080c1108100801b03840048d350c4a216c01884110e4a01bc36e800d002227ec0548be3160a1bdc06f87730341037e06980090822194c06f8221013e3bb477e82891de90386070800d04c22f9c4fd80090c4a104422b80310aba04445f18d3301fe1d6c0188adb049e3e6c08ac739179504462f98fcd01c60e1c1c283a881ff53f487480b51a5103860d880e10ce209ac55a40e381263e5a070c00d13f5037e54287df05250336329816d008102a62598937112e00341bc4093a5da414410a400d8012177c006403b810616dc37a400d97b200342f9803b00121044293818302ee115c9af8be31a5203ac070403b80762f6201ed05125d64af201dc1b1007602a40048411012619140d18ab5007a19c468194b2814b3554466403b819a02a4226800d0012004401895610be20a04041867108220294293821302b2068c0d9819f0076089c4558897216a24dc11d868f01b21b32066c00d002220a2054c0310022003456b80a90ce20024018841116fa2a24404864516e206d41c940a9806203345bc40418ce20c54346400d801a0104049c0830b8d0106130800d0c220024208803100820d5c110824f2aba4bac7cb404184c200343088009082200c4127811105fe3e5a006c0090bbe2f9c02087390012003413085170eb600c4382824f1f35003601880410a2e1d6c00880e30126037c0318ab10aae0032049c09314da195428b818d01522bd2071cad71512037e3388655014e3622054c3bd045501060208009268e2f2a020c0410152098205cc89715d102a63389561156a1a3449b889729662f62020c0a90012104400880310a4e189404182130366067c20885270082010c041862515de15fc05e84ff182602e408a40a98012004401880a58822149c31280832a5e084c0a581da811315c47ca400980122eea02cc49d01061c94383402781061c9437885890c4a009a006c6250ae64262004c089014a002402c8b290caa19c400681c90d1d003601891b7014a022406f820a801302943388089001202a400680830b8e020c01880e30b121c948789487099e133413182751afd038e59a8b1b0d322f6a06fc94111e6055a006c03101122c52004c031236e002405286710112189400680df1661003604181870b7e08341f4800c81bf00c48db80a50ce20224054820b02b6020c312865508ca2c6c204821303460a6416140a98112016459440a580222b0c044c0df036211943388655014a184404488e911e242d44898691047e1a3c0d180d91bf1022661581b10112037c01880a9139d022606f80a50062022407184490ce203fc338833d07ee35d406c849a81ff068c1fb848a81c7195422483a316fa038c19e8ff481c715540b04089814a00440188ad7011218441fb80830ae6131c3258c32811300c400880a500122b5c0d181c1036a06fc623861115be0fac1b984610892022419e848111d223ac46e88d9078a0e3440081592a1e08c206fc059179503362f98b74814b038c018801100120164066810917c6029458284651baa23a485a823f01b21a440d184490686345c0c38b7301be10243799051049e0fdc3c7808b032640fa071c9fb014a2f8c0d8801100120274066803108922e040ad8ba081bf2e340ad8b72814b01640d880a517c502c61ad80f703c50296a9c844917b217cc18c409d8812083a013c02704b233ba044c24f15ad01665dd8b3901122f8c0d8867108ca01641868dd4811306c433880591baa23a42248d23011242d43388465047e036434881a3001218740c38c8b17422d9c480840928fa390a044c1b100b23754478891309662f6202cc9fb001201463dc84290e1e05dca7e80c1266632cc2fd400980122eea022c6550fbd009e39286251d321024188400980a20164022867100120364232823f216a23a43d48c0b004e00c41fb89b880a3011402c867100120364232823f216a23a4225833d0909) (ReplayFast.packedGroup 6 0x38c429839717964c4c208861106ba0d5c049875b04423ae40e2813902661bb2008c0e306c6214ca9080e3008e177c1cb802b005e1c4458a80e306c6011c2ef83970b0600ac090802f01621a1c429849907d24d1c54486571452004403892888023011c07185df072e4d1c0158121005e03745148a8902b20594a3a801081bb00ac5148a8902023e5c0b2860516e902c67dd813b1f2900be07185df008e0e5c017846d102e101c1b18615084e0f7c1f08583068e14346cf8c3b01b900be01780e30bbe00ac02383970242160c9a3836301620fec3df816300e322bc454802b022e066c302811300e21a1c7dd813b85220a3c13c87191cce490c7d5407183f601c426a41138056044a08bcf3d1e8e3d04147868703f5044e7ca868702033e5c79e8605033502c602380e30bbe0e5c01587110b0628c450a837307da093c0b98f9514961a1c080402f81c6177c0158047072e04843888583268e27fc04e83fb1f2a1a1c0178407206e18140cd8f5302ce2a9a017c04701c6177c1cb8583005604849a388530e2202747ca868706c612647c68f97005e02c4420846f06261f4a071c0e301f9042e19e8209049e10740af40e381c600845f1810b00422f8c071885305aa1c946f2410b872e041e07b8dd8820318147cb40e3808e17845b3804701c60d845dd8da70c2247045d0833304ce415c343857920a9038e01080ab17022d9c59c8bbb008e369c01080ab0c22470407189e5065a2e8455a80e704ce093c10b80e51a860dc2073cab507722f62071c02101560abc5828b8116ce2e8459c821906e2099c6834051849e32ac7ca404797c60086010885300a20d5c237855f1702214c010805101c60d5c989804714ba2ad458285f7034e195c16440e388de0d5c97b84990852101c29040a588d20f5204dc3fb020d008601080c91702011c55a8657004229745b380510f821792010c051008e214c010809b020210140ae8b67156a2e0459c83af049e2f2c2b695251f2a1a1c31280e281370084028809b16ce005c429931306ba011c3378ab5160a2e045d08b390cae0ebc2358dd119162f2c5ec88bd021617cc46b868b0f120ada04dc05111862d9c5828027174100860108be680b317cc3c14051804203f2013c3ed00b1008601085df02fa00842ef8853004e0c2c47c871101c20d1c059402780420d1c023802106c6009c203805101ce195c04d846d0c2a109c2fb80a5034e0384222885305922d9c23589591172225c819822901322dd4945874714e6045c44140e7813a02c434283fb151102c6541832b14f10296070885306d629b456b82c903460f8453982d880a300842ef8a5c804f026c01085df06c6011c2e481d5016204840598027034e17dc02880a5151a195c1648b68814b069c2fb866f1b2e11a41fa88b9117632d444b88e1014a2d9c1378417151640cc30c8b76814b069c02781631509009e2fb836b15be009c0528ad6816728c45038a2907da016451240b181c228c45038c8b1172225c059409b9186008202cc46b0df900be04d88412299009e52f8a6314ca2984246824f14bd0086013802b170200840238ab5004e297407085f702c61efc45788a9073601c41eb4021808e009c52e80e1156a00ac3888b3904f62f6481988ab112e42d44758bbb146a0ff458280211e062d9a013c5c910a6009c1f98027081e2f642f980e710a6009c5ec8b39005e2f2c2c18047156a195c207818a805f009c2078047156a02c460340279776214c5c08059004e0d8409d8b050b121c940418b8f05b2150c01787092672096c40088111ada2e82013c0591702009c0898bca80b32e040238ab50cae2f6457485f30b1e05b4457891d00b216aa0c5c58f0be61c9404186252276150c42594870fca12ec400849d046a1752073c3610e4a020c3128e988163225c49b88af123a011c55a86570cde214c2f9858f0d161554392808322760a74a434027808e2ad432b866f1672301c44b8937004e1a1c2c487250106521c131875e804f1a2c2aa87250106521c1318026814b06a4162409d94f2093c54440478d02011c04e9347094d02761ff80470162214c07e8b67268e115c9a492e7031610449898bcb085e117c238875b29120ca4582870504322f9c5c08ba1167211341278373054a1ce405240478162172402380c9013a030433485830e22297459c85f7031a2e048db8b6707f20cb4010870d11d623b4582891b1152039c3dc870f17b210940ac86530b1e16ac0fb849d034613ac298418d813a4d1c5dd409d808e0ffa028cf831ef209e41478f7f199a395a023c0510162011c2c4872501061894a438543031a440c04e826321ee35fa0c6cbd9258e17cc134411d836649d2058c853023a063452e80b101f90636429811d01c203f42b6835b0ee626020c3c17b030e006e00d8b8081cf1ee4212870f0182039a0c3c0df03424d1c0bd818d030e06860bd819f9c3a2ad20c6cbbb18ca2c120c3c20701bd05ee0098a5c822f1c6435640df87fe004e004801306ba104404ac6250bb200ec3744013977605ec009800906a6063407b8465030e112c32b80830ae6037c09f80992342225c475848506960f9c1e181b080270024057817b012a06840d78013030e1894041811708ca2f642f980ab12f6067c5bc401380260e4a0d7c009051a2f9a0d0c0090df2025208bc4650896))) (q (ReplayFast.packedGroup 6 0x1c9400e830f1b7a1f2c1948be316721cdc15f810f18410146312872500320e0c42987730ae200743e58355269e014459c405399162e82010c05914ba014c01040598032016459c824f070618740728021002227ec0278bcb0ab20222030c24f1cb5008600c805900c22ad400889fb088e2ce41bc8343115e225c45488eb00422e840338a5d07f2058c0b4808103862c12033c061002227ec59c83791162234455a809f00ce042c5e5405986aa0162040c01101ba27ea030c0611775019e04080578e6e015a030c01906b201664298190803b1dcc622401996ce006400e8a5d01c201645ec816700c2553455a4061803a004416585f700ce02c202cc01914ba016407040198162006419b8011003a0b2c337806122062f6432985f3215e2f2c2ac814d0d162c144a088f3004250745d040618162006419b846300c201640734061956a195c19b8447179601242ac80a11912225c0388b0511d60364010939b1741016600e80478ea2106200ec01d16cd00861f58020807b19bc048401d9672007401e801908c60a94058832f14ba0ffc1fc8199008e19a447588ed11e22c14467891b1152244c0278bd90ca617e40b381fb0ad6056c5f1866f0b1e1a2c2d58119093a3034160405381c2013e392857d073612a430c890109fa018406391391c6a52da01ec019016200f45e580a3185a2c14a0e8ba107d6532447588cf00a500f600e803d003202c42268250807b249c582401980322eea00ecb39156a0a94058832f089a195c06793868033007400c80e1144610441c18853007a115c989835f26062b6c5868695168500f600e801901c2288c0588011007a2b34541804f05960c2c5a18c8b1172225c6d78b54809f007454180190022034c00e8b0d049e02c419f801901c2288c1838383270e027c45888af112a234446d87251a6a18943f292d7071e3b8476f829f0d0e049200ec01901c202c41c1801110a600740278457177a2b6c0598a41142a1564051824f0a7e3e54761895b00b2522c09a40b3809e327400e404f803a214c5de8019003a0384058803d148227fc6d78dc101d9007600c80e107060044429801d06be0b2c18593130165007600c80e10706214c00e804f142a10449a48bed08da09c4080404f80320384058804f148230b4503404f803a115c05880190706214c208934917da11b456d8271009e173c56f404f985a2f2a00ec01901620074197804f17c60e5c00880b100320074197804f17c6034c2088da7044202d456f81b704ce0fb477240b5802230b4149401d95860e0c67088b9112e0074594404faaea1134152804f14da06dc1209386809f05d46168aa08033045c00c8b0d009e19a422b80b10706004404d824f020604449408c9d21d223d451180b500e6080472d4103822e00641c1804f08ae19a404d80b10022048451186f70205048608b824f0706013c22b86690136214c2088bed25ce4a048748f8f04e205dc05a8cb325c5045e857804e8033013c0a7801880b3093c2e78e5b00e628c200cc71b009e214c02c8a5d016217dc00c4103849e01cc72d93090afa022a04dd1b125da08da00cc0191609016622b838308222fb4981827100e9013e55a80590022013c5f18bdd059602c4081809b115e22a44588895161a288c04f816302270f6434393a082072f7404d88b111a211c40768163115e22a4458889507f60cd403983d903e61a1c0d19479024503b62278a15013e0652027c1031506016401e810313fe17dc05880ed0616013a076c059007a040c05889ff0bee15ac3bd838300220274076952507f63e5439281131cea40dc80f903909e21394a2a9045206a2fdc76d4113880e013e0278a8c8207016401e80b1097a026c45788a914ba058c06ec5f707b100f6058838310a610445de93f30932109c22283290bfa256c06e809d151a0fb401e8f8e81bb0e0c06e8b0d1686027c1f6824f2a09037606e81019b8a2c6a06ed39d054a033e04f824080eb37145d040598162004402c807517c60b2c0678a8307062c34511824f02c615aca928112819f0e0c06789ff14da0274338896b0aaa1a1ca92860d1f2d033e008809b115622c445790b5112a22a46708a0702c601cc19a83d90d0e0c8c092409b8cae4e1c3df8a1480eb01d45668a830cae28942fb809a80eb02c403a89ff14da17dc00cc1a70032329203ac0b10706195c06787c100ea0c2c05940cf940e058c2fb80678f7e019c45740758cae05d43e08a1480b31c6c03a8a8300ea12f4067805916b1033e03a8acd016200444298b0d273a22ac85a8c8b019e2d0a03ac0b100ea2ad425e810115ea016606e8058820305d4652873b165901d655a84bd0162004459c81b900e9038e2048c63109503763f28d34819f1874208830b01021d1c53993e3110502c600889fa812317cc0bf4071a1563242003c9e9000e265202ec05d03a5013e1b981a9012209ba023c44707f2033a017c35521b90086223947a8023038c42980470932038c0088021005d011e0718011081a2e02017c35701562e02008c38301c600449a38ab5005e29741fd87bf02c622ac85a88dd009e2e840718047080e11b440b8011268e214c24c93031e860d5c213819b02060f7a027c04701c6365c5828bf308e219f45b39203009d00be07180470706214c98984110c220d741ab809304420bea008c011008e) (q (ReplayFast.packedGroup 6 0x111c16583830022017c48a80b911d500565dd8007002e50744ad80148097003400380170022037caba801d00120b2c337805500c2377c02540618022037c4fd405f802227c44d28029805252ca02ac007002e003402f801daaea004406f80271402290c4cb801d00a9017e00880df00120b2c3379575000e005c33f89fb00be11c485d80d9000e005c55a8bcb0ab2028419a807080bf004406f8a9917522e9c32b80a9192100562088074801b00540068a5c80970044231838a802b0054003892714b9005600880df004e2f8c3379539000e005c0258447002a118c00889971b7205ba025c67f00222eec2389425225a03ec52e8e0f18f60022003cb0516ce012c003801101be017c1be8011002603240168b8117b217e4037405f8cae0044009843d14b9012e0258ab480b3111c02c404b8096001c00880df00a70304303404b800e004400980c9003200b45c080110ce203e4022c8f11226321c5ec402d802205ea00cc0191775001e0038b04801b0044025400796ce27ec003802d001a338445c8897002201141bc80471795001e5b3802d001a014c003804f0022011400483c0800f014c016800d009e0044004800680a742bc02989fa805b003401689fa80b300446e4402d96ce00b467090b5126a2f6400884b30e3500b60138be32a722d9c00880450e521f0a006cb0517ce00345b380ab002227ec67084ad0aba42d432b865300a624d4016400d96ce27ec67088b9119e01640308b7f001a195c3298ab317ae25a420c8607166e13e439b8099089a4de2006cce11172225c00887c3001a13843038be1013217dc6488a5b00be2aca006c01117ae15d400685f3059501864fd8ce1216a24d402c8011095a157432b8653005a0df42ee402d8022189c2fb802d14ba017c55a402d802229340168aa880bf00446eb800880b327ec0298b6680af111c0664053802201145e540518bf21372025d1030011005600a8008807b0044016d0af001100a644b808e804f00441cb802900110086153835108aa1aa40058552803300449a380de8023004400c80871609004601380fd002202c42ac80210056103c343885317961c9437b81510c4a44ec4258be317b24954a108801035620544378ba0802300640088b81005600f40258be305961844016845b030a017a016c011016200b40258bcb05962ce405180d30bdd012e01e802d1796195400c8b810056103c338805100961a2c59c893506aa42d41e18052807b00b45e5865500322e04058802b081e2d9c0558051029900b60588853007a015c0168b3880af02c401e8019170200ac207885300962f8c9ef861102361db4392857d0bda212a025c019170200ac207804b00a300645c088530be605445ec404b8b9202c400c8b81005619c4429817f156a116c06b8519174207d4052403d80322e04015867110a62d9c055804b19c242d449a803d167242bc15a8ab500a22f6201ec019170202ac5b3802b02ea36ac6f38ab4804f008442980270dd62c12013c021007a00444fd802b10a600a415a81f511462d9c1658bd90be605342ac8bcb113a18942aa8ce1117a235c06d8453066a015c013849280af00444fd8b6701b608e45d09201035a099c7bf84391e59009e23588a3004e099461d82f90ec232a42a691e701c500f6008802113f600ac338840d08a6214c59c805708de37442af934917b22ad451688ab216a189401e8be30a56094c5d08469047e08f406c81a3061e131c0fc8cd70422034c6f086470c9206242cd8309060653ec4e3403d802200844fd802b10a62ce402b8dd117b211bc9a48ab5145a189445590b5013e114420684530be6163c01e8c8b0aaa15645d08bcb015a1adc629838919c5015e008802113f600ac0558b6702ea30b412140518be60432013c46d07ba14ec63b40219702006600c80fd004e115c00c801113f6008452e80e10706214c0398051160a53c48578369290a2b6c0308b3880a3008452e83fb004e004407088530ce2014459c82cb1a9a032c2fb81a702b2023465a846b16cd01460108a5d002227ec03980e1004e19a422b83830566093c04d80510aaa14346428e5b1f3e34bc04540518706009c22b802114ba038433482b30136093c2b38f94804f008452e8ab5004e2c1423887bf115e22a40b18657002227ec03983fb07b207cc34385f703462f8c165942b1672036407740278042297455a87bf115e22a44588895115642d40b1801113f6214c6708b670cb22ce404f81128043006400888530822008422b934926262c94973846f160a2e845b380511672009c165405185660da2010c02121f200444fd88530042196459c824f156a027c2088383160a01443388bcb01a61564761817f0be2024a010c01910a62ad400884111cfe0082028c01113f6104442980211c022ce49ce88ab216a2c1433880511742322c234820517c5014600c801113f6104442980211c022ce40288bd91c822f8c2d2803c80a300444fd841110a6380459c939d1162234404f80570831008658286710cae00444fd8b670ed622e444b8daf192252cc5e5809905f900560288177098a008400a88e280a331ec875842f08ba08bc1f28488804319fc0c18177098a37d4151401d8cde295200cc01900a229740708f03160a19c42b5877300422f642fc8167002227ec42980b707b2229445390b5119e) (ReplayFast.packedGroup 6 0x8620785690041012e61d83b30a0901263118006808f00245dd40458c6e49ca020cb7d02ce2a9201ed0ad16cd00d62c0869680673ae489191b280632ce408a8be6805f16bc577402d94ee018c54f402b834e06a456e40299fa239b40f58f4a804f00242094021815e03442b985270c4a05e40c484cb0702142200fc3bf086a1e343ce90a0800b0014502401d800a28e200dc00516c100660028628802f001450f4015800a28ba009c00514ad004666b91b9102e05c2006c44b232a501a004c0070012188c55a800d00222e04582807d215a002c5d08b6717960fac12a80a70e722f642118853156d00460048ab50c462e042b481611795002659c8ab5001a00240088b810896188c1e686770aee4c4430b885316ce2f6419c94d880230d4c07b85d8801b4dcc5f3400b8cc216ea004c5770325001e5f28005800e43e401e8011000a00ac0098031000e18044fd8b0518162eea002cb81000a004400480df001a001c00581070022061c5f1400b805a17dc00587bf1162234400880df09c2004406f8bdf0832181c39b809901860d04598400b8022037c0098007088236e2002c009001a004406f8013000a27fc2fb85f9155a138455340098012003400c8a5d0bee17e401a8be28013006c01e844f0cae003400b85f30cde001c0088009054e17c45ec89fb0952011c5f3855d0d1e24d449b8941216a225c4798c910b3a02640ac8cc128e600cca0887f70fe219243a58e2d002a11bc208835108aa4c94221800b01fd0056340885f01c6005200dc03d089e195c00b866f000a00445e589fb0152012200cc00501c20072006c01900220034003803d0cae006c3df8897126e1a3433685631609006e016800c803300440068013000a2ad432b844f0082058c52e400d801a006401e8657000e004452e8ba1058a35140d18a2b1609006601e8011002e278c49a90b50012001c00c835108aa2e84645801a803300f4008801713c62504479801580222eec6348ba0801b003400a8007089e195c0088a5d1c3a058c5f180410089005600a8019001a00144ff80e1080e008404e8537003d008620390db000d003600680188017001c354835108aa0a9c2f3847305c2002c16d8b2701b2001458289fb009208ec01081a30d350066008803d004e006401782cb17c600a49cf8b4a805f004470e8a5c803300444cb89e1003238740e14027802a00f432b80050396001c0088009002e278c49b88971922167404c815913f61874013835500921d441728c510065009e30e80110d02171200cc011132e07844da40158032001c01e8015004e2f8c017867128fe2c12022c1cd1609005601e8017002a2f6201ec005156900be1658017000a004432b868d126e225c3df859d296604c49c98a0e804f004470e8026805300140088a9913c22c849c9800721f24e12013c015149900660028011004e293c5f1866f0d1a24dc44b801880374c945824019800a2ba2006c011000e252c0044005801a006c002400d800e0014070800d1e0600a4582400d800a038400c80530032001407084e117c62f9c00285f7001a0fe40174019807a00a4003801917e62c1200ccbd9000a07746dc803d0052003422383f90022194c5f18b050cde0064353881e807b0034002805113f500be26e89fa805300a40088005001a31941be80e0805300440028671001a0fe42238045277d007e1fd8f8e80330014070800701d203cc05e86ba801b00140708007001a2eec7818b0500522e84320804f17b1003600c8bbb0b4a00140708011003e2e840178b05001a42bc8748be3167202642fb83ca805f0dcc00283ef0212038433480111b2e190445c90b517b2236449a86270bee12a41658be327462ce4a308159089a0e4200fc00501c2007c5f1800d160a00bc01ac4e117b100be33880b6803f001c00280e1002217dc3138939115200bc5ec801f160a069c650402f800a19bc05b4019803227ea014c00706b2259200fc4571325001652e801f000e004400480051609007e01e80291b7e001c0088009002e00d4017801f1742322c85a88e91339007e22e821b003d00be00b8011005e2e840d685a50b4d00be01a80070022002422e821b005e2e040c290cb080205aa017c465002e19bc02b8be6803f331c3b98355054e11cc528802f04da007c99c82e2806b001c5dd801118f20022014c01102f627ea00bc0110012004c1654007800e2d9a00ac011005100365ee8148800f001c0068015006a012c070801700222ad470e837c8097053c0704035802a012c084800d01c2077400380170706015401a8059009604240038017001a00541c181dd01c2015401a82cb2ac2004455a8bd917ce2ce42fc855d00d90156238866908ae43a494088f5048d00d6008819e802b005400680e106fa00d400680e1002a19940038017043a00445dd830111e2244c49685550952071c99f4035802a0034070837d0096003400380170bee2eec01a8be6802b00340ee8007002e015400a866f00b3056c5f14055809600340038017177601465ec8be707f20142025c007033a003400380170022012c55a87bf112e23ac1808bba809700340708007040e27ea00acbbb17b2118c3298058801b00340258a5d000e005c008800900260b2c337801508c6111c02a89fb122a0cdc4758897156a195c89e8dbb1922186c2aa84e880ab)))) (q (q (ReplayFast.packedGroup 6 0x458c00340738986001a008c011000d01ae4c180068017002c0034069823e001a032c12b000d01866ce800680bf21740034059a5e6001a029c975000d013e8bf8006809b184c00340498cee001a021c65f000d00fe33c800680731a7c00340378cc6001a01ac661000d00a67e080511f7d00662b48006800b162c0034003800e3f047f890070f3a3f740028ffd0d3e07bc1e480031fa100160ac8fc11fe2401c0ee8019000a00a473685010516485c7d8401989ca3f9c00c805b1e2500ce299805280130024003402f9406001a016c04d000d003600080390019007e579800680273614003400fa58e0b9436f9210801b00fc0a24009806e544c21d40018002003c5f140018026001c2c58013000e0ed40008635000e15dc00980372372131c09684fa800300cc0068013000e19d400f85d1006a010c328800900fa019c00083290eb62eec808906d005e00b4abc88eb112e501c1148b2d014e2efa021c01326e2001a019c00700264cda006c0671776004c0039359156201f40198b0110a6007c004846506522f541fe800c8067000403e8013000e0ca4027805e803f001c32f92f88027182c003400f80e6003c1ad800900fa000400383290026019400f8af50066501c457891d02aa1f941e6800d07d212ba019ca6d003f41b41fe870c8027001c4a2800f800e187c03b80330002007c3ad8ffd0026000400f875b0012003c0d385c900fa3dbc2e58bf91fa207bc7a54033801201240038587003e004c007807d00ce0004018875b034e172469680331cb233b40f881ed1f0e3cec1cf839d072a010c7bd911304fa3e02019c75b03ba075461f85cb00b201ac31f919902a600cc28381470762107c9634033a51e00cc021405983ba172c61f875b008a141436c928f09721fec1d8919900d239e2024c0070b0e0004009801f0012003c0d385c903ba01f40248061187e172c02c80450a0a1b6494784b90ff60ec43a4813c80b3172403e8013001e00240d3801f00b2018203bc01f000200c2030c0010eb600c47c44049801201f40248f6b00b307742e5806b233201ea024c0070b0e1a7c00481dd00fa000402285050db200fc947882f107a12e41d88bf503023dac3b281d2808b187c27f401f80ce2eec003801304fe003c0048001065228d483690b511d255e442986770d39004e1948009001e00040338bbb236e1c341fc8b80801f01f45824009800e187c003856914ba003c0248081001201ca007c00f000e2974009862300ee04e4099812d000e00040088045003e17040bc811c803f10041ba8097062e10c42148b9b03fa504a009ca5d001e012400385870802001c10981bd039e05e402280590802001c860801309b2007a009c007002630d2024c04914b9003e0038a5d0c46001c9ac800e809f018459a400f801e2974033840f004e2eea007c00714ba188c0078083009d003e52e80070c4601f4000800f0266084c0628081a6b2001a007ca5d01062974033800726e6010c311807d0426073c007814b031e15dc09e407d800e161403390f9008501d62bb8006805b00b453c8739154101ce0338bba8077049c01d40718c1200da037c56f000d01b630f800680cf360400340638b0a001a030cb01156211944564033885600ca02fc569178d00de5fd856f006d016633b841a80af11641734003904e000a02ac7a7100d00f601e800680870d9c000836c806b198401a40138c4a36049b9871d0e46161c34f8823105e020c41e82130a4e052c00980010eb60d9c87c85870022020c89f804f085635943f181da803f161c31280830426149c2829487258e010c2b284b91092178c10183db1ce9006e00f8435003610d43c28791211500ee651807a804b00ec012879d0109014e0f28bc7008f011c7e08ff10f3a401a023c04700a31e443c98fba808f3f6c7df8fef00831e5c98d403b9f7e0c6c7f740338806279c1d840259f761e147e140219e8e146c7a240138b0e004a00ec01d14b9005e07b8016803b066c03d40138c42004c041803b0285006e843877f2111005e2bb8140802b2df40b180408027020c2c38144802318d494140018002001a002cf6f1cda077c7a540018c3e0d745dd8001000e04e4979802106521a7c4298a5d0cee0c7c55a83fd090e23ac44b8256800300841a985730002001c97986770d3e0c7c52e8853033601ec41e8c350a0a52ac61d8016800315cc0108459000a4bcc33b8bfb0ad21a7c30986350c7629740098375080654ac03d8ded0022466400a83ad258e000428384d710460f8a00ac82f0c79004e0028bfb0c7615cc34f80af06a60d749008013027a03d40788479002a368200bc3cf1d7100560128000802700145fd863b0c7215cc34f8459015e0d841a9835d01760b1c1688129026e25d48cb84cb0d424cd44e3850708f220f48b99266800b11642b9802106c20d4c1ae8013017e0b4409480052a56480442f84a700363ed2002c01524023ae46bf882b195e172c0028f611caa09f47af401586ea100c78f83ad00661fec6f640138ae604f407a804b01e2004c201885f094e04ba009c013009600748838015073e129c1e740159cc23f347b2800503ce537461981571e91004e00a807b002500560258403094e217c7a88e73200a3ed40f6801704ce0052010c0830092001c010835d000e4bcc023404f97f618d42c3851f0d3d) (q (ReplayFast.packedGroup 5 0x2f1c001800f0da23eea007c07500920134036807300322f1c00a8001002e00240328853005a18ec31c8067003e297415c800b00623a5c0078021233204141e1802b1ec20a147b6400f83de003c2fa8bd680433d140208f46802b007c03a819b002a0082018d2cd0061000e00c801b0052001c03a8049009a01b403980010066005c3bb802d0c7618e400f8a5d0572000c8038fc11e960a140cd8105259a3ec201fc0750002011a014c01b00ea00b40229187024e139c014403380ea01b400d806510a601240398067003e006452e80010016001c004951302820264019403d80024532019c0431775006e03a806d00320124026800d0972006c26d805300f603dc8cb401b80ea003400c8049009a12e436c806d0002050c72e854700362f9a014c075000200ca005c029001601a407a84e505e900a6036806100ea018c0278637003e43e401f8001000e0bc40348d1101ea01f403882b90a96458426d9239007a018c028805500ae007c52e80750002000c014931b1f71015e03a80011f75015600f8a5d00ea01541778f0900ae0104786405780ea000400140559f623eac0208fa880a3000477f8f3f05de3d0201dc0750002050c01d8144809f01d4036804e808b000403a814312be01aa01cc07500023eec7dc851d1d8d00be7f78fdb0a3a3b4a014c05100521e5c7f7400580da0012007cbaf179e003c5554015802a2962013c06f10a6019200fc06d005e007c040840f0812009c5dd802f80de017a00fc0010129003e5238d90800f007c00387250062001c3ac802f001e2974036807500723ff441e8fd103d207c40f78f6f1cda3d2c0a584e700fe01740459040805f01b4022400f80ea000404a883d0109001e39280750002001c017915d001d010e1e68ab5160a112c1fe88bf0cba2f0a017c05500da1c9403a800109ce020c03f802f00b6014a017c6ff05ca024436d808f0ef1001e03680750086023400384f30b7a20bc01c400780da01d437f8055011a00bc00384b10e4600040448823105e20f4043809500b21fd40c086bd0e620aac02b933500ea03c403b4059810e010c02c8197043e0dfc35e8049275502260368088805f010c03684d90b7a20bc017408d80da01d4008405780ea000404682e500ae151ca558006801f01b403a8001000e397405d800e81273b247e78fcb1d7e3f22048c2e525322fc2047c2ab00ad00660368018805700ac5cb81a515f50236000813e80d30004034408b8b22138a044c0750071011603a804480bb498c359805c808b208c01c4007808a001a038c071000d021e20f8006810b18ac003407d864a001a00bc017000d01ee8c4800680ef) (ReplayFast.packedGroup 3 0x1b4003850700f201fc0048545005a18ec31c80730022013400082b90016007c09382df059a01148d1800f0336005418e93fb004649da00ac42f08e655ea007c0190006001c2a2875b05ba00b431d863900020ae4966803c800f0064024807500061d6c05792ef005a18ec31c806d00e6019402680010572007c417883d000e38b48c3872f09ce051400e82dd05be02ec74389c6800700b431d863900ea0124036807300220194033801f0032297402680010572002c00d8003028605141828c3501d603dc0258823105e20f401d801d28b20f8c6a98d5b01aa11e47174003803601d400c80010052001c0198777007e))) (q (ReplayFast.packedGroup 2 0x14a2000c00f0016019c03a806d0002002400b80070a0e01fc15c801900061d6c0578d53005a18ec008825f08f2100c0a09513021200945e38093005e0a6c01c401180ea01b4003800109fa00240a08c130079003e036800700ea13f42838001001205046098003298a00f2004c019009201d4001875b015e) (q (ReplayFast.packedGroup 1 0x6000802d006a2f2a000c02d006e2eec000834f000a000c2328b04800b43e451b80038002413c55a400193f6001403a8049009a00b40018001001a) (ReplayFast.packedGroup 0 0x4e004c000806317cd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39317 : (runProg 6 (evenMask 217) (s39317,get4 s39317 0) p39317).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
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
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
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
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h20 h62 h63 h80 h84 h100 h103 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4729 u62 62) u63 63) u126 126) u127 127)
  have u81 := (R (R (R (R Z4730 u62 62) u63 63) u126 126) u127 127)
  have u33 := (R (R (R (R Z4731 u62 62) u63 63) u126 126) u127 127)
  have u97 := (R (R (R (R Z4732 u62 62) u63 63) u126 126) u127 127)
  have good : Claims4 f s39317 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2999,(R (R Z7471 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z595,(R (R Z4920 u63 63) u127 127),Z595,Z595⟩,⟨Z1442,Z5980,Z1442,Z1442⟩,⟨(R (R Z2268 u36 36) u60 60),Z6580,(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩⟩,⟨⟨(R u100 Z182 100),Z3353,Z7666,(R u100 Z182 100)⟩,⟨(R u20 Z994 20),Z5111,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1628,Z6130,Z1628,Z1628⟩,⟨Z2435,Z6801,Z2435,Z2435⟩⟩,⟨⟨(R u103 Z344 103),Z3641,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1177,(R (R Z5308 u62 62) u126 126),Z1177,Z1177⟩,⟨(R u100 Z1867 100),(R (R Z6295 u16 16) u80 80),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u113 Z2603 113),Z7054,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z495,Z3881,Z495,Z495⟩,⟨(R Z1304 u81 81),(R (R (R (R Z5652 u62 62) u63 63) u126 126) u127 127),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2071,Z6440,Z2071,Z2071⟩,⟨Z2844,Z7327,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u124 Z3082 124),Z7491,(R u1 Z37 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4975,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1477 29),Z6014,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u100 Z2286 100),Z6632,(R u100 Z2286 100),(R u100 Z2286 100)⟩⟩,⟨⟨Z262,Z3422,Z7833,Z262⟩,⟨(R u20 Z1012 20),(R (R Z5163 u62 62) u126 126),(R u20 Z1012 20),(R u20 Z1012 20)⟩,⟨(R (R Z1734 u33 33) u36 36),Z6182,(R (R Z1734 u33 33) u36 36),(R (R Z1734 u33 33) u36 36)⟩,⟨(R Z2487 u80 80),Z6833,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R Z377 u16 16),Z3716,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1197,(R (R Z5463 u63 63) u127 127),Z1197,Z1197⟩,⟨Z1943,(R (R Z6319 u16 16) u80 80),Z1943,Z1943⟩,⟨(R u100 Z2666 100),Z7088,(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨Z511,Z4761,Z511,Z511⟩,⟨Z1348,(R (R (R (R Z5707 u62 62) u63 63) u126 126) u127 127),Z1348,Z1348⟩,⟨Z2150,Z6472,Z2150,Z2150⟩,⟨Z2864,(R (R Z7409 u16 16) u80 80),Z2864,Z2864⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u124 Z3098 124),Z7526,(R u65 Z69 65)⟩,⟨Z767,(R (R Z5027 u62 62) u126 126),Z767,Z767⟩,⟨(R u93 Z1498 93),Z6054,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2320 109),Z6680,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z288,Z3489,Z288,Z288⟩,⟨Z1119,Z5218,Z1119,Z1119⟩,⟨(R (R (R Z1788 u33 33) u36 36) u39 39),Z6218,(R (R (R Z1788 u33 33) u36 36) u39 39),(R (R (R Z1788 u33 33) u36 36) u39 39)⟩,⟨(R u49 Z2523 49),(R (R Z6917 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z403 u80 80),Z3764,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u20 Z1214 20),Z5526,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u103 Z2015 103),Z6350,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2758 u62 62),(R (R Z7190 u16 16) u80 80),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z548,Z4809,Z548,Z548⟩,⟨Z1381,(R (R Z5801 u63 63) u127 127),Z1381,Z1381⟩,⟨Z2185,Z6506,Z2185,Z2185⟩,⟨Z2882,(R (R Z7429 u16 16) u80 80),Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3317,Z7582,(R u65 Z118 65)⟩,⟨(R (R Z933 u81 81) u84 84),Z5059,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u29 Z1554 29),Z6088,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2357 109),(R (R Z6782 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z322 u39 39),Z3575,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1142,(R (R Z5257 u63 63) u127 127),Z1142,Z1142⟩,⟨(R u100 Z1851 100),Z6258,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2555 113),Z6953,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z466,Z3823,Z466,Z466⟩,⟨Z1243,(R (R Z5579 u62 62) u126 126),Z1243,Z1243⟩,⟨(R (R Z2052 u36 36) u39 39),Z6404,(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,⟨Z2787,(R (R Z7294 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z568,(R (R Z4858 u63 63) u127 127),Z568,Z568⟩,⟨Z1409,(R (R Z5859 u63 63) u127 127),Z1409,Z1409⟩,⟨Z2231,Z6540,Z2231,Z2231⟩,⟨(R u113 Z2939 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3023 u60 60),(R (R Z7475 u16 16) u80 80),(R u1 Z9 1)⟩,⟨Z611,(R (R Z4936 u63 63) u127 127),Z611,Z611⟩,⟨(R u124 Z1449 124),Z5988,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u100 Z2273 100),Z6592,(R u100 Z2273 100),(R u100 Z2273 100)⟩⟩,⟨⟨(R u1 Z195 1),Z3375,Z7674,(R u1 Z195 1)⟩,⟨(R u20 Z998 20),(R (R Z5125 u62 62) u126 126),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1632 u16 16),Z6144,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2456,Z6807,Z2456,Z2456⟩⟩,⟨⟨Z353,Z3647,Z353,Z353⟩,⟨Z1181,Z5422,Z1181,Z1181⟩,⟨Z1871,(R (R Z6300 u16 16) u80 80),Z1871,Z1871⟩,⟨(R u113 Z2613 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z499,Z4738,Z499,Z499⟩,⟨Z1323,Z5676,Z1323,Z1323⟩,⟨(R u100 Z2075 100),Z6448,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2848,Z7378,Z2848,Z2848⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u124 Z3086 124),Z7498,(R u1 Z41 1)⟩,⟨(R Z695 u16 16),(R (R Z4989 u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1486 93),Z6022,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2299 45),Z6642,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z269,Z3434,Z269,Z269⟩,⟨(R u93 Z1076 93),(R (R Z5177 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z1749 100),Z6190,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2495 49),Z6841,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z382,Z3726,Z382,Z382⟩,⟨Z1201,(R (R Z5479 u62 62) u126 126),Z1201,Z1201⟩,⟨Z1967,(R (R Z6326 u16 16) u80 80),Z1967,Z1967⟩,⟨(R u49 Z2682 49),Z7094,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z522,Z4770,Z522,Z522⟩,⟨Z1353,Z5732,Z1353,Z1353⟩,⟨Z2157,Z6482,Z2157,Z2157⟩,⟨Z2868,(R (R Z7413 u16 16) u80 80),Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u124 Z3102 124),Z7551,(R u1 Z89 1)⟩,⟨(R Z774 u80 80),Z5038,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1502 29),Z6062,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2324 109),Z6700,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z292,Z3508,Z292,Z292⟩,⟨Z1127,Z5224,Z1127,Z1127⟩,⟨(R u103 (R u100 Z1797 100) 103),Z6226,(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,⟨(R u49 Z2527 49),(R (R Z6935 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3794,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u20 Z1218 20),Z5538,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u103 Z2024 103),Z6362,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2764,(R (R Z7195 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z555,Z4817,Z555,Z555⟩,⟨Z1391,(R (R Z5813 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2189,Z6516,Z2189,Z2189⟩,⟨Z2886,(R (R Z7434 u16 16) u80 80),Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3321,Z7605,(R u65 Z128 65)⟩,⟨(R Z962 u17 17),Z5064,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u29 Z1565 29),Z6098,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2364 109),(R (R Z6786 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z329,Z3614,Z329,Z329⟩,⟨Z1146,(R (R Z5267 u63 63) u127 127),Z1146,Z1146⟩,⟨(R u100 Z1855 100),Z6268,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2574,Z6964,Z2574,Z2574⟩⟩,⟨⟨Z476,Z3845,Z476,Z476⟩,⟨(R Z1250 u84 84),(R (R Z5596 u62 62) u126 126),(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R u103 Z2058 103),Z6412,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R (R Z2813 u39 39) u63 63),(R (R Z7299 u16 16) u80 80),(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨Z575,(R (R Z4874 u62 62) u126 126),Z575,Z575⟩,⟨Z1413,Z5954,Z1413,Z1413⟩,⟨Z2238,Z6548,Z2238,Z2238⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z7459 u16 16) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z3029 124),(R (R Z7482 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z615,Z4960,Z615,Z615⟩,⟨(R u124 Z1458 124),Z5996,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 Z2278 124),Z6608,(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3393,Z7712,(R u65 Z227 65)⟩,⟨(R u20 Z1002 20),Z5139,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1653 u80 80),Z6154,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2460 u16 16),Z6813,(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨Z359,Z3672,Z359,Z359⟩,⟨Z1186,Z5436,Z1186,Z1186⟩,⟨(R u109 Z1906 109),(R (R Z6306 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2617 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z503,Z4744,Z503,Z503⟩,⟨Z1330,(R (R Z5691 u62 62) u126 126),Z1330,Z1330⟩,⟨(R u109 Z2110 109),Z6456,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2852,(R (R Z7401 u16 16) u80 80),Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u124 Z3090 124),Z7505,(R u1 Z45 1)⟩,⟨(R Z719 u80 80),(R (R Z5000 u62 62) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1490 93),Z6032,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2312 45),Z6656,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z277,Z3455,Z277,Z277⟩,⟨(R Z1091 u81 81),(R (R Z5188 u62 62) u126 126),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u100 Z1753 100),Z6198,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2506 113),Z6864,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z389,Z3735,Z389,Z389⟩,⟨Z1205,(R (R Z5497 u62 62) u126 126),Z1205,Z1205⟩,⟨Z1972,(R (R Z6334 u16 16) u80 80),Z1972,Z1972⟩,⟨(R u113 Z2719 113),Z7118,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z539,Z4777,Z539,Z539⟩,⟨Z1357,(R (R Z5741 u62 62) u126 126),Z1357,Z1357⟩,⟨Z2170,Z6490,Z2170,Z2170⟩,⟨Z2873,(R (R Z7418 u16 16) u80 80),Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u109 (R u93 Z3151 93) 109),Z7560,(R u1 Z99 1)⟩,⟨(R Z908 u17 17),Z5043,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u29 Z1508 29),Z6072,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2329,(R (R Z6733 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z296,Z3531,Z296,Z296⟩,⟨Z1133,Z5235,Z1133,Z1133⟩,⟨(R u103 Z1808 103),Z6242,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2531 49),(R (R Z6939 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3810,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1229,Z5555,Z1229,Z1229⟩,⟨(R u103 Z2028 103),Z6378,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2776,(R (R Z7201 u16 16) u80 80),Z2776,Z2776⟩⟩,⟨⟨Z559,(R (R Z4837 u63 63) u127 127),Z559,Z559⟩,⟨Z1400,(R (R Z5841 u62 62) u126 126),Z1400,Z1400⟩,⟨Z2199,Z6524,Z2199,Z2199⟩,⟨Z2890,(R (R Z7439 u16 16) u80 80),Z2890,Z2890⟩⟩⟩,⟨⟨⟨Z141,Z3327,Z7622,Z141⟩,⟨(R (R Z984 u81 81) u84 84),Z5089,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R u93 Z1582 93),Z6108,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2386 45),(R (R Z6791 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u103 Z333 103),Z3618,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1155,(R (R Z5284 u63 63) u127 127),Z1155,Z1155⟩,⟨(R u100 Z1859 100),Z6280,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u49 Z2578 49),Z6985,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z482,Z3852,Z482,Z482⟩,⟨Z1254,(R (R Z5623 u62 62) u126 126),Z1254,Z1254⟩,⟨(R u103 (R u100 Z2062 100) 103),Z6420,(R u103 (R u100 Z2062 100) 103),(R u103 (R u100 Z2062 100) 103)⟩,⟨Z2820,(R (R Z7304 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z585,(R (R Z4888 u63 63) u127 127),Z585,Z585⟩,⟨(R u20 Z1418 20),Z5962,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2242,Z6558,Z2242,Z2242⟩,⟨(R u124 Z2975 124),(R (R Z7463 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3051 u127 127),(R (R Z7487 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4968,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1470 29),Z6004,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u124 (R u100 Z2282 100) 124),Z6622,(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩⟩,⟨⟨Z247,Z3399,Z7798,Z247⟩,⟨(R u20 Z1006 20),(R (R Z5147 u63 63) u127 127),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1657 u80 80),Z6170,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2483 u80 80),Z6822,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z366,Z3691,Z366,Z366⟩,⟨Z1193,Z5448,Z1193,Z1193⟩,⟨Z1925,(R (R Z6314 u16 16) u80 80),Z1925,Z1925⟩,⟨(R u124 Z2659 124),Z7082,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z507,Z4751,Z507,Z507⟩,⟨Z1342,(R (R Z5697 u63 63) u127 127),Z1342,Z1342⟩,⟨(R u109 Z2122 109),Z6464,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2857,(R (R Z7405 u16 16) u80 80),Z2857,Z2857⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u124 Z3094 124),Z7516,(R u65 Z65 65)⟩,⟨Z724,Z5007,Z724,Z724⟩,⟨(R u93 Z1494 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2316 109),Z6666,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z284,Z3462,Z284,Z284⟩,⟨Z1111,Z5209,Z1111,Z1111⟩,⟨(R Z1763 u97 97),Z6208,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2512 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z398,Z3760,Z398,Z398⟩,⟨Z1210,(R (R (R (R Z5508 u62 62) u63 63) u126 126) u127 127),Z1210,Z1210⟩,⟨Z1976,(R (R Z6342 u16 16) u80 80),Z1976,Z1976⟩,⟨Z2750,(R (R Z7173 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z544,Z4800,Z544,Z544⟩,⟨Z1368,(R (R Z5749 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2180,Z6498,Z2180,Z2180⟩,⟨Z2878,(R (R Z7424 u16 16) u80 80),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u124 Z3307 124),Z7572,(R u1 Z104 1)⟩,⟨Z929,(R (R Z5052 u62 62) u126 126),Z929,Z929⟩,⟨(R u93 Z1531 93),Z6080,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2334 45),Z6774,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z300,Z3564,Z300,Z300⟩,⟨Z1138,(R (R Z5246 u63 63) u127 127),Z1138,Z1138⟩,⟨(R u100 Z1847 100),Z6250,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2551 113),(R (R Z6945 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z459,Z3817,Z459,Z459⟩,⟨Z1236,(R (R Z5570 u62 62) u126 126),Z1236,Z1236⟩,⟨Z2045,Z6390,Z2045,Z2045⟩,⟨Z2783,Z7210,Z2783,Z2783⟩⟩,⟨⟨Z563,(R (R Z4848 u63 63) u127 127),Z563,Z563⟩,⟨Z1404,(R (R (R (R Z5852 u62 62) u63 63) u126 126) u127 127),Z1404,Z1404⟩,⟨Z2212,Z6532,Z2212,Z2212⟩,⟨(R u49 Z2895 49),(R (R Z7446 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3337,Z7659,(R u100 Z174 100)⟩,⟨(R u20 Z990 20),(R (R Z5100 u62 62) u126 126),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1604 u127 127),Z6122,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 Z2412 109),Z6795,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z340,Z3633,Z340,Z340⟩,⟨Z1171,Z5298,Z1171,Z1171⟩,⟨(R u100 Z1863 100),Z6288,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u49 Z2589 49),Z7009,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z488,Z3861,Z488,Z488⟩,⟨(R u93 Z1287 93),(R (R Z5641 u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2066 103),Z6428,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R Z2835 u127 127),Z7313,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4900 u63 63) u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1425,(R (R Z5970 u16 16) u80 80),Z1425,Z1425⟩,⟨Z2255,Z6568,Z2255,Z2255⟩,⟨(R u124 Z2987 124),(R (R Z7467 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3020 u60 60) u63 63),(R (R Z7472 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z599,Z4931,Z599,Z599⟩,⟨(R u124 Z1443 124),Z5982,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u100 Z2270 100),Z6584,(R u100 Z2270 100),(R u100 Z2270 100)⟩⟩,⟨⟨(R u100 Z185 100),Z3355,Z7667,(R u100 Z185 100)⟩,⟨(R u20 Z995 20),(R (R Z5113 u62 62) u126 126),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1629 u16 16),Z6132,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2440,Z6803,Z2440,Z2440⟩⟩,⟨⟨(R u103 Z345 103),Z3642,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1178,(R (R Z5309 u63 63) u127 127),Z1178,Z1178⟩,⟨(R u100 Z1868 100),(R (R Z6296 u16 16) u80 80),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2604 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z496,Z3890,Z496,Z496⟩,⟨Z1307,Z5658,Z1307,Z1307⟩,⟨Z2072,Z6442,Z2072,Z2072⟩,⟨Z2845,Z7336,Z2845,Z2845⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 Z3083 124),Z7494,(R u1 Z38 1)⟩,⟨Z671,(R (R Z4977 u62 62) u126 126),Z671,Z671⟩,⟨(R u29 Z1483 29),Z6016,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u124 Z2287 124),Z6636,(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨Z263,Z3427,Z263,Z263⟩,⟨(R u20 Z1015 20),(R (R Z5164 u63 63) u127 127),(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R (R Z1735 u33 33) u36 36),Z6184,(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩,⟨(R u49 Z2490 49),Z6834,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3718,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1198,Z5474,Z1198,Z1198⟩,⟨Z1948,(R (R Z6320 u16 16) u80 80),Z1948,Z1948⟩,⟨(R u124 (R u100 Z2668 100) 124),Z7089,(R u124 (R u100 Z2668 100) 124),(R u124 (R u100 Z2668 100) 124)⟩⟩,⟨⟨Z512,(R (R Z4766 u62 62) u126 126),Z512,Z512⟩,⟨Z1349,Z5718,Z1349,Z1349⟩,⟨Z2151,Z6476,Z2151,Z2151⟩,⟨Z2865,(R (R Z7410 u16 16) u80 80),Z2865,Z2865⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u124 Z3099 124),Z7527,(R u65 Z70 65)⟩,⟨(R Z771 u80 80),(R (R Z5028 u63 63) u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1499 93),Z6056,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2321 109),Z6688,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z289,Z3495,Z289,Z289⟩,⟨Z1121,(R (R Z5220 u62 62) u126 126),Z1121,Z1121⟩,⟨(R (R Z1789 u33 33) u36 36),Z6220,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u49 Z2524 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z404 u80 80),Z3765,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1215,(R (R Z5530 u62 62) u126 126),Z1215,Z1215⟩,⟨(R u103 Z2016 103),Z6351,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2759 u62 62),(R (R Z7191 u16 16) u80 80),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z550,(R (R Z4811 u62 62) u126 126),Z550,Z550⟩,⟨Z1382,(R (R Z5805 u62 62) u126 126),Z1382,Z1382⟩,⟨Z2186,Z6508,Z2186,Z2186⟩,⟨Z2883,(R (R Z7430 u16 16) u80 80),Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3318,Z7583,(R u65 Z125 65)⟩,⟨(R Z934 u81 81),Z5060,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u29 Z1555 29),Z6090,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2359 109),(R (R Z6783 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z323 u39 39),Z3589,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1143,Z5259,Z1143,Z1143⟩,⟨(R u100 Z1852 100),Z6262,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2556 113),Z6958,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z471,Z3829,Z471,Z471⟩,⟨Z1247,(R (R Z5582 u62 62) u126 126),Z1247,Z1247⟩,⟨(R (R Z2053 u36 36) u39 39),Z6406,(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,⟨Z2791,(R (R Z7295 u16 16) u80 80),Z2791,Z2791⟩⟩,⟨⟨Z569,Z4869,Z569,Z569⟩,⟨Z1410,(R (R (R (R Z5862 u62 62) u63 63) u126 126) u127 127),Z1410,Z1410⟩,⟨Z2235,Z6542,Z2235,Z2235⟩,⟨Z2942,(R (R Z7452 u16 16) u80 80),Z2942,Z2942⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3024 u60 60) u63 63),(R (R Z7477 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R Z612 u80 80),Z4955,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1451,Z5990,Z1451,Z1451⟩,⟨(R u124 Z2274 124),Z6602,(R u124 Z2274 124),(R u124 Z2274 124)⟩⟩,⟨⟨(R u1 Z207 1),Z3382,Z7678,(R u1 Z207 1)⟩,⟨(R u20 Z999 20),(R (R Z5126 u63 63) u127 127),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1637,Z6146,Z1637,Z1637⟩,⟨(R Z2457 u16 16),Z6808,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z354,Z3649,Z354,Z354⟩,⟨Z1182,Z5427,Z1182,Z1182⟩,⟨(R (R Z1894 u33 33) u39 39),(R (R Z6302 u16 16) u80 80),(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨(R u113 Z2614 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z500,Z4739,Z500,Z500⟩,⟨Z1327,(R (R Z5678 u62 62) u126 126),Z1327,Z1327⟩,⟨Z2076,Z6450,Z2076,Z2076⟩,⟨Z2849,(R (R Z7398 u16 16) u80 80),Z2849,Z2849⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u124 Z3087 124),Z7500,(R u1 Z42 1)⟩,⟨Z696,Z4995,Z696,Z696⟩,⟨(R u93 Z1487 93),Z6024,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2303 45),Z6644,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z270,Z3451,Z270,Z270⟩,⟨(R u93 Z1077 93),Z5179,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 Z1750 100),Z6192,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2496 49),Z6849,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z383,Z3729,Z383,Z383⟩,⟨(R u20 Z1202 20),(R (R Z5480 u63 63) u127 127),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1968,(R (R Z6328 u16 16) u80 80),Z1968,Z1968⟩,⟨(R u113 Z2708 113),Z7097,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z524,Z4771,Z524,Z524⟩,⟨Z1354,(R (R Z5736 u62 62) u126 126),Z1354,Z1354⟩,⟨Z2158,Z6484,Z2158,Z2158⟩,⟨Z2869,(R (R Z7415 u16 16) u80 80),Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u124 Z3103 124),Z7553,(R u1 Z90 1)⟩,⟨Z776,(R (R Z5040 u62 62) u126 126),Z776,Z776⟩,⟨(R u29 Z1503 29),Z6066,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2325 109),Z6708,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z293,Z3514,Z293,Z293⟩,⟨Z1128,Z5228,Z1128,Z1128⟩,⟨(R u103 (R u100 Z1798 100) 103),Z6232,(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,⟨(R u49 Z2528 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3795,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u20 Z1219 20),(R (R Z5541 u63 63) u127 127),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u103 Z2025 103),Z6366,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2770,(R (R Z7197 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z556,Z4822,Z556,Z556⟩,⟨Z1394,(R (R (R (R Z5816 u62 62) u63 63) u126 126) u127 127),Z1394,Z1394⟩,⟨Z2193,Z6518,Z2193,Z2193⟩,⟨Z2887,(R (R Z7436 u16 16) u80 80),Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3323,Z7611,(R u65 Z129 65)⟩,⟨Z979,Z5069,Z979,Z979⟩,⟨(R u29 Z1567 29),Z6100,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2381 u126 126),(R (R Z6787 u16 16) u80 80),(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R u103 Z330 103),Z3615,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1147,Z5279,Z1147,Z1147⟩,⟨(R u100 Z1856 100),Z6270,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2575,Z6968,Z2575,Z2575⟩⟩,⟨⟨Z477,Z3847,Z477,Z477⟩,⟨Z1251,(R (R Z5597 u63 63) u127 127),Z1251,Z1251⟩,⟨(R u103 Z2059 103),Z6414,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u103 Z2816 103),(R (R Z7300 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z579,(R (R Z4875 u63 63) u127 127),Z579,Z579⟩,⟨Z1414,Z5956,Z1414,Z1414⟩,⟨Z2239,Z6552,Z2239,Z2239⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R Z7460 u16 16) u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z3033 124),(R (R Z7484 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z616 u80 80),Z4962,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1460 u84 84),Z5998,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u100 Z2279 100),Z6612,(R u100 Z2279 100),(R u100 Z2279 100)⟩⟩,⟨⟨(R u65 Z232 65),Z3394,Z7722,(R u65 Z232 65)⟩,⟨(R u20 Z1003 20),Z5141,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1654,Z6156,Z1654,Z1654⟩,⟨(R Z2461 u16 16),Z6815,(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨Z360,Z3677,Z360,Z360⟩,⟨Z1187,Z5439,Z1187,Z1187⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6308 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2626,(R (R Z7077 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z504,Z4745,Z504,Z504⟩,⟨Z1335,(R (R Z5692 u63 63) u127 127),Z1335,Z1335⟩,⟨(R u109 Z2115 109),Z6458,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2853,(R (R Z7402 u16 16) u80 80),Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u124 Z3091 124),Z7506,(R u65 Z62 65)⟩,⟨(R Z720 u80 80),(R (R Z5001 u63 63) u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1491 93),Z6034,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2313 109),Z6658,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z281,Z3456,Z281,Z281⟩,⟨Z1095,(R (R Z5189 u63 63) u127 127),Z1095,Z1095⟩,⟨(R u100 Z1754 100),Z6200,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2507 113),Z6866,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z391,Z3756,Z391,Z391⟩,⟨(R u20 Z1206 20),(R (R Z5498 u63 63) u127 127),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1973,(R (R Z6336 u16 16) u80 80),Z1973,Z1973⟩,⟨(R u113 Z2720 113),Z7121,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z541,(R (R Z4782 u62 62) u126 126),Z541,Z541⟩,⟨Z1358,(R (R Z5742 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2171,Z6492,Z2171,Z2171⟩,⟨Z2874,(R (R Z7421 u16 16) u80 80),Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3264,Z7567,(R u1 Z100 1)⟩,⟨Z926,(R (R Z5045 u62 62) u126 126),Z926,Z926⟩,⟨(R u93 Z1527 93),Z6074,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2330 45),(R (R Z6749 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z297,Z3533,Z297,Z297⟩,⟨Z1134,Z5238,Z1134,Z1134⟩,⟨(R u103 Z1809 103),Z6244,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2532 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3811,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1230,(R (R Z5557 u62 62) u126 126),Z1230,Z1230⟩,⟨(R u103 Z2029 103),Z6382,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2779,Z7204,Z2779,Z2779⟩⟩,⟨⟨Z560,Z4838,Z560,Z560⟩,⟨Z1401,(R (R Z5842 u63 63) u127 127),Z1401,Z1401⟩,⟨Z2209,Z6526,Z2209,Z2209⟩,⟨Z2891,(R (R Z7442 u16 16) u80 80),Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3328,Z7636,(R u20 Z158 20)⟩,⟨(R (R Z985 u81 81) u84 84),Z5093,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R u93 Z1590 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2395 45),(R (R Z6792 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z334,Z3619,Z334,Z334⟩,⟨Z1158,Z5292,Z1158,Z1158⟩,⟨(R u100 Z1860 100),Z6282,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2579 49),Z6989,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z483,Z3854,Z483,Z483⟩,⟨(R u29 Z1255 29),(R (R Z5624 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 (R u100 Z2063 100) 103),Z6422,(R u103 (R u100 Z2063 100) 103),(R u103 (R u100 Z2063 100) 103)⟩,⟨(R u103 Z2823 103),(R (R Z7305 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4892 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1419,Z5964,Z1419,Z1419⟩,⟨Z2243,Z6560,Z2243,Z2243⟩,⟨(R u124 Z2976 124),(R (R Z7464 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u124 Z3079 124),(R (R Z7488 u16 16) u80 80),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4970,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1472 29),Z6006,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u100 Z2283 100),Z6624,(R u100 Z2283 100),(R u100 Z2283 100)⟩⟩,⟨⟨Z249,Z3412,Z7803,Z249⟩,⟨(R u20 Z1007 20),Z5158,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1658 u80 80),Z6172,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2484 u80 80),Z6823,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z369,Z3708,Z369,Z369⟩,⟨Z1194,(R (R Z5452 u62 62) u126 126),Z1194,Z1194⟩,⟨Z1936,(R (R Z6316 u16 16) u80 80),Z1936,Z1936⟩,⟨(R u100 Z2660 100),Z7084,(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z508,Z4753,Z508,Z508⟩,⟨Z1344,(R (R Z5700 u62 62) u126 126),Z1344,Z1344⟩,⟨(R u109 Z2128 109),Z6466,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2858,(R (R Z7406 u16 16) u80 80),Z2858,Z2858⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u124 Z3095 124),Z7517,(R u65 Z66 65)⟩,⟨(R Z746 u16 16),Z5008,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1495 93),Z6046,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2317 109),Z6668,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z285,Z3463,Z285,Z285⟩,⟨Z1116,Z5210,Z1116,Z1116⟩,⟨Z1765,Z6210,Z1765,Z1765⟩,⟨(R u113 Z2515 113),Z6887,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3761,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1211,(R (R Z5519 u62 62) u126 126),Z1211,Z1211⟩,⟨(R u103 Z2009 103),(R (R Z6344 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2755 u62 62),Z7183,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z545,Z4802,Z545,Z545⟩,⟨Z1369,(R (R (R (R Z5752 u62 62) u63 63) u126 126) u127 127),Z1369,Z1369⟩,⟨Z2182,Z6500,Z2182,Z2182⟩,⟨Z2879,(R (R Z7426 u16 16) u80 80),Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u124 Z3308 124),Z7577,(R u65 Z115 65)⟩,⟨(R (R Z930 u81 81) u84 84),(R (R Z5053 u63 63) u127 127),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u93 Z1532 93),Z6082,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2336 45),(R (R Z6779 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z308,Z3566,Z308,Z308⟩,⟨Z1139,Z5253,Z1139,Z1139⟩,⟨(R u100 Z1848 100),Z6252,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2552 113),Z6948,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z460,Z3818,Z460,Z460⟩,⟨Z1237,(R (R Z5571 u63 63) u127 127),Z1237,Z1237⟩,⟨Z2046,Z6394,Z2046,Z2046⟩,⟨(R Z2784 u126 126),Z7212,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z564,Z4852,Z564,Z564⟩,⟨Z1406,Z5853,Z1406,Z1406⟩,⟨Z2214,Z6534,Z2214,Z2214⟩,⟨(R u113 Z2921 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3339,Z7661,(R u100 Z176 100)⟩,⟨(R u20 Z991 20),(R (R Z5101 u63 63) u127 127),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1606,Z6124,Z1606,Z1606⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6796,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u103 Z341 103),Z3635,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1172,Z5299,Z1172,Z1172⟩,⟨(R u100 Z1864 100),Z6292,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u49 Z2590 49),Z7017,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z489,Z3866,Z489,Z489⟩,⟨(R u93 Z1292 93),(R (R Z5642 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u100 Z2067 100),Z6432,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2840,Z7315,Z2840,Z2840⟩⟩,⟨⟨(R Z591 u16 16),(R (R (R (R Z4903 u62 62) u63 63) u126 126) u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u20 Z1427 20),(R (R Z5972 u16 16) u80 80),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R (R Z2263 u36 36) u60 60),Z6572,(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨(R u124 Z2988 124),(R (R Z7468 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3021 u60 60) u63 63),(R (R Z7473 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z600,Z4932,Z600,Z600⟩,⟨Z1445,Z5984,Z1445,Z1445⟩,⟨(R u124 Z2271 124),Z6586,(R u124 Z2271 124),(R u124 Z2271 124)⟩⟩,⟨⟨(R Z188 u84 84),Z3359,Z7672,(R Z188 u84 84)⟩,⟨(R u20 Z996 20),(R (R Z5114 u63 63) u127 127),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1630 u16 16),Z6136,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2441,Z6805,Z2441,Z2441⟩⟩,⟨⟨(R u103 Z346 103),Z3644,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1179,(R (R (R (R Z5312 u62 62) u63 63) u126 126) u127 127),Z1179,Z1179⟩,⟨(R u100 Z1869 100),(R (R Z6298 u16 16) u80 80),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u113 Z2605 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z497,Z4733,Z497,Z497⟩,⟨Z1321,(R (R Z5661 u62 62) u126 126),Z1321,Z1321⟩,⟨(R u100 Z2073 100),Z6444,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2846,Z7342,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u124 Z3084 124),Z7495,(R u1 Z39 1)⟩,⟨(R Z693 u16 16),(R (R Z4978 u63 63) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1484 93),Z6018,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 (R u100 Z2288 100) 124),Z6638,(R u124 (R u100 Z2288 100) 124),(R u124 (R u100 Z2288 100) 124)⟩⟩,⟨⟨Z264,Z3432,Z264,Z264⟩,⟨(R u29 Z1044 29),Z5174,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1736 u33 33) u36 36),Z6186,(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨(R u49 Z2491 49),Z6836,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3719,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1199,Z5475,Z1199,Z1199⟩,⟨Z1963,(R (R Z6322 u16 16) u80 80),Z1963,Z1963⟩,⟨(R u124 (R u100 Z2671 100) 124),Z7090,(R u124 (R u100 Z2671 100) 124),(R u124 (R u100 Z2671 100) 124)⟩⟩,⟨⟨Z518,(R (R Z4767 u63 63) u127 127),Z518,Z518⟩,⟨Z1350,(R (R Z5723 u62 62) u126 126),Z1350,Z1350⟩,⟨Z2152,Z6478,Z2152,Z2152⟩,⟨Z2866,(R (R Z7411 u16 16) u80 80),Z2866,Z2866⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u124 Z3100 124),Z7533,(R u65 Z71 65)⟩,⟨(R Z772 u80 80),Z5036,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1500,Z6058,Z1500,Z1500⟩,⟨(R u109 Z2322 109),Z6692,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z290,Z3496,Z290,Z290⟩,⟨Z1122,(R (R Z5221 u63 63) u127 127),Z1122,Z1122⟩,⟨(R (R Z1791 u33 33) u39 39),Z6222,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u49 Z2525 49),(R (R Z6933 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z405 u80 80),Z3767,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1216,(R (R Z5531 u63 63) u127 127),Z1216,Z1216⟩,⟨(R u103 Z2021 103),Z6354,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2760 u62 62),(R (R Z7192 u16 16) u80 80),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z551,(R (R Z4812 u63 63) u127 127),Z551,Z551⟩,⟨Z1383,Z5807,Z1383,Z1383⟩,⟨Z2187,Z6510,Z2187,Z2187⟩,⟨Z2884,(R (R Z7432 u16 16) u80 80),Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3319,Z7585,(R u65 Z126 65)⟩,⟨Z936,Z5061,Z936,Z936⟩,⟨(R u29 Z1556 29),Z6092,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2360 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z325 u39 39),Z3591,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1144,Z5264,Z1144,Z1144⟩,⟨(R u100 Z1853 100),Z6264,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2557 113),Z6960,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z472,Z3830,Z472,Z472⟩,⟨(R Z1248 u84 84),(R (R Z5583 u63 63) u127 127),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R (R Z2055 u36 36) u39 39),Z6408,(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,⟨(R Z2809 u63 63),(R (R Z7296 u16 16) u80 80),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z573,Z4870,Z573,Z573⟩,⟨Z1411,(R (R (R (R Z5868 u62 62) u63 63) u126 126) u127 127),Z1411,Z1411⟩,⟨Z2236,Z6544,Z2236,Z2236⟩,⟨Z2946,(R (R Z7454 u16 16) u80 80),Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R Z3025 u63 63),(R (R Z7478 u16 16) u80 80),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z613 u80 80),Z4957,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u124 Z1452 124),Z5992,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 (R u100 Z2276 100) 124),Z6604,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3385,Z7687,(R u65 Z221 65)⟩,⟨(R u20 Z1000 20),(R (R Z5136 u62 62) u126 126),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1641,Z6148,Z1641,Z1641⟩,⟨(R Z2458 u16 16),Z6811,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨Z356,Z3651,Z356,Z356⟩,⟨Z1183,(R (R Z5429 u62 62) u126 126),Z1183,Z1183⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z6303 u16 16) u80 80),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2615 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z501,Z4740,Z501,Z501⟩,⟨Z1328,(R (R Z5679 u63 63) u127 127),Z1328,Z1328⟩,⟨Z2083,Z6452,Z2083,Z2083⟩,⟨Z2850,(R (R Z7399 u16 16) u80 80),Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u124 Z3088 124),Z7501,(R u1 Z43 1)⟩,⟨Z714,Z4996,Z714,Z714⟩,⟨(R u93 Z1488 93),Z6026,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2306 45),Z6648,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z275,Z3452,Z275,Z275⟩,⟨(R u93 Z1082 93),(R (R Z5181 u62 62) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u100 Z1751 100),Z6194,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2499 49),Z6856,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z385,Z3730,Z385,Z385⟩,⟨Z1203,(R (R Z5492 u62 62) u126 126),Z1203,Z1203⟩,⟨Z1969,(R (R Z6330 u16 16) u80 80),Z1969,Z1969⟩,⟨(R u113 Z2713 113),Z7100,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z531,Z4773,Z531,Z531⟩,⟨Z1355,(R (R Z5737 u63 63) u127 127),Z1355,Z1355⟩,⟨Z2159,Z6486,Z2159,Z2159⟩,⟨Z2870,(R (R Z7416 u16 16) u80 80),Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u124 Z3104 124),Z7556,(R u1 Z91 1)⟩,⟨Z883,(R (R Z5041 u63 63) u127 127),Z883,Z883⟩,⟨(R u29 Z1505 29),Z6068,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2326 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z294,Z3527,Z294,Z294⟩,⟨Z1131,(R (R Z5233 u62 62) u126 126),Z1131,Z1131⟩,⟨(R u100 Z1799 100),(R (R Z6234 u16 16) u80 80),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2529 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3797,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1220 20),Z5552,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R u103 Z2026 103),Z6368,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2772,(R (R Z7199 u16 16) u80 80),Z2772,Z2772⟩⟩,⟨⟨Z557,(R (R Z4825 u63 63) u127 127),Z557,Z557⟩,⟨Z1395,Z5838,Z1395,Z1395⟩,⟨Z2197,Z6520,Z2197,Z2197⟩,⟨Z2888,(R (R Z7437 u16 16) u80 80),Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3324,Z7612,(R u65 Z130 65)⟩,⟨Z980,(R (R Z5071 u62 62) u126 126),Z980,Z980⟩,⟨(R u93 Z1580 93),Z6102,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2382,(R (R Z6788 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z331,Z3616,Z331,Z331⟩,⟨Z1148,Z5281,Z1148,Z1148⟩,⟨(R u100 Z1857 100),Z6276,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u49 Z2576 49),Z6970,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z478,Z3848,Z478,Z478⟩,⟨(R Z1252 u84 84),(R (R Z5606 u62 62) u126 126),(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R u103 Z2060 103),Z6416,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2817,(R (R Z7301 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z580,Z4885,Z580,Z580⟩,⟨(R u20 Z1415 20),Z5958,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2240,Z6554,Z2240,Z2240⟩,⟨(R Z2970 u60 60),(R (R Z7461 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z3034 124),(R (R Z7485 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z617 u80 80),(R (R Z4964 u62 62) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1468 29),Z6000,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u124 Z2280 124),Z6616,(R u124 Z2280 124),(R u124 Z2280 124)⟩⟩,⟨⟨(R u65 Z233 65),Z3395,Z7741,(R u65 Z233 65)⟩,⟨(R u20 Z1004 20),Z5142,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1655 u80 80),Z6158,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2478,Z6817,Z2478,Z2478⟩⟩,⟨⟨Z363,Z3689,Z363,Z363⟩,⟨Z1191,(R (R Z5441 u62 62) u126 126),Z1191,Z1191⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6310 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2628,(R (R Z7080 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z505,(R (R Z4749 u62 62) u126 126),Z505,Z505⟩,⟨Z1336,Z5693,Z1336,Z1336⟩,⟨(R u109 Z2116 109),Z6460,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2854,(R (R Z7403 u16 16) u80 80),Z2854,Z2854⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u124 Z3092 124),Z7512,(R u65 Z63 65)⟩,⟨(R Z721 u80 80),Z5005,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1492 93),Z6036,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2314 109),Z6660,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z282,Z3458,Z282,Z282⟩,⟨Z1107,(R (R (R (R Z5192 u62 62) u63 63) u126 126) u127 127),Z1107,Z1107⟩,⟨Z1755,Z6204,Z1755,Z1755⟩,⟨(R u113 Z2508 113),Z6868,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z392,Z3758,Z392,Z392⟩,⟨(R u20 Z1207 20),(R (R Z5504 u62 62) u126 126),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1974,(R (R Z6338 u16 16) u80 80),Z1974,Z1974⟩,⟨Z2731,Z7125,Z2731,Z2731⟩⟩,⟨⟨Z542,(R (R Z4783 u63 63) u127 127),Z542,Z542⟩,⟨Z1359,Z5743,Z1359,Z1359⟩,⟨Z2177,Z6494,Z2177,Z2177⟩,⟨Z2875,(R (R Z7422 u16 16) u80 80),Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3284,Z7570,(R u1 Z101 1)⟩,⟨Z927,(R (R Z5046 u63 63) u127 127),Z927,Z927⟩,⟨(R u93 Z1528 93),Z6076,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2331 45),(R (R Z6764 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z298,Z3536,Z298,Z298⟩,⟨Z1135,Z5243,Z1135,Z1135⟩,⟨(R u100 Z1845 100),Z6246,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2549 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3813,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1231,(R (R Z5558 u63 63) u127 127),Z1231,Z1231⟩,⟨Z2030,Z6383,Z2030,Z2030⟩,⟨(R Z2781 u126 126),Z7205,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z561,Z4843,Z561,Z561⟩,⟨Z1402,(R (R Z5848 u62 62) u126 126),Z1402,Z1402⟩,⟨Z2210,Z6528,Z2210,Z2210⟩,⟨Z2892,(R (R Z7443 u16 16) u80 80),Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3333,Z7637,(R Z163 u36 36)⟩,⟨(R (R Z986 u81 81) u84 84),Z5096,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u93 Z1591 93),Z6114,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2409 109),Z6793,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u103 Z335 103),Z3620,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1167,(R (R Z5296 u62 62) u126 126),Z1167,Z1167⟩,⟨(R u100 Z1861 100),Z6284,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u49 Z2586 49),Z6991,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z485,Z3855,Z485,Z485⟩,⟨(R u93 Z1281 93),(R (R Z5636 u62 62) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2064 103),Z6424,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2829 103),(R (R Z7306 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4893 u63 63) u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u20 Z1421 20),Z5966,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2246,Z6562,Z2246,Z2246⟩,⟨Z2982,(R (R Z7465 u16 16) u80 80),Z2982,Z2982⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R u124 Z3080 124),Z7489,Z35⟩,⟨(R u109 (R u93 Z660 93) 109),Z4973,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1474 29),Z6008,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u124 Z2284 124),Z6628,(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨Z255,Z3413,Z7804,Z255⟩,⟨(R u20 Z1008 20),Z5159,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1712,(R (R Z6174 u16 16) u80 80),Z1712,Z1712⟩,⟨(R Z2485 u80 80),Z6829,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z372,Z3710,Z372,Z372⟩,⟨Z1195,(R (R Z5453 u63 63) u127 127),Z1195,Z1195⟩,⟨Z1937,(R (R Z6317 u16 16) u80 80),Z1937,Z1937⟩,⟨(R u124 (R u100 Z2662 100) 124),Z7085,(R u124 (R u100 Z2662 100) 124),(R u124 (R u100 Z2662 100) 124)⟩⟩,⟨⟨Z509,Z4755,Z509,Z509⟩,⟨Z1345,(R (R Z5703 u62 62) u126 126),Z1345,Z1345⟩,⟨(R Z2133 u97 97),Z6468,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2859,(R (R Z7407 u16 16) u80 80),Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u124 Z3096 124),Z7519,(R u65 Z67 65)⟩,⟨(R Z747 u16 16),(R (R Z5010 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1496 93),Z6050,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2318 109),Z6672,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z286,Z3464,Z286,Z286⟩,⟨Z1117,Z5211,Z1117,Z1117⟩,⟨(R (R (R Z1786 u33 33) u36 36) u39 39),Z6212,(R (R (R Z1786 u33 33) u36 36) u39 39),(R (R (R Z1786 u33 33) u36 36) u39 39)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z6902 u16 16) u80 80),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3762,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u20 Z1212 20),(R (R Z5520 u63 63) u127 127),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u103 Z2010 103),(R (R Z6346 u16 16) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2756 u62 62),(R (R Z7188 u16 16) u80 80),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z546,Z4804,Z546,Z546⟩,⟨Z1370,Z5798,Z1370,Z1370⟩,⟨Z2183,Z6502,Z2183,Z2183⟩,⟨Z2880,(R (R Z7427 u16 16) u80 80),Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u124 Z3309 124),Z7578,(R u65 Z116 65)⟩,⟨(R (R Z931 u81 81) u84 84),(R (R (R (R Z5056 u62 62) u63 63) u126 126) u127 127),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R u93 Z1534 93),Z6084,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2338 45),(R (R Z6780 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z314,Z3572,Z314,Z314⟩,⟨Z1140,Z5254,Z1140,Z1140⟩,⟨(R u100 Z1849 100),Z6254,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u113 Z2553 113),Z6949,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z463,Z3820,Z463,Z463⟩,⟨Z1241,(R (R Z5575 u62 62) u126 126),Z1241,Z1241⟩,⟨Z2050,Z6398,Z2050,Z2050⟩,⟨(R Z2785 u126 126),Z7213,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z565,Z4855,Z565,Z565⟩,⟨Z1407,(R (R Z5856 u63 63) u127 127),Z1407,Z1407⟩,⟨Z2223,Z6536,Z2223,Z2223⟩,⟨(R u113 Z2933 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨Z178,Z3351,Z7662,Z178⟩,⟨(R u20 Z992 20),Z5106,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1624,Z6126,Z1624,Z1624⟩,⟨(R u109 Z2421 109),Z6799,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u103 Z342 103),Z3637,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1173,(R (R Z5301 u62 62) u126 126),Z1173,Z1173⟩,⟨(R u100 Z1865 100),(R (R Z6293 u16 16) u80 80),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u49 Z2591 49),Z7026,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z491,Z3868,Z491,Z491⟩,⟨(R u93 Z1293 93),(R (R Z5648 u62 62) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u100 Z2068 100),Z6436,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2841,Z7321,Z2841,Z2841⟩⟩,⟨⟨Z593,Z4917,Z593,Z593⟩,⟨(R u20 Z1430 20),Z5974,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R (R Z2266 u36 36) u60 60),Z6576,(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨Z2992,(R (R Z7469 u16 16) u80 80),Z2992,Z2992⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3022 u60 60) u63 63),(R (R Z7474 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z605,(R (R Z4935 u62 62) u126 126),Z605,Z605⟩,⟨(R u124 Z1446 124),Z5986,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2272,Z6588,Z2272,Z2272⟩⟩,⟨⟨Z194,Z3373,Z7673,Z194⟩,⟨(R u20 Z997 20),Z5123,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1631 u16 16),Z6142,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2452,Z6806,Z2452,Z2452⟩⟩,⟨⟨Z347,Z3645,Z347,Z347⟩,⟨Z1180,Z5420,Z1180,Z1180⟩,⟨(R u100 Z1870 100),(R (R Z6299 u16 16) u80 80),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u113 Z2612 113),(R (R Z7070 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z498,Z4734,Z498,Z498⟩,⟨Z1322,(R (R Z5662 u63 63) u127 127),Z1322,Z1322⟩,⟨(R u100 Z2074 100),Z6446,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2847,Z7348,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u124 Z3085 124),Z7496,(R u1 Z40 1)⟩,⟨(R Z694 u16 16),Z4984,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1485 93),Z6020,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2297 45),Z6640,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z267,Z3433,Z267,Z267⟩,⟨(R u93 Z1070 93),(R (R Z5176 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1737 u33 33),Z6188,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 Z2492 49),Z6838,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z380,Z3725,Z380,Z380⟩,⟨Z1200,Z5477,Z1200,Z1200⟩,⟨Z1966,(R (R Z6324 u16 16) u80 80),Z1966,Z1966⟩,⟨Z2681,Z7093,Z2681,Z2681⟩⟩,⟨⟨Z519,Z4769,Z519,Z519⟩,⟨Z1352,(R (R Z5724 u63 63) u127 127),Z1352,Z1352⟩,⟨Z2156,Z6480,Z2156,Z2156⟩,⟨Z2867,(R (R Z7412 u16 16) u80 80),Z2867,Z2867⟩⟩⟩,⟨⟨⟨Z88,(R u124 Z3101 124),Z7546,Z88⟩,⟨(R Z773 u80 80),Z5037,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1501 29),Z6060,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2323 109),Z6694,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z291,Z3506,Z291,Z291⟩,⟨Z1124,Z5223,Z1124,Z1124⟩,⟨(R u103 (R u100 Z1796 100) 103),Z6224,(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,⟨(R u49 Z2526 49),(R (R Z6934 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z406,Z3793,Z406,Z406⟩,⟨Z1217,Z5536,Z1217,Z1217⟩,⟨(R u103 Z2022 103),Z6358,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2763,(R (R Z7194 u16 16) u80 80),Z2763,Z2763⟩⟩,⟨⟨Z554,Z4815,Z554,Z554⟩,⟨Z1388,(R (R Z5812 u62 62) u126 126),Z1388,Z1388⟩,⟨Z2188,Z6512,Z2188,Z2188⟩,⟨Z2885,(R (R Z7433 u16 16) u80 80),Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3320,Z7587,(R u65 Z127 65)⟩,⟨(R u20 Z941 20),Z5062,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u29 Z1564 29),Z6094,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2362 109),(R (R Z6785 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z328,Z3613,Z328,Z328⟩,⟨Z1145,(R (R Z5266 u62 62) u126 126),Z1145,Z1145⟩,⟨(R u100 Z1854 100),Z6266,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2558 113),Z6961,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z475,Z3843,Z475,Z475⟩,⟨(R Z1249 u84 84),(R (R (R (R Z5586 u62 62) u63 63) u126 126) u127 127),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u103 (R u100 Z2057 100) 103),Z6410,(R u103 (R u100 Z2057 100) 103),(R u103 (R u100 Z2057 100) 103)⟩,⟨(R Z2810 u39 39),(R (R Z7298 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z574,Z4872,Z574,Z574⟩,⟨Z1412,(R (R (R (R Z5871 u62 62) u63 63) u126 126) u127 127),Z1412,Z1412⟩,⟨Z2237,Z6546,Z2237,Z2237⟩,⟨(R (R Z2967 u60 60) u62 62),(R (R Z7456 u16 16) u80 80),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3028 124),(R (R Z7481 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z614 u80 80),Z4959,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u124 Z1455 124),Z5994,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u100 Z2277 100),Z6606,(R u100 Z2277 100),(R u100 Z2277 100)⟩⟩,⟨⟨(R u65 Z226 65),Z3392,Z7705,(R u65 Z226 65)⟩,⟨(R u20 Z1001 20),(R (R Z5137 u63 63) u127 127),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1650,Z6152,Z1650,Z1650⟩,⟨(R Z2459 u16 16),Z6812,(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨Z357,Z3661,Z357,Z357⟩,⟨Z1184,(R (R Z5430 u63 63) u127 127),Z1184,Z1184⟩,⟨(R u109 Z1905 109),(R (R Z6304 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2616 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z502,Z4742,Z502,Z502⟩,⟨Z1329,Z5687,Z1329,Z1329⟩,⟨(R u45 Z2084 45),Z6454,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2851,(R (R Z7400 u16 16) u80 80),Z2851,Z2851⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u124 Z3089 124),Z7503,(R u1 Z44 1)⟩,⟨(R Z718 u80 80),Z4997,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1489 93),Z6028,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2309 45),Z6652,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z276,Z3454,Z276,Z276⟩,⟨(R u93 Z1083 93),(R (R Z5182 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u100 Z1752 100),Z6196,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6863,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z386,Z3733,Z386,Z386⟩,⟨Z1204,(R (R Z5493 u63 63) u127 127),Z1204,Z1204⟩,⟨Z1971,(R (R Z6332 u16 16) u80 80),Z1971,Z1971⟩,⟨(R u113 Z2714 113),Z7104,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z536,Z4775,Z536,Z536⟩,⟨Z1356,Z5739,Z1356,Z1356⟩,⟨Z2164,Z6488,Z2164,Z2164⟩,⟨Z2871,(R (R Z7417 u16 16) u80 80),Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u109 (R u93 Z3150 93) 109),Z7558,(R u1 Z92 1)⟩,⟨(R u20 Z894 20),Z5042,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1506 29),Z6070,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2328 109),Z6724,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z295,Z3528,Z295,Z295⟩,⟨Z1132,(R (R Z5234 u63 63) u127 127),Z1132,Z1132⟩,⟨(R u100 Z1800 100),Z6238,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2530 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3799,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1221,Z5553,Z1221,Z1221⟩,⟨(R u103 Z2027 103),Z6374,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2773,(R (R Z7200 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z558,(R (R Z4836 u62 62) u126 126),Z558,Z558⟩,⟨Z1396,Z5839,Z1396,Z1396⟩,⟨Z2198,Z6522,Z2198,Z2198⟩,⟨Z2889,(R (R Z7438 u16 16) u80 80),Z2889,Z2889⟩⟩⟩,⟨⟨⟨Z139,Z3326,Z7617,Z139⟩,⟨(R (R Z983 u81 81) u84 84),(R (R Z5072 u63 63) u127 127),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R u93 Z1581 93),Z6106,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2383 45),(R (R Z6790 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z332,Z3617,Z332,Z332⟩,⟨Z1154,(R (R Z5283 u62 62) u126 126),Z1154,Z1154⟩,⟨(R u100 Z1858 100),Z6278,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u49 Z2577 49),Z6982,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z481,Z3850,Z481,Z481⟩,⟨(R Z1253 u84 84),Z5621,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u103 (R u100 Z2061 100) 103),Z6418,(R u103 (R u100 Z2061 100) 103),(R u103 (R u100 Z2061 100) 103)⟩,⟨(R u103 Z2819 103),(R (R Z7302 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z581,(R (R Z4887 u62 62) u126 126),Z581,Z581⟩,⟨Z1416,Z5960,Z1416,Z1416⟩,⟨Z2241,Z6556,Z2241,Z2241⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z7462 u16 16) u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 Z3035 124),(R (R Z7486 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z4965 u63 63) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1469 29),Z6002,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2281,Z6620,Z2281,Z2281⟩⟩,⟨⟨Z244,Z3397,Z7749,Z244⟩,⟨(R u20 Z1005 20),(R (R Z5146 u62 62) u126 126),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1656 u80 80),Z6168,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2482,Z6818,Z2482,Z2482⟩⟩,⟨⟨Z365,Z3690,Z365,Z365⟩,⟨Z1192,(R (R Z5442 u63 63) u127 127),Z1192,Z1192⟩,⟨Z1924,(R (R Z6312 u16 16) u80 80),Z1924,Z1924⟩,⟨(R (R Z2649 u36 36) u60 60),(R (R Z7081 u16 16) u80 80),(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩⟩,⟨⟨Z506,(R (R Z4750 u63 63) u127 127),Z506,Z506⟩,⟨Z1341,Z5694,Z1341,Z1341⟩,⟨(R u109 Z2121 109),Z6462,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2856,(R (R Z7404 u16 16) u80 80),Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u124 Z3093 124),Z7515,(R u65 Z64 65)⟩,⟨Z722,Z5006,Z722,Z722⟩,⟨(R u93 Z1493 93),Z6038,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2315 109),Z6664,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z283,Z3460,Z283,Z283⟩,⟨Z1108,Z5208,Z1108,Z1108⟩,⟨Z1756,Z6206,Z1756,Z1756⟩,⟨(R u113 Z2511 113),Z6873,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z395,Z3759,Z395,Z395⟩,⟨Z1209,(R (R Z5505 u63 63) u127 127),Z1209,Z1209⟩,⟨Z1975,(R (R Z6340 u16 16) u80 80),Z1975,Z1975⟩,⟨Z2734,Z7151,Z2734,Z2734⟩⟩,⟨⟨Z543,Z4799,Z543,Z543⟩,⟨Z1360,(R (R Z5748 u62 62) u126 126),Z1360,Z1360⟩,⟨Z2179,Z6496,Z2179,Z2179⟩,⟨Z2877,(R (R Z7423 u16 16) u80 80),Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z3286 u60 60) u62 62) u63 63),Z7571,(R u1 Z103 1)⟩,⟨Z928,(R (R Z5049 u62 62) u126 126),Z928,Z928⟩,⟨(R u93 Z1529 93),Z6078,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2333 45),Z6772,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z299,Z3540,Z299,Z299⟩,⟨Z1137,(R (R Z5245 u62 62) u126 126),Z1137,Z1137⟩,⟨(R u100 Z1846 100),Z6248,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2550 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z455,Z3816,Z455,Z455⟩,⟨Z1235,Z5566,Z1235,Z1235⟩,⟨Z2044,Z6386,Z2044,Z2044⟩,⟨(R Z2782 u126 126),Z7209,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z562,(R (R Z4847 u62 62) u126 126),Z562,Z562⟩,⟨Z1403,(R (R Z5849 u63 63) u127 127),Z1403,Z1403⟩,⟨Z2211,Z6530,Z2211,Z2211⟩,⟨Z2893,(R (R Z7445 u16 16) u80 80),Z2893,Z2893⟩⟩⟩,⟨⟨⟨Z172,Z3335,Z7642,Z172⟩,⟨(R Z988 u81 81),Z5098,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u93 Z1593 93),Z6120,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6794,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u103 Z336 103),Z3632,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1170,(R (R Z5297 u63 63) u127 127),Z1170,Z1170⟩,⟨(R u100 Z1862 100),Z6286,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u49 Z2587 49),Z6994,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z486,Z3856,Z486,Z486⟩,⟨(R u93 Z1286 93),(R (R Z5637 u63 63) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2065 103),Z6426,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u103 Z2832 103),Z7308,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4899 u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u20 Z1424 20),Z5968,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2249,Z6564,Z2249,Z2249⟩,⟨(R u124 Z2986 124),(R (R Z7466 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u124 Z3081 124),Z7490,(R u1 Z36 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4974,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1476 29),Z6012,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u124 (R u100 Z2285 100) 124),Z6630,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩⟩,⟨⟨Z261,Z3417,Z7808,Z261⟩,⟨(R u20 Z1009 20),Z5161,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R (R Z1733 u33 33) u36 36),Z6178,(R (R Z1733 u33 33) u36 36),(R (R Z1733 u33 33) u36 36)⟩,⟨(R Z2486 u80 80),Z6832,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R Z374 u16 16),Z3715,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1196,Z5460,Z1196,Z1196⟩,⟨Z1940,(R (R Z6318 u16 16) u80 80),Z1940,Z1940⟩,⟨(R u124 Z2665 124),Z7086,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z510,Z4757,Z510,Z510⟩,⟨Z1347,(R (R Z5704 u63 63) u127 127),Z1347,Z1347⟩,⟨Z2136,Z6470,Z2136,Z2136⟩,⟨Z2860,(R (R Z7408 u16 16) u80 80),Z2860,Z2860⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u124 Z3097 124),Z7521,(R u65 Z68 65)⟩,⟨(R Z748 u16 16),(R (R Z5011 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1497 93),Z6052,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2319 109),Z6676,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z287,Z3467,Z287,Z287⟩,⟨Z1118,Z5213,Z1118,Z1118⟩,⟨(R (R (R Z1787 u33 33) u36 36) u39 39),Z6216,(R (R (R Z1787 u33 33) u36 36) u39 39),(R (R (R Z1787 u33 33) u36 36) u39 39)⟩,⟨Z2522,Z6903,Z2522,Z2522⟩⟩,⟨⟨Z402,Z3763,Z402,Z402⟩,⟨(R u20 Z1213 20),Z5525,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u103 Z2013 103),(R (R Z6348 u16 16) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2757,(R (R Z7189 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z547,Z4807,Z547,Z547⟩,⟨Z1380,(R (R Z5800 u62 62) u126 126),Z1380,Z1380⟩,⟨Z2184,Z6504,Z2184,Z2184⟩,⟨Z2881,(R (R Z7428 u16 16) u80 80),Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3314 u126 126) u127 127),Z7581,(R u65 Z117 65)⟩,⟨(R (R Z932 u81 81) u84 84),Z5058,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1553,Z6086,Z1553,Z1553⟩,⟨(R u109 Z2356 109),(R (R Z6781 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z317,Z3574,Z317,Z317⟩,⟨Z1141,(R (R Z5256 u62 62) u126 126),Z1141,Z1141⟩,⟨(R u100 Z1850 100),Z6256,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2554 113),Z6952,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z465,Z3821,Z465,Z465⟩,⟨Z1242,(R (R Z5576 u63 63) u127 127),Z1242,Z1242⟩,⟨(R (R Z2051 u36 36) u39 39),Z6402,(R (R Z2051 u36 36) u39 39),(R (R Z2051 u36 36) u39 39)⟩,⟨(R Z2786 u126 126),(R (R Z7293 u16 16) u80 80),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z567,(R (R Z4857 u62 62) u126 126),Z567,Z567⟩,⟨Z1408,(R (R Z5858 u62 62) u126 126),Z1408,Z1408⟩,⟨Z2225,Z6538,Z2225,Z2225⟩,⟨(R u113 Z2934 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3352,Z7663,(R u100 Z180 100)⟩,⟨(R u20 Z993 20),Z5109,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1627 u16 16),Z6128,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6800,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z343,Z3639,Z343,Z343⟩,⟨Z1175,(R (R Z5302 u63 63) u127 127),Z1175,Z1175⟩,⟨(R u100 Z1866 100),(R (R Z6294 u16 16) u80 80),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u113 Z2602 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z492,Z3875,Z492,Z492⟩,⟨(R u93 Z1299 93),(R (R Z5649 u63 63) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u100 Z2069 100),Z6438,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2843,Z7325,Z2843,Z2843⟩⟩,⟨⟨Z594,(R (R Z4919 u62 62) u126 126),Z594,Z594⟩,⟨Z1440,Z5978,Z1440,Z1440⟩,⟨(R (R Z2267 u36 36) u60 60),Z6578,(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,⟨(R Z2997 u126 126),(R (R Z7470 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39317 ok39317)
