import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1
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
private def s39442 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16577896681) (lf 738665114269679624) (lf 57349)) (node (lf 1288081174635470862) (lf 783709901133471768) (lf 891803994274971686) (lf 1288081174635470862)) (node (lf 1466539) (lf 954868683783012368) (lf 1466539) (lf 1466539)) (node (lf 14564368585) (lf 9371756733043346669614) (lf 14564368585) (lf 14564368585))) (node (node (lf 13355901063) (lf 3522833) (lf 6789140486433576091660) (lf 13355901063)) (node (lf 92919941079177) (lf 116559508168744) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412670172896167502018) (lf 7896017195049270280216) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1013431976714764496) (lf 7896125297933001785398) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 3154370575) (lf 3473729) (lf 8560117993903508357140) (lf 3154370575)) (node (lf 11745468585) (lf 918841538581725238) (lf 11745468585) (lf 11745468585)) (node (lf 13758980235) (lf 7896017198347805163550) (lf 13758980235) (lf 13758980235)) (node (lf 15638257863) (lf 1098963530625744908) (lf 15638257863) (lf 15638257863))) (node (node (lf 47832447049751) (lf 3228021) (lf 108864805060676) (lf 47832447049751)) (node (lf 93696104730988573316399126) (lf 7084234350616960499728) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16309199059) (lf 7527172394363048755240) (lf 16309199059) (lf 16309199059)) (node (lf 1144045712696983726) (lf 1044936279022436408) (lf 1144045712696983726) (lf 1144045712696983726)))) (node (node (node (lf 1335431) (lf 1040507) (lf 7674737322161552801800) (lf 1335431)) (node (lf 1466531) (lf 756694358199435294) (lf 7969885260326791331908) (lf 1466531)) (node (lf 1564735) (lf 9371954874934276915216) (lf 1564735) (lf 1564735)) (node (lf 1810635) (lf 954875282866143278) (lf 1810635) (lf 1810635))) (node (node (lf 79791760605869320014209028) (lf 3490077) (lf 8781587004781436207116) (lf 79791760605869320014209028)) (node (lf 15637749897) (lf 900814494413422636) (lf 15637749897) (lf 15637749897)) (node (lf 48933166964805) (lf 7527172385566955733016) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892581) (lf 8265060184905422045248) (lf 1892581) (lf 1892581))) (node (node (lf 44531361898505) (lf 3375437) (lf 114359276273686) (lf 44531361898505)) (node (lf 864786797510852752) (lf 963877535526600768) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 130305886871749) (lf 7527172388865490616350) (lf 130305886871749) (lf 130305886871749)) (node (lf 1908967) (lf 10403086356) (lf 1908967) (lf 1908967))) (node (node (lf 7896026205551489900690) (lf 3441023) (lf 127557308317776) (lf 7896026205551489900690)) (node (lf 9076626847213796245654) (lf 8264852992934283558928) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9002984002601856041108) (lf 7084333445201925619756) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443662547) (lf 1098997066737025112) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 2483200005) (lf 140203706269886) (lf 1098953084459974664) (lf 2483200005)) (node (lf 8412526037914533249156) (lf 878307491057238046) (lf 8560226107782356140102) (lf 8412526037914533249156)) (node (lf 12819292319) (lf 6715371531134182948888) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 7527136372163099492404) (lf 14832804045) (lf 14832804045))) (node (node (lf 1138699) (lf 3260711) (lf 9530507278) (lf 1138699)) (node (lf 11068532865973856059428) (lf 819750794189783086) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 48933703852041) (lf 6641584558137745408030) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047258181) (lf 9371954905720602493000) (lf 7047258181) (lf 7047258181))) (node (node (lf 1204243) (lf 3277145) (lf 8560226081394077073430) (lf 1204243)) (node (lf 64325255864341) (lf 116561923375171) (lf 64325255864341) (lf 64325255864341)) (node (lf 7449747471) (lf 6641602578033813061672) (lf 7449747471) (lf 7449747471)) (node (lf 59930564993069) (lf 11007123492) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 10330573011789929414664) (lf 783715955024183312) (lf 15838740588) (lf 10330573011789929414664)) (node (lf 101717107974313) (lf 7084324422609508073488) (lf 101717107974313) (lf 101717107974313)) (node (lf 119311441748167) (lf 954863188103839788) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007253) (lf 7231790284410349322248) (lf 2007253) (lf 2007253)))) (node (node (node (lf 1543577607) (lf 3547567) (lf 9076464693983683182604) (lf 1543577607)) (node (lf 8486322021408760414342) (lf 1144001175226966046) (lf 8707908152260916215888) (lf 8486322021408760414342)) (node (lf 581699) (lf 8264916047727113371672) (lf 581699) (lf 581699)) (node (lf 15101321375) (lf 1144030865665278004) (lf 15101321375) (lf 15101321375))) (node (node (lf 112709673787531) (lf 3424565) (lf 8559964871516177481748) (lf 112709673787531)) (node (lf 61027123585063) (lf 864790088998453300) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912455598217) (lf 7895981169550786134046) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547813) (lf 747682759421771784) (lf 16443547813) (lf 16443547813))) (node (node (lf 117110136283283) (lf 3195235) (lf 108862791794726) (lf 117110136283283)) (node (lf 9002857885867424759972) (lf 139652205142142) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53331750395921) (lf 7527082322370501181480) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906676941) (lf 747687708499165220) (lf 15906676941) (lf 15906676941))) (node (node (lf 972878684850667668) (lf 116559172468752) (lf 7969885242734605287460) (lf 972878684850667668)) (node (lf 516157) (lf 7084360451406527102992) (lf 516157) (lf 516157)) (node (lf 53332287234073) (lf 7896125292435443646508) (lf 53332287234073) (lf 53332287234073)) (node (lf 16577880279) (lf 101164197019656) (lf 16577880279) (lf 16577880279))))) (node (node (node (node (lf 155659) (lf 16577798329) (lf 8707610875103090622472) (lf 155659)) (node (lf 855771350710796430) (lf 900803493190197272) (lf 972868787567788070) (lf 855771350710796430)) (node (lf 1548349) (lf 7527172381168909221904) (lf 1548349) (lf 1548349)) (node (lf 15101272217) (lf 954863188238057518) (lf 15101272217) (lf 15101272217))) (node (node (lf 13745036271623) (lf 3227925) (lf 738667313292935180) (lf 13745036271623)) (node (lf 15637749927) (lf 1008913530189774888) (lf 15637749927) (lf 15637749927)) (node (lf 8412670172895966150788) (lf 7379517368183718068248) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123709958062288) (lf 1008922876978135094) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 96217938927759) (lf 3178821) (lf 8560172037099036901396) (lf 96217938927759)) (node (lf 1433769) (lf 963877534855512118) (lf 1433769) (lf 1433769)) (node (lf 44535388872717) (lf 7379517371482252951582) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911015) (lf 698140415144149006) (lf 16040911015) (lf 16040911015))) (node (node (lf 118207768879251) (lf 3228023) (lf 130855037943876) (lf 118207768879251)) (node (lf 105015777091735) (lf 7895891089861657165840) (lf 105015777091735) (lf 105015777091735)) (node (lf 16309182611) (lf 9371846801737359360040) (lf 16309182611) (lf 16309182611)) (node (lf 16040927441) (lf 972885282054144068) (lf 16040927441) (lf 16040927441)))) (node (node (node (lf 1597579) (lf 16376496316) (lf 7969930263337716285448) (lf 1597579)) (node (lf 88255274414894044227608610) (lf 774706001822973982) (lf 891820486949388356) (lf 88255274414894044227608610)) (node (lf 8523358271) (lf 6641539518842936737816) (lf 8523358271) (lf 8523358271)) (node (lf 1826971) (lf 963886880167477294) (lf 1826971) (lf 1826971))) (node (node (lf 92919001325701) (lf 3440927) (lf 82472901722126) (lf 92919001325701)) (node (lf 11745468587) (lf 116559776604204) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874311) (lf 954875281389748248) (lf 57729796874311) (lf 57729796874311)) (node (lf 1876131) (lf 1144030866470584384) (lf 1876131) (lf 1876131))) (node (node (lf 1225023080250851340) (lf 3539277) (lf 134150485868566) (lf 1225023080250851340)) (node (lf 12148170899) (lf 1144021520621748288) (lf 12148170899) (lf 12148170899)) (node (lf 114912724033677) (lf 9371846796239801221150) (lf 114912724033677) (lf 114912724033677)) (node (lf 1908905) (lf 972862741596012564) (lf 1908905) (lf 1908905))) (node (node (lf 1253401) (lf 3178881) (lf 135253889826896) (lf 1253401)) (node (lf 35737953558581) (lf 6641584550441164013584) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106587207) (lf 8264925065921484406828) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007157) (lf 134149009530996) (lf 2007157) (lf 2007157)))) (node (node (node (lf 10000343173) (lf 3162371) (lf 7674485122781442850828) (lf 10000343173)) (node (lf 88858040197222780681601030) (lf 918821190502998046) (lf 936857582734803014) (lf 88858040197222780681601030)) (node (lf 17114325151) (lf 954855490180153368) (lf 17114325151) (lf 17114325151)) (node (lf 6510338135) (lf 9371810779537410097204) (lf 6510338135) (lf 6510338135))) (node (node (lf 11476787339) (lf 3375405) (lf 8781478919489890746382) (lf 11476787339)) (node (lf 11068532865973856010252) (lf 900815593925050414) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912455614661) (lf 7527028273677414498334) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693605) (lf 8265105227498765598796) (lf 7315693605) (lf 7315693605))) (node (node (lf 12013707411) (lf 3391835) (lf 101166076067876) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 1008918477656555596) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12322920488879407054862) (lf 954857690277183528) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 13429720636300764741676) (lf 13288824902) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 84122774184073) (lf 878300893047848976) (lf 16375611508) (lf 84122774184073)) (node (lf 12953526455) (lf 7895981161854204739600) (lf 12953526455) (lf 12953526455)) (node (lf 118211661586583) (lf 7379562415175108132908) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443416757) (lf 8781316786604770230280) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 2617368583) (lf 3227913) (lf 91268860657676) (lf 2617368583)) (node (lf 22542605918217) (lf 783718705078321192) (lf 8781695132953935151192) (lf 22542605918217)) (node (lf 1630403) (lf 7084333434206809341976) (lf 1630403) (lf 1630403)) (node (lf 1144037465621446814) (lf 7379562420672666271798) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 774698310208405636) (lf 3178809) (lf 107762072190996) (lf 774698310208405636)) (node (lf 11142328842320922066958) (lf 918841538447507508) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 128107668971721) (lf 6715398556030482104350) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449944167) (lf 936833943771676680) (lf 7449944167) (lf 7449944167))) (node (node (lf 117110136283269) (lf 3228009) (lf 129753513033766) (lf 117110136283269)) (node (lf 9002857885867424645268) (lf 1144031964036055126) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 114912724066449) (lf 7084369471799921393704) (lf 114912724066449) (lf 114912724066449)) (node (lf 7449960495) (lf 891802894427799588) (lf 7449960495) (lf 7449960495))) (node (node (lf 1302683) (lf 963877532305375248) (lf 8560262117887677497380) (lf 1302683)) (node (lf 516147) (lf 7896017190651223769104) (lf 516147) (lf 516147)) (node (lf 123709622509781) (lf 1008922876307046444) (lf 123709622509781) (lf 123709622509781)) (node (lf 17114783927) (lf 118756383326216) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16443449529) (lf 7674674271766769500168) (lf 77978150488493595035746308)) (node (lf 8191210140077751713934) (lf 116559172534296) (lf 1062940780115361830) (lf 8191210140077751713934)) (node (lf 4094074925) (lf 7896125277042280857616) (lf 4094074925) (lf 4094074925)) (node (lf 761939) (lf 7527136368864564609070) (lf 761939) (lf 761939))) (node (node (lf 40133852274697) (lf 3293463) (lf 828739305840508940) (lf 40133852274697)) (node (lf 12416524453) (lf 878297596391964716) (lf 12416524453) (lf 12416524453)) (node (lf 127008023044231) (lf 8264961083723387158552) (lf 127008023044231) (lf 127008023044231)) (node (lf 942181) (lf 9371954895824997842998) (lf 942181) (lf 942181))) (node (node (lf 711647915559436422) (lf 3293509) (lf 891794098670321684) (lf 711647915559436422)) (node (lf 1417385) (lf 918839888039215168) (lf 1417385) (lf 1417385)) (node (lf 100344237589254090412032012) (lf 8264961087021922041886) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9076870068535266164902) (lf 828747553117241358) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 100615582834823) (lf 3342711) (lf 118760544075846) (lf 100615582834823)) (node (lf 100617327796375) (lf 6346391609265000529936) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704738771141) (lf 963886879764824104) (lf 134704738771141) (lf 134704738771141)) (node (lf 1941737) (lf 972886381565771846) (lf 1941737) (lf 1941737)))) (node (node (node (lf 1089541) (lf 2089087) (lf 8560262102494514708488) (lf 1089541)) (node (lf 99517145063557) (lf 878297595452440606) (lf 9076734940747651481668) (lf 99517145063557)) (node (lf 4228243487) (lf 7526983234382605828120) (lf 4228243487) (lf 4228243487)) (node (lf 999920077649821850) (lf 9371954891426951331886) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 110512261177481) (lf 3178789) (lf 107761669537806) (lf 110512261177481)) (node (lf 15772016811) (lf 963864889196724268) (lf 15772016811) (lf 15772016811)) (node (lf 57729259986953) (lf 963886878691082264) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925315) (lf 954875284610973768) (lf 1925315) (lf 1925315))) (node (node (lf 9731956877) (lf 3457359) (lf 9076536757075279380502) (lf 9731956877)) (node (lf 16308920467) (lf 116561655652424) (lf 16308920467) (lf 16308920467)) (node (lf 8117504253868195217548) (lf 9371864810638310735902) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976939) (lf 10403102742) (lf 7449976939) (lf 7449976939))) (node (node (lf 31337759301641) (lf 711647910458277904) (lf 135254426697816) (lf 31337759301641)) (node (lf 35737953558553) (lf 7527028265980833103888) (lf 35737953558553) (lf 35737953558553)) (node (lf 65426915254295) (lf 7527082324569524437036) (lf 65426915254295) (lf 65426915254295)) (node (lf 204517015322676) (lf 6051162634893771505672) (lf 204517015322676) (lf 204517015322676)))) (node (node (node (lf 11074117765) (lf 3260675) (lf 6124985642184786214924) (lf 11074117765)) (node (lf 127005875314855) (lf 116561320067102) (lf 9003056051943247773766) (lf 127005875314855)) (node (lf 11806492703664705601592) (lf 6420241640352802766872) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 778327) (lf 8265042163909842763828) (lf 778327) (lf 778327))) (node (node (lf 3020005387) (lf 3506477) (lf 8707800029585975410702) (lf 3020005387)) (node (lf 11611185293) (lf 918841538044854318) (lf 11611185293) (lf 11611185293)) (node (lf 119311039013063) (lf 9371702681051725103134) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906709733) (lf 1144031967324389462) (lf 15906709733) (lf 15906709733))) (node (node (lf 7748434236364146507923) (lf 3318163) (lf 118758262374436) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 1144026463994478659) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436448841) (lf 7084333443002902364200) (lf 5436448841) (lf 5436448841)) (node (lf 15906726093) (lf 15838961772) (lf 15906726093) (lf 15906726093))) (node (node (lf 119307280507017) (lf 864780748316999696) (lf 8560036937906308562980) (lf 119307280507017)) (node (lf 106115288703129) (lf 7084333429808762830864) (lf 106115288703129) (lf 106115288703129)) (node (lf 9076798002144061571222) (lf 8265006130714777223212) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 7231799291609604079624) (lf 2023543) (lf 2023543)))) (node (node (node (lf 9597689991) (lf 3178765) (lf 114358605185036) (lf 9597689991)) (node (lf 57727112241161) (lf 819747495654899752) (lf 57727112241161) (lf 57727112241161)) (node (lf 11953940561512800755778) (lf 7895990173451506008088) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 106390194929471084095537232) (lf 8265006136212335362102) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 918828891447050372) (lf 3440955) (lf 127553281785876) (lf 918828891447050372)) (node (lf 11745452175) (lf 963869287243235380) (lf 11745452175) (lf 11745452175)) (node (lf 8560262142083443769540) (lf 7895990176750040891422) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7986864231) (lf 1098963530357309448) (lf 7986864231) (lf 7986864231))) (node (node (lf 7822230218758660702340) (lf 3244397) (lf 107764488110136) (lf 7822230218758660702340)) (node (lf 31339772698647) (lf 1144037459110920259) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101206729) (lf 8264961092519480180776) (lf 15101206729) (lf 15101206729)) (node (lf 13503584176538450182190) (lf 828753601303609382) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 156136825651220) (lf 1143993478645571600) (lf 1044925282094219300) (lf 156136825651220)) (node (lf 11585104751533025017898) (lf 7379517363785671557136) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 123709622509769) (lf 9371954890327439704108) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204310421719) (lf 134149546344456) (lf 140204310421719) (lf 140204310421719))))) (node (node (node (node (lf 1335429) (lf 135256306548920) (lf 7674728314962298044424) (lf 1335429)) (node (lf 417827) (lf 963877532842246168) (lf 8560226100085774745656) (lf 417827)) (node (lf 1581245) (lf 1008922874427998224) (lf 1581245) (lf 1581245)) (node (lf 680011) (lf 9371810776238875213870) (lf 680011) (lf 680011))) (node (node (lf 79791760533807327459983364) (lf 3375389) (lf 891789700623810572) (lf 79791760533807327459983364)) (node (lf 128105521160357) (lf 819749701120606252) (lf 128105521160357) (lf 128105521160357)) (node (lf 8486466154191170060422) (lf 954868684319883288) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 843843) (lf 8265042170506912530496) (lf 843843) (lf 843843))) (node (node (lf 783713206178758790) (lf 3260743) (lf 90170020102166) (lf 783713206178758790)) (node (lf 12953395345) (lf 116561118781504) (lf 12953395345) (lf 12953395345)) (node (lf 100344827939109294114897932) (lf 954868684722536478) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13282128667113555558440) (lf 1044920335231418382) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 100615985488007) (lf 3416479) (lf 134153707094086) (lf 100615985488007)) (node (lf 135801968320663) (lf 7379409277394614468624) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704470204565) (lf 9371909852132142661672) (lf 134704470204565) (lf 134704470204565)) (node (lf 1990771) (lf 1107994370387132486) (lf 1990771) (lf 1990771)))) (node (node (node (lf 4630585349) (lf 115457101795695841518534718) (lf 1044909888931430408) (lf 4630585349)) (node (lf 125906229436549) (lf 819744752982736926) (lf 8781623064364780814404) (lf 125906229436549)) (node (lf 12953575599) (lf 9371657641756916432920) (lf 12953575599) (lf 12953575599)) (node (lf 761933) (lf 954863188640710708) (lf 761933) (lf 761933))) (node (node (lf 7379454313395251101828) (lf 3309861) (lf 127552879132686) (lf 7379454313395251101828)) (node (lf 59926403964965) (lf 1144008874291871788) (lf 59926403964965) (lf 59926403964965)) (node (lf 57730333745221) (lf 9371909843336049639448) (lf 57730333745221) (lf 57730333745221)) (node (lf 8929278100447367282850) (lf 963886881912307784) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9731940489) (lf 3359063) (lf 8560172038198548529174) (lf 9731940489)) (node (lf 31339638579221) (lf 963880284506996808) (lf 31339638579221) (lf 31339638579221)) (node (lf 8707854109071898083468) (lf 8265105202209998159902) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943819) (lf 1044920335768289302) (lf 16040943819) (lf 16040943819))) (node (node (lf 48929945329673) (lf 878294295977984016) (lf 135255500439656) (lf 48929945329673)) (node (lf 31339638497305) (lf 9371702673355143708688) (lf 31339638497305) (lf 31339638497305)) (node (lf 103366625961301253300994070) (lf 9371756731943835041836) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443662549) (lf 8707502788712033533960) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 13221798021) (lf 3350935) (lf 7674512144379207122956) (lf 13221798021)) (node (lf 127005875298439) (lf 963877533244899358) (lf 8560262142076933308496) (lf 127005875298439)) (node (lf 12953575609) (lf 7379472332187444281368) (lf 12953575609) (lf 12953575609)) (node (lf 778271) (lf 8265060178308352278580) (lf 778271) (lf 778271))) (node (node (lf 42334217707533) (lf 3457327) (lf 6789077440436839301140) (lf 42334217707533)) (node (lf 103915460010125) (lf 1008913530592428078) (lf 103915460010125) (lf 103915460010125)) (node (lf 119310502125705) (lf 7084324430306089467934) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443613413) (lf 698139315229851656) (lf 16443613413) (lf 16443613413))) (node (node (lf 3556941829) (lf 3490145) (lf 135250937036836) (lf 3556941829)) (node (lf 134702591025301) (lf 117661971955779) (lf 134702591025301) (lf 134702591025301)) (node (lf 5436416017) (lf 8264925063722461151272) (lf 5436416017) (lf 5436416017)) (node (lf 15906676909) (lf 16510050422) (lf 15906676909) (lf 15906676909))) (node (node (lf 119309428007061) (lf 900827137522073616) (lf 8707691955289546227748) (lf 119309428007061)) (node (lf 12416622745) (lf 7895990169053459496976) (lf 12416622745) (lf 12416622745)) (node (lf 1777753) (lf 7896107278036934131756) (lf 1777753) (lf 1777753)) (node (lf 13798732086116386258998) (lf 9076473698983914684424) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 10134610055) (lf 3293453) (lf 130851279847436) (lf 10134610055)) (node (lf 57728185999369) (lf 900812289283219496) (lf 57728185999369) (lf 57728185999369)) (node (lf 117111747322053) (lf 7084360455804573614104) (lf 117111747322053) (lf 117111747322053)) (node (lf 12987084341976450662480) (lf 7896107283534492270646) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 2080514063) (lf 3350935) (lf 9933160468) (lf 2080514063)) (node (lf 16040452239) (lf 1144013272338382900) (lf 16040452239) (lf 16040452239)) (node (lf 8560262142083443769480) (lf 7084360459103108497438) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7986798631) (lf 9396248588) (lf 7986798631) (lf 7986798631))) (node (node (lf 30238650343447) (lf 3285391) (lf 127555697705016) (lf 30238650343447)) (node (lf 65424633159703) (lf 6346364587667236257808) (lf 65424633159703) (lf 65424633159703)) (node (lf 1008921229187940496) (lf 954868685393625128) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16040911023) (lf 972868789379727398) (lf 16040911023) (lf 16040911023))) (node (node (lf 34636696838159) (lf 878288798956634136) (lf 8707691956389057855526) (lf 34636696838159)) (node (lf 1548443) (lf 8264961079325340647440) (lf 1548443) (lf 1548443)) (node (lf 14564384921) (lf 7527082325669036064814) (lf 14564384921) (lf 14564384921)) (node (lf 140204310323383) (lf 6789140484234552836104) (lf 140204310323383) (lf 140204310323383)))))) (node (node (node (node (node (lf 548869) (lf 16577896665) (lf 6789149491433807593480) (lf 548869)) (node (lf 10551960982613777367054) (lf 878301993096364056) (lf 8707800042780114944038) (lf 10551960982613777367054)) (node (lf 1466523) (lf 7896071233846752313360) (lf 1466523) (lf 1466523)) (node (lf 119311307448473) (lf 7084369475098456277038) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 13356032135) (lf 3490067) (lf 7305649320498383061004) (lf 13356032135)) (node (lf 128104447402149) (lf 116561320149032) (lf 128104447402149) (lf 128104447402149)) (node (lf 7822338331541218279556) (lf 8264952076524132401176) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1013431976714764496) (lf 8265060179407863906358) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 87420906365067) (lf 3506497) (lf 7305793440084505690132) (lf 87420906365067)) (node (lf 12953444525) (lf 116560447692854) (lf 12953444525) (lf 12953444525)) (node (lf 1053954476615417994) (lf 8264952079822667284510) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638257831) (lf 1107970729880502284) (lf 15638257831) (lf 15638257831))) (node (node (lf 84022336846697872777953286) (lf 3277173) (lf 114362363281476) (lf 84022336846697872777953286)) (node (lf 101717107957927) (lf 7379382255796850196496) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295916691) (lf 954873083440201768) (lf 14295916691) (lf 14295916691)) (node (lf 16040960233) (lf 1071957876786708536) (lf 16040960233) (lf 16040960233)))) (node (node (node (lf 1597575) (lf 16443613373) (lf 7969885227341442498568) (lf 1597575)) (node (lf 1351717) (lf 756691603313459230) (lf 8560181070686570725444) (lf 1351717)) (node (lf 4362592311) (lf 6198817661073102192664) (lf 4362592311) (lf 4362592311)) (node (lf 1810587) (lf 7896125293534955274286) (lf 1810587) (lf 1810587))) (node (node (lf 92919001325703) (lf 3522845) (lf 8560262104693537964044) (lf 92919001325703)) (node (lf 8560118005452542083208) (lf 900827139401121836) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259987013) (lf 954873082366459928) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925349) (lf 9371864829330008408128) (lf 1925349) (lf 1925349))) (node (node (lf 44531361882121) (lf 3391821) (lf 118757322850326) (lf 44531361882121)) (node (lf 1466419) (lf 1008913531800387648) (lf 1466419) (lf 1466419)) (node (lf 112713566560397) (lf 954873082769113118) (lf 112713566560397) (lf 112713566560397)) (node (lf 1908965) (lf 738675560972320788) (lf 1908965) (lf 1908965))) (node (node (lf 7896026202252887867526) (lf 3473791) (lf 129756331606096) (lf 7896026202252887867526)) (node (lf 9076653869361651826838) (lf 9371657637358869921808) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002017000365523092) (lf 7527055302971760164908) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880275) (lf 118755846742104) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 4630683653) (lf 1148553160883421374) (lf 78074720927756) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 900806791725080606) (lf 8707800060372300988486) (lf 8412526040113556504708)) (node (lf 17114325175) (lf 7084306412609045069848) (lf 17114325175) (lf 17114325175)) (node (lf 1810645) (lf 954868686198931508) (lf 1810645) (lf 1810645))) (node (node (lf 1006739467) (lf 3309863) (lf 8560027918612425900046) (lf 1006739467)) (node (lf 11068532857727317475340) (lf 864786796906020910) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57729796874249) (lf 6715371534432717832222) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258149) (lf 963886882180743244) (lf 7047258149) (lf 7047258149))) (node (node (lf 1543675923) (lf 3293529) (lf 936831194455736342) (lf 1543675923)) (node (lf 64325524299813) (lf 116561924350028) (lf 64325524299813) (lf 64325524299813)) (node (lf 7449665551) (lf 7084324435803647606824) (lf 7449665551) (lf 7449665551)) (node (lf 59930162339885) (lf 11141341222) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 10330573028832560988180) (lf 878297594512916496) (lf 135255903092846) (lf 10330573028832560988180)) (node (lf 101717107974297) (lf 7379472327789397770256) (lf 101717107974297) (lf 101717107974297)) (node (lf 122610110881991) (lf 7896026213243641315372) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007221) (lf 7674512142180183867400) (lf 2007221) (lf 2007221)))) (node (node (node (lf 2617319431) (lf 3383707) (lf 666609719254876172) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 1144021518340046878) (lf 9076843033735778336848) (lf 8486322024707295297670)) (node (lf 614467) (lf 9371720692151699734552) (lf 614467) (lf 614467)) (node (lf 17114587351) (lf 8265105214304626065460) (lf 17114587351) (lf 17114587351))) (node (node (lf 95117487743109) (lf 3359031) (lf 90169885884436) (lf 95117487743109)) (node (lf 61026049777679) (lf 878307492533633076) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668906181) (lf 8264916051025648255006) (lf 128107668906181) (lf 128107668906181)) (node (lf 15369543845) (lf 828747552714588168) (lf 15369543845) (lf 15369543845))) (node (node (lf 99516071190661) (lf 3309923) (lf 114360350015526) (lf 99516071190661)) (node (lf 9002857885867424759956) (lf 139652204838979) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750363153) (lf 954862088323760168) (lf 53331750363153) (lf 53331750363153)) (node (lf 15906676909) (lf 828752501791981604) (lf 15906676909) (lf 15906676909))) (node (node (lf 7969822186296669536392) (lf 116557896769552) (lf 8560181053094384680996) (lf 7969822186296669536392)) (node (lf 499763) (lf 7379508356586416799760) (lf 499763) (lf 499763)) (node (lf 1549287205854838808) (lf 8265060173910305767468) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 16577880247) (lf 107761266884616) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 548875) (lf 16577667257) (lf 747672313524437000) (lf 548875)) (node (lf 999886538786652302) (lf 900827138058944536) (lf 8707908129171172032550) (lf 999886538786652302)) (node (lf 4362575925) (lf 954873081829589008) (lf 4362575925) (lf 4362575925)) (node (lf 14564270233) (lf 7896026214343152943150) (lf 14564270233) (lf 14564270233))) (node (node (lf 22541129293831) (lf 3277077) (lf 7305658327697637818380) (lf 22541129293831)) (node (lf 101716168335497) (lf 1144006675268616232) (lf 101716168335497) (lf 101716168335497)) (node (lf 1630279) (lf 7527091320773662916632) (lf 1630279) (lf 1630279)) (node (lf 123709823844560) (lf 1144030865799495734) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 96217938911371) (lf 3195205) (lf 7674737328758622568468) (lf 96217938911371)) (node (lf 12953444497) (lf 1008913531129298998) (lf 12953444497) (lf 12953444497)) (node (lf 59928820162573) (lf 7527091324072197799966) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577781959) (lf 10403037198) (lf 16577781959) (lf 16577781959))) (node (node (lf 87421443301511) (lf 3252619) (lf 135253084520516) (lf 87421443301511)) (node (lf 101717107859607) (lf 8264825971336519286800) (lf 101717107859607) (lf 101717107859607)) (node (lf 8929188018558074372242) (lf 954875282463490088) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1958121) (lf 1044942876092203076) (lf 1958121) (lf 1958121)))) (node (node (node (lf 1335443) (lf 16376365244) (lf 8560226073697495678984) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 878296495940796446) (lf 7969930296323065118788) (lf 88255274378863047984037892)) (node (lf 4228309039) (lf 6715326495137909162008) (lf 4228309039) (lf 4228309039)) (node (lf 1728715) (lf 1008922876441264174) (lf 1728715) (lf 1728715))) (node (node (lf 110511187370117) (lf 3473695) (lf 90169483231246) (lf 110511187370117)) (node (lf 11611234443) (lf 116559775817772) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453641) (lf 7896125281440327368728) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925351) (lf 8265105220901695832128) (lf 1925351) (lf 1925351))) (node (node (lf 1225023080250851336) (lf 3359055) (lf 135249997512726) (lf 1225023080250851336)) (node (lf 16308936883) (lf 918844286085726280) (lf 16308936883) (lf 16308936883)) (node (lf 121509793800333) (lf 954875281792401438) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638012073) (lf 1044920335634071572) (lf 15638012073) (lf 15638012073))) (node (node (lf 13745439023113) (lf 3244417) (lf 13959692368) (lf 13745439023113)) (node (lf 31339772813353) (lf 6715371526736136437776) (lf 31339772813353) (lf 31339772813353)) (node (lf 65426915254355) (lf 9371729710346070769708) (lf 65426915254355) (lf 65426915254355)) (node (lf 204517015437412) (lf 5460866824533992112136) (lf 204517015437412) (lf 204517015437412)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 5534689831825006821388) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 918841536971112478) (lf 8560262136579375169606) (lf 88859811084653856798556166)) (node (lf 1581121) (lf 7895963151853741735960) (lf 1581121) (lf 1581121)) (node (lf 794719) (lf 7527172400960118521908) (lf 794719) (lf 794719))) (node (node (lf 13624270987) (lf 3391789) (lf 7969876223440722624526) (lf 13624270987)) (node (lf 11611234469) (lf 900815587818102830) (lf 11611234469) (lf 11611234469)) (node (lf 119310502125765) (lf 954855490582806558) (lf 119310502125765) (lf 119310502125765)) (node (lf 7852564549) (lf 9371909871923351961676) (lf 7852564549) (lf 7852564549))) (node (node (lf 14161191059) (lf 3473755) (lf 107763145932836) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 1008918473160097859) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12322920488879407022094) (lf 7895981175048344272936) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 1639370194860736556) (lf 13959913552) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 101715094462613) (lf 819744752043212816) (lf 16509829238) (lf 101715094462613)) (node (lf 101717107875993) (lf 8264916043329066860560) (lf 101717107875993) (lf 101717107875993)) (node (lf 135804116066455) (lf 7527136367765052981292) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443547861) (lf 9076464691784659927048) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 2617434119) (lf 3260681) (lf 101164465455116) (lf 2617434119)) (node (lf 57727112241189) (lf 878297596123529256) (lf 8781713147352444665944) (lf 57727112241189)) (node (lf 1663171) (lf 7379481339386699038744) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 7527136373262611120182) (lf 1843297) (lf 1843297))) (node (node (lf 918813498284261508) (lf 3211577) (lf 108861583835156) (lf 918813498284261508)) (node (lf 11142328850567594852366) (lf 116560313475124) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119311039013001) (lf 7084333437505344225310) (lf 119311039013001) (lf 119311039013001)) (node (lf 7986815079) (lf 972862740790706184) (lf 7986815079) (lf 7986815079))) (node (node (lf 810731505810817156) (lf 3309929) (lf 130853024677926) (lf 810731505810817156)) (node (lf 1499191) (lf 1144031961552699459) (lf 1499191) (lf 1499191)) (node (lf 15101206733) (lf 7379517376979811090472) (lf 15101206733) (lf 15101206733)) (node (lf 8523735143) (lf 972867689868099620) (lf 8523735143) (lf 8523735143))) (node (node (lf 1269907) (lf 1008895936393117712) (lf 9076770951952484466724) (lf 1269907)) (node (lf 516139) (lf 8264952072126085890064) (lf 516139) (lf 516139)) (node (lf 119311441764553) (lf 1144030865128407084) (lf 119311441764553) (lf 119311441764553)) (node (lf 16577781975) (lf 127552476479496) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 1106053) (lf 15638143161) (lf 8560117987306438590472) (lf 1106053)) (node (lf 303139) (lf 116558433640472) (lf 7305793459875714990136) (lf 303139)) (node (lf 499765) (lf 8265060158517142978576) (lf 499765) (lf 499765)) (node (lf 761931) (lf 954868685796278318) (lf 761931) (lf 761931))) (node (node (lf 40134926016521) (lf 3326231) (lf 7674728317161321299980) (lf 40134926016521)) (node (lf 11342749833) (lf 810742501865848876) (lf 11342749833) (lf 11342749833)) (node (lf 1035945575462789314) (lf 9371765728147973521432) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 827459) (lf 7527172407557188288576) (lf 827459) (lf 827459))) (node (node (lf 783705509597364358) (lf 3342661) (lf 8560226080294565445652) (lf 783705509597364358)) (node (lf 12953428113) (lf 918839882200670272) (lf 12953428113) (lf 12953428113)) (node (lf 100344827885064449117683724) (lf 9371765731446508404766) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1908841) (lf 882790748645785614) (lf 1908841) (lf 1908841))) (node (node (lf 118209782161559) (lf 3449251) (lf 127556637229126) (lf 118209782161559)) (node (lf 135801968418967) (lf 6420178585559972954128) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311307415701) (lf 1008922876038610984) (lf 119311307415701) (lf 119311307415701)) (node (lf 1941713) (lf 1044943975603830854) (lf 1941713) (lf 1941713)))) (node (node (node (lf 872488965) (lf 70927023792239) (lf 9076770936559321677832) (lf 872488965)) (node (lf 125906229469349) (lf 810737553727979550) (lf 936856483223175236) (lf 125906229469349)) (node (lf 8523341871) (lf 954849992621932568) (lf 8523341871) (lf 8523341871)) (node (lf 1810525) (lf 7084369478396991160372) (lf 1810525) (lf 1810525))) (node (node (lf 110512261243017) (lf 3195173) (lf 108861181181966) (lf 110512261243017)) (node (lf 8633859947400709554314) (lf 1008900885470511148) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933703852101) (lf 1008922874964869144) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925283) (lf 7896125307828606435400) (lf 1925283) (lf 1925283))) (node (node (lf 9731956873) (lf 3490127) (lf 7674674279463350894614) (lf 9731956873)) (node (lf 8929043885775664726162) (lf 116561654906947) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707800064226900869260) (lf 963886879093735454) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040960235) (lf 882790749182656534) (lf 16040960235) (lf 16040960235))) (node (node (lf 48929945346057) (lf 878288798419763216) (lf 14496563288) (lf 48929945346057)) (node (lf 31339772715033) (lf 954855489643282448) (lf 31339772715033) (lf 31339772715033)) (node (lf 47834326425623) (lf 954862088592195628) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007283) (lf 6789032397843495747592) (lf 2007283) (lf 2007283)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 6789068428839538032652) (lf 13221601413)) (node (lf 100617059360903) (lf 963857187447529502) (lf 9076843028238220197958) (lf 100617059360903)) (node (lf 1441222253865320508) (lf 6641602569237720039448) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 8523604055) (lf 9371846808334429126708) (lf 8523604055) (lf 8523604055))) (node (node (lf 5167489035) (lf 3522861) (lf 8560262105793049591822) (lf 5167489035)) (node (lf 15906218149) (lf 116559910035502) (lf 15906218149) (lf 15906218149)) (node (lf 128107132035271) (lf 6420241643651337650206) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443580645) (lf 1144037464882528352) (lf 16443580645) (lf 16443580645))) (node (node (lf 1220629) (lf 3375457) (lf 127554355527716) (lf 1220629)) (node (lf 103916265447589) (lf 1144026468625399884) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510223437) (lf 7379481348182792060968) (lf 6510223437) (lf 6510223437)) (node (lf 15906726093) (lf 15973179502) (lf 15906726093) (lf 15906726093))) (node (node (lf 119309428007063) (lf 864770297789153296) (lf 8707610890496253411364) (lf 119309428007063)) (node (lf 12953526453) (lf 7379481334988652527632) (lf 12953526453) (lf 12953526453)) (node (lf 9076770979996205891734) (lf 9371810775139363586092) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826975260727) (lf 7674521149379438624776) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 10134560903) (lf 3195149) (lf 118756651761676) (lf 10134560903)) (node (lf 31338833158153) (lf 864783498371137576) (lf 31338833158153) (lf 31338833158153)) (node (lf 11953832472922519257092) (lf 8264925054926368129048) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 12986944728738600517712) (lf 9371810780636921724982) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 918828891648401540) (lf 3473723) (lf 129752305074196) (lf 918828891648401540)) (node (lf 12819226791) (lf 963869282075697204) (lf 12819226791) (lf 12819226791)) (node (lf 7969930299079227113608) (lf 8264925058224903012382) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449927751) (lf 1107970729612066824) (lf 7449927751) (lf 7449927751))) (node (node (lf 954862087049461892) (lf 3260781) (lf 108863999754296) (lf 954862087049461892)) (node (lf 65424767508519) (lf 1144037463741677664) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709085524113) (lf 9371765736944066543656) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114718443) (lf 891803996086911014) (lf 17114718443) (lf 17114718443))) (node (node (lf 156136825651212) (lf 1144021517400522768) (lf 8781713118765142343716) (lf 156136825651212)) (node (lf 1564861) (lf 7527091316375616405520) (lf 1564861) (lf 1564861)) (node (lf 15101272279) (lf 6715425586424339398702) (lf 15101272279) (lf 15101272279)) (node (lf 140204310421687) (lf 135249057988616) (lf 140204310421687) (lf 140204310421687))))) (node (node (node (node (lf 1597573) (lf 1108019664322756792) (lf 7969876220142187741192) (lf 1597573)) (node (lf 1351843) (lf 1008913529116033048) (lf 936849886153408568) (lf 1351843)) (node (lf 12685058221) (lf 1144030863249358864) (lf 12685058221) (lf 12685058221)) (node (lf 12765696389844770111562) (lf 7527172397661583638574) (lf 12765696389844770111562) (lf 12765696389844770111562))) (node (node (lf 79791760605864921497911300) (lf 3391773) (lf 7969930265536739541004) (lf 79791760605864921497911300)) (node (lf 128104447385737) (lf 864785697394393132) (lf 128104447385737) (lf 128104447385737)) (node (lf 1035945575395639430) (lf 7896071238244798824472) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 876611) (lf 9371846814931498893376) (lf 876611) (lf 876611))) (node (node (lf 1187857) (lf 3293511) (lf 91269531746326) (lf 1187857)) (node (lf 1581225) (lf 116561117995072) (lf 1581225) (lf 1581225)) (node (lf 114912724082885) (lf 7896071241543333707806) (lf 114912724082885) (lf 114912724082885)) (node (lf 13282128667113555558440) (lf 1098963530759962638) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 118209782210711) (lf 3359103) (lf 135253218738246) (lf 118209782210711)) (node (lf 7010591510958326464662) (lf 7526983229984559317008) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834406084) (lf 9371954888128416448552) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986913395) (lf 108860242092102) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1409392645) (lf 140204243271902) (lf 8781713103371979554824) (lf 1409392645)) (node (lf 6641602578041397330052) (lf 819741998096760862) (lf 972885280242204740) (lf 6641602578041397330052)) (node (lf 12953575583) (lf 6346436649659320827928) (lf 12953575583) (lf 12953575583)) (node (lf 15101305045) (lf 8264961099116549947444) (lf 15101305045) (lf 15101305045))) (node (node (lf 7379454317793297612932) (lf 3326245) (lf 129751902421006) (lf 7379454317793297612932)) (node (lf 59927477723173) (lf 1144008871808360492) (lf 59927477723173) (lf 59927477723173)) (node (lf 48933166948361) (lf 9371954879332323426328) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876069) (lf 1008922878186094664) (lf 1876069) (lf 1876069))) (node (node (lf 14026940557) (lf 3424599) (lf 7674737329858134196246) (lf 14026940557)) (node (lf 64324987412517) (lf 1144024264971190339) (lf 64324987412517) (lf 64324987412517)) (node (lf 7449747531) (lf 9371909846634584522782) (lf 7449747531) (lf 7449747531)) (node (lf 16040943787) (lf 1071941933532561430) (lf 16040943787) (lf 16040943787))) (node (node (lf 48932092846101) (lf 774708755769425936) (lf 15570305128) (lf 48932092846101)) (node (lf 35737953443865) (lf 6420241635954756255760) (lf 35737953443865) (lf 35737953443865)) (node (lf 103367511432038939215151126) (lf 7084369473998944649260) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443662517) (lf 81372987424776) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 7231862348606289805445) (lf 3449251) (lf 7969660049559096819724) (lf 7231862348606289805445)) (node (lf 6715398561535624495238) (lf 1008895937332641822) (lf 8707836094666878156880) (lf 6715398561535624495238)) (node (lf 106115624304824) (lf 7527046284777389129752) (lf 106115624304824) (lf 106115624304824)) (node (lf 8523603999) (lf 9371864822732938641460) (lf 8523603999) (lf 8523603999))) (node (node (lf 5167751181) (lf 3506479) (lf 7231799298206673846292) (lf 5167751181)) (node (lf 130303739076749) (lf 1144009973803499566) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147913) (lf 7379472335485979164702) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676933) (lf 698140414741495816) (lf 15906676933) (lf 15906676933))) (node (node (lf 10182836929063844724740) (lf 3514795) (lf 11006902308) (lf 10182836929063844724740)) (node (lf 134702859460757) (lf 117661972848726) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510223377) (lf 9371729708147047514152) (lf 6510223377) (lf 6510223377)) (node (lf 1941709) (lf 16509788278) (lf 1941709) (lf 1941709))) (node (node (lf 119309428007049) (lf 918823943845543952) (lf 7305793448880598712356) (lf 119309428007049)) (node (lf 12953526425) (lf 8264925050528321617936) (lf 12953526425) (lf 12953526425)) (node (lf 53332287348809) (lf 8265042159511796252716) (lf 53332287348809) (lf 53332287348809)) (node (lf 13798700558169410289718) (lf 675614719486377992) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 11208351879) (lf 3375377) (lf 134149814779916) (lf 11208351879)) (node (lf 10920724715757726105608) (lf 900827139132686376) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 125907840344261) (lf 7379508360984463310872) (lf 125907840344261) (lf 125907840344261)) (node (lf 12987084341976316444752) (lf 8265042165009354391606) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 3154255887) (lf 3375425) (lf 6789140490831622602772) (lf 3154255887)) (node (lf 131403384971407) (lf 864791194952532022) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560262142083443753096) (lf 7379508364282998194206) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 6912794663) (lf 882790748511567884) (lf 6912794663) (lf 6912794663))) (node (node (lf 47830836387863) (lf 3482023) (lf 134152767569976) (lf 47830836387863)) (node (lf 93694038668630720082395158) (lf 6420151563962208682000) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728595) (lf 7896071247040891846696) (lf 1728595) (lf 1728595)) (node (lf 17114718383) (lf 1044926383417786406) (lf 17114718383) (lf 17114718383))) (node (node (lf 1288063580368977934) (lf 756694357796782104) (lf 828753599491670054) (lf 1288063580368977934)) (node (lf 1564851) (lf 9371765723749927010320) (lf 1564851) (lf 1564851)) (node (lf 123709622493385) (lf 954862088726413358) (lf 123709622493385) (lf 123709622493385)) (node (lf 140204310192311) (lf 7969732104954111623176) (lf 140204310192311) (lf 140204310192311)))))) (node (node (node (node (node (lf 286727) (lf 16577896633) (lf 7969741112153366380552) (lf 286727)) (node (lf 105014031999119) (lf 864774695835664408) (lf 936839990548758566) (lf 105014031999119)) (node (lf 1400987) (lf 8265006115321614434320) (lf 1400987) (lf 1400987)) (node (lf 14564368537) (lf 7379517380278345973806) (lf 14564368537) (lf 14564368537))) (node (node (lf 7305658333200028598407) (lf 3178773) (lf 8781388846397831544844) (lf 7305658333200028598407)) (node (lf 12416524455) (lf 963877533915988008) (lf 12416524455) (lf 12416524455)) (node (lf 8412634141899923931268) (lf 9371756720948718764056) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709958095064) (lf 9371864823832450269238) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 96216999387275) (lf 3522881) (lf 7674728321559367811092) (lf 96216999387275)) (node (lf 11745468561) (lf 116560446906422) (lf 11745468561) (lf 11745468561)) (node (lf 1679437) (lf 9371756724247253647390) (lf 1679437) (lf 1679437)) (node (lf 16577847527) (lf 76974404886540) (lf 16577847527) (lf 16577847527))) (node (node (lf 84023517546404981246148614) (lf 3309941) (lf 118760409858116) (lf 84023517546404981246148614)) (node (lf 101717107957911) (lf 7526956208386795044880) (lf 101717107957911) (lf 101717107957911)) (node (lf 16309215443) (lf 7896107275837910876200) (lf 16309215443) (lf 16309215443)) (node (lf 16040960209) (lf 891820488761327684) (lf 16040960209) (lf 16040960209)))) (node (node (node (lf 1204363) (lf 16443482301) (lf 8560181037701221892104) (lf 1204363)) (node (lf 29140078370853) (lf 878294296917508126) (lf 9002902928456405270596) (lf 29140078370853)) (node (lf 4362592303) (lf 6346391613663047041048) (lf 4362592303) (lf 4362592303)) (node (lf 1827027) (lf 8265060175009817395246) (lf 1827027) (lf 1827027))) (node (node (lf 110512261111943) (lf 3359007) (lf 8707836057283482812428) (lf 110512261111943)) (node (lf 1400875) (lf 918828892922937388) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 7896107267041817853976) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990885) (lf 963886881375436864) (lf 1990885) (lf 1990885))) (node (node (lf 1224988445433233416) (lf 3457357) (lf 127553416003606) (lf 1224988445433233416)) (node (lf 3691421747) (lf 1144019869408149568) (lf 3691421747) (lf 3691421747)) (node (lf 121510062301381) (lf 7896107270340352737310) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638241481) (lf 747682760227078164) (lf 15638241481) (lf 15638241481))) (node (node (lf 7896026205551489900678) (lf 3506559) (lf 130855843250256) (lf 7896026205551489900678)) (node (lf 9076653868811560468630) (lf 6346436645261274316816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002018649834291348) (lf 954858790057263148) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577880243) (lf 1071984265065775208) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4630814725) (lf 70927023611969) (lf 6051171644292049518604) (lf 4630814725)) (node (lf 1368103) (lf 900827138461597726) (lf 9002947965552190685254) (lf 1368103)) (node (lf 12819226783) (lf 7379454317788934766616) (lf 12819226783) (lf 12819226783)) (node (lf 1810637) (lf 7896071253637961613364) (lf 1810637) (lf 1810637))) (node (node (lf 9597722763) (lf 3326247) (lf 8707601871202370748430) (lf 9597722763)) (node (lf 11068532865973856059404) (lf 864786790463569966) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57730333745161) (lf 7084306415907579953182) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852630117) (lf 1008922878454530124) (lf 7852630117) (lf 7852630117))) (node (node (lf 10109185075051545919507) (lf 3342681) (lf 972859991474765846) (lf 10109185075051545919507)) (node (lf 64324987297813) (lf 963882476215304259) (lf 64324987297813) (lf 64324987297813)) (node (lf 12322920488879407054918) (lf 7379472340983537303592) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 1639370194860933196) (lf 12349300792) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 10330573028832560988168) (lf 810737552788455440) (lf 15972958318) (lf 10330573028832560988168)) (node (lf 12416639157) (lf 7527046280379342618640) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415303) (lf 8264961094718503436332) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443547861) (lf 7969660047360073564168) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 4764803079) (lf 3178761) (lf 82472767504396) (lf 4764803079)) (node (lf 1384489) (lf 774711505823563816) (lf 8781713142954398154832) (lf 1384489)) (node (lf 680003) (lf 6641611576436974796824) (lf 680003) (lf 680003)) (node (lf 14967038111) (lf 9371909858729212428340) (lf 14967038111) (lf 14967038111))) (node (node (lf 112709673787525) (lf 3408183) (lf 91269397528596) (lf 112709673787525)) (node (lf 11142112669538808283150) (lf 900818892459933748) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 119310502109321) (lf 9371720695450234617886) (lf 119310502109321) (lf 119310502109321)) (node (lf 9003074085041038983332) (lf 882790748243132424) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 117108257235077) (lf 3178857) (lf 118758396592166) (lf 117108257235077)) (node (lf 9002839869819446395028) (lf 139652205404286) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12396644407632368042000) (lf 8264952085320225423400) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 15906480301) (lf 882795697320525860) (lf 15906480301) (lf 15906480301))) (node (node (lf 972878684850667656) (lf 116561319952400) (lf 9076689887159191650340) (lf 972878684850667656)) (node (lf 499755) (lf 7527082309176361648144) (lf 499755) (lf 499755)) (node (lf 12691792317210438467608) (lf 9371864818334892130348) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17114783975) (lf 108860778528776) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 286739) (lf 16443580633) (lf 7231952413996934955016) (lf 286739)) (node (lf 999903581552459926) (lf 918817891968114712) (lf 1044926381605847078) (lf 999903581552459926)) (node (lf 4362575917) (lf 9371846788543219826704) (lf 4362575917) (lf 4362575917)) (node (lf 8265118743802991411352) (lf 8264961095818015064110) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 40133315338247) (lf 3162391) (lf 7674593209172499939340) (lf 40133315338247)) (node (lf 128105521160359) (lf 1144021519011135528) (lf 128105521160359) (lf 128105521160359)) (node (lf 5839069255) (lf 954863186761662488) (lf 5839069255) (lf 5839069255)) (node (lf 843877) (lf 8265105215404137693238) (lf 843877) (lf 843877))) (node (node (lf 96217938911367) (lf 3227973) (lf 7969885233938512265236) (lf 96217938911367)) (node (lf 1581231) (lf 900825483422752832) (lf 1581231) (lf 1581231)) (node (lf 59928551661581) (lf 954863187164315678) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781927) (lf 738675560569667598) (lf 16577781927) (lf 16577781927))) (node (node (lf 100615985504407) (lf 3277175) (lf 13154385988) (lf 100615985504407)) (node (lf 135802102669479) (lf 9371630615761105649680) (lf 135802102669479) (lf 135802102669479)) (node (lf 117112149942421) (lf 8265060171711282511912) (lf 117112149942421) (lf 117112149942421)) (node (lf 1958097) (lf 1107993270875504708) (lf 1958097) (lf 1958097)))) (node (node (node (lf 1597587) (lf 15839494332) (lf 8707800026287440527368) (lf 1597587)) (node (lf 88255274414891845003001860) (lf 783715955963707422) (lf 8560226106682844512324) (lf 88255274414891845003001860)) (node (lf 4228309023) (lf 7084261376612771282968) (lf 4228309023) (lf 4228309023)) (node (lf 1728667) (lf 1144030865262624814) (lf 1728667) (lf 1728667))) (node (node (lf 92919001391241) (lf 3490079) (lf 91268994875406) (lf 92919001391241)) (node (lf 15772000427) (lf 116561320181804) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745223) (lf 8265060162915189489688) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892547) (lf 9371909865326282195008) (lf 1892547) (lf 1892547))) (node (node (lf 1225023080250834952) (lf 3408207) (lf 10067378198) (lf 1225023080250834952)) (node (lf 12282388627) (lf 918844280247222339) (lf 12282388627) (lf 12282388627)) (node (lf 130305886822541) (lf 7896125284738862252062) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638012073) (lf 1098963531162615828) (lf 15638012073) (lf 15638012073))) (node (node (lf 31337759301653) (lf 878285499884830736) (lf 127557845188696) (lf 31337759301653)) (node (lf 31339772813337) (lf 7084306408210998558736) (lf 31339772813337) (lf 31339772813337)) (node (lf 65426915254343) (lf 6715425585324827770924) (lf 65426915254343) (lf 65426915254343)) (node (lf 204517015437364) (lf 5534653800828964536328) (lf 204517015437364) (lf 204517015437364)))) (node (node (node (lf 13221568645) (lf 3195139) (lf 81373255860236) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 116559172583454) (lf 8707836089169320017990) (lf 88859811120682653817520134)) (node (lf 1441187619047702584) (lf 8264898033328603856920) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8523620447) (lf 954873084245508148) (lf 8523620447) (lf 8523620447))) (node (node (lf 7453250302387237781643) (lf 3440941) (lf 891790800135438350) (lf 7453250302387237781643)) (node (lf 15906218155) (lf 900827139535339566) (lf 15906218155) (lf 15906218155)) (node (lf 128106595147973) (lf 7895963155152276619294) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852564517) (lf 9371954907919625748556) (lf 7852564517) (lf 7852564517))) (node (node (lf 12013723795) (lf 3490139) (lf 108862657576996) (lf 12013723795)) (node (lf 93091568025198314593222676) (lf 1008918479804039244) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12322920488879004368910) (lf 8264916056523206393896) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 1639370194458083372) (lf 14496784472) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 119307280507029) (lf 819734301515366416) (lf 6789149506826970382372) (lf 119307280507029)) (node (lf 12416639145) (lf 9371720687753653223440) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571270) (lf 954868685662060588) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443547829) (lf 666607520231620616) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 4764917767) (lf 3293449) (lf 107761535320076) (lf 4764917767)) (node (lf 31338833174537) (lf 810740302842593320) (lf 1071975467160813656) (lf 31338833174537)) (node (lf 1728707) (lf 7527055291976643887128) (lf 1728707) (lf 1728707)) (node (lf 70925010313297) (lf 954868686333149238) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 7527046280383705464964) (lf 3359035) (lf 114359142055956) (lf 7527046280383705464964)) (node (lf 11142328850567594819598) (lf 116560312688692) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128107132035209) (lf 7527055295275178770462) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274567) (lf 1044920334828765192) (lf 7047274567) (lf 7047274567))) (node (node (lf 954846693886673028) (lf 3342697) (lf 135251071254566) (lf 954846693886673028)) (node (lf 31339772796967) (lf 1144031966183538774) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085556881) (lf 7527091329569755938856) (lf 123709085556881) (lf 123709085556881)) (node (lf 7449927727) (lf 1044925283906158628) (lf 7449927727) (lf 7449927727))) (node (node (lf 1269899) (lf 1008913528579162128) (lf 972867688056160292) (lf 1269899)) (node (lf 1007679) (lf 9371756716550672252944) (lf 1007679) (lf 1007679)) (node (lf 14564384981) (lf 8265105209906579554348) (lf 14564384981) (lf 14564384981)) (node (lf 16577781943) (lf 129751499767816) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1138821) (lf 135256306680024) (lf 8707691939896383438856) (lf 1138821)) (node (lf 319523) (lf 116561320017944) (lf 7674728341350577111096) (lf 319523)) (node (lf 499757) (lf 9371864802941729341456) (lf 499757) (lf 499757)) (node (lf 1007709) (lf 7896071250339426730030) (lf 1007709) (lf 1007709))) (node (node (lf 40134926082057) (lf 3408153) (lf 7969876222341210996748) (lf 40134926082057)) (node (lf 15637749925) (lf 810742495423397932) (lf 15637749925) (lf 15637749925)) (node (lf 963880284776317062) (lf 7379562404179991855128) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 827427) (lf 954873085050814528) (lf 827427) (lf 827427))) (node (node (lf 783713206245908618) (lf 3162439) (lf 8560262109091584475156) (lf 783713206245908618)) (node (lf 1581229) (lf 918841539252813888) (lf 1581229) (lf 1581229)) (node (lf 100344827939109294114947084) (lf 7379562407478526738462) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1621353597059760200) (lf 891797947900542990) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 100615985488019) (lf 3187075) (lf 129755660517446) (lf 100615985488019)) (node (lf 105015642742935) (lf 6641539514444890226704) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704738771093) (lf 1144030864859971624) (lf 134704738771093) (lf 134704738771093)) (node (lf 1908945) (lf 1044943973456347206) (lf 1908945) (lf 1908945)))) (node (node (node (lf 1409359877) (lf 115457138711704186634616894) (lf 972852294893371400) (lf 1409359877)) (node (lf 99517413499013) (lf 810734798842003486) (lf 8560262135479863541828) (lf 99517413499013)) (node (lf 8523341855) (lf 7895918115857467949080) (lf 8523341855) (lf 8523341855)) (node (lf 6510321741) (lf 7379517383576880857140) (lf 6510321741) (lf 6510321741))) (node (node (lf 6198790635083801870468) (lf 3227941) (lf 114358739402766) (lf 6198790635083801870468)) (node (lf 1417261) (lf 1008900880973979692) (lf 1417261) (lf 1417261)) (node (lf 57729796874309) (lf 1144030863786229784) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990851) (lf 8265060189303468556360) (lf 1990851) (lf 1990851))) (node (node (lf 114908697059465) (lf 3539279) (lf 7305793441184017317910) (lf 114908697059465)) (node (lf 1482805) (lf 116561655914568) (lf 1482805) (lf 1482805)) (node (lf 8707854109071898132620) (lf 1008922875367522334) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726091) (lf 891797948437413910) (lf 15906726091) (lf 15906726091))) (node (node (lf 48932092846103) (lf 756694357259911184) (lf 129757942218856) (lf 48932092846103)) (node (lf 35737953542185) (lf 7895963147455695224848) (lf 35737953542185) (lf 35737953542185)) (node (lf 65426780905495) (lf 7896017206044386557996) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662549) (lf 7969624018563054534664) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 11074183301) (lf 3318163) (lf 7231790286609372577804) (lf 11074183301)) (node (lf 127005875364007) (lf 963859941058854942) (lf 1062958372301406278) (lf 127005875364007)) (node (lf 1441222253865320504) (lf 6715389545532692463640) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 6376054815) (lf 954875283268796468) (lf 6376054815) (lf 6376054815))) (node (node (lf 3020038157) (lf 3359023) (lf 82473304375316) (lf 3020038157)) (node (lf 12684992653) (lf 116561320198190) (lf 12684992653) (lf 12684992653)) (node (lf 114912455614601) (lf 6641602572536254922782) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241477) (lf 698134917183275016) (lf 15638241477) (lf 15638241477))) (node (node (lf 3556941843) (lf 3408225) (lf 129753378816036) (lf 3556941843)) (node (lf 101716973625493) (lf 117661971955747) (lf 101716973625493) (lf 101716973625493)) (node (lf 5436448785) (lf 7527055300772736909352) (lf 5436448785) (lf 5436448785)) (node (lf 1941733) (lf 16375832692) (lf 1941733) (lf 1941733))) (node (node (lf 101715094446217) (lf 878307490117713936) (lf 747687706687225892) (lf 101715094446217)) (node (lf 101716973658265) (lf 7527055287578597376016) (lf 101716973658265) (lf 101716973658265)) (node (lf 9076798002144061472918) (lf 7527172396562072010796) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69826975031351) (lf 7969669054559328321544) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 11208302727) (lf 3244301) (lf 127552744914956) (lf 11208302727)) (node (lf 57728185999397) (lf 878307491728326696) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681079912863791333380) (lf 9371729699350954491928) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12987084341976450695256) (lf 7527172402059630149686) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 1171471) (lf 3506491) (lf 130851816718356) (lf 1171471)) (node (lf 11745419407) (lf 1008905283517022260) (lf 11745419407) (lf 11745419407)) (node (lf 8560226109437932765320) (lf 9371729702649489375262) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449927719) (lf 698139315498287116) (lf 7449927719) (lf 7449927719))) (node (node (lf 954862087250813060) (lf 3309933) (lf 114361557975096) (lf 954862087250813060)) (node (lf 65424767508503) (lf 5829855753602429288464) (lf 65424767508503) (lf 65424767508503)) (node (lf 14027399313) (lf 7379562412976084877352) (lf 14027399313) (lf 14027399313)) (node (lf 16040943791) (lf 891803993939427366) (lf 16040943791) (lf 16040943791))) (node (node (lf 1279072875734794252) (lf 734173610880778264) (lf 1062939680603734052) (lf 1279072875734794252)) (node (lf 1548467) (lf 954863186224791568) (lf 1548467) (lf 1548467)) (node (lf 123709622509721) (lf 7084360467899201519662) (lf 123709622509721) (lf 123709622509721)) (node (lf 135805995245751) (lf 9127854088) (lf 135805995245751) (lf 135805995245751))))) (node (node (node (node (lf 1138823) (lf 135255501242552) (lf 8560172030501967134728) (lf 1138823)) (node (lf 1368227) (lf 1143997876692082712) (lf 8707908139066776682552) (lf 1368227)) (node (lf 1548469) (lf 8265105194513416765456) (lf 1548469) (lf 1548469)) (node (lf 1827037) (lf 954873083842854958) (lf 1827037) (lf 1827037))) (node (node (lf 79791760605869319544422404) (lf 3440925) (lf 8560226075896518934540) (lf 79791760605869319544422404)) (node (lf 12416524425) (lf 864785690951942188) (lf 12416524425) (lf 12416524425)) (node (lf 1646665) (lf 8265006119719660945432) (lf 1646665) (lf 1646665)) (node (lf 942147) (lf 954875284074102848) (lf 942147) (lf 942147))) (node (node (lf 9346855575561) (lf 3342663) (lf 101165136543766) (lf 9346855575561)) (node (lf 1384593) (lf 116561320345664) (lf 1384593) (lf 1384593)) (node (lf 130306155323595) (lf 8265006123018195828766) (lf 130306155323595) (lf 130306155323595)) (node (lf 1621353597059530792) (lf 1107970730014720014) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 6715326495144419672198) (lf 3383707) (lf 13288603718) (lf 6715326495144419672198)) (node (lf 9076653869361651925158) (lf 954849992085061648) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8117540287063797563540) (lf 6641611587432091074604) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852679219) (lf 1044949473161969744) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 2483134469) (lf 140204243271870) (lf 1062924287440945160) (lf 2483134469)) (node (lf 8412526040113757855906) (lf 878301993499017246) (lf 9076843027138708570180) (lf 8412526040113757855906)) (node (lf 17114341567) (lf 6420223625954293252120) (lf 17114341567) (lf 17114341567)) (node (lf 15101305037) (lf 9371765743541136310324) (lf 15101305037) (lf 15101305037))) (node (node (lf 7379454317793767399558) (lf 3162407) (lf 130851414065166) (lf 7379454317793767399558)) (node (lf 59926403915789) (lf 810743601377476654) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259970569) (lf 6346436652957855711262) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315726437) (lf 1144030867007455304) (lf 7315726437) (lf 7315726437))) (node (node (lf 14026940553) (lf 3473751) (lf 8560181045397803286550) (lf 14026940553)) (node (lf 31339638464533) (lf 1144024269602144328) (lf 31339638464533) (lf 31339638464533)) (node (lf 7449747527) (lf 9371954882630858309662) (lf 7449747527) (lf 7449747527)) (node (lf 1071986469458493610) (lf 1098963531296833558) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 48932092846089) (lf 774698305241579536) (lf 130857722298476) (lf 48932092846089)) (node (lf 11511025036863824265240) (lf 6641602564839673528336) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 103367511432038939215052822) (lf 7379517379178834346028) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 134706483601589) (lf 6051198663690790535176) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 1105927) (lf 3482023) (lf 8559955859918876213260) (lf 1105927)) (node (lf 8486322024707362447522) (lf 1008913529518686238) (lf 8781623070961850581072) (lf 8486322024707362447522)) (node (lf 1597507) (lf 954857689203441688) (lf 1597507) (lf 1597507)) (node (lf 15101321431) (lf 963886880570130484) (lf 15101321431) (lf 15101321431))) (node (node (lf 81000834017446539126980612) (lf 3522863) (lf 7305586274501646270484) (lf 81000834017446539126980612)) (node (lf 8707709974640019669132) (lf 819754099167117364) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311039013061) (lf 7527046288075924013086) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906676901) (lf 10402988040) (lf 15906676901) (lf 15906676901))) (node (node (lf 99516071190675) (lf 3539297) (lf 101166210285606) (lf 99516071190675)) (node (lf 134702322458773) (lf 123159530176579) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750395977) (lf 7084360464600666636328) (lf 53331750395977) (lf 53331750395977)) (node (lf 1941677) (lf 1269888) (lf 1941677) (lf 1941677))) (node (node (lf 828746454143238280) (lf 918813493921603600) (lf 7969876235535350530084) (lf 828746454143238280)) (node (lf 12416524441) (lf 9371729694952907980816) (lf 12416524441) (lf 12416524441)) (node (lf 53332287348761) (lf 9371846803936382615596) (lf 53332287348761) (lf 53332287348761)) (node (lf 13798732086115580952630) (lf 90169080578056) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 13355835527) (lf 3408145) (lf 135249326424076) (lf 13355835527)) (node (lf 11342766245) (lf 918826693899681832) (lf 11342766245) (lf 11342766245)) (node (lf 117111478853765) (lf 7527082313574408159256) (lf 117111478853765) (lf 117111478853765)) (node (lf 123710025179345) (lf 9371846809433940754486) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 25840603750411) (lf 3408193) (lf 7231952420594004721684) (lf 25840603750411)) (node (lf 131403384938639) (lf 864791188510081078) (lf 131403384938639) (lf 131403384938639)) (node (lf 630859) (lf 7527082316872943042590) (lf 630859) (lf 630859)) (node (lf 16040927463) (lf 972862741059141644) (lf 16040927463) (lf 16040927463))) (node (node (lf 47832447000599) (lf 3178869) (lf 135252279214136) (lf 47832447000599)) (node (lf 93696104730989123407855654) (lf 6641512492847125954576) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7718232147) (lf 8265006128515753967656) (lf 7718232147) (lf 7718232147)) (node (lf 140203773485231) (lf 1071947981182058534) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1288081172555022350) (lf 774708756306296856) (lf 7969876236634862157862) (lf 1288081172555022350)) (node (lf 1564843) (lf 7379562399781945344016) (lf 1564843) (lf 1564843)) (node (lf 15101272277) (lf 7896017207143898185774) (lf 15101272277) (lf 15101272277)) (node (lf 135805189939383) (lf 8560027915313891016712) (lf 135805189939383) (lf 135805189939383)))))) (node (node (node (node (node (lf 548871) (lf 16577798361) (lf 8560036922513145774088) (lf 548871)) (node (lf 122606218043535) (lf 878307490654584856) (lf 8560262118987189125158) (lf 122606218043535)) (node (lf 855787295240175770) (lf 9371810759746200797200) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15101272265) (lf 7527091332868290822190) (lf 15101272265) (lf 15101272265))) (node (node (lf 1122313) (lf 3195157) (lf 9076536751577721241612) (lf 1122313)) (node (lf 11342766217) (lf 1008898686447255592) (lf 11342766217) (lf 11342766217)) (node (lf 8412670170696942895236) (lf 7084369463003828371480) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123709958095056) (lf 963886880704348214) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 87420906365063) (lf 3547567) (lf 7969876226739257507860) (lf 87420906365063)) (node (lf 1433773) (lf 116561320263734) (lf 1433773) (lf 1433773)) (node (lf 59928820162629) (lf 7084369466302363254814) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911047) (lf 698139315632504846) (lf 16040911047) (lf 16040911047))) (node (node (lf 87421443301523) (lf 3211639) (lf 127556503011396) (lf 87421443301523)) (node (lf 105015777091751) (lf 954846693550129168) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430134419) (lf 8265042157312772997160) (lf 14430134419) (lf 14430134419)) (node (lf 1958125) (lf 891820486613844036) (lf 1958125) (lf 1958125)))) (node (node (node (lf 1335435) (lf 16376496348) (lf 891787501600555016) (lf 1335435)) (node (lf 55528894341157) (lf 774708756708950046) (lf 9076689904751377694788) (lf 55528894341157)) (node (lf 4362592287) (lf 6420178589958019465240) (lf 4362592287) (lf 4362592287)) (node (lf 1827019) (lf 9371864819434403758126) (lf 1827019) (lf 1827019))) (node (node (lf 84122371432581) (lf 3408159) (lf 81373390077966) (lf 84122371432581)) (node (lf 3154485291) (lf 918841537910636588) (lf 3154485291) (lf 3154485291)) (node (lf 48933703852103) (lf 8265042148516679974936) (lf 48933703852103) (lf 48933703852103)) (node (lf 1876163) (lf 1008922877649223744) (lf 1876163) (lf 1876163))) (node (node (lf 10035389073414974177288) (lf 3490125) (lf 130851950936086) (lf 10035389073414974177288)) (node (lf 12282405043) (lf 1144019866924638272) (lf 12282405043) (lf 12282405043)) (node (lf 130306155323589) (lf 8265042151815214858270) (lf 130306155323589) (lf 130306155323589)) (node (lf 1908937) (lf 882790749048438804) (lf 1908937) (lf 1908937))) (node (node (lf 7896026205551422750854) (lf 3539327) (lf 134154378182736) (lf 7896026205551422750854)) (node (lf 1515577) (lf 6420223621556246741008) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 7895990184446622285868) (lf 1761367) (lf 1761367)) (node (lf 1108019665060905138) (lf 1108013062084804712) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 9463472261) (lf 211114890608704) (lf 6124958620587021942796) (lf 9463472261)) (node (lf 30239724216359) (lf 918823944785068062) (lf 9076734941847163109446) (lf 30239724216359)) (node (lf 17114325167) (lf 7527028270378879615000) (lf 17114325167) (lf 17114325167)) (node (lf 1826911) (lf 8265006135112823734324) (lf 1826911) (lf 1826911))) (node (node (lf 13624254603) (lf 3457321) (lf 8707610878401625505806) (lf 13624254603)) (node (lf 90673421238057828838834188) (lf 878307492130979886) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 99135164195684672269221896) (lf 7379454321087469649950) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315693637) (lf 1144030867275890764) (lf 7315693637) (lf 7315693637))) (node (node (lf 10134659219) (lf 3359067) (lf 91270471270436) (lf 10134659219)) (node (lf 93089501971846011145191444) (lf 963882483530252364) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12322848423588385046542) (lf 7527046293573482151976) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 1639370194860933164) (lf 13154607172) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10330573028832560971784) (lf 810727102260609040) (lf 135256305746036) (lf 10330573028832560971784)) (node (lf 106115288719513) (lf 954857688666570768) (lf 106115288719513) (lf 106115288719513)) (node (lf 119311441649815) (lf 9371765739143089799212) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443547829) (lf 8559955857719852957704) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1543626759) (lf 3211529) (lf 90169349013516) (lf 1543626759)) (node (lf 31338833174565) (lf 878296496611885096) (lf 1098992666878574672) (lf 31338833174565)) (node (lf 1614019) (lf 6715398552731947221016) (lf 1614019) (lf 1614019)) (node (lf 17114587295) (lf 9371954894725486215220) (lf 17114587295) (lf 17114587295))) (node (node (lf 112711552868493) (lf 3424567) (lf 101165002326036) (lf 112711552868493)) (node (lf 11142328850567594852390) (lf 900818886352986164) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128106595131529) (lf 6641611579735509680158) (lf 128106595131529) (lf 128106595131529)) (node (lf 1892455) (lf 891797947497889800) (lf 1892455) (lf 1892455))) (node (node (lf 117110136316053) (lf 3211625) (lf 127554489745446) (lf 117110136316053)) (node (lf 9002857884217955877012) (lf 1144031961552699427) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14027432137) (lf 9371756729744811786280) (lf 14027432137) (lf 14027432137)) (node (lf 1957999) (lf 891802896575283236) (lf 1957999) (lf 1957999))) (node (node (lf 972878684850651272) (lf 963849490866397200) (lf 891802894763343908) (lf 972878684850651272)) (node (lf 1007677) (lf 954862086713147408) (lf 1007677) (lf 1007677)) (node (lf 1549291054346862616) (lf 963886880033259564) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 17114783959) (lf 114358336749576) (lf 17114783959) (lf 17114783959))))) (node (node (node (node (lf 548883) (lf 16443580601) (lf 7305739390291907379208) (lf 548883)) (node (lf 999903581552459918) (lf 918841536568459288) (lf 8781713119864653971494) (lf 999903581552459918)) (node (lf 532541) (lf 954875280852877328) (lf 532541) (lf 532541)) (node (lf 778333) (lf 9371765740242601426990) (lf 778333) (lf 778333))) (node (node (lf 22541666230281) (lf 3277079) (lf 8781397853597086302220) (lf 22541666230281)) (node (lf 128104447402121) (lf 783720904101576748) (lf 128104447402121) (lf 128104447402121)) (node (lf 98531217821732469624815622) (lf 7896026202248525037592) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 876645) (lf 9371909859828724056118) (lf 876645) (lf 876645))) (node (node (lf 6420178585566483398790) (lf 3260741) (lf 8560181044298291658772) (lf 6420178585566483398790)) (node (lf 1433745) (lf 900827140743299136) (lf 1433745) (lf 1433745)) (node (lf 100344827939109294114947140) (lf 7896026205547059920926) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15503777959) (lf 747682759824424974) (lf 15503777959) (lf 15503777959))) (node (node (lf 118208171548823) (lf 3309943) (lf 114362497499206) (lf 118208171548823)) (node (lf 135802102669463) (lf 6198817656675055681552) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510599237829) (lf 9371864816135868874792) (lf 121510599237829) (lf 121510599237829)) (node (lf 15906709713) (lf 107760730464324) (lf 15906709713) (lf 15906709713)))) (node (node (node (lf 7158066364012550996100) (lf 134156258083004) (lf 936823497874341896) (lf 7158066364012550996100)) (node (lf 99517413531813) (lf 783713201077731358) (lf 8707800059272789360708) (lf 99517413531813)) (node (lf 8523341879) (lf 7379409281792660979736) (lf 8523341879) (lf 8523341879)) (node (lf 1663131) (lf 9371909855430677545006) (lf 1663131) (lf 1663131))) (node (node (lf 110511187435657) (lf 3522847) (lf 101164599672846) (lf 110511187435657)) (node (lf 11745452171) (lf 963864884028997667) (lf 11745452171) (lf 11745452171)) (node (lf 48933166964745) (lf 9371864807339775852568) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892515) (lf 9371954901322555981888) (lf 1892515) (lf 1892515))) (node (node (lf 79724190736521) (lf 3440975) (lf 7969732112650693017622) (lf 79724190736521)) (node (lf 16308953267) (lf 918844288233209928) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898132676) (lf 8265060166213724373022) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1925227) (lf 1107970730417373204) (lf 1925227) (lf 1925227))) (node (node (lf 48929945346069) (lf 734173610343907344) (lf 130856380121176) (lf 48929945346069)) (node (lf 35737953558569) (lf 7379454313390888255504) (lf 35737953558569) (lf 35737953558569)) (node (lf 48934106488855) (lf 7084360466799689891884) (lf 48934106488855) (lf 48934106488855)) (node (lf 1675403390463279156) (lf 76974940848136) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 6051198665889813790732) (lf 10000375941)) (node (lf 100617059377319) (lf 116558836293662) (lf 972886379753832518) (lf 100617059377319)) (node (lf 11806492703664705601592) (lf 9371702677753190219800) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6510338079) (lf 7896107282434980642868) (lf 6510338079) (lf 6510338079))) (node (node (lf 1155085) (lf 3457325) (lf 7969930266636251168782) (lf 1155085)) (node (lf 12684992677) (lf 918829992434565166) (lf 12684992677) (lf 12684992677)) (node (lf 110514274869385) (lf 8264898036627138740254) (lf 110514274869385) (lf 110514274869385)) (node (lf 6778560549) (lf 1008923978503028822) (lf 6778560549) (lf 6778560549))) (node (node (lf 14161207443) (lf 3539291) (lf 114360215797796) (lf 14161207443)) (node (lf 101716973740197) (lf 1144026466477916236) (lf 101716973740197) (lf 101716973740197)) (node (lf 1712209) (lf 9371720700947792756776) (lf 1712209) (lf 1712209)) (node (lf 1941739) (lf 15570526312) (lf 1941739) (lf 1941739))) (node (node (lf 101715094462601) (lf 878301992559493136) (lf 7969741127546529169444) (lf 101715094462601)) (node (lf 12416639129) (lf 6641611572038928285712) (lf 12416639129) (lf 12416639129)) (node (lf 8191327264458147414166) (lf 7896071249239915102252) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443416757) (lf 82472499068936) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 4765048839) (lf 3326217) (lf 108861046964236) (lf 4765048839)) (node (lf 57728185999399) (lf 819747502097350696) (lf 1098997064925085784) (lf 57728185999399)) (node (lf 1613893) (lf 954858788715085848) (lf 1613893) (lf 1613893)) (node (lf 70925010280529) (lf 7896071254737473241142) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 918828891648401546) (lf 3391803) (lf 118757188632596) (lf 918828891648401546)) (node (lf 11745452199) (lf 116561320247348) (lf 11745452199) (lf 11745452199)) (node (lf 128107668906121) (lf 954858789117739038) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047274535) (lf 1071941932593037320) (lf 7047274535) (lf 7047274535))) (node (node (lf 954862087250813074) (lf 3195245) (lf 11141120038) (lf 954862087250813074)) (node (lf 34638441930791) (lf 1144037461594194016) (lf 34638441930791) (lf 34638441930791)) (node (lf 14027432081) (lf 7896026211044618059816) (lf 14027432081) (lf 14027432081)) (node (lf 8523735087) (lf 1071946881670430756) (lf 8523735087) (lf 8523735087))) (node (node (lf 156134677839884) (lf 1144003925214478352) (lf 8707908128071660404772) (lf 156134677839884)) (node (lf 417835) (lf 7084369458605781860368) (lf 417835) (lf 417835)) (node (lf 119311441764505) (lf 9371909854331165917228) (lf 119311441764505) (lf 119311441764505)) (node (lf 16577650871) (lf 130851011411976) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 1204357) (lf 135256306679992) (lf 7305793433487435923464) (lf 1204357)) (node (lf 352291) (lf 963853888912908312) (lf 7674737348549831868472) (lf 352291)) (node (lf 12953559221) (lf 963886878154211344) (lf 12953559221) (lf 12953559221)) (node (lf 1007711) (lf 8265006131814288850990) (lf 1007711) (lf 1007711))) (node (node (lf 79790579942186610048679940) (lf 3424537) (lf 7969885229540465754124) (lf 79790579942186610048679940)) (node (lf 101716168319113) (lf 878300894926897196) (lf 101716168319113) (lf 101716168319113)) (node (lf 1035937878814244998) (lf 7527136356769936703512) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 942183) (lf 7896107289032050409536) (lf 942183) (lf 942183))) (node (node (lf 783713206245908614) (lf 3211591) (lf 972858891963138068) (lf 783713206245908614)) (node (lf 1417361) (lf 116561117970467) (lf 1417361) (lf 1417361)) (node (lf 100344827939107644646129676) (lf 7527136360068471586846) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1621353597059760168) (lf 972862741193359374) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 118208171532435) (lf 3219847) (lf 130855172161606) (lf 118208171532435)) (node (lf 135802505322647) (lf 7084261372214724771856) (lf 135802505322647) (lf 135802505322647)) (node (lf 121510330671253) (lf 8265105207707556298792) (lf 121510330671253) (lf 121510330671253)) (node (lf 130857723298000) (lf 1071965573368102982) (lf 130857723298000) (lf 130857723298000)))) (node (node (node (lf 2483101701) (lf 115457138711704186097745982) (lf 8707908112678497615880) (lf 2483101701)) (node (lf 125906229502117) (lf 878300893987373086) (lf 8707836088069808390212) (lf 125906229502117)) (node (lf 12953575607) (lf 8264852997332330070040) (lf 12953575607) (lf 12953575607)) (node (lf 794717) (lf 7527091336166825705524) (lf 794717) (lf 794717))) (node (node (lf 7379382255801213173892) (lf 3260709) (lf 118756785979406) (lf 7379382255801213173892)) (node (lf 24741897609229) (lf 1008913530458210348) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120437257) (lf 8265105198911463276568) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990819) (lf 9371864833728054919240) (lf 1990819) (lf 1990819))) (node (node (lf 14026940559) (lf 3244369) (lf 7674728322658879438870) (lf 14026940559)) (node (lf 31339638579237) (lf 963880277192015939) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854107422429315212) (lf 1144030864188882974) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726059) (lf 972862741730230294) (lf 15906726059) (lf 15906726059))) (node (node (lf 31337759285257) (lf 756683906732064784) (lf 130857453863016) (lf 31337759285257)) (node (lf 35737953542169) (lf 8264898028930557345808) (lf 35737953542169) (lf 35737953542169)) (node (lf 103367511432038939215151174) (lf 8264952087519248678956) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443662517) (lf 78074452492296) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 13221666949) (lf 3326211) (lf 7305577262904345001996) (lf 13221666949)) (node (lf 127005338427527) (lf 963857187447791646) (lf 1098987169320435782) (lf 127005338427527)) (node (lf 1441222253865304120) (lf 7084324427007554584600) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 1040479) (lf 7896125296833490157620) (lf 1040479) (lf 1040479))) (node (node (lf 5167521805) (lf 3408175) (lf 6051207677487115059220) (lf 5167521805)) (node (lf 15906218125) (lf 1008901984982138926) (lf 15906218125) (lf 15906218125)) (node (lf 128107668906183) (lf 6715389548831227346974) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638241445) (lf 698136016694919176) (lf 15638241445) (lf 15638241445))) (node (node (lf 3556974613) (lf 3473761) (lf 130852890460196) (lf 3556974613)) (node (lf 134702591025317) (lf 117661972586582) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510223433) (lf 954858789788827688) (lf 6510223433) (lf 6510223433)) (node (lf 15906676941) (lf 16375570548) (lf 15906676941) (lf 15906676941))) (node (node (lf 119307280490633) (lf 900799095143686160) (lf 8560118002699601379364) (lf 119307280490633)) (node (lf 12416622761) (lf 954858788178214928) (lf 12416622761) (lf 12416622761)) (node (lf 9076798001593970114710) (lf 954873083708637228) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13798732086116386390070) (lf 8559964864919107715080) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 13355786375) (lf 3260685) (lf 129751768203276) (lf 13355786375)) (node (lf 57727112224777) (lf 900812295390167080) (lf 57727112224777) (lf 57727112224777)) (node (lf 11953940559313576148996) (lf 6715425574329711493144) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 12987084341976450695248) (lf 954873084379725878) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 25840603766799) (lf 3522875) (lf 135249863294996) (lf 25840603766799)) (node (lf 16040452263) (lf 1008913530995081268) (lf 16040452263) (lf 16040452263)) (node (lf 8560262138234951729288) (lf 6715425577628246376478) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7986798663) (lf 10403020812) (lf 7986798663) (lf 7986798663))) (node (node (lf 1237015) (lf 3162479) (lf 118759604551736) (lf 1237015)) (node (lf 30239992635415) (lf 6198790635077291409424) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101206673) (lf 7527136365566029725736) (lf 15101206673) (lf 15101206673)) (node (lf 17114718439) (lf 936839992360697894) (lf 17114718439) (lf 17114718439))) (node (node (lf 1302559) (lf 711652308504789016) (lf 8560118003799113007142) (lf 1302559)) (node (lf 1548459) (lf 7896026197850478526480) (lf 1548459) (lf 1548459)) (node (lf 14564384969) (lf 7379508373079091216430) (lf 14564384969) (lf 14564384969)) (node (lf 140204310323415) (lf 6125057697579801018376) (lf 140204310323415) (lf 140204310323415))))) (node (node (node (node (lf 1204359) (lf 134155989614776) (lf 882780302345797640) (lf 1204359)) (node (lf 1400995) (lf 1144021517937393688) (lf 7674737355146901635140) (lf 1400995)) (node (lf 1548461) (lf 9371909838938003128336) (lf 1548461) (lf 1548461)) (node (lf 1810643) (lf 8265042160611307880494) (lf 1810643) (lf 1810643))) (node (node (lf 79791760605869320014209030) (lf 3473693) (lf 8707800028486463782924) (lf 79791760605869320014209030)) (node (lf 15637881001) (lf 878307491996762156) (lf 15637881001) (lf 15637881001)) (node (lf 44535120453701) (lf 9371810764144247308312) (lf 44535120453701) (lf 44535120453701)) (node (lf 106994141370981130044981282) (lf 7896125303430559924288) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 44531361898509) (lf 3375433) (lf 108861718052886) (lf 44531361898509)) (node (lf 1581201) (lf 963875879145463872) (lf 1581201) (lf 1581201)) (node (lf 114912724082829) (lf 9371810767442782191646) (lf 114912724082829) (lf 114912724082829)) (node (lf 1621353596925313064) (lf 698140415546802196) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 7895918115861830975622) (lf 3408255) (lf 118761215164496) (lf 7895918115861830975622)) (node (lf 9076653869361651925142) (lf 7895918111459421437968) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834406036) (lf 6715398563727063498796) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577896691) (lf 1044953871208480856) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 4630618117) (lf 140204243140798) (lf 1071931486695702536) (lf 4630618117)) (node (lf 8412490009117514285188) (lf 864777994370547742) (lf 7969930297422576746566) (lf 8412490009117514285188)) (node (lf 12819292335) (lf 6641584554839210524696) (lf 12819292335) (lf 12819292335)) (node (lf 1843421) (lf 7379562419573154644020) (lf 1843421) (lf 1843421))) (node (node (lf 7379454317793767399556) (lf 3211559) (lf 135249460641806) (lf 7379454317793767399556)) (node (lf 11068316684945203691532) (lf 819750800632234030) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57730333810761) (lf 6420223629252828135454) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852597349) (lf 9371909869724328706120) (lf 7852597349) (lf 7852597349))) (node (node (lf 936828446616682632) (lf 3211609) (lf 891795198181949462) (lf 936828446616682632)) (node (lf 64325255864357) (lf 116561924087884) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436399631) (lf 6420241649148895789096) (lf 5436399631) (lf 5436399631)) (node (lf 1941613) (lf 1107970730551590934) (lf 1941613) (lf 1941613))) (node (node (lf 10330428896601853558792) (lf 878296495001272336) (lf 135255768875116) (lf 10330428896601853558792)) (node (lf 106115288719541) (lf 6715389541134645952528) (lf 106115288719541) (lf 106115288719541)) (node (lf 103367511432038389123694614) (lf 7527091331768779194412) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007269) (lf 6789068426640514777096) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1006706695) (lf 3514795) (lf 8781316788803793485836) (lf 1006706695)) (node (lf 8486285992611741450374) (lf 1144003926154002462) (lf 972891877311971408) (lf 8486285992611741450374)) (node (lf 565315) (lf 7895981166252251250712) (lf 565315) (lf 565315)) (node (lf 17114603743) (lf 1008922876843917364) (lf 17114603743) (lf 17114603743))) (node (node (lf 95117487743115) (lf 3391797) (lf 7674521155976508391444) (lf 95117487743115)) (node (lf 1433647) (lf 864790095440904244) (lf 1433647) (lf 1433647)) (node (lf 128107132035269) (lf 954857689606094878) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547845) (lf 738675560167014408) (lf 16443547845) (lf 16443547845))) (node (node (lf 117108257235091) (lf 3162467) (lf 107763280150566) (lf 117108257235091)) (node (lf 6936804533563976614036) (lf 123159530987616) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 44535388905489) (lf 7379508369780556333096) (lf 44535388905489) (lf 44535388905489)) (node (lf 15906480301) (lf 1048699) (lf 15906480301) (lf 15906480301))) (node (node (lf 972861642219094152) (lf 918841536031588368) (lf 8560172045895129923620) (lf 972861642219094152)) (node (lf 7084382990303170461848) (lf 6715425569931664982032) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 48934106505241) (lf 954875282731925548) (lf 48934106505241) (lf 48934106505241)) (node (lf 17114783987) (lf 91268592222216) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 11208417415) (lf 3457297) (lf 9396289548) (lf 11208417415)) (node (lf 101716168335525) (lf 918841537642201128) (lf 101716168335525) (lf 101716168335525)) (node (lf 125908377247941) (lf 954862087250018328) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709890961617) (lf 954875283403014198) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 25840603750407) (lf 3440961) (lf 7674674278363839266836) (lf 25840603750407)) (node (lf 8781505959233624260750) (lf 878307492667850806) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15772262603) (lf 954862087652671518) (lf 15772262603) (lf 15772262603)) (node (lf 16577798375) (lf 1044920335097200652) (lf 16577798375) (lf 16577798375))) (node (node (lf 30238650327059) (lf 3195253) (lf 12349079608) (lf 30238650327059)) (node (lf 93696104730989123407855638) (lf 6715299469142098378768) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430150867) (lf 9371810772940340330536) (lf 14430150867) (lf 14430150867)) (node (lf 140203773452463) (lf 936849887965347896) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1288081174635470870) (lf 878296495538143256) (lf 8707755006783841157158) (lf 1288081174635470870)) (node (lf 1564827) (lf 7527136352371890192400) (lf 1564827) (lf 1564827)) (node (lf 123709622493337) (lf 8264952088618760306734) (lf 123709622493337) (lf 123709622493337)) (node (lf 9372058511608756486326) (lf 8707601867903835865096) (lf 9372058511608756486326) (lf 9372058511608756486326)))))))
set_option maxRecDepth 524288 in
private def p39442 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40410052fb8f961ee435c52f38cee4bc6229851992b2256c481420d83d20832289c5130c2614628d3c6430f8220ba4bbc43d108122ee42d88a8852f19144164175905620b43cf86d90d7105be0b7801702e902fe10d804b0dc20d5c14b8240817b02fc00980bc912f01cc05e484f80ae120a426c025003e1994088484b90ce147e008884f1099031e063851f01d9098e04082628fa71f7c41f86250f4d126e33b8837092b266c4a9428d9326225a131c4690b961c2c24d41178daa1202046c21d07160a34130408ba5f221aa002c06100c6019402f811b011a02240458123092a463c859911f22c2017417a821d04c61b9c3868709232e001412d8395022d1726361822a822f045c103818d108630f43b78c4e800b01749939193000a000413e931484c701749939193043a0014000825f04c609f41cc914d23361b0c37587d2892b046c030806300be017423484951e6242a488d82f50e1e045c24d92dd0cca1104106449588d2048c08d806300be017424a884b216a458c2e4870f12ee4b72425c4950116023408d806300be01742e4884b22d61c1c97992ed0992457a425c05d25e21e3485e45c98b9242b417c916a8b930bdc17a90bc892b048c045808d00c6017c02e80050002125485a916305ea0874387932725ba097c8d0838b073209f43749175229e1b0c45d871b2306259c42788b3045a0cd419e833f21da469c0a380570b3205c40e6881c892b022c044808d0236018c02f805d092a212c2e4932725e242e2425d2ff22cd172610e870f05ea42e42698289262e4c8224ac4690b92022c044808d0236018c02f805d10964bec85692f3022e457c26484950336063c64452fb8236017438792fb25e34b74387846912ef045c0cd849a90971ba4045808d00c6017c02e82df265e4bcc97884c925da1e4c385916922da1cc435e871f12ca212c4bb8771106645ba997c2f50e1e017497dd2fb25d94c5e98b8260a5f7132497d90b0a65b0f3c40e532b888620f2994c5c509314c9e10e87030512097a992c6410a694c8e3e4881aa64311a4269870109314c7e193839ca63b015c0b8531ba60e23aa4a0c99512c9214e42989410bc54c660a381a2a62f064c62245c980c2018c02f805d06d64c5c2e490a922360bd496e531786d6048c045808d00c6019402f805d000a00048c790b322c20bd410e826304b61b9c381827d23264c568a686c30fa71c6c4b3884f116608ac15e879323291726091808b011a046c031805f00ba11a498a91631e8642b43e981170226081c00a80cb25e6457c26492ed092a1a842e484850a4a18c23e9d31500c60174091916300be42b497f91670116023416f82f922d64bcc97884c925da1e4c38591690fa645b2980c46926014bce02e92ff22ce11a498b849b0e164bca98bc05d25fe459c2e592f3a2da4bcc286879322d14c561b5812300be017496e931505ea42d298ac05d06d64b74387806300be4c5497884c925d94c561b5805d043a1c3c13092dd0116023402f82f705ea0a2413e90bd217222ec855531388ce086c02c802ea62315fc318530f899a4bf2986d30b0e35221e4cb8886930b26544bb485590aa2612985d30712cd257e371805909091f4e3788007000a1af4398871b12ca212c4af89770d3e1f4c3b8530992a22442983c99711654c162d385e2a6070ea461f53018b8e134424a52ff89a64bf638092eca5b701541ae817091771ba4360800500024b6c38d80d912da08ac42cc859117503360f680cc85df0bcc1778406a5f7001c00086c10dd21c6c9618476a5f325e44a052f788d21252976c469092d4b9623492ec90c322bc33b886112b9229697288a4a5eb151c949c85d115524c69498930a5e71bac96352f1a1620bd48af52ef84c61c243868842a5db1c3c24b52eb8e1a0982974c21d04c54b9e0a3819c9257192c31b85470cee24ac972c99d12a54b8e0af8165005d4b86320859ca5bf11a424d52dd843a1c3c1314875931621d296dc6e9258d19e63058678a5b3267449552d782b64b56487888b92f2222a4b8c98b12e126ae4c589aaa5a7265c48552d18e1e098249cc99d127124ee44d895490bb217449848cb9332232a431c8631256152a42dc85b12754b3e488895111714b3639684faa597242c4cb893ea59323844c9889ca58f001c00086c108ea4b1638d92c39216265c4b352c183d207b408852bf843e088420352bd883e1d9441752bb84d64562952c42325494ae642e887f02514ade47e889b9332226a95ac14f04194ace47e88df9332237a958c46b08da18c2957c4690e0e020424b52ad864e0aa6154841b080d4aae0808b98a55310942118e04a54f0bac1f7837ea54b0c941bf43cb87960792951c16703cd4a860f4818d04194a7e36f8486a53b22c494dc9951179045608a801d022d4a664d3844f120b218448248dd90c2237294bc84b12be1a7a94ad28f106d4a4e4bd89a2a5230bac947c9a311b325ec46c48d5933a2352946c147005d4a2e0f4820ea51315fc2cf528791f64a164ce88a4a5072694456c95b1159266e4ce899aa503184c2a4527f9336267447d527d884a49ee207845301aa240c0f9885f90be228293cc0d503e649de09492759136266443e44578c9619da22ac45707c21152939c637081e07c233dc64f084e07fa33cc0b303cd183e33d860f0cf149c61d8842308a9) (ReplayFast.packedGroup 6 0xb3610f82cca64f01ec993531788864c5a96ec08325b9257e233895ea57b191495e544f8a521212a26c40107fa0e72a25c02f0d5a097a44bc2870266225aa24c187005d511e14381330171511614e9443827202d2a20c103005d509625c9424849b1bbc10a9359049950fe360891108ed50f64b3888702b550ee03a821d050e0bd412f5439899e4bb2a1bc5d52596179aa1ac29d026602d2a19c07725bd50c609993d488ef010c23b542f80ee250638392ec917b1bb445e894127054ab621f92ac914322841f8895b11e924564aa8672918b23e4462473784de1cda45ec21508c222f448a824d091e0dac2d381a2a85b075c0249422a857140429a43838706101a9e0c04d09ca4eb2488d3c1122150a60d180250225509e35f8714a84b010c9a092c308ed126e326849aa74309bc9d0542380ea0a1c05d542184de02849acd3590e354bae05a801502250e6610e839925d54ed61ba93b4871b08741c6870d04b9098610e826104be0e0c17753e5843a4f922e2c70b0b8911de22f86c108ed507e14292d0a83b018c38d9411282d505695b844ca6fb1184a0a47a18f4218c40a7858a8b2f165c9be541b88be11da9f9c21504991cde10a86ef27e50b3639b82cca833047404d52d1843a4b42a0bc03503720272a0ac5af091d4b461c592d0a8271afc9c153e58e1a4f924b6c86f12da1c62a08c96d10dd503e3ee809ca81b050c0d78184a80f0754a0353a981024ea24c8c4690102172c24c48c180d623024b0c6410b3d224e380849788d201dc24b400d8de21cc43ed89871322265c47c896111261a7c006818492df265c4b7540b8d961ebaa04c1d7280f012405d53db8daa4f6aa02c65f0d0d4f6e2c993da91db267447683f0911f223c4bc886aa807050c0d794018086056a9ffc1b90bc54fd62d7846104da1bec9fa837127b9242e22f81bb12154ff60eb8049016d4fee234870109b6125a4a1c21d25a124fe3f783a08b4b072405d45a18b42187c2d2490b8086178c49f8943132e2544485898f08ee1a443ed53f990aa1eba4a2c143030a178c44988f912894fde3f785d2890f119c24353f5a79a123a446c99511191a5634a868d27e70dc412640a1842a02829f8c7310e914fbe0a18184a7531c0423484d727514c9e17a9326a7db1ab4357802ea7d70b7c08953cda79a246a994c4690dfe135c99442cd85e20b3406482b2a7d31f7c35c53e7843a098242ac85512211dc64198770a6d31f7404c46f9818a04c408940a18df24da204fc09f000202829f2c38d04c14f8e22f803908ed4c660e59318a7b7119c9ed53e19136229a9adc2b1080d1f769ad890a8fb31f7434b87d8a7bf00e42ea53db80ae4f6a9eec2150df60932046c70301194f6e2718486a7b3118437b85ad091d4f5e17b9326a7ab076c14e80bca7a711249e8c66704194e861b88341267e4e829e7c01300461b7c2c88486a7871bbc1b893a126b24f0a9e6c95111854f2e48d93c1a7821c529e4c687278f189c29753c585ae14b407653c38d7a1c6a9e0c95112d50b5616a937a8bab117c36584768ba7174c31285d4a77f015c0ee52e581064b929dec5ef277715fc2e853b78f3e1b7c35c53b588be01b425185b5276a4edc0c253b98dbe16449a9529f88ce4a7a9dbd39f12314ed637b85b5091d4ece9c18065276325ac9d7c09d10db254443653ad83a201cc05d43a38e1601dc24c43a187420fec1d153ab808e04bc95a534384264d0a9d0c21527414ea62e38498a74f005c009819ca74b004c0cf53a3842a09b4125935f01394e86377806b0499124e2348492918308540a181ad06e209340c288c1273f25e4447436980fa125a1b2c36907ea0d92968c08325a14e760c786650ba117162e28492a73718749ccc443107d06960d290e7037245da0d2c1b7037a43ba0d0c1a5003e0682995c7e926554e5e9cb939922a609cc8bc539984ee09e48a453979fd63f8413a8fdca72b47248ad834521f14e4e7dd8ff1068a3f729c8c21b00a208ea9c7c4270c9e4cba9c6d38d21de45dc0d69122a71b4e3487381b521a94e360dd81af22394e2e0a3816aa71315c43038688a70f0fcc42048cf92f6233a469c90711a54e161848112a7071bb438d5381854e0baa9bfc6e304854df62c68630a6f70314074420f87f20fcc330820ea13f036484f5379985a30a41d48c2aa6ef10fc1cd5375828e067a94ac2eb10424a524b6c8f912d908ae109803d057a08aa9b9c0c502254ad606280ec8d1707a495a86308d131a2c30e868891ef269c1f8890711ed4dc61bf936f9342239e4c988e6a6db16043d3536b92ce25fe4cb897ea6d30dcc126536780421ae29b2c46100de123a4c1c97913054d8e1938406a6c3087438486b8a6bf4a6c432535d813622ce459935b932e219a9acd29b12c94d5e48a899510c94d5600f802502214d4e23384e5009a121a9a8c6b90f4618c29a7c01111622654424444f884a113a9a6c40f08a111d622f8474a697265448a5349842608aa9a3c073016d4d1622f86c1096a11d23d0c7a10c614d0e19e86c3008208b29a0c6c109721c6a99fc3bd267b22f44ca88e8a6771f3c4155339828e05b299bc4fd0c6a144299ac18f0cca0842079c66708922102077c0ef002a03ca999c56102514cc622092a0a65f4bc433a53218c8211e429853178cc61fec41f5315885a05e40ff52ff8862)) (q (ReplayFast.packedGroup 6 0x5caa95c04f02e553163718059298954a603f838b27cd549e02a86e106ba0902241c0530905549637180590911548e37684b1006e548636195148e771cec159551f80720272a3ac86d28e95066019805f283154762e384cb1339546e14883570481546602c8486aa2f00cc37481232a2b25b404d45c38a3614942e0c5c30b8218c2a52d4a50459544e0de809eaa231b5426f8962aa1f0164a63545d80ae51724b1c05312c554364928946a98f0a0ca6354ed8daa53b214cc2990dae542e1aa8240aa13020c9875505867e5412a83c6cf08e953de38094f6aa0b1b34116544f8d9e513aa81c317175d540627f873ca9ff0c9c1cf531ba6360ef2a52d4a502b553f637a824aa9f70e841b88d6aa9f3020c130535f8dea018c09082e301364d7c12554f789a60da2a7ac137022553ce03f94c6a9e353bc13086a1048208fc1a782cb05de101c1c3825aa9df0b3c1a9823aa9db133424254eb8e1e097aa74c2cb080d0b661a982d8a9cf01d405d534783a24d1aa72c071025e03148f054e380860cf411654e189de012c14d93aca9bf01ac1b893f2a9bb52b44b3548fa91e02e2a6dc327087e0e7aa6cc61d0ba1535e0738532a9ab059c944418983120542a69c073039e02eaa68c29b009601d4a6354cf8dae08faa66c6250d05532e02286cf28360cf44898859045953263e485a085b30b6411d52cf8d9e4d24967941aa98f1c0c36b94c5a7ce097c12092ad047d530e3718240a9831b8c11f54bf85a208faa5ec1af297725242d7885390a62462a5cc073039e02d2a5bc04b047552d637794b3a6861b0c98654b18086117c0a19279280552be03a8287016952b6983822ca95701dc26d80b8a95301dc9fd54a7a60e259c38b54a5911622daa51c04d09ce02e2a50c3a703c14eae02286c30e32259c969930708ea4d2428282b52755527e361871aa93b0be437c5473808a506aa20c6ef04e2092a485c85111ca0dfa29cc06304e2505a299c5330c4214e237bc5af0dee0dd448553eba53647849ee802528e5478637d806f25364fac1255131828e51049ba42fd85fa4782897d12f0b5e44c2a4dd1df2841521e220839e8307050c0d68182a6fb1b04a43494980da4df23edc79b0baa1f6c4a4890ea933233c44154978cea23c44aa5495828e4c72a49c70d04bd4e3e422938ea9230ac435c548f8c1602d2a46c59909114d162839344a597179c9658472a7eb4fd4855548b8c7e209aa44c89b24e5520e35e8714a7eb4fd4a4190aaa90f2444a105485870a068a39bc06b0e6d520e03b914f0a824b7c383915686b30d642cd5443808e510aa40c8f5113151fe21c845aa8fb1c1c96f414982920e92a3dc9670d1951e622494778cce4a2aa3ac96b0d1951ce1b581a2a8e305840a8546f8d7e1c6aa10c03f284151b629f914e9a4b51b469281791cf151b60be817b1a1151ae0be848ea8d30fcc1d25467809a1b5424254658a6a518e3138686a3d710ec10451318b6a47aa897d12f0b5a44c2a30c28f00ea02e238fc28700ea4cda38ec3cf07411a3638f868d0e394fd69fa914ea8bf01d414380b8a8bb166494f545b80ee4bdaa2cc0771331515e2ab8bb6a8ab199c10854539ece18c2a27c50908e9478e855811f20cd477e9619434a3b7477c8f184b523b5511ea1a86c1008651164b392d3283550d63608718a84314249a25413903e1e7c40e53f58a7e45328efc4a9093e477a9e1c35b0b354ede36d8484a767198494553a38c4a167a99bc2f723c31c2412f51dda66e478424f91dca66f12cc25391daa5df1b049c152a58d7a1c5a93cc88b00212676387849893331c0424c40fd81fa147a3d0d2b10f4125160d7894484c30a14130499780c64e8a4cac4b12765264e20a9278931b1bbca10498b80de4fd24bdc26f278525e610e92ee92c7119ca27495b80f6511a4acc047288925460389434929f12b4a09469580d61a5216ac13105a9253623393b68b93084c2e4494b8aa64cda114c213045108b6109822c88e3117c238447388be11ca483c3a92549092610a8248891f1184247424b842a092a41cc821107120d64108834906f208441b4477897211da457c907115d228e48388a29103241c44048f392b623ca0a2c95b028924ce4ad8958924f256c49948f992b6249a42bc8f910ad21be47c886e9237254448d489192a2224243cc95110f124964bd8924918f25ec463487f92f621fa470c99311c123c64cc88f090a3266442849239332248a47ac99d11e9238e4ce88e2929325e44c64937931624da439c99710e521264ca88488d3f258c34f461b929e186a4a3c94b0c3523d64a3861a91e7253430d48f19292186a1f8c8f507e123be47883f0910723cc1f8485191de0fc20a2c88302890046428801090932124008485790ae0042a28c70709254f7603793dc874711a41d1436988d20da29bfc21b26fd08ae364822aa70f197c9c3533583d24cd297fc65925fd4d0e13a9342909f119c427530181024c0208bc467022d05460f581508567087c159425f843a097a12ec21d04b9140e23585028487086c12142418436090211ec21b047908fe10d823e84b7087412d448388ce120a244c46709111266234849886670884199458b88da162a11dc21b0475082e0f4820a842307a4108420983d20822242c467090912062338480873301fc1cc49918e162642046c07f0119) (q (ReplayFast.packedGroup 6 0x3d4c7a78f431e96130c03182712a2e5a1435d86bf1e82593c7aa4badad161e4c3c88787175a5a4c9c78edcad2b09ac8a756938c4618a43438f5d1dee3d3c7a18f4b1e9a09c4091866f176d2eb631186290d0e0ffc42085d9271e3b7477b8f4f1e863d2c138812317594e3e03892c0975b07a45c78bb9175a2edc2078637271d5a469438450ad1f15d408a568b8f265a2ab46c4bd098a3e22b45cf4b0f0e5a2678585411ea553ae04194eaad0f23f4226568589861b0c13b95169edf3dbc13b8fa48da3008401186fd0da149e693c815aad071f9c2e6498b895e262ab40c1b30b5e55427c2cf852d02128c25c8f909f0b3e147c584ad1f115a06b408f92accf1b6c02684e12ccd5a062508f9ea5df128c977567f899e54dab3ec1eb03da119c026802eacf714fc7864bc39812036c5e156798dda12a4a4d4473a5a611cab3bc7b30f4d1b4636884030c5a1ccc35c880f10121e9ab38c4dd2ce13df67be8f730a863c3a7a3cf47094a3d22b1fc0552c7d123e2d3848eaceb036c5dd567389ba149cb38c5910901548e0329522acdf015c9c5448f80ca123ab36c35d02e559ae233846909ed0d660f586230c5a05b41ac816aacd31b6cb33c5270909599625a949aacc709b40de809ca7db07ac0f693ec911f223c0c24f659eca08aab30cbc301ae3752b2fc4d11281597603081ab012d596e94e822a9ecb22e443680049dcb3b9402c804d1dbd3b96772804b1ec90f9632783e4a7df169c1b5806103564fbab2cc70304bd595e058872b09e959562138450a7b305ec0fe533b8c86107499d48538b5a214c9ec56538e1e594604194c4ac9f0d5c11e564d81b607cab25c7510eae1ae2ab5c5530c6a036c0f9956b2c79592636d86d90b35591e33287ef0336174247fc8e711fd591639c8630ac8718dcac154c982d25322b20c64d104218dc478563f86ba584ab1ec6350a291f363aa874f0d711eee3dd87cd0d7158ee047812cac731104332819b041958de324864d1d5958d6220818d041158ce332818f041558c6332818f04194a56219876f252958be2208199041114de3ad8536ac5b18dcb0e562b8c6e587449d8674ac53156c32596278c6e5874b12c93b0ced588e07c855b04022294307562182522206440895cac3f024c09643e584020b26452867485870b241f282c2ac3b105406a81f2ac3719343278d1ea45b48b481584a52481586639a8502ac2f19742f98682ac2b1034b0651ef9ffe47bc13891d2ac271b841215611888e583e3f38663107d583615382c4ac171d6c29756078ef6581ab04c65f2c0f111c42056058c7e5012b01c76f05d5580621e95f2abff18fc41652918ede4a4441c55fd8e1a09720a8c58702a1568e20c863f2b4620aaafdc049017157e620c9554abef0f6c22d55f5883220b2101c65b086a1f5410155f3882e0f4422d55f180f6096aaf7c4350cb620daaf6c8e1069157ae21e845aabd3198c4bb55e78dba08faaf2c2eb11ba1522af1c2a72a611e8e3d1858aa5cf0e2c03f92e68407060441c92830405578647688c90581577eaeb82eaabbb0f4c22d48cd88220c941d58225068e233416455db8dba08f2aecc7e9107d575e45688daabab091c172556d8c7655b2ae9c8d110be07d2ae8c4192af9573e3ad8296ab9b1dbc41c55cb8c861064abb55c9885e20d2466c8e11199571e3bd932a8a2b13f428a55c58c121a22ae1c65f2b8315dc343425384a64ddaadfc429106956f62fe959a81c7122c2e640df81c6037aad5c41f2b5556ee304959a81bf037c01755b990ba1522adbc6270a6956d636d8486ab67107c31f882aab63059c2cf55af8cbe1a12ad6c8e7115156ae31f9592ab531c2412e55a7933620daad2c58302a1568e21e865f08b6201441f55a1845e0d82acfc57f0b9d5676123837cab3715dc34455998c7e55e2acbc4fd0a9156560b38362ab271d744165293a5261522441c325048e220cac8c8d905cd23de41087d5064a23daac6c4372b19563e21b84192b1b0f2422d558b8e16124aac4c65709fa5602ac3c76f106d561632c8181091a4bd4101558382ae07c2ac0c83712621522abfc8f9134955f63e1882aaaf723cc4d255798cba17cc34255778f8220aa47bc8f7107155d63ea8834858f07d41a282c6aae70c94476556d8cba55b2ab8d56b0a2155be2fe863b0d0955b62f4868491bb237449a556b924a227aab4c7d11069559e370823c912b226c44a55658b3e558e2cd93b780ae4edaab0d2c90699557e02a823aaabb21742a3555b8dae08f2aacc23d04761a84009825eaaaf020497b5555886e0f1c22d533381b203dc10093332aa721fc455555180c612bc37d809d26ae123a2f3c5e725f2010c487941aaa9f07249ba554d96f604045ba554b8dae012c11f545989b65162aa4d505067e4c6aaa3c1b729c622cc04f528d80f24a32aa2c6fb049516562ca92daaa871b0c01b886710ca4c1c94d85c9045a510420882a72a81001604e8005013d5506377806328824fcc192842b2a7554fe377949eaa7b10ac153953b90a2235c17555398cbe20faa9bc07d1281503ea0785d485fb01ec17e55358dde1c6aa99c33504594d063779340aa6323b446482c48a57014c2958484aa5f00d425d941a81fb2194446929b10ce0854a6f837102861a6412480fd0305546637195188533015414c54738d9e51caa96c04f0b32) (ReplayFast.packedGroup 6 0x552a79ac4e728cd2676041899c9e6701649bf4f2f887658c2796c6392c993cae31c94152c993ca631c8451256e5932793c43510693c8e20e8f1f82ce1f3c1b14f1d849e4dda78dc6532ae93c6632f93989e2f18f42b586809e2b10342264f138cb64a144cd81ff06ea20d2773c6391dcd3c46422864d0ce93c3e3f4839e9e1b192431b86749e131dec0794f078402554c0954f03818600ec93c4f018caa05ec0ff4eff8bba183a77ec6610d0d3bee33a8ef5892a20d2779c667089220fa778c61d0c4a3bbe3e495b09ddb0634220839a9dd71f0c4144ee9883210ecafb47658eca0a5a773c0d703e53b96223877b10793b8e32c883f107610843b3929304013b863f293e89dbf112433380f3107e1ddc9f44edb8892515276cc04b05263de276bc03928893b5632c92f503f934ce01b86c313292f4e0319440975b4b4ca394b6780ae52325aac4e711252abe03981470392068a529c949279a537a4a2c3450459221636d967290af0a44b274855a6b2092a429c37104991f6e03c81188da34aac5e946cf8506022a35dc02326cd18b626f96688807100c0db93af11711746367954688071b3ca714399916222340c242db8d8254d20fcc6c108e905fe26496688117014416d40319ea21e44018406d80aa3de2018cf51080601b413281eb03d21aec78a82230dba3de416980552c9e004c018823d066a022c0bf8ee51dda3bac76c8ef10d8212e4a0d890f11164be44c1940328163b6c3cd8ef3071e06740d381a9260905fe7a782711e85022e7a88f150dba0994169823d066a1aecb2784031ef2016402a85a10062004c028822300da18a41ff862d07322eb49f293371086174436881f901163c6478b8f071e363c4cb46817f27bd07e679c8f331e3e3cdc79f8f3d0d8254bc3cd93f88117017c0458f9f1f123bf47948fa12d1a04740d5936927bd022e04585b11f4e3e3479786c12a5e05fe96a9402811707a4045821704322abc5298b67082a07e441095e0811705fc797808b1e0505fe02f85a103d2214c7958f2d1e4e3bd4b4686eb27be1f6c22f80c3122634cc0bf885690a7022c77f8f011df65a349ef879b10a9022e0d9805f023a030ca588f8b2d1a4ffc04580988da318a431685d100623b947758ed91daa3b6c76b8ef308be500c0a180c300ce16c44428b5510910e660f586290c5a07a403f839907164b442e681a68d7701b435d88530da23c72429cee310a63bb235dc06d04ca3de43c9894504ca004c99b8bad1dcd100e036826507f2100c35d8edf0dba3de41698055047a0d8c4068945175a3ba24a2c9451dda3b841378ee29dd31e4c76f82651ef2004c35d806d266e1e44773ceef1dd23b9c7bf82791f393ba67c182791f493b9e2a08f1904f23c4276fc6bb00da3b7c77188530f223bb276fc6bb1dbe1e4478e4edf80da1e4436846bb8f2601b478786bb10263b7a35dc26503da07a47bc805100261e1c79186ba9dbf099476f8bad1dce4cdc7778f6f1e1a150479a4ee79dbe020c7848ee91dce14fc76b4f099e1a3c2429f8f35a29e09dc7ce4f0f84ca3cd47bc80511e1d3cd64098f149e43046409f4f1580da3c82777cee91dae15047774edf9e2a3b7c7764f31809e04fa790cf211db93c96408882a90ab2154a054f0d9e3209dc7864f099f2609dc7b34945928a3c22790cf4104ee3d3a78ecf8104ee3d8a368c2790da13c5678a8f7b04d23db278ac27104ee3d82784cf8104e23dc276fcee104d63b7a4a2c27904da3dea429c27504f23b7a368ceed04e63db22cec19303c10d660e480b485b71b7416d823e80db1e4403682651e8a3d3c13a859c80db0994314862d06b206a40ed81cf0da23c2410e93e52cfa174478a8945133a3e147988f491e9a3d640368852928b08740e781db03aa07ac0f6849d01564fb401793e708d20dac7988f491e4201b47a685af12893c5638183cf27cd3c263c88f088da30d640e781db00e201d403b86d11e1309947b5859d8b3a3d02368c6290c5a173c20283ff08061b4440482ff074a3c247be8f1d1e2a3e647cb8f9105c60de42d88e0a9e3b0ffc31488431ea6150c78b8f1d0b5e0de4705876f1d1d3c267848f350a863cea1acc2650b3a0d640f581e91e6201cc0ce838b1e821e447b5459d80963de21acc3590026011c024804d04ca07b40f4859d0f0e1aec18f8f23861a3d2c08796888b3b04f405e84eb09aa18a431681770b9e188c2ce8f491e9a5a74790435984ca0d64a2180b51e1f0c7c35d435992a20d6403b80751e461e447bb8f251e1e14fcaf38f729e1f3c641358f0e9eef18a431786230c5a453cb3d94529ed73d0c1358f4e9e4b3ddc1358f9c9e4709947bc4359827a599c13280bd016a13ac27684d500ea0d647928f790c5a188c2ce862902ee173c79195e72d3a3dac1358f9eabcf3e4c1358f669e473cac1358f229ef30b4caf34f258c5a188c2ce862902ee173c7bc8f731e4a5a762d781af19615a6e3ee9416aa371b84a8d566d8b3259b2a52c6cd068a5292434c87510d15a664599342ace31b7cb385697a53a4d229aed35d26915a4e17c8114ad1718bc31181ed01de03a4029852e975b0bd45d6551784d2026aa4dc6f5096a09aca4d538f8cb608027aac6bd04e21c625d6c1ed03d22eb235dc1ed03d25a2c35d82f5175b01ec08c46bb8f265a2c3c88787175a0c5c0998edd1dee)))) (q (q (ReplayFast.packedGroup 6 0x842b6fc76f2dbd5b9e3f7819b073d5b960bc837eadc7196c98a56e1abfa4b7412d807f0ba540e6800826b20715b7e07d82ecadbb108c1d88450ad770b941f7837aaa47035c3475477a8ee0eec1d88d70a8ef32441d78c4c92f3199c2248978a54f199c0798ef3041a4a2c3b387d102ee03d495352d58ff6210a697cce328aa36a2200c3d92da651dc200832706125b62200d33b1a5e5b4ca3b874d08525aec96a889f10fa23f446796bd06121f0c77587550e7e4cecb6c952304420fec200832b0f9a3e7c39088170e1a0bfc6f480f501aa049409482c304e615546c656db8f22207aa3bd6d3267637a4a3b8e2aad475b4cb5156d9883a1f0c775954f8eaa553ab61c73f1dd54b5644d840f2d864b523a6c41d2b9d1d2ea0a81ee8d1f1d34347874a8ea31d44a8056d58f92059c1b252798e0a1ffa697cd2f24f21f0cb6a8df101aa1074775882b0e7e18cc32296bf1d9a53e6a7c889eadaf182cb5b56d5883a1f0c415861d2c0d521639384f8a4f30c1c697c3d91a5e0c9c3e1841d1e463b4c3f4939b105534bea4387c3083a34bc7488e3124f237c406a8eeb10561cfcb3996bea8ef035420e933b1dd6573cb5d873f2ce549e620787c3257a3b34773889b11fa11341d792789a5f046c3e1841d10561914b6980ef0c463bac3aa96bf11324a146978ef3089251dc3ef92bf29095b4e3ae8eea84671f1c11983649dbf03cc3b98edeada303e495c56cf9246145230bc55f2c3d0dde94280f706ee185c10056cdac463b9ab65d3e11dcd5b269588174ad8f1f3c1b356c584620d9296ac89b2d7e103c77388cb083a5aec6f187cf01aa4b52b61c15302ce07bc06a8de8ad83505477356bf8c8a190cb5d52d5905e0d9439f92d4a88b577c2264d2f82360454a228d2f01ae410ab5ec40f08995aee2079452ad73103c77355878cae561a0e9c1d304195ade396881ead6b23ec94293e4ad67109c9f256b19136108c1d79686ad5f4a0c0ff56ad888a4cd2ad2c16706525692b55c2212a895aa630e95b6ad4f0ab420356a5883608dc3e3836086ef4a1446a837711d9515632d9454ad47046c190544983165122b50c07101715a7e246918ead3b112407a9476ad2b1f1c1b252b9a57222aab46c8ab1152217442d968d091a18642df56938f2e1ca419055a5830e5692b46c559091a151ab45c44d250e07fab2ec8e311aa091c1d7965cad13079c0f08073017159f6218820083d707ac19482a887030b941f78380ab0b0434ac25143a40a450c1b8921aacf7447c890853d224d4f3607b8431279959ceb0a9669919e227ab31c0f51db55976ace83ef05c9593e94580c528851d6620d8759046e0b72a42c0f30eee1dcc76f86bb2909593603f825eac7b199c99853c588860c9c393954726561fa4a8e881d262e1dcc3bb8ef3073a0e7c30586bb26c200b40cf4d2f9a5e19649e25623a56e114aaffd28708a557de79d85a0a78b4f1469755eba50e0802af3c0f913255786280944292f325e403d9476abbf23ecad8d28525fd50a677987e9285132de23d93f8880b10041fb8405292130de65b8181186d568620083f706c15616085802eab070574017468b841a1a2c0d14e8d99223a340bd8d10aaeb0cac3d3556b806a06dc13c8994aa9f0d841b18055047d552e6e283b118c1551e19587b70fa55516194802eaa472c2c1d78a88aa3b1f1c40b5507a5fe10c4aef437785ca0ddc0fd54f9924a14523fcd28504011fce3fc87f2a9e74fe4009804d25be13e2a78c6230c5e5a2c29a54efa342453c1359162a9d342b4855826b2171524695f9491080d538e07c8f06a983109c2118d10a97f35346b88d8d08463caaa58c051299d521e2129486a78b109c9e2548da56e1152a43c4231c1952160148112a8cf119c23484f0a8ab03dc10054539dce3b12a27c9711169511607d80f919e5510e106928b00f2044aa20d695240550ce20d834f29d150a633384491de6083494587e700f250a2a05c02503454ffe0918ff4a7f313eca1984f0a7d301d412d53e581f2196410053d98cce1124421477f8efe1ae23f9c7f30d7114562aa8514a79b195410053c581f208029d7d28511f611329d0c441080d4e660bb81e0a6ff0ab439e536980a252fa9b3c1810caa07fa9a0c1670b414cce1dd8454a60b1ae496792e784aa0e727b8c3271ee14b5611182c2a59f1f8c3f686b8a5570bac46a88faa4f30c446cd4fa7864e521a7d2c5551f430364b1d4f9f8eea1de435c4f9d874e113207ec06b01f93e6621695849f2f10c49994f9384fe53c224dc8210935294e37d8a529eab1bbc7aa4f918c96588a7c6c4152ad53e2e03196629ecb00f47b24f898e1e53e237bc4a10ded3e1614194f29f071ba4a4149458d9a25127c0c4192bed3dfe2a9963c9efb19549ec4f7b806a597229bc6450a6d3dde2099582800b00cc0024f7384de4d027b8c41b2b4114e626285389edf09dca914f6d807a513a7b5c045259d3d9e0a694849ec7014c9e24f61835a4e827a8c4151e593c9e32d8f269e3710bc78d4ef18c0a3bc2775c41d1dd5215e09b96928dc31b8442b4f4f808a541a7a6c06f2a893d2e20c95ea9e8b12ec9ef45d5808617520e5c1cb25cd3d0e039954e85b3014416c4f41852253ba79fc0812a39171623485c485ab013c16a4f3d88764eca5b3c6df16cd3cee02c94c09e731064aff4f378536) (q (ReplayFast.packedGroup 6 0x2142b72c325075a5b92bd6c76f2f1d5eae1d6834aaf53232c428833b05811d9620f8764ad975b2c9f257a787524ebabd2c41f080d23fe1d488feae7f009c010810e85cb0fbc191973f05c95e8e012801f02255e2e3f3978aaf434f847bb579f875a0dfabcec89b1eed55ce2159572af37227c43f9718a97f104c0ab94bf1eed4ef63fd93bc86930c941a4529988524a622c4c5890f4d5e6683c906f0a7a41c2bcbc3ad068d5d36329974cad9b103cb6657958f824af28fdc325075247eabc9c3b72e2e3ddabc8c5f90fde2072abbc6432aed5e3e27e85550a915e360898210af1717b49dd57898eb6209abc3c42308523a42bb8c89f10fe5dc2bbed28513364e3caf780f52ef95e1605981e2af070f341ce4997895e1bec4cb55edabda23babc0c46708d65d7c29b577f914e226c0f747618c8a1d827bec0f91ef95af63e096bcaefb1d9c17f577b8c0a0782bbcc6390a295dde39f95f4a5934b240f747618ec25dd63df8826a5ab110c96a577387ea0e7abb3c7c12ecd5c8e3e08826a9331104b914339867a0ce4a4c82beaecb1044bb25771ad3a04a2b7fc0fb2dfd3cb619288a11e595dbe302859aae775cec44e576d91ae580abb5c2a7084a0b94428824506463bb2bb4c3a91d215d9e302881e85f7108c78a40c985f60322bb2c899113e23b44678336aeab0914173433787de0cdc15f5371885e1f549b88f1a8db358d40c686d91dd95cb621a93e48f6b1b5c12042ed865e1ed49b642e985da0fac17453218fde064c49f94eb2e114b86970862b2641241e112972c91ff23fc48357458096078a47fc8ff08995b663c580f2ad7f108c2285367885a4d9ab5ec605103156b637f87fea9870164a6154bf913a23841a352b3830219541bf95ad03fd47ee22692b3069134be47088a88f5b1eb471d83b51ce11eb61d583af1c8d1cee00b801f016918461d591fa85e3009c00c80ea84a7094c8bc42318f5a34bc17896d304611006135907484634cec193841d0f860f14b6c836306c23c74118933885e31f0cb5e97671a5e184422281e9083a5b4ca29933b1dd620ac39d861d251610041d383d70f220bc417a9075080e41a41a790671d4e09ac20794be880334bc3e1841d2da6514c20096bd2eaa0c24a3b440188025af66978611088a1ec2a7cd3e11ea14e9ea7c8f508c231f0cbb386110f5a107469796d328a620ac39d830928ee4e9ca6096bd11fa226cb5f53a7a8ee41ac08d97452eca3ebc9d39064aecb347464e81791ce11ec620e95dc8f5b5d94200c4012ed11a463d886910f595da699d8ea6aecf046cb69874d01dd5d9669784391f011dfe20682c08efb1df43bf576386c601541b05761803a004c076575f8052006c0744f13885e3c4c44c575d8cb610d40ff575b883a1f3c321882eaeb310d47894047808e517a9c7c435271d5d5e30584faad6b5ad42265755823603bc39d906aa8ef51dc7388c9d076635f2308c30d1a5d16ee30885baaea7108c226563b90fe58eaba8c46f0a2d34e60be81791a715d3e2f5857f25c311e49705299a53220da1bdd5ad06f552163059484ae9b1f5441c41998afe17ac32084790b3506560cc8195005d5d2e21693e4ae931074abe53118c824c42ba3cfeb1fbe09ac7ee57438892593ab51c01302251cee06a80d71bc50326064873a9a5f34bcba183d72d455d1664e808f1af95d0e1e98d2eadd303d4b74566382ee598aba0c40d08a55cfe122839aae7b22a4b9dc28d03855b9e22096e6ae732d245a6802eabb3110caec573788820e72b9ac08103455cc621980fb0ede195c2aa955389fa57929d0c32727414a4632b9290837f22a414681beaa97554c09254538c8a5cda697d7311a5e10743e196d302364cec414882b0e7e191407794531ba22adc5598de30802035c83587912e6a552ab9bc75b105d5cd63a78755259e205a697c41d0f864cec414882b2b9e1cfc30e973128a634bcb99c78712ed514e20a80d5054e514cb67d669058934beb9887c3083a20ac31988290e7e573cb698df108665b3c453970d1a5d5b3eb698de301ae5b3ab98c7c3083a20ac31988290e7e573c99d96d31b52389406a94f928a55b160b196c4ae5f01e40ce572d81aa5cae15382beae5317b494446198ca24b6449c85490c3216eab93c60b2e4b1c9c40f5603886603ecb014f4f8a0e3d3ab91c66503360842b7fc5551325514e20a9452a00f217c4d2484b909602721bbc3771131400eb3482be8db35bfc1cf46d38db21b4c3cb4ff7a0063fdc13a9006ae431ddc41e571f8ee61d42b7cd6f91fc245741389178ae3b079c0ee85f9034d5c6e33392b0ae331554b8a5717a56e1142b8ac0fb02515c4e39f8514912b22540e355818cae5602b88c97112d1094e135915c83230644129570f803600b40b6570d8876116ab85c76f21791ede2c287e10f6e55d21b9d16f06e645fab84c5f90ba55c1e2519020ae0b03ec85f5703841a01e49455701808e02da81cd03920155bfe386807b04bd5bf64cf8f1aad5f195421a8f1b03025abab7dd6fb04e609b48a356fb9fbe099c7ee56f9adf209bc1368feaadf3459c13c8fdeadef238c44c52eb80e24baab6fc4332dbd5bd68fd900b04e64752b6fc76f0cae5b7c9478838ade70c9c3f4839cade31cb415156ef80e6068aad4d5a92bfa20f2b76c07527cd5bae3f48ef2a74f4e9ca5c56e982ee) (ReplayFast.packedGroup 6 0x5522114d88906e2085484c86410e462004403875f0452099c8f387b50f2a624a114c1a924ae08a412091e7007a5522114c1a9066a106c0b39595222229c40a18f0281cf49b4073988b23cd039e24e926d312e1c8c242852d31122004afb82b501ce52aca3094a3017a480492b925500e606a4362833f227e08a41b8931aabef127493698972a221c8c24398891002201c09c94ab017a495c92495f7067e15645d4589b94de29cc1d48a6cb12f622409c9896a3cf2d548f35897a956518490082673116479a936c807312e1e5492f878b0a7a49b2c4cc79524bd625e2538795235562561879492b12714d43158eeeb12301c405b588f8e52528ac46c7230dfe14d4ac592fd09fe1f8435d54b1852a52c2a8bc0372a2d622e1688f3aa9630b44a585889901245fa9b2c6fb26c9621e91984a1249162163d7869729bd620e8a4915d04d23f82c40c9830d2161fe224820cb0fb588c939587ba49e26444a1914506e24822bf3d7e72b7d61e61f983f5132226741cd55fb8c7653342cd51d9afb257ea8e9c66f229d3ffe8e98fff202a099c80451d3a3b209cc13691d2a3b3476413491f8b04f1934c1358778c82166a90dd14f24ce0cfc90d5875933a1fbc4a1586f8c7661bac39c93b0ce561c631e93c70d0161be2cd86250d0961b620c88288ee31bc43b8586b82f210b416452898c7617a4944586987b65c9ac33cf7727c23c02acac32707865652c14c7c3305161963ad9722b0c71064ae75861888e20f2c2fc1012525617620981f0b0b701ecb2c56f388663beab6bc5cd30895b161e296f2ac870f74b6b53c5878a4f12699c2771a651d8e20f8762808f04e402343d587aa5b12ac3c4332b0d251602089448b13104cb21433186621622c2cc037229d55061389540aa8709c4aa148bd80de22f2441c42b11054fae03c93ea91ef10bc47b513180f244c2c2bca550bba27d2c2ace950bc23262c29c42f1c055c5e2079716ab4f1934ad38674b0a310a421284231c1d613e20a81f2abef059c3e495f72da9613644d980eb097401c93940e581ca121ac22d8451669612630585f909315b561ec96d4b08f007400980f0b08b176c5ad544b843a512ac21cf511b755c5eb8b81f2831305740c458418c9a193c3248d3ab07f1b7c244583d81ee0f92c1dc64d0c9e2e8ac1cc4271e014d36213934cb06f380c70c96af1c2959f607b967cb06b255433b5833803a004c074583198c617846ee500fa01a128c8074d839b06176c6c8580ba39e602ac17c64d25e560b620792f2b017406cc059030b05718ac310859eb053107441757e7afce2692c13cef50ced569ead38952b04b0fec1f98360b047193421492f2b043146422a581f8a1a41c2c0ec60b09f1606e27a846708f61ae2c0cc4290935605e636927d18b50ca62c18328a74307a49d04f29882a3ca2c0ac75d2eb5604e0de8c44b023014c243580f881e07ca8e7d1cf246a1294925580da39e406cc05c4a32045473e25884bd2441303631a8e208b0f30542ae8c0c8313161c0c44d81a39e36045d75809a50e5d02c03cea301ae301ac02cc990bba3a92c01cf1b1cd93cae20a8f2a9df7193477d58018c8a14babffc7550eb61222bfec21b043a0a8abfdc0db20e15fe67f391a1231e3dbc8a757f797223d445cd57f58c9e21840fe57f39a2e5fc67a88cd8a8e303940174329865251c20c4c329031146d6213845284a7094c8a45169a2d246d41359154afdf0054009810eafdb158474957eb91363d42ac1d23f24b212c481451f78db612028f4c0492b0602ea8ebd0af22ea047c8354ffd9ffa475c838811d1fcd475e08f81211f5d474603b804b0171473645281fe9ffb42d482181231f6d0b2632782c903fd3fe603588529fef3ff48e68ff904d609dc7fb51cd9ffa09e41378ff69ff33fe413891cc9ffb3ff48e8826704e63fda8e8d1f704d2404a7fed1d723a209b47fe51cf8ac615745d84ffba3d23fec135827720093fee7fd8271239d47a68f4903104d2481abf4c17b2245551695f9545080d5f9e4998676afcb193c21397e38cee229410043e588620f92460c6f511815f862b185611c3536062b08d80ab3b10acace57df87760ec45d557dd8c9216daa05c01d28155f6e9f09366afb3007c0098172afaf3d4495b9740ae47190cb9157d58852109c69e42e7854e0b9abe7cf3b2bb65dde9c885328063188cbbb8030837f0c940ab97d52f9e09a40df57d5864a104c0ab96e31a5e0d1abe7c43502f20decb714e8d864a5eba61bcc371d195ece21697b2880700e4201572fae7e5f3c35c42438dba090a199c333080d34e6be8972e986f34e461b47ad8f5a35c46b283a91af908ce1eb823287271124b75960f03450cce1c9833291ff108c47f56a3802a5a8abe9c01500260442be8c025003e043a9a8d2b126a15f3e35d8029021d1d8e3b197ad8f7e20a2199c14d0f4a0cca959c325085a4acaba6c65701f65eb29b7c42f0faa5d349b7959caf9b0f740f257cb844a35f2bb2c6430b350ce6bb2833903e95f263d48826af8f10bcba65455886651529ddc66527755f16112915aaf87559caed8828837f10bc32d8179037e07fabe0c7ef033d5efe205834aaf7b102c2068db6af77074440e57b98816114abdbc70b26a1578631395e0af6b157c09657b39152239cb725731854e5cc2bd8c42d086a3a42bd7c2a70822))) (q (ReplayFast.packedGroup 6 0x4f491a43738036008c24e901b0172119c8ee8373026604e43c58791062e566c299925d156e2a9c2ae90ce86e7127400d802306e6406a8eec49d0036008c80d80b9027a406c23391dd02721e2c3c89259057a4932867c543219d496684d849f21294776234846723ba453a91ad2352456128c92c52358952127c91a525da4ba127c91c57b782f205f452c51cfa39e12bc26284bb24455d9625084ad20395a0e3e0846708da5d92910c6632d05406e233901b244212bc25097b7095a1e5480e589989724092910d01b2f6e48842348467098a12ec3ca9222a44311a4233901b2f6e405c25c87952049406e80d922108ce11a43ca91ceb01b46148c884a51fd148862348467301a40c43ca901b88d2119c910901b2046127c814522188d2119cc4c84ab096e4882c4cc46908ce48ac252923eb12f11a423387270c1602bc27b58598bf24e7294ec4452515472629e91c288bb6164234919d312612847ae91b286e704f405c400d88d24674c2c849d08ba008c00d84a5094246ac8d98ff501ce203440991cb239245fc365879b06e61e243c780b901764eb48e291c1026a06a489690c100ce0dd42da800c86e745fc132829b051e456c8b78373008a4f7494e9504b12b11a42339895230212a48c35895893e12d48c9589388d2119c8c6849f23395edebdb846908ce624ab83c4bd2e0d624ec499017094e4062c49c4b309424082bdbc4bb2f6d400620b90009ebb3d748d552678aea499ab41c46908da5a0aab8c0d72ae1623623484670e5a02cc27b565788d2119cb2b58898c9619d2c43c42908a162164f6823115ed61ee2a7925eb0eb156c4d94f5d9eba19f433f92b0b0b3119c8c657b788d2119c26084af243d49ae23484670ace13ca926c46924b649ac29e924ca87f1c9c05c4ed7897a1b0476b4911a84212d448843878dd612e4a1f4383870e0e0aba6c075280d5c4608e8096adeb017c09084c3013559b6030966ca8d74a6c9a5946b27e54d76032803726b959b601b81b104e6027296bc5d506824b5aafbc6610d0957ce3e79594ab7f013494f513f8d8e44faa51d4a3235a467c2549190aafb42dc85a866f2181547ea8f911f0b62466aa8fc5af0b5a44aaa85c53f217d4d3e0a1934e9eaf1f047ab54a3a9464684256918ea94712fc25391928d0718ec341546794b6040456b54118c7e40d29b5d36b0d214df635e87152e221a3a991c3c526454cfe91d8960a07f40fc969933e8e8b1d144b3533f92ce520a1acc07306b14cf6138806310a94ad626a813d23a11d1e4b3896f0e8d49be488913ea4db1bb49be52678e4e13c289fc03f227d497e3939466a4af06d4a5d525586d6169c557524fa5b25d32924c065006a06dc04e473b8e7605c291dc0552a15260627581d712fb04f405e400b92fa260494b887500160372919c0832cbd444603081b1222148a634694112221486e01c93448e8b25bc3a252098d8212f49f1520582624ad2900c4692f6d47b635e8994a3cf0164b3651458066048c04d51438dde51ba89fc50d08e9445e3029518a22312f4a8f50cd8b8e555a84cc7eb0b9941060dd85e2a07f1b142838470a06b1064415502f80de2152813c01d0a05407e03a804b050202e2805c8452b7d40061e9947e9fb71cc415e874890ab1bbc42a4f31ae8e09dc13891469e0701247984a71884e193c97948eb883a18fcabe48e9889257ca459c43d107d1e66330843b04191a5e0bc9315075a5cf234ac0390d8e506a2d2c26714a514b603980490b49125e4599504877b0dc41de88e9092e4a6c34a449791d623a44bf929b3109039e39480e684531a5c3d74117a67e4f72073c49d0e46200437f880701ce006c00980190452015c026849730ea097c9f38799259e1e3c3c482b12a021cf4c158116892f201cc4480e70452015c02688011012016400986ff092e1e542968365093a1e6424589910932078c3f78c3f1882486cc3d84c120820cfc80047998f3229c492784ab24bd29c625784c124911e6681a902f094e409a296c52d206a06ec7e6452d837a06dc88b4497adea09b413390008453039c00986ff093a201c3ca92ed092e492491484b3249d039e40380e704521e54296901f206a12cc817452d8a5a130425d92328a5b48ec25b925e8453201c40087233112039c114849d090e1214320852d206a49bc9279509132248248a2826d03620dc43c887990a9e6234c4591ed006e5522296c49d100e622407382290a5a13040de87998e46121c24286413112202440087950f224924933988d13225424c459143240a61648a7826d2a9114b63918487090a1904c4488012082409ca84899120163f6c0da806b06e21e543c8878b311a40fcc4586f520020cfc13383bd267a4fca114c229094e12bc3ca902e845340d4255989881cf201c07382290f2a125e24b923b093e497a24bc48b094e621a114c0e7100e08a4914924f09661e54c4342298dfe127424b40e78e46127424384850c8249b407382290ade0c5c2968791311914b640092570e461bfc24282290ade121c23398891e6e479c2968267240201d4c4a452d867e1b3484c803d0c82541445b89830f5e1e6429696d50176008435d964b09fe14d2296ca6d1a82592c15e925484531c8c242848731122004a559461294602f4b509201219a495c84c805d00e606a489f837104523cdc8f3803d04ce) (q (ReplayFast.packedGroup 6 0xdcc9338b3484bf411c0168023072619ac8238ad10bae430c3068575003600a412f98c1318e283c07889ff0aa65fea12fc637025219ac8238ad10bae430c30696570e4e192c35686a70046006cc6098c7047e097c3f4880b27ce2a0c53f8a25150a154c76e4a838776094a12fc01b208e175c861866b0c1a595c3538ad1318e08fcc6085750e4e1ab40118ee504be2d0c5418ae98aa653ba568d0470bae430c335860d0aea1c9cb878129005a008c40888031de63b940cf908f0aa62b44c608a0e95a363043e18637168e2b445258ae9084a619a861d0472115423e2348467231e44848ba91a1230646a48768143035a4ed2845c02d0036119c23686430f826322823d04721071814b415047b12e411459a98450c6e192c2ab867312aa226cc608b431ea20c5c55650458bf248821c9c667072661fa7a3c48d0a893b762ee875f30712b8e28c8450953f036c83f4a6bb1821d94bc049b98aa619da235cf471db904a609489b90aea11ac8228a9f208e29ac5878a070bc24cec571864b15ee281a823c31f02512a7e3028a9ea08b04a418f8b1c95ff1124b074a9f86e60c7c58749b982520c7c4dc4a9795d23d4454b49b9937229040f492392e3529ae31a98c1162926e62359259163a07dc234802d0046180430285ed161e281c0cf8b21091a05ec89d412988d626e482289cf025229ac18a830d145628c4548c0fb14eb18dc4c94a6b8c9600a401181110d5a1a9c00d8315061a08fc12f8a7514d62dcc5334a75861a0c5407c8a7502563c1c43e8431113658b45484a75a15a09a4138914f0f2a430a279c269229d04a64e7864b0052008c0889045137211ac53a8a4101f213cc56381290bb229d4011801b060e2a7c57f8b15208e02e458780931f6d411e2b390b495ff18d406c96210ce504a62358a7509e62b1c3bd80f9060e2a7c094887b250a5d2c9958afe82530dcc587812b0252021c06c926b162913ce07c846908ce10c47838087011e024c5038b0f208e59ac3ca84f2a08f180c58e50459372008c014831b06120c440898ac7153e2dcca3c8a4096e74bfc5afc8a7169b226cb164a1b805a008c01486671e1211241c9978c939f00a450d49b988d6275418d80290036618c07589df083210f44dc8031139d2bde339893b0b11273e4dc86b10d5a1a9c2348023003600a418a830d047e26fc08989c304be0acc06d840715ee091c4e78327139208948a79083208a1e342a1908495ef422c823908d0a861e34847475f914a19ca235c46b15ee153c233875f29ae0c542ad89d488d72bdc235855b31822752235c31f0036153c2358467005203a429885330c3a5cca57bcaf70aa6156c18f89de96470ecc1128325297d2c2e11290e28387055c0e14af78aa62c5255bd2ff09fa04042a992929513200c2fb819f074129763e486052681286e33398ae896711a423685f90cca12ca4f6cab713da6214c588a1b16be11ac2338a8908262c8c52e83b716e623f444d81ef1dce033c29b8b4c956f62c450d8a8916462adc1d383b716162bdc99d970e956f63145448b2314ba006c016802900466304b9c98c71e562adac64d33b02d6168ac63c41f0eba20a2c62ca89164629745af840f003600b4014802331825ce431c81f1113623f42268a89164662c450d83a70f865dbc5855593883e564ac61c425089963062b792358c8a48d25b9ca89089a2c8a56cc7272cd5175eb07844908d200b4011846d262e198c3f3819d0bad29762128429084e2b645b98f0914b962fe47e8f14aa0f0a9c0809506b11b182cc46576f805a006c233846d02e605ac3e086432edd2c2e1d883b716162bdcc5ec327316d574e321875d2be92a261868ad9317a2bdc2098b5f06360c7c18a9863151227b455b8b4d120e035431c95d2b17b0cd418f9884b14f105cc534b5fb162286c5af815715ed2d7e0a998b516bd62ee4068811202562e62249630b16f1f0c909c41d06c53c3e19384431e1d403e80784b1097a484ac5ac46708da1f3c32185a2acaf15d4b2b58b3894a3faac58d8b10c0a2d7ac58d68316bd62be7848449288562b605781e6b1574adc0f858a9864e0efc21b839ab14f10ecaee400d88d2467400684a32375629659780db1545628e21995a6a2df3fd4134916eb1431e34079578faf1e4b6444c589fadf6620ac4ec9b325fe270ab62c3b508a9582e33a867730f661129c2c4432d8949a62b08676a01719348054495892a19c292ec11328f149661b9925f161d48e63218b1ca46b11ac233960aa3bb0a6c12050d38c7e11ac23681e924b1432e1b986890aee15ac2b88b2f13b2434c06b90caa1a71a242b58577003600a4ad580eca1971a241b985770ae227642b58b2f0a9e11a43c690cb154618e44c9906f0a8641e2865c9d9004600a41838113159a03ec821501b8046006c05b8319017512ce0c785ce86e712cc1b98795203611a486584b92325432e23484672301406e23384a1095a461a259c373203611a425084b3231d406e234846706e6460c253918086e7119c8ee901b246a1ca41b9501b86e61ca4865901b21a647743c6925ca197477425184672036432c3c68543247149762a19268a4b31984318524d888a58c280dc023203604d41b9802927094776234919086e7006c3538373047e008c80d849d219f0c5c05c437388d2464400d8023093a406c05c846706e6) (ReplayFast.packedGroup 6 0xb8c85f419d862a0672353c64d24d111ae4408672833b11ac4f698630d4e0c7c0ce854f0046006cae5831b016a28ac32586370ce6255444d8a0f155928ae2ec8ad91435283e20a8f5103e2283c0a98b4302ae62d454b4a1b8bb20dcc59a43bf877e53fa50cc4351e0127260478f06937f40e4134827724191ad68b7915a8d633d9c20346ad8e4e2072353cee9063e1ab435886b50d4e0c34b97831b004600b400d8029289606743ca87932ebe08fc20c95cb1dd655540b989c9291e28644df8a67145603e4a744a198d5a1ac435a86a72e5e043c234846713b2277c2a186f3216242dca7490b9284a429a4efd07922ae0af48de49d9a0de453415e919493ab19343248b6c93930f6c01680231dd25dbcb8e49ad887a20f2236c12f021e26b44e44393821e11a48ce853d23890676c31846b13da275490a89d508d2008c00d846708da0e4c921922f033a0c7c05c89d9094a40b20cec19d0542119c2368393245e11a492189d5205a0c6425289d887271e440cec9d5005a008c00d802913be0c6c18f830d1ef203b405c944b229e0e4c53d98a50339277e23689d508d2119c921922f24c2128c4ec84692486119c91784a30d4e00b4011801b00520c2c18c944b047e510453d49d9965e2a8c00d802901da427c4ec446d821e1cfc3cb873f13aa11ac4f68469003611b4014831f01da61b4afa95cb101a200430e96d724b1275618f9216936710cc3b780fb2b0111ae31f846a8cff12a4261901688d7432c4d9867d0aee00a400d856b01d60c542b8854f0c12406c33f846b314926ce4d985ff8bfe27260878469231e42cc4e1c541232d26ce77e802300520c7c08845ff821e17fc4d6c53f0a7a42f22ffd0b5021e150c8d2446b88d64ac2087cb5b13aa27b408787871e71043e4ea89ed219611a40168023021e2d0c86985ff0bd217ec0cf8a4b141e2d1c597817b1359043e31c810e935b123488f410f821e27544f690cb0bfa2c72087c9ad211e043a4d6c10f13aa27b42bb9604833b4234135909c821f27544f687670046006c01480eb135a043c33f89c90ef6044ca3c819d13be270cc4e89b309fa22ac08086592b7106764ea89ed0052008c3bd811328f2197c865802d01ae292caec8609033a2c045078179143127265a980d713e5043e4d689c90a9e00a400d80eb13aa27b48658023154e15545a9877b0c0e286c08780b71ff92a9e4ea8a6b93da27a630490ca939327544f690cb13be154458a49ad93aa27b4865842914d62a9c86986090be623ac4d989ad13d2619c4e4445da196117458ac60713b12a9e4ea8aa713aa27b486585fd16852a9e4f690cb0abe2a9c584c5fd16692a9e4f68607219529ae014801b01d627544f6867f14d6277c06d95ab137d29ae4ea89ed01ae0354ad58aa68cff432c838867f0cfa3bdc95849d58ece2d6c3c690c3244248e458489d50052006c0758637246a29ac58a49d593be275431a9234a4b30dccc52909aa47304a4847c6b10d5a423a91ac8453031488609486b10d5a423c91052158aa64852910cb5b0ab6154c4ef521788d2008c00d846724be1c9c27a831b291d48562ab8b2ea1b717dc92f4edda096142486d4a1f8c9e11a423384f10c1617dc50f8edd16d9449e9d79838a1871e1c094972316c9423e1878780a08f486490a84a3242d41163c691aa961304a45845019961e211459e4b5b8f1a48d2584c6b10d5a0c343c04ad182124a72542c5d924bd2a0e284850720ed29fe212845294d7035c8384a59a306607c8d1446b88d2119c2354a3d8c9a193c5314a37a5720802512c10928f1282e31b8af693f327e450549ffb12a11a42339183231e128c8d049f98bba2ce24e7c637081e29c22ebc43d1f010036233800d23190e4e234846713f248b4251825f89624062094c12904be0e4c82289cf0c96175c4f48a590ab603e44ff860516b527fe2138373167227fc56c49cf84be273a2ebc39304be04a42eb8a25093a19ac2348557091a463c5358578944b109c3248a250bb2182c4ec93e50ab618dc3af4a2588d2119cb418b350e4e13c456c854f010e2892518c0d720e528964f284270c92538a501c0f913ff021c78349f988d2119c90f97072481175e12f9875136600a401181110726411401689f90bae4cac0d345d784be00a40118111136661d44fc839308d2175c4ff911f2152150c89349ff947a04a412f8029004604444d9987513f20e4c23489ff2c0e3b9430e8a03144a463cba48a37075245cc4028793104d28962d7848d0a86291430591ae940711a485985af091a42dc3058a4493ff28f4356802314624ba407d90ad06e2091c85783dd144927e63bd8a3101f61e3485a45d788d200b4011801b00524cac3f483cf0ef60e84518944b01f66234859848d14890e4e12f8129005a008c01485d71436067c088839313fe280c4d9987513f229fc51880fb216a42a40be878d265628f253fc77b1dca4cac4058a3d07625edc88e4a03943600a401181110bae00b40cf8469143205ec0c089ad140603e43f490b30b6a42fa50cc469223e42a42a180f90202449c3bd89c293ff0e4c2ec825f143600a401181110c9604a42eb802d033e28644f48a590ab603e421390a904025edc4559285161221744a9932b0ce61d9c94043938bae097c50d9683005a008c0cf8a51142a2d6c2ee97e884bf11a423390c304be))))) (q (q (q (ReplayFast.packedGroup 6 0xec373943d29051ebe03a8073163a01dc8b0911f232a528c4bd91928f37257c31595190c820164a618b2f16aa146c8c780711385002e4af85010a36148429185052a323cec15a94c3066a16442c9800b27820ca4989805d00ea01dc0389161231e41bc8ca919921d6447c85982150d8a00ec0a180c3023e037443888771092260c34e87ae80170034a8c85930b22257c27f85010a361484291862f0c4e18ac2828f3b056a530c19a80590dc6086c37e86d10b8a594c866957506521ae498986e70e0e01f47fe8b291fd63ebc7f68fbb1fe23fcc7ef8fef0d7a00ec3cd800a96532ca413891b7217215048d04b29a2d6458c2a090ac8da3463c8378fe5232609e40918271098645cc8b08f93286601ec03f82f3041642cc09f86d08dfb0034a8c859112be13fc28d85210a4618ac2828f3b056a530c19a86e304362ce4403918f20de46547f29199233655d401981230d8a1e6c35c86e70dfa1c0c8cb916100171cc410a800b0f5d2c86122895f0a3618ac02c951929861b8c5948b3516422ce47f2826d22e60a64a8d8960967300344af84ff29861b8c10d87010d721edc2494b358c822cbc03b8071231e464c4e1d0b30f16270a597ceef01752ca600682450a0218ac10d871304de2c8458e80bb005e0ca40c481cf2aae45ca590d6f92a364cfa58ec07722e602fc99f4b15826a5a82587c077287108a635f822928dd2b560a381cd0b8e5cd4040937508823cfc56a83c5263d2c2602a94c6960f09f4b294b0185264ad2577c04b23b92ba6b4d952e95b32b647f284a11fc52b6625d84af23012b562c981cd29292b362c9931c958f36740808cd4955b524c1cf825a954f00dc030809c951b2414ba04a858dd24c2c9524a7b920a29ae1d496be94cf0c0418280b894c736cc06d8e54932f06f44cb428f80ea0a3ca0447dd9eda1f748a24a5180c6545a522c6c304992156171806910a9290609c93d4947b5ebc47e4a1f977603e46694a1b83b6280e14e897c88af156c22b49f3884e103c31b962303e517a62bf85e90b3500c6018840693db476c8a749e9844a0b0a070c00d01c251c24f2d11d1fc206ac87349d59e0605aa234c1571ac5119e6248d930bba36421b9d8051d4d04a600b93a4821f1e3c41440298052043c84d85072129043e285850d245500a692d90a50a1248da006c02913da04a40064023ab0e4a0c97f401b8786536a006c00d11f6006c0878429005227b4422845c801b0dcc00d810f085200a44f68845004628f40068469250a266c80587d113aa19ec0bb97090c6e103c2338b390b624cba37bd2731546054ca504467801a182c01489ed003618dc94289d50cf6043c4cd900b108a008c51e846908ce497c2a7867712aa257444d8905236646748c692730dee2a8a4eac02306e629145538a5086e7008c00683730c0a294400d802913da043c422849d13aa48544e749d5b1822754011800d06e6181452849d586e6176400686050036043c214802913da21147c889e4821f003408783730c0a2d92087c02913da006c0118a63084e28f40068b3d021e625c92f8ad913e6153c50140238046420c00644b3881e18dc078c55b25e5008e011801b005227b407884b28de3102c97944b3805227b400684b313aa18dc378801b12ba24145b285ff885211762078452833b0424b1a410f8c160032011c023001900a64f4800c804704a4535401b801a420c0ce8b1c801b067400d800d13da422c01188451639008e00689ed0252422c5b2400da1960034011802921a6043c33e845c821f18fc006810f08d2008c9588f491ea64b042a18f0a88bb04442ff401b803627b48658f5d08ba006c4f690cb0c0e286a22ec01b13da003422e4a1b803627b400685590aaa2cbcad59780942b107c3ae91a6940f266cac345198c6e3c4428c8aa2805b035c826401b833a422c58e802d0036422c0b68129140e286c5b28a150852193420786372f2629044ae8905143e2a8a520c5d930f619da503d08b0252281c5b24a1f874e0ec457798bd160d281e214864d13ff103c31b932e93f352244aa446d88160edc22843938cca2b42006d08b033a2c741c989ed02520034078c84516c9003600680f0872703c41b9863f2b8219f44ff880d0f22209a078c0f113da432c3038b0881e306742348467025203c45948b0f072615d439384f508da1dbc5468ac688db043c2348467232e46248d291b708da49b483c43938aea436c0ce8a41140e043c234802d0046067c590817b2cf503c607889f9148a04a40ce9019021e11a4c6091c5233a0e4c5338b2e93f315d453d86370252211439398c114c62d4c2a98a1e81e327e40788129154e2d92078d8c101e11bc633a85d92c1503c62148845021e03c42ba87270eba1e5a078c637003600a407884670aea1c9c5428efb2b4e46348d591bb20fe1bc43608910951b04242ff49f9951a1994094819d20322cf44fc86370852569c3b7830f15992a360f48a8d2562190c59a4a8d95a207a4094810f005a008c00d8029256219143218aad108a15d4b2b872716a6512c54687971ef22ba2556c64b155a254c4cd8b652b0e2b52556c6370cee19d42a78a84954f1804b41400db1260032551c40f310d2a5e29e91a8880709cc2014a7b872646aa533c5430c6a5f920e9c1d32e19292e333897694571cfc7bf43bf886e0efa507d16d2386) (q (ReplayFast.packedGroup 6 0x7dcb9f8aa10e7e044453283a7019e2ac43f787930f0e42d47fe90bd01660e8c29e90b29563046c0fb8a8f01ee0874110839d074244c4bdd97fc954303541d3811102360874110821b1fba3bb45138aa1073a10fc547973f01ee42ec855822b116a25c4a914aa181aa0e9c10e8fdd0222299410d8aa101665bc2550c0d5043a1fbc55886af00422a8424c8f1d091a458278ec3a701aa3f7410e82211dda289c07c83a70442044406a8a6506d608747ee8eed00421abc3f784991fbe3c740bb8aa1144e2ac432a87d12d1a07f27efca270236086c547973f01ee42ec85990ab2cb64f727eec11101aa29941d3811b043a0064010821b06d627f489980b715420a8c0488fed1fba3f7c11588b125364f747f289992c72452c4c893291f9e06d47f4514b944e08747ef83a704420e747f9843f01422a3cb9f80ff1f6d44ce06a89fd022229941d3821d04420c2418d8a8f15360edc549938527122ae455989a1073a0e6c0bb85ba9343086c3e198248b77211432687d10fde402c55889a10bba216c2dd96f2a26310fcb9f87912175445e3e081728223044406a911689e713cc8b15117823644c451391171fdf44cc4fe808f043a086c1328019004202d4ba3878b1fea4cac4048fef157220cc7f9513387860f1c5498a9b084e102cb5a513184ca046c10e80190042088410d911f31063bb405a511fac720f3c132811b0d5e087400c8021043602d44fe808f2e8e1e543c592df1fce3fbc29e8fe48223099408d821d00320084110821b074e5bec05a8eed04ca046c00c802104360874b7d80b9019e009c88f826502360064010821b043a5bec05c802704ce09d48b384ed22c6047c08890aca23f451c137915309da453c08891e2a22f0994067811b043a0064010821b004e094cc4180b909da04448eb50ff81aa299286dc3252f3d434e3f287df0da25c8a865c3a92565430e3a790c310821874313882d07ee1cf2861c3f307fa20b485bc6210e791fde3fb8f0290871dec42150178f9e5352127c24f263d3f4e80b8fd3226606dc86f5017a02e3f0c0d890fea02f06b40d59010910304ac44086768f33154c5cd445baeca405a166c43b0cc25c0c3cc8f3d03d2106479c845b059a1ac2852d69103fd427e52e895f2da9427631d87c1104e270c9db986e963b198458e509b884a5f5a847c4452765422ebc78ee6a10756c444c475185621d4280dd3e50ab65b42307c5630c1d40660bd85dd05913fc622281090411049e27e855510fe249442e81270a22151c043846f091613da452d72d114a115a7f5c5dd0ce93e7e0ba883e9f23040c00647f18fee1fc42484f6d8bba3c327b3c6371e213d76b778017268d3d4e06a96cf2c593d3e422846c9dc321147704f49881e62ac551459b8b3e59bc2cd4f198ede126a503ca0711f53c1e942867a9e07198c41d45e98c7e197434097230f824a242f4959f00ae05fa77ed73d03fd3beec2f92fe9dc310a477d4edf87164fa25c1c03704d2018cb4b93f28f4b1bfc3d2849094b3154c52c4b6d90561874311883f257e1ef25b2c66f22a1263637686c109461c524bdc6c1161e452a01fc03f2835172e13786bd12f62634126911922b20dac0398147155e22f42e5914c96b70314027800c96a712eca894b4780e204bc9fe4b43a91a58720bac705105a1ccc0ba4b3d8fd23c6259cc07d25ed2cd6399870709212cbe02f80332e212ca68d490bf02423fca41ec12524ea07ca3e9d5772e460fd41f987d3107a1ddc3684b218fd24cb258ec63d0ada1a1a4e1d56f0bfa4e8a4bac64f239a19ca4b6c70905ee0e0c12e482f8dbe20ba006c00d2519258600696aa90f30034aa24195801a065243bc00d28911df6006877c90e30034ac24849801a5242202c00d08091fce0068ede8f9b00343f947bd801a3b823ddc00d26091ebe0068f9e8f37003496746fd801a4b8a368c00d0f991ae6006964a8c5f00343dd40df801a037a2e2c00d2261148600693608a03003497d4175801a05d2248c00d0d7100be006802e86af12dc7a743298dde018c3618273006e0ca49f98357013a0eb4a6e953486af1b0c4b643298dde1b0c139935885af0b5c902416180c6550c52841418cc61f9c41d400b92be140428d85210a46141479d82b52a32530c0a085910b26002c9e083292626017403a807700e245848c7906f232a4664875911f21660854362803b0286030c08f80dd10e221e442489750d361d22005c1410016257c28d85231e761bf40b08357231e41bc7f291930246130ca814357801a54642c8895f09fe140428d85230c4e18aca6186e304361714866957506521ae4989849100fa082c09f8ffd16ee2ebc5c78bb502f644847e784c32249058688b81418c56257ca8c94c302820584951816706ae25820b0c6e302c22ce48c881411fca18bc4af852320de146c8c78123098231145c18b21027e4c9c8b0462f837206f4875923b22e505860a0895f0a02146c291862f0c4e0164a8c8f3b29861b8c3cd923b02ce058498987af23223f94a5186d1302645ca3d7c6272a32257c28d86830a4618bcb29807d2df204fc7fe8b77175e2edc2f09457233d1e6ea8c895f0c56530c3e48960828300344af84ff0a02146c29085230c565464a61833500b21b8c10d879b0f5e02ec01791e903520504194818912c2555c3de906f232a528c8c990eb0d72) (ReplayFast.packedGroup 6 0x16822e5c9f5144e055c06a904c85e3006401380e90eca0bc221bc63f1e2e15ac3ad95b6814318fcafb80a1043e0884ad786850c52172c36683cf2bf210dc395843f2b76101c4e8841f00011cae59286b30d5e00840138ac30f0204643b78101219110de2e58427024a102c31f95f701421b341e78437004255e4357868525be191c8bb91730b5e5a2a21bc63f2af256bc21b46cd8b9618fcad79579024a1b3421bcb6908261a2421a95bb271215ac84e84368d9b18fcabc95f72b5e1abc35b87ff005600840d392df2a3e46448d885b52245172e010863f2af21abc34292df0c5256bcafb8125043e00ac35b82210436295452f85cb080e107c51386cd07ba0f3c5108a39034e1ffc11287d5225e4792366c63f2bee1a2400c8a4d2e461f04bb3862d30dd172e1f9957714990bae0bb975c84930eac1da8afa81430e9c17595bb0c7e087400c821f044255e4ad786850d1218a4203841f0b960284366839b0002072412489e08d9b1abc00c802100561adc0d387ff03c25af40b945cb8032009c074821d0436172cb7d8aa121fe26d22e5c021003215c405c42eb874e18fc00c802100560fccabb882d02e6566434482eb03c110de59f96cb13c10e5e0c9893e824b04941d380190d122bacb9187c130de18b440f4125824a2bac31f801900561f040b589c286bf1f04b94435b8c7e57da092c63f024a57dc51941258c7e1abc010802b0d6e07dcabc95af15e2049457c83cf15ba1ffc0d387d5030244aa175c1a7072e1e3c40e42498c7e5c8c3e085fd0b42207c2cf862d2999049631f86af004255e457892df22e612349c48ae482232144b4340ed88265e4a044c6632f1501a68bb917f0cde45d2000c11b043a006401082210436009c1b58111011210dc03487a901da0d6c1af839b024a0d9407481c920ce41a405b849d0d9a099439590750d1a09344b380012959049610e843704420d7c1ad80ed010e01a43d480890222046c00c80211526172c77680b71092092455e82a7024a21ec43e88d511961cac18d8adf2c2a109439f82eb0ece5adc2758796909303ec1848abc8b970874110839b02ee0e7451980f92a964e3c0fe8af90caa1fec578435f86b603b404380690f5210dc088821b0886110421f982515f228cc4248abd2a9651521adc069086e044408d80190436009c0749067067e41aa124c3090111045e07d80f9145903b621b80890143086c10e80a080d310dc044821d043601a4050c729054501a60348111011210dc4d0835b02360fcc13286af043a00640108027016e028408b83a103c224fc400945d09320924ae780ec849341a4835907320de419483a906d0972294a08bc0690236006401080b703520dac0888089086e0d6c220843f07e609943578221043607240c9835f093209244c8906b209a41bc833833d022d092608d973f043a086c8ae9147215a27f487240a1843a00644019347074101a6044843713420d6c220821d004200ac55880b31512046c1ad843f086e02241b5811108821cb455880b32e7e099410e80190436009c034915d228e41a48b29167215a27ec07690e50ace172c8b184cf0a7e4582034c11b06b610fc21b808906d611043968ab1093a5cfc13280a109c2133c03490b9234214fc8c940698dde1a344b2929b27ba4fcc03490b281430dac0888089086e0d6c220843f02361cb49c48ab101661274b9f82650032009c05086ef0d1a259494d93f300d2410c85880ed0a0a4b1a050c21b06d645e48d691532172461c0348bad117e028412491b901ee1fbcc2b8a5a8b971274785806912f613c43c98a450b953c2e10e821b228e459c8af8bad28f525ee357821b0dde4fcc94d89650e32527c4bd4ab1843a086cb784a4580d229122e5c21d043645248a391532156455403485ca93fb0cf4424435b934210dc04481110236087400c821f0442009c1b5839d073603a477b840720d6086c83382650032200c40090732ffa41d44fd904d06b607249c549fb867a4d0c0dd931a9343009c00c811b022203a483d4849946603dc55e4437879a022608d8111011210dc1d38a65223e3fbc513443793f62992044c111043e08844fe89a11dee022453984370832101a044c111011226848358ef713fa046c35786a90d6e08842258321087e212420e8aa18436419c00c802b14da0cfc19e907b222e41324fec0890222046c4fdc019004e03a4113c21d0436419c834826720d50226088811b043a006410d89a120ce41a4044826b04d241d47d794ab0f2a1e2cbcc4089878a087408889a120d2086c833811b003200841b58a6d044e0f3c05a89fb1f5e02440448a77049a1c9c83a49a18236264600c802701d1044606a81108b7742ac15e90ba8223044453283cd0b76046c4d08a8f13221104513973f01ee42ba4c8c21d0b76457410d914902222994110836b073a0e6c4fe88b1260e4a6c4b393dd22e6264424e872b2a7e45e24fec03d269217243669179100245ea4d0c111061229922ddc11101aa2994184811101aa29941d3821d0442268451384411dda0e741cd89fd02ee16ec18d8a9a8b772a3c10e83b715264e1455c85bb11d62aca4d0c0d5151e0e9c08d821d004200ac11081f701ee5cfc55089fd15622a6c1db8a9313420e6cbe0839c956327f47858019005610dc95f841702d62a4c0ab90a69543035454780f70236))) (q (ReplayFast.packedGroup 6 0x4d2c23b894921ee0d648954edf8e3e470c376911f009243dc23b8909269625242a1912b217e0bd476f511fa95e52e40d494bb22550d56376826504d609bc8ac917d00963b64a5c91bf22562524a5d8917035e4b4c87b913f06aa41f416894b6a22f127426a91a9222e45b4377826b04de45648be8ed9017e46fc81f91c6a22f1c7c38791c3287644462a090bea1ff09d48ac50d382661f763ee8f738dda4bbca12896521ee4d2c1ac894922551f7614e8293050e45f48ac916d1ee62eb44b344038fba100c83e90c996b643da84ec07900fa547a83dc1b9036643dc5ad912aa0d71f8c197839ea02f190c3e097230eaa1d3c415881507ea1c849b6849081cf2064073881e9fdf15ac344467d8c62170433e860c9fdb00e425d940e9fbf0d040db8c3e802f005c00981a2830b050c1ba81ad03093f7602594e69fb7142c364822b289e3f6a7cfcd671b3636646278f978b1224ec7b64f9182a607d27bec77726553bbe3318eee9e63181499583cf0fd21dcc3bb850110311f4e86987c10fa523fe20788fb11fa4a1444d867b035e07c2429c40b11fd01ae03588529e5b10acb2e4a918ab62a4278fc5ef202d3c7625797649e1f09e48884f0b8d7a4fc277bc4b52e0d3bbe0c993bc96d31ba49524b618c9e3e5a3d2c2210f490e5e1e7839686bf190c1af435980920d62421c44710850a3e277828e95df0f147874405883a57ca145c28b2e990ff61fe84048daf1b5c5774b5789aa50ba59fc42b254d2c9620897a88673105419c468bae061a2a58ec0632a850b961f482e4870310ac1c047bb887e1eea239c04308e523fe21191fa90a709bc42948f78ca623da1f1c40b11fd0cde1f183368c2f036430b4b1988664a422e8c2730ba12c0e3028eee95f70f6478f4af1885a5b92571c3cf2f212b7633187f1107d2b6e4a992851ef92b0e7cf8976957f10f4b074aa9a9d60e8254cd3d11f2251e2549d6d51e76297253ecae30ce929bead8895294db1dbc8e24a2d8c725c5a4d0c4272f4e4d9a259c0a113d510061d483252f7d0f0695d916c8493226c4aa8456822f103c213864f139e114c08f95ea81d70084013925c800303ac050811b0032087c1108027022e0c1c07483c1000228b477b8309096610742038421088e11141248561148e2c445a7884513e5092610d9067043a41a48388a7d0f2a1002000ca6d0eb6045c07583090e9a2a4c08b830721fe00040758249153202841e089a10846113447e889b2e462aa2536c117060e1d6c32280a101d60f0418498290967086c08d8019004e03a48338ef9043a41a40008021096609a41358faf287e41d2259ca7314ca29bc536989b081e18dc211832514220bea1e0c11b0032009c074821b04622bd455980d520ce0c241128a86822f046c178811701d6028416e8001078203d4a3c8add0c9603ec5618abf15b6108c42284b295bb03ec56b468f87523caa1e0c2dd022e046c0108027078228b4089904287830b7408d86b30d5e008410d80270eb6044c85d94792156410c15e878115725c2c54741178236086cb9f83c104ca1b3416e8add145a14143ad8117215642ec2dd822b289e1a3a56ec11b07821b34b9f811720851b3600c8027062203a21e0c11b05e2046c075832105bb087c10d841f0eba0b72075c0a10236006410f8221004e10643669863061a5cfc18a80eb145a0c6c77b9043080e0f0422c8227150e29a456e8a2095d7035c52d4ae5881e61f256fc55b2e292b762b08a5a95b3103c0784aa9ac5a2aa254cc0d515312a862148aa0957b104411283b5057e0fac7954ab188263b9a124c24915be0ebc56e4a7d950e29cc5328a7d1516103431a8aa1908a60ba549c0d501ae2a6c3b28b10951310a42128ada94bf41cc83684b920e9028647580a08d9b07a43664a5b927e03dc95c4a55843a086c8b5915704d646da529c3cf26412936207863903e129162ed8f0c94730ec47954a2d81aa035c55243c1959e291c07b89da849f0f041274a1191f623f4476889b056e613a4fec65f2c0d27d6327931493871914bc449a18816103454949918c9a20da4bdc9031266115a101c76f0202080a49fc64f2cf921460bc912c9093267cac3472b854e3cb2366c43b08324afa2e5c7930d1100ae10e8021005608840cf97370345162e56c980c8ae7087410d856d9e625d1c8b3826922a506fe9cc975c82e318ecad741258faa436a050c0a10bfa1adc01585f30b16006430481710c0e18fc010821b14222bac5988125149a07a433082cd0c622c641db81bf016e2784048939310223f820dfc6b3004e2c74281412596622d5c5758a1100421abc24c8019005605c40fb817b033e055c24690dc8143049431f8019005602840b585cb0d9a104c50881570e5606fc58c856d019e07bc44c9285307255e45ab41bf8c7e106418c95af2b1a2a045b08b03077206fa2b6c6cd1422055c35786a900320084424856d0ae6122459892ed21d243ac25090ee9093109c31f86810cba2d5cc338639086e2cfa395c2f113c2413406a80d715521d9459f46cd8c7e1f042cf94cd0d9a1caa2e5c5cb0c7e1a14330959b135d172e0158019014205ac092863f0b9657dc4fa472b8c7e1aa400c87c10b3e168431284850ae21a022e5c5cb0c7e1cac06b95f7148d1cae0ab811b05e241322e5c11b05e218fc3b295f70b951b36b9187c10a4e) (q (ReplayFast.packedGroup 6 0x46a2542c2752965147e132829d296645f2109d1b10a1645644b98085237243dc1098265050e0a748b694b522f9084e8d8850b22b243dc04291b9009a25cc267821322fa09d4a5986e7161d084e03b80b9027241f409990bf018602ec36180410426534c895814300ce147c1358999a5ca45b228fca79079e147c4a189672a6a45b24b9c04d010a46e487b849d095a12fc8cd91a900ee599c09e8b57237e02e48e18265053a45f454293428a1746c404291b90a1612b425f919b160246a2285c50b23362c0426789728a173b648df86e305264da483e850b009a08fc15a808523721bb49be49739db20134371829304824da4a8c895f0c8214d43e4982a8a171414285895f09c246a216ac2fd239103f62648368818b1644a8c4097a5ca466a042c0c5217e1e548d480851fe62d542714085a1ee03140428795235242fc04b80fd09c63d64380881322fa09b4139916d2ca2456207ec08521ee031485f87952352025c043853f2336204c9d48791101a45f40ee91c71dd63f7a04bc121006a017c132829f051245f48b682d5012e03f489593a909c714fc8cd4085818a42fc04284e31fe5247685f84e396aa138a042c0c5010a148e3ca90bf235214fc2914085818a42fc042912b0102138a444c29510f31e243a4c5432385021687b91b1037200d406290bf00be021c0bb81df010a099414f828922fa45b407e8b2f012e41f4a888b28810b021c8d8815b22b21b148b6808504d213346228795098246a2362d0bf0106138e3ca829ba3360a5629f91a882b7004c04391b1217e52c483e811d02b6174ca8f8b890f2a04fa0add4b11ef2122c26694ed0f2a54640059324818b43dc062807900e201f403d912b1fe6466c8b681ab028600d419e915902b646c484e84af123a4d5c9b2415b80260a543da8335299e0ad47bc91bf09c64f3c4af878b238e14148e186c502b64fc44b88888818b03148ac8059053646c4271951912be16448e38505052a3de43c594cf0f6a46fc8e182b5066a1b143988749310225ca14dcf59018a4564987919b2a1e45b402c90f705363fcc01a81b9095e0a547bc94b1299e1ed48df907d056a0b3c165891d10ce2194439934b26ca547c3ca91a9024614f428591c301ba0be40608119040a21e248ed4b120fa018c273c0990246230214dc5d900b20a6c27380bb0dae54641ec87c910310316062932722d92316407917c818b0ae47f98269118a466c266953729ee470c8d480c5026241f47ed852a918b1be4460c79523512136899917c8df30ae47f98269018a12ac08d813114a214f483e886723864c1c3c1822b237d0cf615c8ff304d200dc03c807d2256466cb4091b109c64f6c9e790f7238e06ac15dc143294903160b091b905723fcc13482bb053e45f4062849d095613048cd91b1133254dc9ed85c70b4e470c87b88c1225503160b091b905723fcc15d829f22fa0b54134803700c602744338865260e54148e3833d21ee5174266919b23c20314426433d82c246e415d829f22fa0ae47f9803700c609a416a809d10ce4c1c19e822d0d9214ae3c891be8a474c3c8cd42d5837a06dc8d893db21ed0aee0b091b905723fcc13480630576148c266919b05aa169c9b2891d118a21bc7a6914505be1be483e42d582c246e415c8ff304d200dc29184cd2336138c8d8968122560aec29590f7028e018c7ac8b4710ca451404e907d035241ec16a93750346110495f4b4782c246e415c8ff304d200dc29184cd2336138c8d8968122560aec8f093eb018a06a4426c53d20fa470c7b2912e8a5705848dc82b91fe609a401b91b12d0244ac0318153282e06e443388652aa24c1c2d3894527d6471c40781e68a4705848dc82b91fe609a415d803700c61b547ac8baf14ee048c83e8053018a14ac2438485005e148c2c18631109a26648cd91e110ca22c404e907b23624f6c2c890f7128a471a15dc49d095613048cd91b12a6e26649d493db1026470c2d3912b21ee23048be42b980e204ccc47416182c241f4029813105723fcc03882bb093a12fc05c91b1053a4ee49a38b4722a645f215dc0710262014c13586ef0d861c644b38965260e4a6ca72919b099e02e405b829d22fa4d0ca6f914c8573058483e8131018a3d8c8df826b0d8603d47ad803709863d5499e896712ca0b7c983929b0b9208b415d82b92a8214f48cd807d26e5058607a8f5b1b2e3fcc03184c302465a140b04d9784d61bbc3618071026601347fc919b0952455427291b11b2e25448be85a5296644ac87b81471179365e8d8826b233612a42a780b3229645f40e785d32a3e472c344866f1b2d455602680b9016e0a748be914b23624ee49a393fd22a7471c8958f6121ed452e13586ef0b4a52cc8a64ff9809a04cc038826b0dde1b0cb3f84cf238602e405b8fdb053a46fc8be95b5229646c425f94b31ff2453687b81c92255452e26785ef16714526409917ca28f12ec899c813236144c640691c6a25f1e0c8df41358a7a150c8d48135217d01be37d806f175a22fc48b93f324aa4d9288fc2791fe525be38f91c322fa25bc88bc4d909d62a5c8cd496f84ea456476c91bf093a1c7c8e182871dbe1384c458f3b1f0646a483e82b512ce142c4b78f0a9dbf46c41328713093a462c88b919b09e21bb409e835522da1c7c8e18edf22fa09d48ac8ed9237e3e0c4b3896525a6) (ReplayFast.packedGroup 6 0x12c426191b1233646a40ec859301fa213c0a5851b0a4a19f202ec05d22da02147f9800b00ae081409a8593109e1d842434135806a002c02b91b1026a44ac96881cb2a5201fc1c586a12632121c332858d213108160d48d33079e250c8cd405d810a3fcc01b8035001651748e386bf00c601740d481d9236213149d8953480bb002ca2e8713102a01740428ff30016015c7ac8593109e121c35082050962130c8cd91a90b861262102c00b00ae164cada91bf109e02147f980630dde00d47ac8c45018a03f4294851b0a4a052c83e867d0456466c458946b028e44aa062cff300c61bbc01b8035001651748e386bf235205844fd405d810a3fcc01a800b00ae007c02e919b010244ac09a80c5236104d626281b3188903f602b80c58b2605b202ec01f00c61bbc01b8035001651748e386bf0962311402e91a9018a42fc03c912b036651ac8d888b12a662b32062c5430f1a470a042c00b280e0754038850a806b002c132803522fa01648ac827704d63fcc145916c80b31b8c91d403584ca002c02b827904ea09bc7f9915922da3f74371951902ce0902005c085237200d4005917d040a0164132827904ea09bc7f9915922da01349dc8fdd0dc6546411f824100ea0b3c533959527d1016607e919b040a016489580c5001645f404291b921ee120c8e3956b1ec23fcc8b6804d0e3e517c09a91c28907081407e919b001645f401a8085237243dc9dc85911fe6546425892492d324562102c0fd2336002c8be8035010a46e487b849d09ca147c7f94059801645f404291b9018a081487f8058818b00d404291b90d861afc8ac80c5238d016607e919b001645f401a8085237243dc1029159268622e44368059238e4ee47f984b124910166005917d010a46e487b820522b24d0c983896701fa466c02c80352ad651bc7f984a9009a4d1c1ccc13d2351081607e919b001645f401a8085237243dcab58ff305264f0207ec00b22fa00d404291b921ee3d6426580fd22b22c1ca8c916d0b22471c7b0817fa19a44aa07ec059001645f404291b921ee1b0c9a18275294d031e26592e480b3002c8be8035010a46e487b8f590dda1bbc374919b22da470c2658b071e7e267438f82f722b244ac2d38ff325ba4d0c03081ab02860dac1cc400b810a46e400580418dda26548cd400b9eb2002c8b682850082456402c86e31e822c1c7c9823f233601ec16590bf018725b43a44041801645b4142803501863fcc04291b904ee0102061c04d09ca076ca734041806a010440891c68083002c8b68285006a02148dc90f7128a22c4446804101863fcc0268b468187127414284b12336507c4a1899d27de44aa020d0f7128a4c1c4b38085293e46e2005c085237243dc10a800b22b209ac06380411fe6018c06180150026014c83e80fd238e251445888b9253621b41258a5128320b7c08d8113217d03f64088034818708540059159010a46e413580c700823fcc03180351eb6030c83e80fd238e1b7c2c88487099613748cd91a90a7a14fc58e914481fb02148dc826b0d8603f487b40c38016456404291b904d6031c36190f70186471c07ed30d1289030e04291b9006a1b7c2c88489090e14a426591a9233601760b0950a808343dc0208035009a13949dc829d2862076c9e080bb148229e48e390bf2256017483e894501864d3a063c00b22b200d404291b9018e3fcc026829d168d031e24e8085237209ac122803500c612c4261919b2352031c00a801300a6597c83e80fd11624a6c12582df29ea283a07ec03521ee251411591c7110a46fa063c0351eb205fc8df80fd056a0af483e89630a5204ec35084832ec2031c2c785c1093103f60bf91bf010a46e413590f7008209142e488b1116a4a6c4b8824b0f1a470c5078f0b01fa14143508484801700d404291b921ee3d6402c86e305224da411f907d056a00ec102849d2a32257c2c78505168e3fcc13884b12336002c2e08b39217e433408e80c322563dec43480dc968f12740ed80bb12fa14e603b91a90952466a102c059052200d404291b9040a09c47f984e52862076c05d850b92fa42fc109c0770535081602c86e3052208fc7ac824128664da483e951b238e00d404291b921ee08147f984e5062e4f52102c6bf00c600ec38d824d12ca25ac1b5929b10da092c04e809b28320b7c0d481ab023642fc89582051a7100d604291b921ee3d648d882131fe61314285919b0a7245f44ca803522b20164a8d8b07238e45b435f8271283900d604291b90a16466c29c917d132a46c41098ff3098a43dc3618277006a50748b64035810a46e41098ff304ee1b0c285919b0a7245f44ca90f7236206e42628035283e0a1489581df188a53ac03084c905ea27ee5949514932b1bbc374916d2386020c4b9c285266d14e6285919b010a46e48d882131fe6131487b82790a72456419494b313f645b4374836b23860bdc96e4539810a46e48d882131fe609e4285919b098a43dc7ac8b0722da51d429c450ba1ee46c41098ff3010a46e4262850b22fa147e13c94752491142e04291b90dda43dc8d882131fe606e426280351eb2142c8ac80592a36471c35f8995297a09c4895916d00fe3e4a285c1b91a65084e8d8850b22b2084c8cd808523721bb44b986c321ee147c542917d279602148dc86ed009a252489594d3297213840998b2faa16)))) (q (q (ReplayFast.packedGroup 6 0x45b200fc035000a3fcc005801f238e16641ae9527016605ba00fc035093a00348cd86ed000a3fcc27291b1003e44ac4a4891b12d6509a00fc0051fe600d427091a9001a466c7ac8073003e45b414094c50e12472200fc0051fe600d400581470392007c8e386bf00e61274006919b117a0994137805922f9007e2cc92da801b00147f98b55099e00d48dc4005807a46e400f912b000a466c040930e800b002c01e91b900d6456414c917d1eb2015c00f912b1f0a45b41368063042a051c9ed91b1037a086c0a98f5b08c212bc04290bf00f22d6c006907d0182032c01980051096265caa8886710ca169c2d4887325364f741b5836f06da069c0a282070b2e5464a9284df0a0a46a409180dd082a0a9c1f84085807a22248dc401f801600f48dc93db236201ac8ac829922fa06f40438f5902ee079400f919b131645b4584828300f6056a00fc00b007a46e49ed806b22b20a64043817703ca46c48be81bd00ae1334987950928ba007c8b691c704da0ef419a816a80d700f48dc806b23361334a84916d010a0cf497e4085a17e00f48dc88c1001600f48dc806b233654248b68269006e4f6c8d884c126be1e2c8e1406b807a46e40358269010901ae01e91b900d602168b69327111242fa036d3272a1501ae005803d23724f6c8d884af00d600dc36a80571eb25a0437d912b00da46a4a8884df0c5a146c83e8487237e165c364822b057a3d944588b8326ba06a494d836b023604747a690bf05be081c69c406d806e002c01e91b927b601b48d8406b806e002c01e91b927b646c436a805729da12148cd84df235201ac8b6826900db5a04895853f217e01e437c406b807a46e499386c50a4500f60058035093a01ac8b6803d23361bb40428b67238e027c26e91b100da456413b8d33129e06f40d9896522fa44ac9a5807f0716123c98c406d801600d404f84dd236201ac8b6803d23361bb424e86e300da031403f917d24ae44aa04fc13523510216035916d007a466c042809f235104d6035916d007a466c04fc53f217e01ec0364085806a127400584dd0a52149c8d8907d237e02148ac82771eca06a40d9814b2255021601a84dd08f611e4035916d010e002c02b806d018a007c03f81e502d901ae01a813508f601ac0058085013e4562042c08510da25ac13886ef006a1274a4f4135810a21b44b58271006a12740058b672286471a042c06304e200d424e8087001602148ac86c3006e294404e81a9026a137426491b1233606cc895814702962d9c8e3894f12ca22f494d80792e0a2f4a0a5c05708f24ce209ad1a902c22ca2042c06b010a002a04fc291247501ae1388035093a002c8be832922b2086c0a5813520fa0b44b1f91c70d7e01ac8958b5b013e14a409d80ee813f42fc24e808723522ca429f809f233606f426591b082971bbc01a849d00162194436929b12d61cdca37912b238e051c8f341358066018c24e91451f1604d201ec083007904d68d484dd2361031613f923a80db002c02b8f5900da09e413b917d1f264562036c03d233600d406291c305ee4cdc4b9827d22fa456403691b109ba46a429f90bf1ede046c091937320f9031601e919b0dda00d424e800b00ae3d6406291b100da45f41428f9322b204d489581b312924d5c5534135843a002c02b814703960e2c12d887101fb150c85f40c5806a137454b406d801606f469991590dc609f49b4806d20fa46fc01991ec807b087401a849d00163d6426584c9236246a401e91c30dd22c1c8ac8277006e527c4b5886d2dea42fc17a94eb050a45f40de966d000a44ac02ecb5b20f900f601e8265266d00f601e897322f900f601a84cb236212740058f59037a2c1c17b915925ba1b0c01b836b2a92471c3c391bf1eca1a3483e896712d64c1c436822d2cda0cd489581472a5900d6005805728ba471c35f803500ba031401e8ff301fa456401b9505260e259c09a95b5237e2da48e1814b2706466c04189408297131425884c32362466c91991a8826b03f48ac805d001651748e38035007a3fcc01b9505260e259c45b8983067e164c11484c5236103f6005945d00ba0e9c38995190b26206a01ec0c50016015c03a803d22b21b8ca8c82810482059c05d403d81fa46c4062805d006a002ca2e91c7026a002ca2e91c72a0a00f4023907c826b4c1c4b3894f012d03f6062942d00150316005945d238e017435f916d026a164ca8c915901fa01ac194912b1fe6072406240fd801604d42c9951922b245b402e803528ba471c07e8ff3096200dc8cd950515aa22c4895929b0e6d03f68b6800b026a164ca8c915900ae56d48df805d006a075c062912b0e6e22fc983822b01fa41f409c80bc81fb002c09a81d70b2654648ac80572b6a46fc427805d006a51748e3822b01fa41f405b85290a7104d602e83a70e26002ca2e881a81fb0a4c09c915920fa00f4a82405d801645f402e9159010b0a4402c405da2fa0174042828522d9031602b9338810b45f4042805d006a002ca2e91c70d7e3d6c377829d1fe600dc03180c5236254d4126896712ca25ac983929b10da1724116824b013a0cec1a1842b054e06cc48540c580ba0a747f980630dde021401a800b00ae3d640ec8593109e56d48df80c501fa14a428d85250296051c83e867d225608ac7b2919b28d622c2042c05d00163d6414e8ff3098a) (q (ReplayFast.packedGroup 6 0x260198ff3007a52a48cd86d7066a3cdc15a804b006a002c8b680052316016427691a9007e0a6405f90f7238e010c2ea8909121a243c9a58875126e222c9b2853f2a3e42fca5c812f023641f428480dd001250042ee8564807f016402e85d900663fcc01e94a923363cdc10d8035001645b4002918b22fa01942d385d326ca245c48c92d325f2410487b9527028e0d648e380df0d9600fc83e406580663fcc276806521ee45f40dd91a9000a462c02180331fe600d4a588ed915064b2c33791ca80cb45f4005916d00663fcca54919b0df63cdc36b841b006a495c8958aaf1e8651349d0405d80663fcc27691a92952466c038950a80b31764005916d00663fcca54919b0df61b5c19a8035000a462c02c80732256547c2e98949122e221ca0190f7053245f41d083711cf101660198ff31e6e012c01e90ce806b00f40198ff3000a462c24e803523621284449919a807b00cc1508ff2806b12740198ff3006a4564025803d233601dc3809849017500f60198ff3006a4564025849d000a462c24f91a90f122c5402c4035902645f424e80331fe6002c8b680052316088c13380352336127c8d4880d12fa26048e383650c0a0cfc6b14035800a462c022800b22da099c0198ff300ee4ea4a04880d225643dc8e381ad057500ce002918b006645f48a3878b23861e448df8731000a462c363800b22da1bd401a803322fa018c01c821508be3d6c01e829922b209a402e91c71e8a3fb47b58909122606cc94d929710b2092c9f9879d045a0b84bd788e521b5017601988c4807b002c8b68035000a462c3c891bf0d8e43dca97806315d209a48ac891310de52c483e800b22da018c002918b007200d40dc84e6806b2134019c00b22da018c002918b007209b40199159007a00d445f88c325a621b47c5809d236206a40db81b121ee0174895403d800a462c25b88c0806b002c8b6826d00c600148c58039006a2424489934b10de3e2c04e809b236206a40d8811b007a44ac9d4919b26ca169c9f5405d828e16549ef91c6807b002c8b6826d00c61e2c01e40358a56001434a918a806700148c5803300ba00d201ed16d2386283ca7e4035801645b40318005231600cc13683a70072021c7c5966d013a026c8d8912b03524ea48cd879523522ca4201802b175a169c48b93648067002c8b6826d000a462c01c84a50976466c8d893a9225620340d883712a92471a005c2890f2a002c87b8005231600cc7f991a9096e019401e917d0ba2456401a8043264e52c485f907d00be142404c847310cd01969938b28807b00cc7f9808d22560184002918b096e00d400590f70086026443392d30baa01aa01ac0331fe6002c87b81b7035645f4046912a80674c9c85f807500664fec8cd40338a86003638f91c280171c0c10e80051eb2002c2d3803d001a3fcc14780752dda0124a2c91b12cb210fca8f814703920d647a18391005e171494582af0c4a187420389d527864ce2006c03d235200148c58f59010e00e425b803522560184006915905322c24a93917d00f6471c0d88b290d96026443392d308ea141c28491bf0d9e41f2006c035225600f48d4800d006645f2006c005231612dcb36886725a60d5c8df87832386150400640358016169c381807f006a4b7c8cd40359eb201fc5849159011a45f4381964d006a00148c5803d235212dc01c8087043a01942018b29013601765d68866807b002c01e84e909a646c48cd951f00fe4c9c9eb80598e9242fa01ec0591fe6002c2d3800523163d644ce919b094a00f48d8880d238e0174895806d22b22c2403d8879217d01b6002918b00724524b368273092d0176381803d236220348e380591fe600148c5800b0b4e26748cd84a50f1e3d64046807f2c9a45f4584803522b20cfc7758d5e807b01647f980052316002c2d3899d23361294381878f237e08747ac951f011a01fcb26917d161200f401a81bd22b242fc7b2805c80b3002c2d3828f09da51648d8852d2a3d002e005805900da3fcc276828a80db00148c5808d225601b448792f9102646c425d81b30bc501b6002918b1026203c8d88f45238d01668d4800b00b23fcc14584db23360b54a85406b901e471a02cc00b053245648d48033800a462c25b8045011a44ac40991cb101e46c433791c7036650da005c005231645f40058ff300664c9c85f805923522ca425b806b006a0c3c5d7406ba9d6138a02cd327217e00cc01ec879012d00ce0058ff322fa1274019919b09ae134ca7591b1006a4c9c002918b1fe606f48d48b2916a621ac97c91cb0cde1792019c00b1fe645f4381848b0066616cb2c964d04ba42fc895962f03620a5427481e50ba631c40808c3480674c9c01990be806b3d64139915900aa533c3da82f306a20aa2019c54305ee470a005c21d00ea0124b2c800b0a5a051c1ac84ed09b600bc082801fa352542c8cd400b80ea596438196ed29b6002c27684db235201b48cd400da64e42fa005c04900ea59647ac94d122b20a3c8d88005231651841828097091612842e98d851c9e08946ec4005801646e40028ff305722472005c035001a466c00f91590016246c4b586c3093a1bb438a400b806600147f9803509c246a427291b1093a00348cd86ed0016252429f912b217e04cc1ac4033803e45640028ff3006a13848d4800d233614fc85f8161050e) (ReplayFast.packedGroup 6 0x8847918603138a0ed4129879500d1002679d80550b410016002918b001246e4006849d094612d425e919b23523fcc00e92e516020f0200ec009237200148c5800d097a3fcc25a91a90946466c00e8b0122b1007600e917d001a1274002918b001246e425a91a90946466c02184bd1fe601dc25c91b125ca04f48b693fd21ee4d0c458929b29be05fa00ec009237200148c5800d097a3fcc25a91a9097246c424e8a1a801b00248dc801d28ea0024002800d006600fc27d84f52352462c7f98039003a46e4b7a90bf00fa00ac031916d0e1e007a015c00900660014006803f09ea13ec7f9803522fa462c8dc8f0f2256171c01c801d23525bd485f809d228a06a40db907d0056432201ac00900660014006803f09ea46a48c58ff3007200748dc8035007a01044b3896b25a621b40fc921b2842026c28291bf20fa011c59440418012001401a918b003a50d48dc403f800a462c00e800923721b0401f919b0dda4b140068ff3000a462c0049209237100fe002918b001a3fcc00e8033001246e426891b1007e1b9c37786e9132a45b48e1917d05ee020c0de92dd25be58e442b90bf00be48a201fc009237200148c5800d1fe6482400e8009237200148ef918a803f018496f85c72255003600e8005231600248dc86c1007e46fc00f91a90a0e003438c896725a611c2006c00923721bbc374800d22d9007e00e8033001246e4002801f231500fe01f8787238500fe002918b1db2456400e800923721ba401f91a92cca41f49d59110807f00740198009237200148c584eb09aa46c48cd90d301f9007e275813d09aa46c43ee919a803b00748df803f003e3fca01fc03f22da099400491b91eb209e413b917d009e456200fc01d237e00cc00f91c3001246e400291171dbd00fe004803f2371007e00491b9003e45b401fc27104d600fc7f9401f84ca00248dc8f590082013c38f915904ee3fca00ec033000a00248dc801d22da09c4135826f1fe645648be8edf0096076c26c84eb12a2007a00ec033000a462c00491b90d82010400e803522b209dc7f98edf00ea076c4ac84eb20fa24448d4401d806601041328005231600248dc86c11eb2007499b91c30dd23e4c028926f20f9010600491b922fa25bc88f401d84ca00248dc8f59003a004c03d8075010642fc7f9919b04f245f47a080410596030a020cf41047608fc1a786a10d460bbc12e82b3070500ce002918b001246e43608f5900663fcc01c804504ca09e4138827722fa45b48ac8035008246a402791bf0e2a259c96981f9227e141483e805105a204ecbb08f92809f1b741698f79047a00540098353069e098417786ab05660e0c12d4041809e466c00491b904f245f401a8005231600e43608911131a41f44b3804125a64d148df404f801246e413c917d006a09dc8ac827122da0994002918b0d823d647c482d9122241f2023c005231600248dc82d7009e511c87b4045800a462c0198ff3001246e476b8005231600248dc86c127061c6c8cd8043801246e43778998808300248dc826504ee022c8ac403d80c601848b6941f225500d60048041237100ce0218035233600cc8b68287008e41f401e91b1001246e4002918b1ee659e41cc403d801246e4019916d006a466c01e9159050e1bb403a940921ee0114542917c808b00cc8b68287006a01648cd4043806a466c00491b904ca010c8ac827522fa01148d8805983b650c44be8b2e808b00cc8b680092372010c8ac827522fa0a2c87b871f238600d48cd86ed000a462c23b8909269625242a1912b217e073c44b4043806a466c019916d007b407c025895b008500d64cc8033801246e4002918b0dde00cc8ac803504de45f405f8ed9238e46fc01e919b160240fc8d4403d800a462c0199159001246e401a8ed9237e00f483e913f12124d2c132804b04de45f4a69912b0dde25248d893d52862010e09e8b2e807b00cc8ac8009237200d4137917d04ca00148c5803d148204e48cd8355236100d601a91bf006600fe76c9158806b00cc8ac800923721bbc002918b0d821c644b392d3227e41f401a919b052600f609c91d0806b00148c5800923721bbc360871912ce4b4c89f907d12ca4a6c01991591e9a539485f80fb052604e45d74033801246e4135803512ce00ca01ac009237209ac002918b008a4c1c2e482b525a607e401a8009237209ac377800523161b043c38793238646a4a4d885520fa4eac85f40358a0a00248dc8005231646fc9a2850d235241f409e80ee8067001416d918a801707447ae400980663fcc01e803f21ee012400481d512a242fc005940712fa084a005c0331fe600fc87b8049001207544a890bf09da136c14d4009807e43dc0049159006a00cc7f9800b22da00148c5917d04ce01648d8804309b6466c2d2806f2255010e0049159001645b48be8267007e43dc01a803d00663fcc296804280b300248ac800b22da45f413380331fe600fc87b8049006a00f427793ad008753ec895403f801645b40049159006a00148c5803f22fa099ca65403f806a00248ac8005231651cc4878983101e471c1a28690801300248d8881300663fcc00491b129c244ac01f90f7028600148c58043006a45f40d692d7226100fe0198ff3001246c4a70912b09de3cdc01a803d001645b414c81d722fa0e8405e8371191235ac1dd83131cd1))) (q (ReplayFast.packedGroup 6 0x103c1db94151eed087e08081d8843b181cad7421b853e0a7427d42158aaa076a109c0cf25c1081eac386572af50816492851683f318f400641db88be118cb5c86392ae1076623084630cb24bd410041d78fa200020eac63929023d420e5d50d0a21072623284630c3622bc0ff41bd9152216c0a34195aeba07fc2138b2682ff02bc0ef417582a6079a0b6c3a703cd058620796ca823f1194231861b115e228c100811f03e5056e05781e2829755744a3414788ca11840bd85b8828b023c1dc81c6827b192c47d890325b224cc2a486130ce504ee0368210822310a441082a7081a044209ac3272425037e06f8613136504be066812392762ac208ec42b2ba904667bb96f721b50416231846511e103f68b89179094645ca075cdab108a3682070c52723ed037e219855b1e31037621292f2819b18d435340c5b09a2552061c40d1541030631c8992814310f420c8645014102fe09c82af019902ee30495f6817339340ab8ca28003000480b40b580021f4a050c0011585027e0008adc813b0004798409b80022a6204bc0011669023600087f0811700040ba408580020382041c001303501ee000935080f30004900407580020652039c00110ed01be000877c80db0004438406b80021fca034c0010f99019600096c880c700043de406180021eea02fc0010f5d0176000879a80b3000437e405580021b42028c0010d71013e000862e809700044a6404780021402022c001092100be000802e807b0fd441187a6806f08942ab914e806b187410640318ede541a013c0f72085008633080198c7e5702000c001004e04cc09e831d061e0064534831714ca1abc0108035006228840809507216a14f402392df216500c601a8001004e04e4099831d061e0064534831714ca1acc357821b006251e43c08059151500d6000802702660c3c35986af006e51e43c08034806f0064000831d150e009c099813d061e29a4510803d020242d42ab853d2afa29dc26c90b2804f000418e830f003229a408d821d0042086c01380450f261e440258a87009e0464510803d020242ac7db90b5217242b43b6803700c6155ca90404f809601143c38034809701143c9873f00020c7418f801914e60c3c534831714ca008401380310232288409f80cf2c2a56c4464404580020c7400c9723150100f6000831d061e0064534831714ca541c510403580020c74187801914d20c7c53980f3151600f453640198032000401a81330f0e1e443c98054806b00643c8857280631e4c015c6610c7e1a1a00cc04500320004015947902665b6402f402b806a00ac00c8001061e1acc357821d0f0200c490740358032000409e879500bd00c6015801900021abc10e80212406150429e90c723fe04cc976872700bd00ae00c802b000203d4028813d061e1acc357804528f21e04027402b808a0064000821d043601743c580f300c23ffc0288031026241dc000831f062e0c74187804b014200d40154061826642ea028c01900be1e2c3ca805100c209a47dc85412075018610d90c50a8247ca02fc21d0436017a028c21d0436480c8a7826920590116000830f0042009c08c805100ba1e4c022405d8032017202fd1ef00be482c134903680bf09dc135900880bb087410d916880a300041878021004e046400c87910f2a1e2c85d804fa34615048de404b8f2219144078826808b1e1c02a4019808a087410d856d0e7e011435786a900320084b918727090e4bb459880510b1501160508045000204e4099813d0e7e0c5c187821b151e2b5c027878b13be012c2a0914f057a41c2027c21d043653bca7485530aae14fc5678ac913b2133c2994045800204e4099873f062e0c3c35986af04360114559804f28f21e0402c8b6e808b000409c8133027a1cfc18b86af0436011432296a90a660a5c41383f3083a4ee49458b0f2afa04045138a3313b20894a364045800204e4099813d062e01743cb8f3500be011452c8aa480bf086c2a98557154a2cac27789df0a8255f202ec001061e1acc357821d04361e043c5947929de53a42a98101148d01663b789de80ab087410d94ef14aa1504a744051843a086cc4f88130ad9013e000813902660c5c187821b28ce2acc025c5bb2085011e00c80210d1217d42f880ba808b087410d914f008a0af482490a105c64232022d26524060b8c86840438f820662020c40b134100fe1ff8629108100d67758034807b2a1c4228a8a806b2a2401a884515162d3c55c8af900730ed47954035950e2bd41da8ab31e562d22019c0db2ce63d42018c21d043648448fa8269207900ae54d80db1621007e4df903923aa09c48f8400d8cc215ac34340018d661abc35486b700020034184831b062227044dd801f135e5cbc36681010002086c82185bb01b61d6c4ed401f800227444e080eb13de000400e8845096500762128a072e810036050801f003a00044da821d0032008410d800d016a627a00fc01d000226d400c8027062a618c4dd80e913b6036c113401d800226d410f8221003a106422c8030803b028400089d1136a087400c8021043627ac00e80b5003e15b419086b5108a27bc4048ee4803f0bc416e401d8002274400083a7079e272c178842305ba26ec79589db30ca2782006c00113d6274400089b5043a0064010821b313e02e4006800113c1003610d821d0002) (q (ReplayFast.packedGroup 6 0x4b7c131807d1db50b5e006864908ca118416b433d843e0cf21a9c047102e1c8c176c2ed00890cf61488afd2b962c12148c7e92bb2189412e939b26561ddc3b980552eea011212ec32f2ced087e0068845043e0fb41488423084a109c12e8a3b1e122b0212ed6eb0fd23b9412e4291801a18dc22f846508c60a445b58b630c92190cb91986511ea564c39f8b5112420cf455d421f801a2114148821e86a317e43db8eeb0f860f6402a87eb1031087e1a8800d108a2d8c1a983550cde2aac3b1830700d62b4c10f8a4e86ab2d6400686491556564c3b1861d00d65764527827f16090d4e1aa835286b35d24775841d0f86187c30e87550e9e2db403183fb0f4e20ec3bb805486a70d5c5ac835315da2264ba48f510c8a2d021abc00d05a62d6457685db07b21f0cb938b3286ab2d64207800d06aa176416985db16661c9c5908b0507525054393800d2c5a3d444f18b410ad202bcae789c30ec21d6cc0e83f70f661e5c383971f00890d5600686490c6e0d4c44c895303e63d4433980cf1682153cae787610eb60fcc1fb96a92e3e018c41f4353801a1194230928512725f743e88ef31dca293c97f8ad286a30034422863708be118c05a86432e466194ac9873f16a2081655d80db1ea2081444f4291801a0d3cb078aff07e6111cabb8a4f15a6573c1488b40869f2d8c1a1d7230bda0cfe00087550e9e0cee3f587e100890bc60f882ef82a60d7a171c42908a50036177800d05c62dc4410846508c60bc45a5863911ea248419d433d81b6145a19dc00d06762ad4ac9864316b90cee31c800d08be118c06d851716ba0bce39f972285e30034c328b5c80e310ec1e39635031a55540ee83f5061a0c6c0388aad1dd90bbe00682e30cae2dc2171c00d016a2d72170c4230d1d00fe420803f07e6019431882dd8e6a20b216dc77321850b6621296cc85af06049b388bb0b7d0b56036928a85a7284c2ee8b5885a3284c2ee8b63157e2d62167c9f70bba295a04dc44901350b2e3b9806285770c7c4f14147828e20da15cc31d07bd0aa6546895c8543108c53e429f88ca118c327949685371184231864b0a890a663f3866310863bcc51740a196822d6458d866301410a563bb81408523154c0ea428f9122263c3eb428b8fa20f6c30586ac8513154c3394281820e0a02141d63504ce0a06081802e84ff1194230827e84ef1114036820884cf041cb1741f988ca118c33a81f912a60f9c47a422d88be11942318f8f292d07e6232846314fa0fb4a4b411d854e04720edcb0d30c62cb209ac3c5026906f6422845082e35a742a640e584c64672006c00d037a2c6c2fe81bd001a03945938171163506f6ae580e52b462d8a072c1bd03f257142a780e52712572c5998a4f0c7e3e04afc8439045903960fc8f3d0cc206f441095992b8a55bc05d854f026e2d6431e89e30ca603945a041bd83f256649c495cb16b22ccc50981db037a0b3452741bd8ca610d40de8f0083f3003458d9599001a2c7c329846308ca2084c328b130c72251c49285fd08be118cb9186890e7e153c28741d981c259c441341d58862087a0a5c46508c2118c0ec80f90cb20fb40a540e58c7203920e5d5ef028f15049c740e588be119423180d7039501de27f8044801b01dcadd8077001a09dc0a3857701ca18f4b0b81d530ca099a0ead5bd149d051e0fc80e58aee07540728a490cc22d042fe868281cb07542bb863f2c2e03940a38b4484cf051c5ac40e5aaf217642bb81d52712099c3ad98650ec210dc072987084ff06049b388bb0b7102de3d9805e801b01dc0ea8a0d0c7a566c00685fd016d09de2ec959a84cf2cb42ef8b4480ef075403b82670bfa2d02133c077271217f4120c56b0c7a1d6c3b086870c4e5aa4c089800842b014c94f407780ee3fbc0ea89dd141a085431d8b40842b4e240ea8b2d01760904524407780ee19840ea8f17042a2d140ea81a9168218ec2bf88eb0bd21f042cd421583aa198478b89dd27122cb45a086890a9e0854125c3f32aed01de0ea938900ee275c4ee89b11e2e197413f89e680ef07549c480771fde2cb203bc1a903aa4e24048855904ee29242b58f1700ee19742ef8a5680ef117c2308076842b194410a4241884e15640ec421588ca118423185df0496247c96c89390a8e5ba42dc4077a05248fc03b922a83b7284c2ef8b5883ab075412093892b3608540ed89e2842b08544eb41d5848205c4120868903aa4e242bb826683ab0754120868884a718ec34086250f825c8cafd93b70b3d0756120835b0a9e20849c495ab0aee195c1298281137a119423181d4850310a40ec427f8bbe051a133c267167509de21381d8840f20842328463040d09a631f868484cf076c4f84261a73a173c3f5836884a7094c52141d981f20762129c1db136109062fe824116c6197cb0386090bfa23ac129801913c509762128427145d094e31c938903b628245658ae7049b109411041db8abe076a125c45f08c2024426340b7816e293a120c241049609342fe85f31042119423186391ea2278c44c802111ea194c52b424d8bfa278cad580211451092e2fe81db2712157c59942418bfa02de2ec80b70c12284a05bc1470be62d6203bc04d00ee02da116c463160a2b4c0808f992af22d62115d74915e5051e32a8147117660e2114c82108ca118c329957b1e35089e0c78b368443) (ReplayFast.packedGroup 6 0x590a04cc003001a001c0458a4f059e06fc04e8a608117022c0df800314c2003c51f840f02e229fc14c408b837e000c5308171001a18dc48189330c9626e452495cf07e6583a003c003000e022c52b40078006003c51f81bf02e2003431b869d000e119434c84610c923c340fc895312aa24e444d85b92fba49cc1ba828f0305022e0b8800d0c6e022cc448003001e28fc006895511360bbc939408b8006293a007c003001e0b5a01fc17108c20392007c00f087a199c106817108c20394459400f837e572c5b14003818e000c007800d0c6e05c414f83e70c9e19d44aa889b05e1003e06380030afe190c2ec800f0cc6027cb24809910561ee40458f030fee00fa045c08b012e173204cc6630131027e331857f0c86209c41687cb01330fcc1fc809f2c8a2102007c1bf069e031a001c00d02e218dc0018f5f053d000e0b88461233a05c422f918d001a193c0b8863703b604144aa867708c6119430d88af0bb2031c0fb80a1099e003c00183e1081e104c0e4820103aa05dc7fa81210132047c0f2830b07a20c4c5634099837e0b440064003801a193c31b81db08c6119430d890502b6003431b864f08c611940ed861b114607cc06781f10142133c24e8171020a255433b854f115e031c2d38003001a193c0b8863703b604144aa8677018e4ffc08f40038236000a007c0a1099e1274006864f02e218dc0ed810512aa19dc2a7846308ca186c4518905115e031c2d384152c3a613c0f880cf02b6047c001c13f001a193c0b8800f000e000c07a820103fa3fd421681af111e026208fc11f157e274a050c00d0c6e193c231846503b6186c4518905018e052c55584151ea2056c2d381bf01422d8a0adc1712369052e20f8765090247dc36f8828823f06fc0a589f0818f05c47af822b040e031c006815b05a6176432781710c6e1194231861b020a22bc48289550cee089c213867b08a2047c0bb83a713c6078c05780ad1b060ed41ab4227801a031c0ad8195044e0b4a115c0c7001a056c0ca822b05a5081e063800d02b6065416982070457103c113c5d71635081e0a9800d0c9e05c431b846508c607c444c8f5f11e906560df8b6282b7031c2ec800d0c9e06fc0b8863708ca118cae581db0c36041445789051146255433b8207164e2dac0ca840f084e60e422892730bb605dc08f8a1d074e054c59d815b13e1081e3e08643001a18dcabb972307e610240f881530b42167c36d8625107e2104399806283b705c47af40c7801a193c0b88637053e19d44aa889b018e190c0ed822b0b123e8c3028a1683b7031c006863702e20a7c327867512a624e40df869d08ca1a64349846104fe5f743eb898712fe1eac7ab40c7801a18dc0b8829f0c9e19d41f682c902ee254c49c846508c22d6480c827f2fba1f445098b05079e08b47cd8fa3018e0e820adc60302b5052e00686370ab6052a0dfc17108ca118c0069641133e193419e88a30c6e06fc0a981f107c220d43e8985d044e081c0ed83db1042525c2ec88190f862bb20dfc227040e076c1ed800d0c9a05c431b846508c6590441094970bb2229c77481bf149d076e0ed82271425076e006863708ca118c0b888210c9a525c19e88a31eee081c0ed8435085e089c52782d315da2c140cd87ef077d089eae5820683b7089c2328463001a59044cf81710c9a20d43e886371042525c2f0833d11463ddc103844b0bb2076c356829b07a658b418a8a948537081c2328463001a59044cf81710c9a20d43e886371042525c2ec86ad07a60a6a113c00d0c9a05c431b846508c659044aa89b8840f003432681710c6e1194231964112aa19dc4109497067a228c1038227140a2c6c7b68f770bc22c7c5708b0d0f9206642a98b1286b71c8402a4207801a05c423284632c8223f410385ff001a19340b8863708ca118cb2089550cee229c4cf81cb147d08a62ec81e0840f003431b846508c605c4410864d292e176419e88a32c8223f4103818d04523fc437b8171001a18dc1ad4229801a05c431b846508c659044aa822708ae274a113c00d02e21194231964111fa17fa103c00d0c9a05c431b846508c659044aa86771042525c2ec833d114623f410384570aae274c4e689d7081e10a4228927304520ebc1d3815313ce26dc0c79784840f00340b88637040e089c1878ac0844f003432681710c6e1194231964112aa19dc2ab82070452089c5628393163d089e006863702e208a4217846508c6208432694970bb20cf4451964111fa103c2289273074e054cc56822703c10d6e1038ac4840b003431b845f08c61cfc3ae820485771d54c36421f8c86011c4134171843e572c0b882bb11462d8c19ec00d0c6e119423188210c9a186a15dc21f2b96618c5a08f5115565b4c5768ab105750a6e18f89c6843f05c410f800d0c6e11942318b271042193447a88991636190cc32959316263d4454e41d5801a18dc231846511ea226458d800d0c6e4cec1af8ae102a661720b8c00d0c9605c410f8abf016a2c6a0b8c21f10620cf41b58171108e26a44c2829b03aa28fc16bd5cb149d0a6e58f95cb16b10756006869b04fe4d9c16b866f1156075442e8771053505c6418800d0c6e11842318aff1de603cc784806b0fca1d9c4bc872306aa0d6c082892d02e10d6e22f86990d26118442389ab12d23e1c7ca86e30e2e3dd41358f6886ab)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cc3c6940489073a7c6e78e150c725bfa23ccde105323382231cecb1a7611cc6f743ff9d960a6c75f43f181b20a62177c75300b90b3e1db81570e95089e21488eb1cae103c0ab83b7089a3b0c47e87c1113656cc1b481ee840b18e4110416182c20814c328ece840b0584755809d1d9218e406b96b9113e249428a873f2e463b3a0b0c09d07e205843b295cf083a089c10282cf108a11846f780111a76035480d42cf9b9e346c31b855b2bcd0816102836d059e109c3278201108a229c5a683fe844f089c78482ef108a619476842efb0ca3a92113c765059e21143b0806b044d0b3e6e78a911c2905861f8809d08c6211416780ef06d20bbc23b816108c31dec86196070c3a3b943f287df08c20154bba447786ea0272177c3f1059e118c42282ef1e123b2c1abcdef1f1a1cfcb918ed085df02742ad82cf07e2118c42282ef1d9637bc71780fb01810bbe04e8463059e156c1b486372ee2603a167c3f108c6211404e95930c3a0d5c167960702c33b2c00881611a750b3e04e83572b26190c761840f05ae156c06b96b905de227c52d887f059d11c63b1806286af631c18384711d960d5c7174475af365ae2238cef301e61e7c3bb87730f7e0112232c0fb2115118e04e8e9f08c6346c2388ead086a11946e78473882a5b2a238c4631a36193c04e8e9f01ae158431b847101de373c838962d16c2226444f889b1c2a4a144aa8ee50ef619cc2bc90c30bb203e4ba581270e4a01a47374471ab261874b038e15127e229c44d8ab12da63912231c09d1d3e118c75684651b9e3e3439f97231d491196b698e45060e2ac41c88e1488c73c240798e150ece1ddc3b9864b152203ec6e7908b318e104c0278e44886f036480d43ff85ae37bc6d38ce11b6a0a4497f840b2f4e370a1f8c43708ca0ffc04e962907e1100e213901a87ff119421b809d080618dc2ad83fe88071194201809d08c6270c77980f30f3e1ddc3b98761008911963b2840287ff20c406183fe88c758a46f7446180c66182201c437080618dc04e855b081e2a82201c09d080610e6077836920fd100e21b809d0ab610e4183809d0ab6100a21cc307013a10e4c5091aa88733b2c16c8e2e886f027421b8e9f0eca10e222fc793235510de21b809c88b303ec209908a887358a46e744378c6e115c4aa889b1246035c5588f7f1c8a1cfcbad8ea488070b5c4e796cd1a59000e9cf800287ff37bc207863730450fc608b8ce080df1f7c03743e7884e5b2a1f0c3c529b50f061e687c31ee10efe9c590e6877b25742058a7a87331c343ff4391a49e22621c1c41303e50e062b08aea86eb04541b8c36d20850dbe1d3881e85df0bbc711416582ca078212dc42904b509fe212827e85d3091c17483810ece1f444d6436d81f203ec678436981ae03546f0435d81ea423a1abd6b901ae5e6a14cc55501f20a621aac0bd1fed0d3e3948816867b10a42118e8e802310a42138d3a8007000c00842f180061a7a177d6cb19e10b5e213842519e10b4e6d395871bdd0b463039724859f5c6467842cd82ae397214fd2ff1c290a6e04897b485334ae49c7428f89e21c2c9fc427f8846382a06ec64b01b9096e2128e2e8473109415392ab1e2907ae0f592ad034508b62ad8aa084570c94ace42279c5e2a446f7421f8ab6037a08bc11713e5081e21e95dc840b33c45488ce083f303dc21889c883b757c412d807f23d5075630495ae83a718fc05d41bf81ea4a520a6c76f0aa65622072c73f0065027604e95ab037e300c04e80e5167a2fdc211865f1792074c5f483a90299074e475809c81cb0274ad58c1f179206fc601842903a62f6404e88eb17d20c245da83b51e5603920e9c09d180623ac5f484290c7e074c0188b9e83a7027433080bb17120edc0a6cf2b029a30420e4c1012151027604e8c1f016a305a04ecc1d013a211460181bfab96305a0cac64d0aa6060e27e92ff02021dbc9494171af664c52072c0e51821056e330843b08320b340e98268829b305c2fe8f1682430e440a6807f0345027604e95930c86305a08fc553018f1dbc91a409d813a2e7c5e480c71806047c60f81211822426c7848bd8824302745cf811f183e03cc77987050eb61dcc10f8c16823f031c6018bc908520394beb8c10818f618c0638bc8813b047c5ec83070cb204846018bc9082a02740a38bd913fa1dec60e8637238a109cba08a7111f615043fc4147884e602497f412197920274ad18c1d0c9e18dcad18c1d30c630447a8893b1371047e0fb82df0202041608a90c0813b307c04e802317b1002611d956700110396c328c16818f30440778a9e814318d44dc409d813a2fa460f84350826028460e830d1806114c47d8c170cb610d44cd88370ece56ac5e497d718221d6cae787510ad61e5c1f983f7043e1c0cbbe40a1813a2fa42098c1f0cb610d41868c0308a623ec942899b271e026441b409fa50a266c0a3409d983e0c1c5e48435083a573c1868c112fae300a04cc541139d022e31c8435145a3c4cc07403f91c6235421182472d75003638583548007003400181bf30ca5c8c1028b50801f03d4b56400d80060652003c2392d29000e00193d3007e3bca001c003001a18dc23284630116295c324800711f6076c47a400780060034003808b14ae176c5218a4f059e003c51f840f02e2026451d96bf07520ebc51a8a230f92) (ReplayFast.packedGroup 6 0x39822a6c61d278d152633192d48a8f207c27884f9009a60fa2a0c0fb163106c60d88fba834b06947dd8fe103763fa229cd191235a128c8c2452d862a037a156c64f0ebe24fa06fc2ad142a300406f82ad0ec6631c3d98529142a14ae4228c1a855b1d94156852b2da60c1c50a864d1d3a384c72184598ede11621c8c391156114ae3b198c70f6614a450a82ad1d510f9e19281572f550ab606f82b50cd62114b6987650eba1d8cc6383070f6614a415681150ab6119420583e701f642d485d85790f2a1e3424e90b9217a1af47c187690e8d0f9e71383e719e9119672d8d0507023802156c0df0ec6631c3d985292b26188430f96d3060e1d743b28a15108a14acc2c833b055a1cf43b3852d0816192c76384651c5914b672d8e010c9603ec207908a8a5718dcb1c98511cc2088465a4529852a0b6c02245278e4e049a292c5e112e9148e3d497be8a3f13f40808ee28a37040426945178c863c7a287c0f901f633aa280c7c30a011426278804d09f1006e19387ef087e0f1400d94ff0a030d8cbb1933889f71f1c391881e89cf2fc42ae8bf289cb401c80544cf8e161bfc27c424988fa53220fec249301d037eb6984cf01be18dc0fe8be1180213944aa889b30ba054c1af8c0089cb192c4dc804317fd138e32584fd0aa6151a0feca1503fa133c06f85f709c625544ae889b120a49cc0cb815309ae143c5fa44e381be192c31b89b90eca303a0fec0df03fa2e5431b84e317da008c28444e38eca583c5f284470aa62f3c16ec1012fc907f606f863715fe2fb41838765179e047c5f240df899e139c06f81fd05ba18dc22b895312aa4a1444d8ab130ba16240a9974f1a2e325c452974b1d463bbc73542dd899e07f42f5857f01be139c2ad864b0c6e115c4a9895513364b6444d8ab130ba16240a9974f192e4e743e896470a0239acae484e283fb139c06f863708ae255444d876509c9037e50a84cf0bee139c2ad86370c9619dc4a992d9250a037c67c80f92e9607f4b968e3302ee3aa433182dc81bf139c2ad8aff1c92037c1838df485bb1fec96a84fb0ba5019616e806489cf156c26785f709ce145c31b811708ae25544ae889b120a5ae49398589032e054c28d974f1862143c685451b9866143c686451789ce18dc50a845712aa257444d89052c725ae40cb87651cfd144621180ec89cf139c31b811708ae255444d96b90eca33f2273c63708ae255444d96b915fe1d9472d80df060e139a280d47901ea063c3f393d92e1213ee3b3848b0a95133e27d84cf0a023002286c5571731133e27d84cf0a02155c605450b8aae2f8a267c4fb099e18dc327867712a64a1433d895d120a255444d850b081629c2285c177081e49ccb2a81530a1a0e9c0d681e116f9133e27d86370a161404325867712aa257444d890524e6065c28684cf1739143e1e7859c8a1b17b42fc84d6899f135c5fa818f099e4fda285c637172a192c33b895313362bfc5f695870a130c1c5e745018bda15fc321841f0f820d7c8d392bd2ac502262f6857f0cc61f9c0448f03255e173227dc55b0cd61d9425240478bda4eec2f687eb008d13d632697e689df294c3948ae284c3063c332826089d31f449ce44e7ad7237e2272cab11d39138e7518ab11c91137e0b784d721f102ae2b080aa89b732bc5588c848963463c8d084a30962460c0268fe689b3136426d84a33165136e8c984bd1fc913668c0918709623f8a26bcb8702ae2f9a269c64f2fc512962bc91aa85fb0bf425244d1875229f2267d2e5072d06f6214895312ba5d6448281bc899b154c60744cb8aa62e12263c61f29b112ee39e8044896708dcad08758894b0c9c1d244998ffa1fd435d449788523d3a248c64d1dea115a12fd22d1dee097c90f4485885210ccc29448388c6324c1d48c8488f3158c2b08eb688ef178475e413b888a04ea231c3b1076e38f2023c57f008e0cec23f987687ff17649dd435d8af23f4a168c5632fd9064e2c287a68037064c00d4197881629aa036c665088a4a2c106819700d90a6631a8d2a848318d47634227848e1842102c55318290536219814c82c30c5400840bb88265b2a055c64f10c224fa024c0630eee26b2014c0490e7500460b0801130ca4e241204011817611dc04e81612b560da407782990022118c23c840d040a00a4696865b27ca03e49428a3711f615642268eb31d860e9c3e082d0805356ac1b484791e565ae444f892510fe0e9cad583690c12089c014872705a25d9c40e87bf051e1224a7980ab0e166072014c63f04a65de439f88270f7e12040148555025a424c25d8eb8844f23acb5c889f124a21fc31c95ab06d218fc2a785710f1a030409680f506da5c4c413882d2e461efc1f983f709020bfc4ce87950612473c6c283b51c9d081605d8477013a0584ad5836905320814113868885333a7c68d82991d5902ee0b0866108ee0274ad5863f06ba02ec04e95ab0c7e081434082278c0e089c1b488eb0bfa5ae431c889f10fe0ffc2148483053632c2102c09d2b5615c42a788eb040a089e7658227195508161b482052d7218e444f887f025a0ffc21484830122185c6259731061231c2241cca50442393a1ffc3ff197108166f78c5f1b6a10a4102435d9d3e373c24186390aaa0d744c94477813a0584ad5836901de27f42428476891f18fc3c68793270e20b2242c1610c7e)) (q (ReplayFast.packedGroup 6 0x14920c1c5e108d60a6a071c03b0d0618a40c186650c2214b432680e318a611645bc469181b618be112904e8c2300ec0c1831b0c5214b433295cb01c62f1c06b8d491b66023c07d841310790d760cd9499079218bc97585f706b9038e7a888991136228c4cd92d912aa038a0c1c6290a5a00ec20c864d2b1a1a0c30881830d1b158426546838f861edc77583d300aa1e4434646118076572c314852d0d061c9c2fb80ef0c2215842664611ab9605bc20c958d0a5a193418d97c32dc2184406d904d20d241d4833826b08d118465e38cdf03f235220c1c43310421a441538f51082a226494288ed0c220c940c18c2a8d23060c612468d8fd6205a341c68d0aa61a0a346c5e1032a348a341c64d0ce6282c4aa889b1ea213f43b78efb19a9186e21988211d19038e326882109fa154c30d86730af61764071467d8e7e3e3233ccc092c523752336c76f0aae126a331c0d720fd197e32586539276028231ec95325b2158a317c7ef07922aa49fb462d987217846944629863e00ea309c7092c99184697f8c288bff0fecaa7447788ee32d22facf511b8d17c667796e31c1117ae2f1907e8bcb035cb3a45e381ae036c5e645d78c9602822c5c1ad13f1161e2ad858a88f311e42c344f5908a13d201fc3af007d174631b88fe871b0e34b7045638aa6158a1f3c41307cd012635580488b930f7433c4125885e049228cc8450a31105e296816084bb1f8c12e4207882e081a127c43f049d1696206976a8ae7112459f451f882a28420a1c427214904960be812481bf10547a940dd8c6e19ca044c4250852109c67a403b81ba00ec06f81430a3e21142ab80888a3f037401d80df0ab6050c2ab8c091c36147c690802301133adc0448eb08a3f386c57f8eb7003a0c5c6ea41418a5a2f1206fc1430ae6211401d866d01ba156c2fb87270686034c28f80df195e389c97f88a7113616e206fc03b0ab6050406f87670a5a2f54a838bc48a3f037428f803b0f32037c698457381ba147c0a1803b0ab617dc393834301a615cc1e08d2b0b4a175c63645738bee1c9c069834301be137a046c2db0119037e39385f70cc61f9c41d8815103a4c5c14a87730ae60ae2046c41d01be013c30f88290eaa015404695748b7f2114102c55b0409147e06e814300762bfc2fb83c10a3e19b44228caf0e4e034c1108e5a8a3f147c57f83c10bee0d0c39380d30b4b18dc0768e548a3f0d0c65443c1884a10a471342998c6e103c53e42418aa6155c749414381ba165206fc41d009e20aa06ec5530075034e3e187b71dd620543f5805480cf154c64b403b8076034c42280670b86019c06e93172c1e0fccabb8c0d01be050c32783591c120a646fd4143ac1e0fccabb8cee81bf583c1f9957718dd034e2c6806780760374069884500ce1794422814306863b1c42280df0b7d050e4228caf25fe229c44d884501be3d4463140678cc6019c3f3960f07e655dc0a183590c6e090214cd7a12629090697f851f114e5e7472a4143ac1e0fccabb87e70cc6147c654406782861f9cb0783f32aee09042ec85e11a461c9c03388148483583c1f9957706b2192c14c8af719fd07fe1db840b0899050e1a18c3281a716540698143032a0d0c75441859ea2374a0a1c0d32c1e0fccabb8e9d0fce198c28f40d381ba031e1a18d1880cf1efc2e4403b84820f04213864f018e17442d386370cee254c4aa895d250a226c48281ff00ce0b7401d406785ba31d201dc4270c9e31b4500863509ea19dcbf2895312aa2574942889b120a07fc939980f1546050c03381850076034c00143c18482031c2e880dd19da309c67a86350c9a19dc4aa895d1136241467a842908da339c55185a507620eec67483c1197d09062c680c78ba20374063824100460d0c14c42418686090216ec40f24e606b4b2a40c78bc6174406e82dd018e17961a18d368bc7174406e85e50bc517a62e696d32fe1179631a8d1700463a8a2f1c5d10bc60374b0d8a6f0ced178e06e85d12c3619dc4a9899b2b0e347a2ebc023195d047e31a811e8bab24142ce45d1a08a05022e6cf7719f117263d985288b8f4bfc683451b8862146a2e2cf5101b6227c467960c8b7718d4654433f9ea23ddc6d740dd867e2bfc06e88450b76170e1a18e2c8b770cfc06e884515fe16ec2e0c3431d8d16ee19f80dd15fe211406f85bb068616fe31a84251bd63e3439f82211dd639822ddc42518c63e3439f8f2b1dd658e424145b99eee39822cec4252e81037619f859d01ba0d0c71040dd881e18dc06e459d95fe0cfc06f86350b3a192c4dc8955113616967a8927302a60d7c6d2459f9ea231422cec6350c96047c4dc89551136426c939815306be37aa2ccd09b18c5165e06c971881c710cc3b788390a8a1f4407140df862e037a19fc33f0b2b0d0c74e433f867e16361a18e12867f16341a1833f0a5a16466008a911b990cfe18b8aff0b2217642ca882108660cfcb1c8dcd1cda10547c682a71ea21cfc44c8eeb11da0c9472145959ba63aa42c9c2f31f19164632586350ce62bdc4aa889b1ea236bc99d8dcc867f0cfcb91458d8b1a32622c7c3171849163633295770afe190c99d87c10bda0fcc2cd820c892b1254ac3458b8aa62ffa2b9c7b70f8e01122b4c32f008915960b790f8871b53ac1c6838b0ba50136026848889e713cc7f345638c96565a2accec71562) (q (ReplayFast.packedGroup 6 0x4ce401a46d19ea22f02367c63500360044366c5dd0cea2554363c89b067d04d63e1813489d7006c03685eb0022177433586c70ac2107cb69875d142a05bc8d991ab105243e430684eb10223fd40db917e8d8f285460045eb80da1b1c2f546cb82fa05ec68941c582fa07122f5c31501de17aa363c06d0aa61b1a362c89b0c6a3d4436286948d8f10e418a86c70c6a19342ee867512a6266c78d96272b1e572c6e046c78c6a19342ee867512aa226c2ee864d14163d445de86c5a6762f1a21cc01b08711ace7a88da68873027420b84388d1b0f143e196a52ec6017403a94fe8ca7572c71445e98aa61252036c30f00d914063298f5085a710d480c406d80360c7c0368ead1eda255444d85e880db01b418f863505a63db42ee895312aa266c44d8f1b1ea20c5c6dd8da1067e5bcc1e2841d26760c9c3e885011f4d0b4e18f96370c6a385421983171b9e0b4c7a8867511323a942ec8679933655a400045e9862e0612169c95312aa266c44d8f5105a501b631a984100da0c7c68f8e1900763ab2036c63500da17a47b6895312aa4a144cd889b14323c6c7bb8f5119ee5b4c66b45e980da068418f8d1b10a239ba036c635063e01b47b6895312aa4a1444d8a190bd101b618f863500da19d475285d90bef5c8c2e8c0010b831d543a7805c80db255444d8f5100d9165640e839f073a1ca4390964c80db0c5c6e7403b8862406200dc03b00361acc0368c970b2a2114b088cae8b2b00ecb08801b00da32bc2e8852d18b62e143598c97081a10a42298b4d11f9162e3d988148a4f0eec1db8d6084930edc2fb414191f64a14b59406d8036162c01d806d108a58442e0406d80361744296858b036a16540368aff0a4e3052036c5d10076006c2c581b50b2a01b4207868d0a5a18dc21480ed0c9a3d9c33b85d90bc219e40a0927b17ca0924266414188ae05022cac52d173658a466e458b8d66006c2ca41b5881e18dc3278427036a19d453e858b05911b0e7bb8e408d6f25744828aa3076239fa346c42925e117de1d88e368b7f1c9c99141c5811e0ecc0e24527ac523792087cf7719f9034e7bb8e5480371acc00d86b70076584434680c18b7e161a00dc68d0a5a00ecb08801b0cca1114069810f18c603045c6410f81a61acc35b8845003600ec346852d0c9a111431a866b1702315c06c866501de4a2c8388f5101ea15e444f85f70a4d034e01d801b0d1a043c06986c30cca111431a928b01ea264a060d28b01ea0302361d6110686306a069c343021e00ec00d86b70d1a1acc36180d90c9a21142968665088a18d433580ef251641c407a85790bee1c9c06981271c86227c2c446c3908a0d0c600410f8d661a34296803b2c220d0c6f5868d021e1ada35fc0cd0d77255444d96b88c7b192c31e80a08d6f154c346852d01de198c346866b068646ac26f85790e4e17dc06946959eee2ef2346c01b0cca2b4401d40c787623ca200dc01b018e1acc6168635007617442968b75184a15840619611187115263b3854888e71034beb83eb0d290ef61de80a088071b6c36f986c818f00ecb08801b0ba2031c5c6852d18c603643598403193d031e21a80c7108a1744296801b0d66315c2398b808b0b572c62e42dd8b0a59da063c01b0d661744296868d0c9e18d433b895511363d445bc811718ad006e01d961100361acc1a18d3705ba211406344ed974621145cb401b807658442e886b300360b7401d83090d6e1aec1a18d950ac2036429680ef20e20d0c0478fa11f5e21f44be84ed09d6226c06985588d770fc435bc52d021e1a0e1a18dea821f14b442283431b99006e16e85d10d6614b401d834301de1adc35d87b70f861074775805500361fac002810f0ef241e44198204821f3bac3db80550fd6001420e87c30c9e18d4838810f0f0a034c83c85d910661a0c33946bb89ae1ae60b7904c8d6f036c35acbc1108a2f32359c30d00750b7616e961100751abe21497408d5310fc9b142dd8ba214b407782dd0cc641fc353c0db17210b7632780a10ba214b4077803b12a625544ae92851336226c482830d20fe178c793975d0fa205dc16e864f12a64a1498a89551136610c1f086a68ba30c3c01d41b5881e1aa42e89655113206d478346ad8c9a0282354d273081e17440dd96548d4f257448289551136254c9428635067e0b7433d469f9ea237aa34ec55312291a0e4a98955250a226c98a85f48c533ddc7a88cd486bb3ddc7a88db885cf10ac12382e681c755fc7bf403b80762afc071803b06ba17c6ae58e2086bb00ecae580e31c5a00ec071862906ba572c637435d81c6154c296803b0d06572c20c80ef063617c40b7852d0c6a038c01d866b06ba36947048dfb1646355a34dcf511b4917c60b7831b0bca563482685f109ae11a445585612c751a667a8855d30e5038e31b803b157e038c34c803b2b963b1a34cc62901c600ec34d8a910d311a6e01d80e30c521a6420c852d01b603bcae5868306362fb426b816f17725f0c31746998a5a572c6f546959ea2036cb6746938ece1162308d0831eed14962a9987288d7154c50544598c9e2ada071c03b01c618a4341846b2b961494153843310420c6c3088b85191631f4192841108b118463088e55054e104473f832508b118465f28bf316462ec2292d5cb0a5a377a156c55b055911aeac7803a88b32284b0e429b8aba) (ReplayFast.packedGroup 6 0x629cbe1831f01de572c31a83710bba192426a85e30a1e1584339895511360d72287c16f09ae2f345f6862f17711356ae584192f86143c0b784d50ac21b1426b88e50b8e04945f345c7977e2eac3488bde8a1f572c1e4830d0a1d16fe11283b921f5143e0b788210bba18d426a856109ae143c5d48ba7174a10cc15380db0abb0ce4829450f8cd6143c06d905b209e414c30682750e4e4172287c561178d135632685dd0c6a19cc505895511363d446d94371863e03bc20c831b2b96006c04e856106d2364404798a702de5f0c16690591f56413c05e84e109aa1274393905520ae4174a3992c31319060e2318635003661040c1850f1d5a0dc40c2450f8a1e18d42ae81a10b7e341c21787d502fa046467c933b1a3116fe2ee863502f610d450c829b2246229c45488ad1136239c42d89a530860494be387d50b7a0014379880b1006201c88e9129224a0ecc9b5946e8abb17742b285bf19f2282c2ae8d150ab234622dfc5650c6a286436388a68acb10743e18eeb078a0c9c3aa874f2a9e01741a74559ae4618042e8450f9b9e164c287451b80ba205a287cdcf1ea2226c4aa8635300a0a221b8c5dd0a49060e20c801b30820dc418f85e301de0c34ac681a120ca1b2c0c14371ab96106400d831f06360c34ac681a103060dc43d887c307a613ae2ff8eea86e313ac287418381de18d404e856106d2419483881831a4a5a3c1b8450f8c6a18a444c88e319fe049468644eb9432229c44d8f51086a18d4c338db289cb089483344638c6a006c50a96d3062a58dcc0285530ce625547218439913616221f7c46b1c8901a631a80690ac2306a034c6490ce6255444d85590d9d00ee3248fea806b10e401d80350036103c31a80692dd60fbc7b6895512ba226c4828f511eee5b746d6933b1b810fbe11b84e50c960fba034c1b50c6a01a47b6895511363d44314933b19bd01a632f8068887300d417ec2db2b26631c30e876308e21ecc41d8777008900ee01a803b05fa046c182cf0928510bf601d8561023618d421c86490bba19cc4aa889b05fa118cbf8803b023618d4182843888c700ec17e83070236143c08242fd862a0bf2182c5dd0ac2192456d867285fb046c077866285570c7c04e42378cbe3d4201dc03b06b200d20f5cf51178d01a67a88ce0807700ec31a801b00d2027432485dd0cea255444d8f510d2901a601d8635003601a40f584630c921b320f5c1eb006908d633384492e064f4ca3c81e90832292c7a580c90d6107aea3c80f50cce25dc3b3863c80d300d400d831f0c6a01a4230868c80d339140ab80b50ac900ee01d8069046a00d431a801b062e00445f785dd30d62e5c0f484490cce4f4cb81940b03d6510a11ac207006908be2a9851a80d3006c18a806882d3171c7014069862e00447cb8be080770c1c18a8305064e106c01a8635003617ac18b8bd1007630045cb93a100d24f4c155807502d25b1a034c22f08364e841558443064e07a4b538237046a01a403a93d905fa3b6a182c4eb0c6a006c35484630c92177433a895511360c142df44638c6a197c23146a9860613ae01a863509d60c54b75868d8c92177433a89551136162434644eb803613aa346ccf9007637d22fac64f14de02821f2c10107c916fe7bb8be089d702742eb863512aa226c18984639eee391222ac46308a911b615786a888bb0c246b34301811211b2127c40d081636e2063cce50b3a33d201ac0350896006c063811b0ac2004435d8efe818f093c01a801b0602117420780c71eda25544ae889b120a5b742fa40c7867a3a3c0638dee88bb093c01a801b0602117431a86490bba19d44aa889b0daa0d7222ec4eb26763b42180c635060217ac32485dd081e4cbc2119851060a2fea180c6350602117432485dd0d5a19d222ec1b51a760c9c22081e92f4a0aac20d96a70d190c06275845d0c6a19242ee867512aa226c2df866b06023e7c1dd86be8d9f16245f646bf8c6a19242ee98210ce916fe2c48e0089d718d4732865f1eed117631a842509d619242ee867512ba241422e44eb81da3992127c0350d7e13ac01a86cf049e16fc31a85dd1e22255444d8ee10faa1b5c7a88bbe8daf18d42ee8f110d5b1b5c4aa45bf806a093c31a85dd1e22257448284292e8200d4367824f0bba0c3c31a8f1112ba241408f845507760c7469f424f8d9e00d400d824f0b7e240c49986ac8b7f10a4ba084e5a4e2370a127c4eb006a006c08f86db049e1b742f0866b15460eec0dd85bf149a1f4427246dda67638a2127c6351dc23c443e8895511361acc1278aa31ea20eec6a546db91fa1b5e44d86d5a4e6054c09a45bf849e16fa367d6d309d517ae18b809c8b7f176423385bf1b0913ae01a86bf006a18d400d84eb0bd6177436786d51e22257448284292e822ef236aca1509bd1b3e18b86350bba3c444ae8905154618d42ee8f1112aa226c77087d1074e0eec7a88d410e5236cc3e088168bd713ac21485eb0bb217847278e5d0e4e28543e08db5103e0e9c79445eb8c6a3c444aa889b1ea236d450a8e5c89d7193424b83ef920624cc050406d881608943bf83ef068d00d631a801b00da17ac00885dd2c6e00d460385610ce6255444d84eb030900d62758635003601b42f5801105a61774b1b867512a625544cd889b1e36610cbf884410d9e0c9c1e287c3026a1074ba495772ec6)))) (q (q (ReplayFast.packedGroup 6 0x2de21e2d2750b2d0a962479604843b0c4c0108313043a0a9462d8c6d186200c465742a591d60a946168c251872309c614808908b10a9647582a518d231446328427063a00e461e42a591d60a94642803118a50a961f7831d081610c41528c3b076a5112152c431054e0f141b883b51042313a10ec8eb0c7e2cf405a821d2af20a9464b8c3118fa322c0208caa854b0a946168c25185630a4211845a854b31bc23182a51931118e63b8c7b190213f408085511f310a9621882a508b73cac1d48c8c88b30a9c410837087df0aec62b43c588260a9c795835d044a310a189c3132b9632ca1aec0db20063d42189c313060e0d74641933b19650d761ae8c9d18c232b41708c9086eb108c795435d86263274656830718c20d746418231061e2e2a1aec309189a571c65d842900710c4e1898c72869f10941d48325147a0a6a189cc9d195a0d3c648835d084a0dd465d882106260a9c212837086eb0d643478c82869f32741a7829119762084212856518c2320c15383718c72036c19c8f2a86bb31841a7ca1519650c4e64180e51dd504461d4832502210b4e453889b15610aee8418f5082b755e40ad42ad8c724e9a152cc550082317a150c639301d0a2626b90e68493140c3d041c7b016473c22d41c381ae036c5bc416182c2034c01a801b04920a941ac8ef30fa218dc05a93d302ee071c2ee81c31ca9071e74f8e8107c6395a0e1cf77113a0a340e381c31cd5092631b80d3006a006c15281a104920b041ac80b502de088c86a424986b21184124416181a605840e4c1c900d50586069831f006a006c0b08f4b061a0e9c1ac85dd0c6e0a240bd816917ca0ab46fc42898c962e6c67e855b141509266968e230c22395a11ac2890ce5071e1d6816982d23dda034c1c700d2107401a823504925d24abb86330076257448292711d390926034841d054a00d4abb8e7e846b01a420e803500360aea0e3c069040e034a034c069038e0c1406941c7854a034c01a801b00d208d40e385dd0c923e5c71b8e410c6e103c12482a0838f3a0431b8e570a223a7a034c2a50036068401a8069058244b2034c069038d0b060be817b1a150aeeabb8ec2854b0a44069422382ae39520e3ce9f036a34b20a2c63705a5034e31b80d3006a051442281c71cb64cec76341c7876e162444d88fd038e379414d8e270612363c11294bf07d208820e3ca151d8d0716b698564828b006c01a80d3081e06d40a285dd007625544ae889b119624149398f772dba054c0e28d311cb63b1c742841d2eb660543e7832727421cfc6f28367054a088c16041c592aa226c93981531eee146477087d1038a107409a95770d6d07161d38e550a4e1f041a741459d9610a40768e57021f4cec76140d38c6e043c01a835d05761774324803501a63a8c7208a0b0b0e3904361889911c60494735889d051a055c18e8d770772071c04a8e930ab23a72069c31f0636572c01a8ec70bba00d4069831311322274471828d028a38dc5f281c51ac105160ab812517e605146b640d39042572c0b784190bba192401a8315079203bcbe1947f0be210cc069889d11360a344aa867306e2156c5f2437182ae0dc40a28d4701aa0a9c2ae4371978a16fc5d8435da676629c74e435797e603546df410f8c6e043c01a933b1d3a0cfe77587c3083a5b4c1e987b1063617fa087c2bb006a0cfc68b8d31021e33f444c88e32b1e0494685433f806a0aec2ee801b30820cfc7518e5b2b1e055c34b8e84867f10d450c9867114e390444d8313ab96034a15dc01b006a3a7c034d5cb1d8500d601a80b100360d6405a80690c92177417e86350aa619cc50589551136298cc07406986b202d423082910c6a09fc1108e5c806b154c0588035108a006c15d85dd0c6a19243398955113601a4189933b0d3d0c4e31a835c80d3006c01a80b1057617744228317142a5b4c03442bb908a0d5c225831700210a6e20698c283870edc0e142898c32254a11ac3130469060e99593850c262bba0b4c1572e7502c60b480b103063bcc07987730c6a006c1ac80b508e260141448649067d0a2632583ee83931efc15d4183863e0c120b4c0b108c2006c0b481830022177432480b10c6a161c339835906e1060e0588169040e0c54077801b02c20a6c0c181a120ca0c340e480d70f320a220e4c115039217920c1c43d0fd24cacac683c903063b943bb83f5073a0c6cb26429b8bba19240bb817d02f6060c2358cf6830710f43f4958d07925dca0b0c161013a03bc1b4830d06e905a61878183063e006c0d0829b0bba192431a85530ce6254c4aa9285113605a498a83172fe10a6e31a8d1b1cde05e4216829b1d2e15d42a9912086a705f40bd8d068513177431a86490ce6255444d83150c51060e058801b0cd6060c19384430fd24cac9e283c51dca1dcc3bb83530c1a16520c1c635063e192c3f4932b1dca1d9c0c185dd05120dc64a98955250a226c2e68f0108623ddc6fa41839a36116470a40b188c6006c0c183712c6e02c4237933b0bba18d434e889b1ea23732237c0b10036118c0c183712c6e177431a833f8a4a0cfa058c01b08c6060c1b88dcf016219f477540b18036118c0c183711b9e3d4444d8955113e249406d96370aa6004431a866b0ce617642f083731d2e1f04b9185750e4e156440f873f07be144c058846f25990dc620c831b0036) (q (ReplayFast.packedGroup 6 0xa02017c06d0e9a00bc26d806c805f01b419f806d083a55dc762802f08b601b420e95770a1e10bc51c8ea68a1f01b4775873f0aca39c40198610805f01b420e95771d8a01b418f841d2aee00bc753445b80da0d642b28ecd1d22116c18f8eaf2f0e28e222dc06d06b23b3418f802f1d5d086639c852080db086403698651bd101b6036831f043237440d4802f1bc50866036821908b60c3cae78063063a37fc1fa83f31cce35943b780311a0658c430c8e630b8a38ea22dc06d063e391c0d4802f1cb10866036831f0352104422d8343016a61942898613061e086415386170a1e3aac2ae8e708c2f3b242ae8e828c2b1044153855c88b701b418f86170c2a19143ad830f2b9e018c413831d07ea0fcc3d496310c321eb43148e711c2e3abc6be845b1d5518a6a438ed31c56208420882a71d120c94af682251b2518661e786d88c2f0c3c30b8e2b006234d230bc6151da6018e322875b104e1eccae783f30ec20b6c03197210089185618f8ea700da0c7c0d4802f1d89184e036831f03523abc0178ecc868f3cccbbb42c3ad5214cc025883e84330b0c712406d863e01b410c8dd118c236dc6e28423068e0d0c05a98651bda37c46f187d502fa18521a3cde9043301b410c8e47190638ec1d88423068d086603684110c26327473881571d4e0d0c05a98651d563abc75081252dee086230ac6390231184e0368613076e185405a9865056e5e1c7958e828c2b01b430983b7056e3a22308c30f1c1917fe3a7875500aa0cec16e45d182ae439a200d6e31a5e1002036c31f061e01b22e3c6450eb65f22206c63930cd01b60368e471ba20c746be82251c2e0a9c208835d1d426194753406d852201b46d48df108661742036c31d0c2617fc148806d1cce10a41a3cf2b1cb2619472f406d852201b40ff829b068d01b620788fd113601b43b0875b30ca08f40b7861080db23f446f88cb113610342e397230e7e055c03645c791fa226c2e345d198c236dc6f4822130ca1742309c21d30ca32ca308c15721c643cc15e81ee8bff0eec1db8d648433086431c81f482eb05d40fa44eb87a610643d887c309d517ee30d899e8be3153c09f43cb815a0f2a2f6ce311d22091c6cd45eb8f8217b42bf859a8ba318e46f145cd8c8a57422e3cf511d8910367a88d8c856f108c206844d056e23f22e0d59113450ade0ab8325056d15ce1128cce868f10a471842b791be226c0f881ef068e0d2c30a82bd056e2c9228ad5d72701143e18b802e86475f1c498846284c30984b19402f861e087401783231c62143c1618dff267638aa161ce2b2e461f0439f84fd0c0a36a406d86391c1a0c746ac8225119a0b0c0a988d10b4223e4ba8450f8a1e15946ff450f8852143c6d443238ae60c8c6db84db883a55dc6f44323843a14542b9840f0c7200bc2e08821084a0a9c06d84db07b23bac39f82c52a622344191885f1f2262da2e2c2e7251e5f1a2e0ce67083a55dc76945738a2a087401785731be237141d483251bd20d0c6f6876f26de0c746a64585864a208444188ef1066239cace4573866a145426dc42509b515763b788f68a4f08946b84515843a00bc28a85650a26397a292c103015a05740ee45158a2a144c6f44515884a0a9c01c837110420c746cd4513879e5c8c2e096bc805f0a440178da90a26521c287c0390a1d00be01780b51bd100be1489487054e145415d83591a06199cc5c947927a6112477980f32e0601ac27e8e6301ea040c0c382630ece00bc3918651014e57942a78551303a394228ac33509b7136c795451386b237fa287c31d1ab1136e18e87ac811b0a5404641bfa66258d432381be89ab427c30283d9015e4a8a263c5d3098e025c416415d82ba058c017448faed2399a23ad7db1ea1086606d8dd0842f085c10c88ec88e303ec07c8c2688df216c2de446b861e31a2227c44f11f62354471857288c7194427e85511e8d0c4e16d84711de5087610e83150625116e3b7832526dd0c4e10e8313061a0c7c22d8c5b18da2e14153846288b70c7c22d415b8c7e056a22dc1c311d63ce439f831b08b630f4628859f18ca59a44f4445b88b61612231d5a3195e5db420a80d511960b1439f8f3888b710542e243ef87de0ebc98143ef98820ed463b421d862656ac10e43c59e5a23ec1e0c425066f0ebc22642ad8852588a10ec313043a27f418782ad192e32bc214830918b62e1406a80ef188e325c31f88eb271231f465080bd076a089411c80930e7e3ecc7d886e1104d0ab6156830f1702315c7a8889f10fe0c246218617192a15c434485fb19310ab618782ad16f2070c9c496b918b2227c2af887f025a024c1848c3a855b0c3c19b9389038603bc21488eb07820c241568c3f18f63d4493a8616855b23ac31f82ad0e7e209cb9187bf0f66559c02f8c49044a0ed48449085210220cc4029086878323ac5be803906122dda19bc8eb061e27f45c68c8501b2136c44f88cf157a0a961848c4e847327a41da88cb317d0876189821d078a316c5c28c9718da0a9465783c101aa208420682a701f61dbcb0182392a76235c46588eb066e31f21e2c3c518a22dec06c859f113e18e449285150e7e5c8c63743c5854a0f1462b8c9f2e622e021e2c3ef03860a9422d82a511d65cc41e284da88b70a9c2128b8d0c7e18e40198f2b10421cfc19c882d083a2df21f7c1c308ea) (ReplayFast.packedGroup 6 0x35e2195c725196d0c8e182806d80760d1c1f7831f064601b41958ea8864701b4292841b06560f643b787c30e9a5c9c7368e9d06463a5220dc06d06563a921f7d8a700760fbcb698c071522374a1f7c34700765b4c1a8801107b20fbc3b7874d0f8615945ff972717de0c8c5fe43ef87b21dbc548841d0f86573c2b297271b9636ec1918dc8878b176c74a436f8e9a034a1a3c03b2676629cba4864501a632620f3c4fd03cd0b0e3a6806883cf59042d485448227177465a403b86de00ec0f38df902260b0c1a38e010aa64f4ca3c810300e6029c22486672e0662e403580f30e4651f430b8df704e212c21a3c36f0076079c6fc863505860d1c6fe855309ea1f546f985131bf50d1e422836f0076079c6fc86350586063cb1980f50aa613f427a892b0fa2122cb8441e786de00ec0f341bb95fe06ea161c03b06de31940b081e7b0ca37ea01dc36f022600ec16193d328f2040c03980a701ea58f42128637081e03cc77987670fa2018c32583470aa6158c496893510ba226c482895724e619cc0a985d91f3a079a1a3ce37063a0f146b042c385860dbc1a388451cb6044c1b783ef062e36e21f7c0330e7e5c8c730434786de0b0c325840f0c6e1094229982d11f6154c4cd95871cb50b0e1b782c306272114c328e6085871d6c089836f00760c5c2b784250c6e103c18e95cf23820d1c1fa83f322b61864161859d08a235041d78dac858723ec47e899b1136561c0f982bd1b71011e0a9813303bd00ee1b781130076011c0b08c7d2dd610941898c531e560c741f7404780760dbc0898047089619ac0ddc56f089203cc03596eb03761ddc3b986a50e461d5c77993d3063a098c098826f07be020c161860d103d06ee2b7806b0e461f143ab847f063a535c1a386e4808f2bfc01dc36f0076034c642811f18f900ee2078637084a0dbc089803b108a3214c3285b9063a226c6b388fd0776113201dc63706de011cc3281bb190a399401d893b0b71011e1b780471cc206ee2078425003a1dbc0dd876518a5011e33281e9262213fc32285eb008d0dbe1b781130e9a106c2cf8007089613544228eeb1c4e5b4c39f8f8d01d5135626a85252da638a434d889b0d5a38b234dc69b1c411ab64cf8f1b1c11167e20d816118da167c1ac8c748b3f2114638933b0d623c344aa889b2da6167a20dc06d0035001e2248667000d0cae356841b06551ac663785dd1c51198e7a88c5e8a4b110419396350786063436c82670a490dbe1ac836e800f51e49e9970302060574039806b07b2001a2ccc55319410dbe08996d306de1074ae7933b108a3bac39f8deb00663b1a1b7c59906de1d343568deb21363b1a1b7c4250f863bac1b78a6c8b331664422841d2b9e058407245998cc61d340348599195d198e3a680690cc6047c62d436f881e18dc32687670f06569c94c85d906dd1ab61ec8a5d2daa181495180ad1e7501b62fc806d02c601b40c780a703bd19f662d811f18c5198e84d801d195d06ee31b864d2b4e4a644c881bb309519465e3801d1835044e08986510cc65b4c5e7466382261944b69876505fa2f9408f8bec8ca3044c32896d3142a37ea328d6d3142a1d9417e8651108a3982328c2d91ca9044e3318113179e4cec5eb41138cc6044c3288bbd0cfa2fb4354c0b517cd19f6422801c8ca3103c225856506b21d341a8933b1dd6004439f8651108a1ad40198c148cc7044c331867d1b3a1a7434fce01016a37ea34ec637108a10a493d467d88960d4400887c307b215941ac874d2e4e4cecbf0867d0d2b2114716467db0a21924207863725e5198e34a867d108a198c05a8a911b651a5633e8eeb0e7e4cec422869106b237aa348c2a701bd1a3631997488cfb18dc207897b14fd0cae1ec86050f922becaca8819103e0cacad644b38cce0f6403587c72e8612ca328c42508a623ec4cd847398363c6c5fa445f8ac23b1a089c11308be21140728305190903961ac96d30e9a3bac63a8c6301ca32ba22fc45f16fa5b4c3a68eeb16f22e1439f847288bf117c63284250ca25b3463e46518eca19f4629445fada61d34ba48eeb0c66117c2b098168227044c32896eb02c21a34422874d17d91a360b0874d09bf619426f465182261104225866b2dd605843b2875b0e9a619432295cf104e05bc1fa96390022177432888451c02198e5488db88ca346cc87c881110062034306917f073e0e742b381b700fe1e5c99b82871fe9044e08981610e9a6194328884509bd044e331811302c2183c6f987650846367433ec63724f5044e0898663908a183c328c16130ca018c730460f8e9a0582089c1610e9a044c4ae890524e216743b28dac822705843a6844b0c1e044c2ad8efe8227004420b866530ca1d6c322816f2b9e43e41f980b925165c0c2b381132d464deca15460f8bc2183a31ec427224d03260f4844901e63bcca3c80c927a518be2ba97568c53079cb1f881e8c2f15d4c0e46138ade5f3a308c325048e4d9c0c0837a85cb03d417240778a664c9423f80768ae7182c94f4333a022404c25a900c84f30fd4a344271826e51e2064c0c9066509be099947884db09c4136826f04f24022136d20b04da40da138d21d202a09c48fc455da1de43540d98fba8a1f40acac184ad2041136ea79983e802b00540098f2088b7338c2b98d02826304c4a3c402f862e00ba036d6330312))) (q (ReplayFast.packedGroup 6 0x35c06a8cdc828706040a1410d928604349f3413b864e06440ae81ed08d9013e187804e817f3fc456886270212029c05f8072809f3c24045841d02760c9c0c683c303224e849bb82af04aa0574027413b861a022c33583d90f8604ec3a682d507aa098c1ab81eb2356156c2a9855718110d5eb21857885ab1f0c04583d905aa161cb93917f0ab636041d784e685ab1f0c04583d90cd65c9c2524263888a569477882d483d7182c059872d259a206c238848883133a8c78d8e6a82c707ac607413b87b219940c785f9031204ec0b1974506c906160c28ea283471b445ff410f8f2620a206ec0d706ad022e0458335060e01b2045c33500da1184045874d02c2006c06e833500da40042b2810f0226098c4228caf18c611d464941139972211464d410f98722114616408ba6760cd403684610e9a05842dd801b01ba0cd40369001011630e464f8cb90226109c16481810aca324a045c0dd0e9a058400d85bb07ae0cd403690010cd60dcc2b2801b1866068c0878c5f0116323a1ebc74d00360374c20867512aa226c4a9899b02c20cd40368367047e10d41648f2702ee1f441f081a31ea20f5a089c1131da111fe5d1961d19c9068e034801b0346114a1b3c01b0cc611fa11fcc311ea23092086c70d0ba5037619a806d060e4cec086407780ee0372086c74d00360cd403684cb021a042c222841d0f8615944158eeb0c3a1d54106801726722584c5b823f06cd132e19a806d088a4a2c30e9748838f602c0e391cf1e3a6262259c4ab249506c60d681b087af315478d8c62847f0f5c11f448b8ab6132a1b1c4150c6e07c2027c44503d24d6c027836280db0cfc03644718d4a1a843ff43d388e25532087c10f18650aae21e954707a626b43b987770f165474022406d8c1e0aac036860f006a122c99d83592da61594087448b8c1e001c99d8c328557183c01a800704c71d34b698565192e315ca7c8c2d26ce321a0d1cc8b2d5e32ba087cc8d2d5e32d201ac10f0346098c08780b1000e00d418f933b013a5804c2082ab2cfa229c44d962d1bcd0aae67096c30d2100d60878263000e02c4c31847f02c200d462f8b610555098e1a8826288df54040224263821e173400d410f8162098c237810f083a1f0cb69933b10521cfc0198de6806b00d461a410f8e9a098c087447f82c232aa237d33b1d49114e0348caa84c71d341a8801a83c71c9c30580af303a207413181e288a30a9caea441b80463aa2063d587018d07360348c9a816300ec0588df52b9637ea058c0b10076211434f40e5830225d2058c03b0162039418a8df483470c7c20b40e581ca001c01d8ce7022e2f3a072c317016300ec0728df51b3a58a405840e5800e00ec67384271b3a0394beb8df881cb00ec0038ce7084e018c70089cf039a5d0201dc03b000e068c20d831508920c7c3e195cb0b9a0d442b298691c5a10d41f786531c3a176c31b864f2fc225d406e8955113658b407281811b3d0c6618c84ea8893572c677441b840e068a1f7d5cb17ad0dbeae58da485870c746ab41a3ada64cec01d80070586068a1a3c7270c2d0c8e18e8a5285870b0c1ac82e78d2a384a161c7c3083a514c1a8856506b260dc1618e2d2d5e1ab46cf97eb1c0d0b0e7118e2f1b4e382c045c0db0115073604f88fa834733ac0e68845034507363e1841d19a6514c1a8856506b233b46788cf51ea2226c35641bb97a221145ee41a386b233d204fc64f013d03963598e2281630c7c5e7403b8076618c072403b81ca112c01d8c65016237e2098d86302c1039601d8c651bea03944228e0100c60582072c0070076339c6fa81b518c900ee19f803b0c1e31a4036c84501c900ee00382c318d20d6431b840f18ea00ec20e874d003655dc358403b984e193c33a81bd038a319a003c03b000e01b40988ee91be904c6c53933b1c2501de49d962c80db04c418f813100da001c01d807718d104c6182806d800e01b4c538c6530c6034a036c007007637d41b78c68800f06ec03681a3000e00ec03193d328f2040c03980a702ee03d433384492e0662e409880f300d60c7c77987670e46391472087d10c2e19242b18e3f125e176c246846e837701b418f803b000e07340d1806d0cd606ea0e6cc79006a39020d1c06d063e01b4003803b03460c5c6d741a3800e00ec0d18e4900da0c8c72081cd1c8a19342a984fd0ede0a9c219831d2bca357407a963505cd07360368007007658cc07a876f0ac623740e64323ab9e1dbc1fa83f3063a58c46ae86191c8a0b9e2e28e32846711041e7831d0db10736b1c8e3305ce0c746ae41a380da0c7c003803b18f2034c041d8651c8501b6003803b00da0c5450a8e4280db020c003803b00da3ba45f0406d810600ec0038ee900d9020e1828082829f5a8cc4840838076001c04195cb30c6034c63f409b8ab6142a041cc7901a61d945f0806d952236ba003c06d0106001c04d4131801a51f49ec409b80da020c259806d010623a4036808307b201ac27d93d3039a08cc190408380da00ec1918317040e4f4ca3c80f50892199cb81808318ae2bfc03596eb01e61f1c643801703461d9c04d814f063a310c17388db124e158c64c8c970c8211fc2d14083840e01de57f81610892199cb81866b00d65bac079856f0d4a1a8435187230eae25e4a3e831d026209bc299807701061b8c1b9860d1ff6) (q (ReplayFast.packedGroup 6 0xcaa0c4cf09000d061e78481758c6e05d479781870312069c1198266834f06fc7544189830e05d4797803f17ae1944600418782ea3cbc0d3818704ce193431b8188834f05d4797803f00762f1c60d8be71802069c5fa8445266a0bd41cb41a78852208420a8637064a065c1d488fd0a3e3ca446f83490b8e303a0bac1a702ea061cb1481e482eb069c00381750c6e00fc01d8bd7013a2f1c60d8c01055e06341e396352f465a8c3b781730452628a0d3c175034e099c32581870c6e00ecb14855b08ae379c6d9895312aa104c4cd889b1e3607c46e08153031a0f1cb1a81dd01ea021c4404267ac5237320d3c175007e0c3460041758c6e00fc225801102ea069c0df82338d3a079610f8da4837f37ac93e8e2c834f05d401f865117ad062e46a82e482eb192431b8175030e06262148ad8830f58a46f541758c92103c31b803f0076306c5f3882108520c245d996c5076a23ec4818299253260b44cd853b201616ac4794135ac5236ba064c4290551011e7748010807f011c01f844b0c6e51e408198b9144a032201fc047144a001c20998b92c7a00fc7438e2902ea3a9201fc637008e51e40818a25317200fc064c063019100fe9e9817728f203d451280072c7a018c0428649007e377c1de8dc0807f109432486370b3a426c47d982d15ca39fc01f855702a6362c2e48eb0810b369470483191c41011e09a80070c6e104c02393312c6a06343238085078e05342ec867512aa226c0f88153026607720a6c44103c902160238135029a021470981bf1b9902169988647000e104c31b81871b4a02142808e20830f58d407a93310c8e06340c3876f2532628c1da85d9079635220c3c8210b3a23ec47e88d5079e1692042c3cf0ade062499886270c3a06341338283010a029c9df8530829b011c99886470c6e04d47168ea9084a60b44ff8ae50aae17640a98ebd079e62b2023c135063e001c0a680471d52069c7094047ac6210840c780472c650546326963108420fec0c796330c6e3d2414c81530bb2054414081de808f192c4ff8ae50bb2011a0a6c007029a3aa470982331b9905360a68ed11d0e379c0888e28829b05340b68dc1003a38220b6cf1b24fe065a0a6ce2d1bd63a2c09fcf5f069d04d692680bf1fe204240ce818b030e0c2c31b864b007604d416a813f1d0e3b0c6f38ea5067a0b6a09fc637027e3aa40a68e9c827f18dc01d832708520cb478686770bb2153c09f80cf2a5605b4b8b432d92a625544cd889b1e36603c6e080db1cfd0c9e6f58e8b1d8e0c6621182db87523ca216ace391cc2397472a842f0faa154cc134281814e0a020fac03b0a0236d2064c2d527a6061cb1e8ee9000e104c9e9817728f203d433381e9007637347098e6d01b60c9421582db019203cc77985030ece1f443d185630c6224b4497882511365ebc47381f51f520d041bf42d59dd23a720bac3a9089d053601d8e431b9a036c16a85d90bb63a5405781751c26053430a80f52c6a39b20bac4131fe206740bb8e6d064a3c6c9b8899f074e226c0ba42d58c92154c24a86711c26254c0ce899b30050b26b1e8bf528f203d40798f090ece54f45eb42af98362fd42fd847284fb0894b9541e5831a0f2c0f286d9014e0cb414141a7834e2122119cea50c2a39b20dfc2a7037d081e30d96fc834f373430d8e6c83130cb41194135810a15bc09f40e7861e001a051c30d000d00ee346803a809f25544ae889b120a1674bf9403b81ce0cd404583d9009e00d400387c30076176c99d97271a4500ee19a81350146039c02780350c92001c01d867512aa257444d89050b3a5fc43a68d16826b0c7c10380e7066a022c1ec804f006a1924003803b034e176433a8955113604d423f40a3866a013c07380070116028c66f4135ade61f440de40e78d1a06243e18335009e00ec04583d9006a09f499d83590e9a1594b9385a7026a291415780e6826b25742ea8134855f426c75840e781ce39b213ec7c3066a022c1ec804f006a09f42ed933b2e4e375a13ec335009e0f9401d418981160f640d385d9063206220d3ceeb0f865b6a0c4c1890b9a18dc77587c3083a0cd4027803b0862022c1ec8035059205dc0d3832731520d8413e954e834f192433a8955113610c41648181307a3d445f941898b9a18dcae58335009e00ec6ef80ab178d059e9b392870b3904ee5af93cc826b254c4aa899b11363d440c48e9e809f022c02783091525028e28b84050c86059c1ec860516062a4c2c192a303c2028c0d340e7ad5e3aa2027c04f0276337c1ac808b026a1f0c1ec82af0bb204ec1a88deb01ce5c9c6ec96af1b810abe327813b01160f641a8856506b206f431b87d10cea254c942899b1e4e37bc9b38dc684c7178c6f2413b809e098c31b841d011604ec15785d907b21f0cb6d8828855f013c04583d906a21d341ac81bd30821f4433a8ee112aa5fac698413b811604ec68c4263883a022c13183d90f860d442b2874d06b206f441487d108e21d3c15785d9103e1ca43d2954e855f045c31b864f0cea3b844a98955250a226c7a882af26ce3b2a157c30f17f5098e045813b06b23aa41a885651d4a5abc73641bd883a1f0c415861f1052205caba835a827710741e8947e826b0f6420e813b0269027e3278637037a19dc213809e83db10a44ff41e38aea078a0f5c8a51ba50646325962a82bb) (ReplayFast.packedGroup 6 0x3fec328c0081a3226444d81093069026603880030c6e103c04c80d1022e61945e340d199ca08b45c8409981a2000cc328098818718dc0614099828e045c322875b0ec2209c3d98bd72182017c04c91c481a358a4038800330ca2e72027ccd92c522e5a001c04f016a000a027c06500e2047c18780f1009e034401182371c21013e66c8ceb009e345a078c1850cbe3a8a068c0231b4101e6219866c80cb000c05a8064809f013c2eb406580e2047c001866b00ca02bc2ba86430c060004b918343290a133cabb87550e9e19a496f83f9204e01e2032c30f023e000c03880890c0a00041a187d10a26019406897230f8200ec18e8ae52bb6054c9ca40d18c6e00ec05880ff027e065472540658c6e034403280f11dc205b42ed8d0882a319dc4aa889b1ea2030c698413f828e36e2032d84100ca34ea08fd865000503c6678801d19c1019667a8d290bb60192068c03b19aa02c400e8d04803f155cb4f4003800603440788dcd061e384c218801f1d4a106c97f81011156236418e8d7908a2541c2a48e6c81ff10c4080855709a5007e01d85db1d2a1c9c057862f0c2e3ccc18e8d7929d6007a078c00301a2193c31b867512a64a140a840d180e23462001c13f0006034418780231b4903461878deb1b4a18dc031822f1bbd021601180b08007109c08f80f101a20214001830f1c4200e41614085861e03fc0a38291010903fe763909b1c5903460788187033a000e04f8821081e18dc213864f0b3a0ab447d8ae503e64a144cd821702b20554068867b040220d42d880ff000650320cec187013e03c41878e09033a23ecb6282c2833b109c3279285133619ec41a85b1064638a204fc40f032e027c47d4187861e051c0318e2c823f051c08f4175861e53aa0a1c3a9028504fe038818702ea04fc2eb8d2a82eb01c40ba418780c601c469b8cdf003a0c3c677417f9b9a3d4474e413f827e337a0bac03b19aa33f484d811e82bf226c7a880c31d8d054697f830f1c25053697f80b0827f257448296c50b3a332c1848cee823f0c3c0584109a50a266c0e540f18c9e109c4ff40a38c8a200c3b082ef104d028623e85a12ace016a038c0a1007f3ba401f40478686004201fc04700e200441a1803e80e305d403880a30ab6011c2a98bc481c72f342b08de4814758a4051804702ea03bc01d80e3153e2f9421d83db061a0c6cb86811f07ea1862071c0a300e205d42a9804700762f945ff84150c9200745ea830917620ed4b628519253223ec47e853b133659042d5900a814701c40238175040901c60ba8649008e042431b80e3027e028c20980f1025e19dc4a989551336226c78d81f11b7e054c03840f1808e03c2071c10902ea1924023813f0c6e011c01f803b0c0a0544209814d1542038a0a6c637029a2f020a8c6371b5e05360eb84f4827f18dc01d8bcd1bca36e4091c1230ced042601f95cb0211047e5f9820717a9042632496270c6e05d4023867712aa226c0d18f5101863052083d6270c6e2f945f080db2c4a0a82078c3db2e1a0fd421d830d06362eec5d286d9177e076c11340e38076372c0978dae8193178c60a40bf84ee057c0f04047808e028605a803e80cb10944ff4059ac66041c0818059031e17bc0bf80f0808f00fc30280470142019405f831f068639ba05fc03f008e019407180c902ea02fa071c6050142061c6e140c98c0a02841a18e8e80cb00fc30280a1008e05d403280c91b7e572c6dd830f023e367a064c175008e0194324803f0c0a028405f830f0192036c084843300025c8c3e8873f01c620d2084d5cb1c0503267748e6a817f00fc30280a108520c3c00e97d71c0d02860ce814c80cb011c01f860502ea028416f814d1d0a572c739909b1b8d011e01f8175008e019405f80c92b96061c6e740c98c9a04fc217803f0c0a065c33c88fa817f05d402380650c9a04fc217803f017e0c3c064861b133e20d43e88605000103260c386531c2902fe31b842f0c9a0ea40a881112e2e3ca406480cf1c4619dc08480bf0be1061e1259630827f00ec003839303ea395a032c047007e18140f4813f00ca37ba09fc03f008e04fc18f83431d5904fe01f8047007604fc0ba842307523ca41a18eca80cb1994b18818f0afe173c9ce864307e60194318413f800e0e4c732404782ea19240c382df000e04fc78d899f1346269c42e8905034e18dc0cb8ee91b96011c3b78553037f19240f341a7827e3c6c4cf8821030e0b7c003832508565eba09fc03f030e0b7c003864902ea04fc6f295cb077a374a09fc03f030e0b7c0038325085605d420882a70c6e0c7c09f8ea301b61f04b91873f1efe248449488ed1146234c1638fa8830f028418780e71e36269c482818706de065c6d0418781420c3c0ba80e71e36269c482899f124600fc0cb831f1c22036c062ca2b2e45028601f86050c920284062830f1c1e05361e7814c818b05d401f836b061e389c6d586352b963864c2883a901b65c5a050c175007e00ec72d8db90c6a572c72480db018a0282032c70b00c905d6c32803e81e315fc13040479ba617a46e5403f808e00fc7748dcc807f00fc0ba8187000e58a45e384112c7a2fd47af83250591011e0ba8aff030e001c2058175007e011c32481a7178e369431b842501e1069eb1486490c6e2f5c212909b13fe60b460785d90bb6153c605806b0d42))))) (q (q (q (ReplayFast.packedGroup 6 0x31e7c68dc8810b1e4c120919e806f02143b2856f0ec20c7411e80c71c86373474a80371af1021604285750e4e02bc18b97572a4a031e18e85751c8637346bc822523a60262042c637001a19241e28085060e0904339895325b23aa474a8e130ede118c74e4085878a19240bf889b12aa0904339400d801a021404582fd00c602d41488161018e32349b388a71136010463e8f5118a50216006808506b2118417e8063052205840f980e518564de461283751861039605a82911de61f449e9817707c63232042c00d00c602d4039c161193100361ac846105fa018c05a8291001a01cc042866f01ca02c46d982bb1ca903960728dc11b4a377c0c090cb020213f42d68ed481cb010473f82bb1c11021621380850a9e154c2ab8eb10e4e02bc305811f2eae60741ee952525ba3fec6c540858c6e1924339897512a6060494292ff1c1101ce74e8dcd0576384a006c063016a0a4417e8359010a00346958d0d19be0b8467f400d80c602d414882fd08c2169c77980f3000e51e49e9800d0fa21d9c18e80f5020605dc03980a7068e03c431b80e701c903c62d385db1b064aa475880391bad039e2a985571d6103963248234810b02d403185a7010a02bc1a38d19001b003477940858482346477980f328f24f4c3e8876701ea05dc04240c782c2169c0c3866b06e6321c063842d01c9031e2a98161192d02163248085127a21742b1854b091a3a4a042c3c50c9216f42468e94809f04240428131010a03c40738163009e33e40a28e48809f021407880e702c617747b681b512a62574682899b120a146418b830f018e0c7402740e781ce03c67cb8085863e0784078808b010a3214084c06300cd021618781e101e202140f940f1861e019c03181e10116019c18b831d01e2069c08497c5189d042618e831701e207840458067034e042400e97c5188504260f097c5187903c6033864903c2315c6318c5108161dbc94c83b50211019e18f81e100d2019c23581e100d2019c64b85f501e1019e0a1846100cd050e0f080f1003601a40a18c710bea072a0a1c1f503c2022c03380f100d20a440a180b118a6059c63b414383c203c403382910c9e01a420581fd0286322a0fec0f10c9e102c0a181f500ce01a40f0829118ce426c62a41f585fa019e187831700cd03c618f81e100d203c461681f5184e0784034808b18520c1c11f889b11fa5b1410241f583c201a4618909b0b1d03c60f08069062e0c7418781f303ea102c033827104de3bccb6c8637003601a432580f1001a1094979932f03fa17642ed84f90b3107d664b8c5718d2310c0dfc2a7044a0762078c06918da08dc628406783c201a40fa80f1037e081c03341bf80d223ec4cd85532b0e32ba078c0690c9618dc33b895512ba226c4828367040e325c0df80f0840f01a42ce867c83eb01a46348c5118ea07d40614205863a308a0fec553039507d62a98c6c837f1dbc24a81bf2b0d07ce03680071851078e1838002837f267c4d1885d037d047eb9380af023e2d9c0f141eb890a38642158e7283cf3a4c2ed8e9e83cb1084044963104b501ce03987da83c30c5c00140dd823603720e6c01b03990776213803883b310541ae41d78ab61332055d865015504c60d481308397006c22941a7862e184a0cec48b043904fe213813e830f16ec10e41858fc20b72024c6a1009105d60588dfe82c706a4045406d866a01b201ac3350069034e0d480d280d306a403441618352058209ac00708c9048e26e81d8815717f412940a19f1a3052038c23b2722557c05040038006572c09a807119be048c5e3800330c6377c31a80ab061a36920acc5612c49055673082251b2904d6b14800307b6048c038803b173a2f9c31b9863061a03bc6078bd701b604d20a8d8630806120209acf0521220a9c218833882470c7c001411f8e4e18ba04cc31d015e1c9c30b860b013101966838cc508220894032409982ea3fea032c3ab0691013e05883b5197d000e31b8065013203d4038864b023e000c027858709a619dcbfa83ed086a10b44a9895501e24b6444d81a302fe589c09a411fb0ca047c04c80712fa64dec032812320fd04fe21a84311c3104d66e58dbb09fa138c77788f10b66373a091cc0101aa3732083c635015502b605697cc80cb026407a840f00ca193c21395ff040101960388065020e019404c8071022a019431b807102462e444bd812300e200ec66a83092d8a32f2091c0650c6e01c409188fd1206226c4999273301e58740a980cf173a192c33a86770bb2153c970850c824701c4032809901ea00ec09196c500e258a41848b8e8247103c31b8b9501aa5874ba08b43107a227c1f588cf057e09cc1848cc08213619418e8d48813f158409140998006026404f85870c9618dc33b89551136068cb0e80ff1562372a04fc09f0132000c0388107022e04242eb8bc5028e11845ea4109822e254c4aa895d250a226c482867b24e64d340bb815302c60e9cbbd41078c6e04fc32587992c4a5fda04fc09900e2000c04f85870c9618dc027867712aa226c08481a2813f01c40018099026a045c3278107022e193c31b80ef20fe0324068809f02c6144c5f980db177d041e01d8bbd17ca154c08341358c6e04d409fc15d03f904d6325863717221e640a840ff807604d204cc06300e2000c04c804f01fe042631b962903d5) (q (ReplayFast.packedGroup 6 0x18c14882fd0ab603ec06380ef01ba410a063c3a9008201ec480887f02ba5c52057c3e311f602bc09e40c58d42159c305832a815f16bc43140ad875608aa053d32b0ee63df41e787e90886571c59085950e4615a204cc40b076a630a03dc40b2ea501c690391fd097a401201ac60b0af1002618f800880633a6c0218ea8803f00e411283eb03b100261878071001200d404c801f006221141a1863701c9016621c88fc8063002401a8099003e006c18b803101623684634834313860c740ab816f2ace2c2c6a84031813200c43f7836b001200d400f801b062e573c4e1831d00b2001403d80ad003e0264018801b2b9e270c0048035062e0c7402c83430c6e0214c2e8899250a029c97f8cd8814f002401a801f01320d0c0188637010a617444c88d50fde00141b5807b106610cc1539755003e0264018801b2b9e270c0048035062e0c74ab383f307ea0d0c3f7839d1022029c6bc407b8fb2211c4d5898880b30fd43f7819b2dce09e4408838c806302642c68009006a026400f831700f600c463c8cf91c6636bc1a189f5010a4f841b14031803e01ec03881eb001200d404c801b062e0d0cae789c308121ea4754882100b2341c0188dba80f701c40f58009006a026400f801b062e001c1a195cf138605bc204831d0f52559c1ef8ea9104201646438dbb1ad2055c2df40598c6e0c94042985d1132227447688e1054e0f9c62b401f862e007c4228071013213bc2fc8009006a093c18e805900f602c46828d671c7a577c1e0407b80e2007c42280990b8601c404c801f108a1a0c038801f108a026427785f9063a01641a18d9506860ed414d88fb250a4bfc69b4059adc261440048035000e58c4b19805907e621146f588452b9e5f0c03d8d730d1e363a03dc22522a204dc099866f09e5007e18b80710132002401a801f2b9e0fccb18807b01623924056ccf9006236ba03dc009006a026400f95cf07e658c42fc831d034e0d0c709807100f63734053c56f044a2d948a7407b9afe33143b7807a803f01c40048035014e007c0588e4919f20654720401f81320d0c7098099063a0d0c6e68071013213bc0f582a7082202b47518e6b003e35da056c09906860c740df8d78814f01c404c84ef068607ac2fc8007031e02b4709963301ea029c6e98dbb1b96350c3b7832509fa091c1d58563125a24bcb2088e70af613a41be40a7854e10440538ea31cd635dc410876f1105029e15380f50c96029c739876f0aa6554a053c411064a0a9c7a8889911aa23b408e88211afd0266004803500e2029cae7831730ca270c204831d0f52026408982cd015e211412d8e650c6e0882057ce451b9e35ec2c483b9044a558204cc009006a029c2b78071063a069cc328317013221147684099801239146e78d7b044a453c337855701323a5a053c00900e2029c4228ecb006a3994069811303ca02bc18b8dee815f00e418e8d98814f00240388e9f01a6044c18b800900e2385475684331042029c2898ea4814f00d47228dcf082238541538e6f064a036c4768ea512420312038c30f001200d403880b1000e0bf4031807d1b6a395c15d8d0080e3002403882fd00c602d4148863700fa029c05780c711324a1497f8e28818f0e0c6f380db1d8502be16b8d0f1a5a1a3c67040a79a360a7c9f0817e80fb0a54b0783fb07e606142ff97ad0a5101eea838dcc80e3002457f831700c65bac77980b527a61f440bb831d1d4a09fc1f18e811b8600e46b7403d8c4a00f200fc3ab0b0900361d5800c80130c7c004400d88621842004c009001a0c3c036400d801a002400f88451dd61cfcb6987c326761d3432483d92e4e0f140388dcd00fa3a72038c0c71d25007e775873f2da61f0c3a6841d01160f64b9381bd021e01c42d3958b003d01c66ee8f8d1d6d00260048845001a029cc328a152e46058439f8071195e3e346314071814e5c8c3c98009001a029cc328a152e461f0428986050e7e211403d8727015e590c27c8071128615b41878d8f1a9e00cc6ad407b80120034053864330ca2854b9187c10eaa55dc2898605000218dc3e883f90e9e211412785a72aca15ec312862b0b0201ec93c8721063a5d9c11e830f074e614422688fb120624e449980e70cde176c8a78e531bba08946c440e78c9219cc8d7853d0b6d029e0048845001a029c31b830f01cb32d4730824d1c59029e0048845001a029c2ba80f1014e15bc2a7800d00122114324831701c9029e0068009108a169c18b80e70c8a1d6c3b0831d104e08f43d980a70e4e02bc305981d0f2e51f4bec808103bd029e0788ebd0aae18dc32485a7023619cc4aa889b301e033c2998535090e13fc00980a7008a4bdc39097f881cf003418b8009108a039c39380af2eae549418e81030cde37ac0aa914e82070c7404c8d9481cf039c078c5db1d79039e18b864901ca155c2a98eb681cb18dc33989550c6e057c6f5400980120394c328161192e28542c98c5681cb002431b831700e61914ae7875b0812209c18e87a9010a07c444e88e11c8632646bc83b9069a08946e640859932055c721407d8c6e1a6201bd2f72aae01f41044009806e190cac9800d30ca1f04abb86050a26102404285750e4e02bcb21981d0012250c18781eb0ada35fc6bb8d431aba35446b488210e55021601b86052e461cfcc3286432b26169c04285db03ce) (ReplayFast.packedGroup 6 0x2404696112bd22e545f28693016101060008188801f012455f843d00020024032854f01360c34058800f172a1e6428682ab2a8e014439380c505961e5a007c00f1152216c45588d90cde1924000800900820aac3e88bf5030216f45d9853f023901065d4804117bd026e0008009014e571c3058183013501960048b9d0c920004004800f11564a1446c89530ce617640538be717662fd480080b10083040408e400f800200249b3800f17be40040a6400f8002571c0a6400d879a146a000c00d00020104007806501be030406940df860e03ca060c065001e0104000800d0eca1d6c4e1864b2e461d843d9805f0ea2011439087970a9e159c6e688453062282c6314065801e00040068065108a03040698caf003e0a92060c065108a003c0208001001a1d6c4e198650ec21ecc02f8751008a1c843cb854f0ace11dc07580e280cb003c020800d00ca034c64b859300e50196020864b001e00043ad89c330ca1d843d9805f0ea2011439087970a9e159cc2a807701c5003e0008307001a0104004800f0d6a019405080c1108a3794b5c889f124a3dfc39f97231bd503066e58ab1113e24947bf873f2e463732050c0090d6a028442282628143035c6e54065801a003c0008307008261946e688451bd5003e086864d108a019406f8637001a010406080a1000201dc2ec8133093a1c9c74e81372c5a2264942889f01aa1934b968127001e346209bd62d113e249443f889925b2193403b80d5108a2084004801109fa3e344a58b1711ea1d0c3a0857d0b5215143b582f126124f8c0964133814200340208065018203540048001060e03bc335857920e1043600680010082019406f8ea91d8e007c1848d9481bf003402080650182028400497230f820d0c289873f0022192c06f884501aa58b403b889f119e0434b2189e91f1a35da086cf8d03cd037e086962d00ee037c44d85db07d623f478a811f074e5c9c73e410d9f1a3a8a050c00d0082028406340c180120302050c00d00820194000830700125c8c39f80a1108a3e345ff40658002010400680090eb60a5c4e198650ec20fd41f983f70f521ecc02f87510612011439087970a9e159c071811301d617640998845078a0044b168a751132227407a928511c20bfc99a8257021a0bac03241339b2a3aa406a962d044a227c429887f2c3e39f2089c3cf00ba4b9a075c64b00ed038e00680c6815b19243268cb880830c34000c00d015a038c0008a1505cd00060718001001a03ac42295930eca18cc32180411d8d03ae07180ad00020034ac987650c863aa41c88e9c81c700340008113108a02b407180eb0c6e587444e889b11c223f40998c7501a60edc0ff815713860fa4291413381c6044c422800d000202b407586372c3a226c47e811f1c1e144c716411f875201ea089c00d015a038c07581131c22164c7094113815a038cc328e1281e7315c4228c6281c7038c42280ad000203cc0898dcb0c6e01062b08040822702b4071884501e661946e640e38002003400480f30c6e044c6f280e30083035c07d804082270034c328dea81e72a4400040ad862a02b4006986301a6572c637831b1dd202b4c31800901de1064000800d066a5f0c07985e51562226494281131b565cb466941139562226494284e51ab65cb465f40f39b46355406a84e4815b0c6c18a95cb001a618c00080ad0036034c089889f119e03cc62e85610cd60a9c0ec8225189e119c326807681e7104c62d8907188d02b6c31863700020034774958f023e057420983831132227c43f88cf01e61584471812d026632f466b8093015a0a2c66d413388260a9c0ec822519a2330c410957282272ac4089411f8002572cc31893f114e226c1c08113ac5a377a079ccc904fa3372072d8332e0102beb0e8dea800300340728001022603cc05780c682070a9cab940af801a104c069810300122854b9185130d6a1cfc05782a7023e208442295731132068a08fcc150066301a089c00d01a60024ae58ee9170d039e1e7805d1039000600680e501a6039c081800909da00040088343018d040e0048b81108a2e32079c0090375000600680c7001a002450a85130c0a02bc00093670fa2229c865889b0345039eae58009173a00241f7800901ca572c0738195181d039e004800d183502860508bcc81cb0034c31875b2e46031e004852b180102be0048bfb108a2fba035c5ad0009010693b8382801b01040e480410012618c1488abf2b96118417e831b0c6e00345ce815d0706227c43f8cef02ba2b7a006c64b001a01ac1b4855b06da296c51b842d1c1501ae0358da52c5a226494293671c1101aeb3e93e100d5003604e83ef17ea00345d9406b88263b9c09d8dde808301ac784804100120bf405a85911c2501ae020800908c20bf405a80631c26300468c8dcd16c23a72020c009008201f417e80631e120a440b0806b00221efc06380b501e61d9c77987d101ca02bc5fa40e5801206742ab85531812590c1904041818e002403e80b5052200445fa80411739031e004807d0022018c14880b505fa11840638ef301e61f443b380e50ab63824057c3e32cc602ba072c6490816156c07d80af1522422c6df40af8c920ea4057807a818f002403e801100c60a4405a82fd08c2031c0728ce91b3e381c213843681cb010467740c78012118408a807d0022))) (q (ReplayFast.packedGroup 6 0x192028c00100ce01440018765011600740118007000204bc710408b803a0024716407980023854214808a80cf0074637403f8012000401f8c510d3a31a2007c01d0002003c5bd4051803a00040278bd6803b00740288023000e0004ac38439133d00760288001043e0074ae5801d00ce0c7c5c340678002000c18a801d80a2000410f8023000e0144033807901426194011800700a2019c03c800101360c5c00e8c5c8137008c003805100ce2e1c03cc023000e0144036800103c218dc001864d013e19dc50a81d680cf10cc000809b17021dbcac380670c6e126cad3899f00f2153c2ec889b192a61741c181530426326204dc4330002078431b876f0936026c2c340a7831a1c72050c00100ce2e145c0909b16f228545c3409b8002000cbca809a813f102c21992f0813700040f08c00811b00047cb408b8c6e03b2028c08b00a206a40118007066a00040b7815721f1022e028800930ca034a044d62918c50146004800100a201b431b80890116327c212979518c649ec5c68ae5009e054c1af8cb88117572c044c00900a201de65a806d80021d9400140518046001c00080670082000c20b806d142a192431b80010012019c045845f00a101b6011800700da010631b80010012019c0208caf171a02b404f406d8002019c01180070006105c324806d00ee3ba401140778002002403398071d4618dc0ac838280db00247748c0680a3000421286f080470024000805103c2008c03680b1184e162444d88fd06021124675406d80da0004028986500cd01b604480770046000402881e100da019c31b8cff0866000407698631a31022603b802300a20224000806703c218dc0508c3500f2010c61740898002078461940778046002469b800100a2078431b95cb0111008e04680230162193c000809b0c6e01da050c001009d026e011800100a2019cc32800103c231ba046c00100a20784011800918ea06d40988e18804700040118051011a0004028804f08620784036834301350236000806703c20024c31808d062e06d40a38c62813718dc00480011cca32e407695cb1d5902360048ea880a30144004808d19ea2e4c000809b0006334c61381310d3a33aa04dc051011a2e4c0048cf5016200043b2812f19d902260368009000230e46828d1f011203b2046c08d0002014404d806d0866087c000863716ea2e5409880ed172d023604d8051001200045d1808d187218dc0988ce524fa347a04dc00100061d940008003142a01440008003011a10cc04d80a72da600040018315014233f416c8cf8814f00040668d2a8143257448297b91a31026e50a8b9c811b01440048ba3011a1d94698408d8012000416c8d1f2ba634da041c0b1001200047cb8c7480ef03442c4406580120004c328a1500d2000c5bd80a118e9014602895cb00020194001805130ca01a4077907f03862e1408b8c9680cb2854028c00100a2618c046807700ca026a03bc00930c604fc00086370eca000c03b80b118ea03b470c407780122dcc6f54051800201a40288077170e020c050c00100d202c40978c6c80a30004001808d00a20c5404dc1171c25014600080030c6e193c49f928512a6045c18a8050811b2f5c00080230117002460d4083800201a40838ca880ef00040348009195e31d40838b8c80cb000410f403bada600ea004c0010012018c034400980120004032810906090026000810900ca1184004406580020bf40014051800219dc60085611d390106000801b0a5a000a007c4170005002600083d3020900060208083267600041838051108a37ac004804100a22114041874d00ca022c3e183d92e4e11e4007835100224cec32480f100ed01460418001060e4cec0078dcd01061f0c99d874d00ca0104007800901160f641a89727002258dc16880c08003020c99d804100a20004003808d108a34da046c0830002001c99d8051001e3462041c083108a0104000808d000e0c1c053809b1cb6164c730409b808200041898083808200040468007001e0c1c0418e41014e3e341798e42810700040078082811b014400780011a0a211467c4065811a01061ac800100a2010405a8cfe80a301442ad809a80a3014400780090136019499d874d01165b4c3e18eeb06a20f6407780112e4e0314050879320e1031600780c5108a03c43278076818b193c060c3c500ed01960288065060e029c04d80f914e9029e0078001018101960008051001e019450a8e61108a390a032c051000202c4053809b00ca211409a40a780a2003c0008765014e03066dc88451b5d029e5b9809b80a20236007808d2676031a046c00f000200245f0884517d901461ac805100020bf423080b500c602c449f88ab10fe39542cb8db280cb003c0008e4116c236ba028c35900020024354400f867e0194007986301a60004028830d03e5014618a805100ca0004c318ee919fa0c34058800f1a0a5cc466a4065867e0c540288001061a02c4c31800f16e636c40ca8db880a3000400495cb17cd003e1ac804100020194007831519a9003e032800f00020bf42308abf016a0a4418d80b100a236d2032c00f0002118454880b080a324fc07b88ab115223644738dc11a920604174400f80020024c318161001e01260458b7c801f00240208049013a18dc00082fd06b202d418d800f17790126c3180410002) (q (ReplayFast.packedGroup 6 0x6a408d8dcd076e439c40880cb291602f407095db272643a4871808f01223daa065c6610c7e1a1c2f98811079a3c94a4583f3041e1a2c065851d2c3100b60f581e502ae00bc08681ed063604141db90e71022270c08380ef005907b60868157035203ac0478fbb01fe180405e41eb83ca0cd40d4816f0bfa180404195cb02ae04141db802f30ca04340838091112a5ae20f2c157066a06a4877816f03ca1984ab741e582ae43bc19a81a902de07940f3c02f0219079608d9865020e03bc51841e3861a077a0f0d5592bb6556ca5b826c8393055c96481c883bf572c0ac41d9825a49d40f741d7886203dc28a93cc839b450490c81ad222506de4f28fcf036e43520e5c31b0189072619281572f2d04060a2810102e90006000848e838700042f641bf800208720dec001186d06ee00087ac836b0004bea41a780025ec20d1c0012f0d0676000947683370004a6041998002521a0cbc0010bcd06560008bf8832300045ed418f800233ca0c4c0011809061e0008c12830b00047064183800238ea0c0c0011d0505fe0008e7a82db0004738416780023a420b2c0011d75058e0008c1882c30004762415f800232ca0acc0011c5505560008ed2829b00046f641498002349a0a3c0011a2105160008d028287000468e413d80022e8209dc0011d4104de0008e98826b00046db413380023962098c00117d504be0008e5e824f0004723411d8002399a08bc001194d04360008bca821700046e241098002338a083c0011bc504160008dd081ff00046f440f380023132078c0011ac903b60008d5881d700046a640e38002333a06fc0011ae1034e0008d7c81a300046cd40cd8002364a063c0011b1903160008bb6818700046c340c180022e2a05fc0011c2d02c60008eae815f000469e40ad80023b32050c0011841027e0008e30813700046f8408d80023b02045c0011d6902260008e50810b000470f40838002376a03ac10b00e901e687690f1095243aa03bd10500e7444c251910a80df18fc340406dafbe0ecc5f7406980d2111ca9c406980de5822033c001180a2fe41d48bea80cb017405340598002015c3ea8ed280af0004744405182de0a22017c001005d013eaab92f728b65f640ef40498f825594b9140478eb6270c2a682152d51010e0008dd12f96391a020c00108b500ee00097bc806300047534023ae4e15e200ec0010461006e1538540800f0004003400f884a4ebc9e6400984062efa003c5271b89000e302801c8003000401d8007061e001c1868023001e000c004801b0062010406980430d3a61946d94043803600c4001800101fd010663c869d18a500c600780030012000402484df01a5008e0078003000e00240008bed1c92321431b805908ad00761e7804080070074003830f004600c40018043001e011c008834300a1011e0078007000217740b68b7f0d3a0c1c62a4043804600c40018637001e013c02380010bba321c5c0842f0faa1242011c0230062000c2ec800f008617dc028c637000210a4076801b170e1a7462e4043801e001c21f80030bb2000402786430f82014400881cd0fde15fc021835e80a317742ed85591929013e000816f010a43e2021c19930ee166c02b93f702d64b940a44031800e0c3c00080310c6e010c2c4889b11fa255422b804e808700c431b80090002003c64f8b8d0906006c5a18c628063000c004800100a206a40698f970bc20044b1c80310c5a010c69b40318012034c00081b5006101460048001001e2e3400d80888007008c001404f80120004603819717f501060c68165017d000e00195cb001e010432680030002006c31b867512aa226c2c483830386013cb15986518b5013e31b864d000219d44aa889b0b1225744828b790d5e2e02020c0032b96010400786370012000400d80730906013c5a18c630a22371a027c637001200045c6851117f50106007804f0262618c020404f8c6e0024000801b00e6013c008963900a2045c0364051801200045c681b51745013e00480010c923e5c5c6962b18c5000e001864d009e105c02880010c6e19d44aa889b0b12617426b962b18b9013e001864d000207b4001864d0002003c7cb8b87193258ac62e8303000d000e004800100ce000c032805100d2226c47e8197009e324a032c40b0c6e0004324806508461342001c067089618dc00480010006014420b80112c7201a444d89550cea193cc1d806d987233941db8b428007000c00480011f2e32d2001c06d0005019e0018067082e618c039c0090002301c0c88dd280d3105c0288637001216240578b8c80cf00240468076800718dc00080670c9a19d44ae89050006102c17140038002001c00d8003061a01ca033c00100d2001c0f1804080cb0024745405992ba2414999845c809f058c004800108a900fe79283a080470c3c003401d861a001a00dc307000d003e003800103c5001e0038131001d001e0078023000e006c00e8059092d007600d800f003a008c00380011f2e163403c401b801e06a400e8023000e002400080831c3238bc31b858901da192c44d985112aa066c33a87ef07fe38b2007c01d009e0144638801b30c6013c028801d18e2006c0048c7518d2003c62880c30aae31ac0218c6e801f0c5c00e8009009e014463a8023001e105c01f40518002000c0f08416809f0144000804f003a) (ReplayFast.packedGroup 6 0x8941ed9080802f00bc00780c1005e06540178189005e005c098804300fb28540b14043805e01f40c38423021a010c01c83dd018901f60178067b0ca058a021c02f021a108c0c38039018a1ca4bb38162802f00bc99d8162801f003c03e802f008606540c4813d0762108c00b96d301361d347958186802f00bc0d48305014206540988067020200bc0c4819508460ec40d48011002e05f43ea80b52239019e017813103520c14050818908460ec4081801102fa1f5405a80672239040e01781018686058a05ac02f000a046440286391386061a021c07d001e007405a8043020204d40c183b108463cac0979865026504060218101028e042c06a80e103463c240cc410180860edc00e82b70059010e00e802f02da0414093841101aa055c0e481ef0086226444e830911c2040c1f385c701dd02d60d4801d142a05bc188819d07be1744097409f81ae08b4083407d805e040418a986300fa027c0c0818302162ac444f887f0b2e078a04fc07d30c6027c09a81071562035c31c889f113a249447083e70f525c4cc36409fb0c601f404f81331ea2227c43f831b1f4a03c204fc415005e618c11680ef083206a419283ad02ae07bc44e88e106961ea441586430d7101f6c31802f032a061c0988325075a055c209863930ba2274470834b0f52631c0868b230395003e007831f00fa196cc31830d0202027c98a88a7062a02d408681910c3604c205ac3151062618c05a8133045e04d205ac31503be196c98a88a71136618c30d8ab1020d027e0ca8181030a060c169945480fb0c340fb81a9013e05e40de807d02cd027e18d81f70352027c0ca80a10322031421e960f048e56a40d0911a813f0c6cc31801d013e03e405a8181030a037c2aa865903f102d6216801d03f622ac45488d911ce02d40ba82e901e102d621e8af10fa226b441f87770c3a57d481a87b300a9027e0d38167013e04740e181fb064a0eb41bd400f805e003c0a040678352055c1df400f816a003c183810100ce00b409280b1024e5b8c0ab841101aa5dfa092c101076200ec17d88fb0c7a4a1400896e306860552016c02d0269019e0c4810d0262019c15b400f801e040699d801d02c5003e05a800f068604bc0d4816f02f207dc1d6815721ce43541ef8d390e52429c04f865b02e21a5c3e885d9102a05643d480f708020622007c179085a06a40fb801103423c0445488e7020242a4bf797d102d643540ab812702ea04c41d8840f001d040604f812502ea03dc098409f814203dc04f40b582f206a40fb80b506b2118403e811502de068485490d502ae04020a0c16d03ee065400e8183033605040ff4209901a1e5a0d2c1a5037d081e85c90b5096a42c2102c2050412081c106902280e701cc823423383ea15440f641f583ea12d4254913483db07b41608e808463068405c8d2521a906960b781a4832718fc01740ed83260cc40cf40d9846203640938f2b084e10a42128145023a3c240ba40d984620364068c01f1e56109c214842501c6034478480ec81b318e406c88d110be587206cc0d90062034c17989e8846300740dd82310a2600c2118c231003a0ed40dd8513019908c600e81bb0a2604ba117c11d2e6205d2116c0d501b6061a0dcc2b501aa2f0a0d9c1b3037206bc7d641b3a09606cc7d5422b8bca388210fc21f2206443c25c910c843f087c88a84a12211087e256821e845312048fb882e844f428c84a84a3212d08860d984c50372438210fc4a3220d087610e821f24c6127c91e421f8952128c918421da48e489c25a9252839b494492284b5244901ce0e68073220a06b489b4073894612d403981ad2275085e1328354842b085405f8433016108562148425013d03ce049809101e5040e0b680bf020a3be4081421397be157c71b407ba56e01ea107d6b90301079e74e81e71a32390c2068ea480df19742f9806e841b082425490308413081410384bf094e4092103c4c3098212ca040c081074a1264ac542058a1e560c26284af2481080e87190f113ca3eec8728079065107f686693ad03c900562fe860726a6005424341e583ca097c77b867e83eb450489e849f227107ce7e08fc3096a3f1a0f6c2c102f234b20f5c1eb07760ecc73541eb9aee0ec46b641ab8aba07ac0d581b9224507ae7f481af1f9d079e70984311a31079612f81e5096e127c81241e5a03a12ac911414d833602fc218814281ff1884a3140e1881e0b3a05dc423066d026e00e81e6805b00b404d80bb01c217f466f40e1a71202ec66d8157066a06a4acd8689172215ac077815d209a41cc0b785df2ada338205dd389017601262fe863b2ade1a24312856b009102ee0ab8335035205bc05d8dc102f24354acc81a081772cf46f5843501c2566c3448bc70ad602ec6ef40e1967a37ac32d843502ae17642f98de702f63bf41db958f1b99032e6ee8a191bb1026e016810901fe61941a180b5020e053404d8639086a619a016c02d019600bc07f810d01c22ac4c32810681c306a4182809b01fe176407085f70215038644c88e301fe04941a1814c8197198401685d904d100b60f281eb005a198431f815b0d0e03840f683b7019507b62bb8bc08197056c31f85fd0cc2055c19a81a921ce204c4088f25019643c4a4583f307be576c10690e3071643941358d4881c3198431f868702b617f43038157066a)))) (q (q (ReplayFast.packedGroup 6 0x42fb81c500c61efc3b18815103e03bc04f838f079e06fc0b7906520e606bc82640638e0e005400085f7005e1e3403180670f6600c40228069103a0f241e68321083e564c3118073098e0e241c296a680e7136c9fc40698fde136c1474067802a000401798c7102a207cc36805d079a1dd41904063802a00043a7809700ba162a00ac78d0d1200543c1880d2915005600a87872915017e30481bf0bfa181c2ec95ab11d6046c0108eb10c7207c444c889d250a0a3402f90dd21c2435c7b781c080bf007c692829102f6032c74b8e4f03ba361200fccc719f6345400f8cda80b301440bd823300ba08742da81cd068a154467e405780ae443c24f910880af12a402b405183ea0142009c0130485014e6f98dad1c6e00cc7194051a28244dc251913a802b17f430486070f1a01bcad588eb0c7e1efc3d98803102251443c3816f1e7220b41fa83f300a2005418e801100a60a1c9a9839d043a002c02c80e50a6501660df807303ea16d40be821302ae443c02bc4b52205014e0f28f33253e12041518053043214d200ac78d11d601bc30386090bfa1efc01880510c7e1e1c4168f3928a256ac1908021002a04e434381e5008e120200ac3210c1217f40b7860728a22044401801503ca010c299871f04f206fc119807280a318fc3c38051253e1204029946480a318fc3c393c9017205bc8798eb121da141c8744043825207f2020c1b92cc100ee05e81a480730e741cf85210e721e8200dc0850106006c04640318f7e02da013c7210fda1de412a8710802f17f42fb400f82fe18fc00780212b86005c684400f82fe56ac0078e6902fe568c73e8bf11b7a0c34c318e052e6239d2007c00f1a12009c00bc0171cf9009e0078d09084e05fc4758e3508162fc403196cb1ce9003e0bf88eb1c6a2fc40e98c89001e56ac6de400f82ae102c06a81ef01c2227c1f592a9001e233c16280690e7e1efca454017802e05fc2b585772b5639d45f883f11b79005e0bf80ab1ced003e21184291cf9000e03e80030182003c0e2810d0006005c050803b031210a40988027018a00e402040278076062400180170142030409883b708520c241e6819100a261940214017860a009a001c003004e5bac00b4003804e00c400b800302c500c60138057030e0644086803100b20fd4ae74059879e063422082a70142195c776839f048a1f443b784330b8220e202bc0a1032210cc08682a71042009c282863901b603bc02c805f07b6015a02fc0a1032210cc410810d082a0624b0a95e300022324b1a83cf088206340c540598e7e5c8c0b1405786360cfc062810d0262078411283392101009e01380010a26058a021c189014220840c3810d00660a9c39f83711dd604c2013c0270083019c0c3403bab96058a013c027018204f431c8101013a3c04c3388a70262226c7a896d30219009e09e8431085a10d40c881952b8e028200ec01d013e419a00ec0f90081001e0778ffd021a061c0c48131018a077409e4001801e00040df986502bd000600b80010062001c18a8017003a009c01bc413081e049a013c001002e00c40038027142a0582013c017000200c400e8027006e060c09396b12d7100de00b80010062001c00e8027060e00dc0b6820f030a226c47e8098806f035c773889f113621fc47e80bb2e3202fa013c1bb01e2037c06380d300f63b9a003c01d000e03c407580c701b2078c07582a7018e104406f8ee90856038c1bb8ee6800f046c003832108c2007401380370376027c01d80d90276068c11c873f2e46058201dc105020e068cb6040278266036409a4007803a027c08d80ef08320c340f197c320ce009c0039068804f076caf880270081001e1238007030500c603187650002005cc31803b003a00dc08d81bb0eb65c8cae78761138600c41f983f70f66066c22688fb12024a1443f88c702aa0c8402f8751008a1c843cb854f0ace010c02b8165012604ac07a82ff048a250c386827b000a01043ea975d002205dcb844043ad66038a01dc75b30c6046c3a681bb007661943b295cf0ec2018c4e183f307ee068c3d981550642017c3a880450e421e5c2a78567019a046c01b844d1202231c43f88fb11c6015c0b28093025604b407a933505fe0044122870d0faa09ec8df837d057a0c9409a403bb0ca00c6c3180308003005c0218001016900de01d8413024d000608d98632b9e0fccb1889c307ba1ca404d83090206159c01b95e10a9e1ecc03182150eca0fdc20487610e9a1d6c02c878d2a02011438887d11006042404380a9090e14dc067964f025a191c43d887f133624040ac8001006104261ee86290545016608d8011048a01640aa96df02b1000622695cd0001040e4e187b32b9e0fcc03187650eb61914c3196932c62578493c852f0a6a20740298572816b0c240218765002e046c0219863003a1d6c08a80fb21760534282826507ba1ca404d8063215e42e405a8659040222ac46c815902064e04082810b075204d2081c6bd0e621d145b440fb81f203ec0c740b5828e04240578143028a04440c7409f8236027a021c043002d026e1ee87292ecd010e18d83dd0e525d9c01883dd0e525d9c0b0804307ba1ca4bb38ab1113623f408f8056808700741ee87292ece04ba00bc00f002e0c5401780c1067e00bc08698630832065409880ef045a0c6c06297c30756) (q (ReplayFast.packedGroup 6 0x543aa874f000600b40178309004d00be30480e6804f10fc0168003002e18fc00a87550e9e01743ae875b038a0a440038793061a01bc9c486890d0e0074792862507ea097402a802704aa020497b402d800618fc00a878f0e42015412e86250d0d00a600a8791002a000c010815b0eba00a41e68321005200540e2875d079a576c00180210eb603bc00b81d302de1104330863f0eaa1d3c02e80070f261a043038f2527aa47dc02d802d07160bd4108402d87ee110413c807505fd00a60018021002a1d6c3ae81d3038a005c0ad866103d218fc3aa874f00ba0a44003881d102e181c2f987b300aa007412883a10f421e4c07f401da3ee205c40e81bf02de576c05e801d09ae008c0168029181500b67e68fc91f963ef47e3883304ea2ee2014c0951765008e07790531f7e440487e84bd0081007605e80ef037e05bc002801d08d2414c7df80910081007607781bf011e085cc5d8fb3133a403c0204005800a0eec1dc8e42800b358c1db8d788007563c0e28037005e00543ad875d01de000c04f87550e9e017414880070046007428987c105da06fc390800520f241fc0168817001a20cc1d3811d015a0344058402381de000c04f800520f241fc41980ad016202bc0da96ca803b071400a875d005e1d6c03383cf0e9e1d54220818d00ca41ac02a825104aa0c8200ac1c50522001cb918015003a56ac3b195930c424dfc02e8023079e05bc03990f921ea001441981548047001c00a801d0ec600e4ac9862126fe011439087970eca017440e95ab062a0c44b9181c5006a05bc039807a802b001c187802f032615dca45882d0f2e203c00a401d80725c8c0e28007003a618c3b095cf00620fd41f983f70f2e54042b58567008a0184001807d079a280c0b78073009603cc7dd401d80d220b431f802900461efc003801d0f2e5c8c0e28067006a039a034c0290072008c3df8045000e00743cb9723038a0fd41f98419104a01f40338061079a0c8401382550ae20204abc92f680c3011402e806100d1019e0778003013e019a03ec05d079e044c034c39d04a20c82011c007003a1e5c0779723038a522c001809f00ce0f3c011406782de019a014c007003a1e5c014810f104e0fdc85b4029800e00743cb807d0c7e15e4003807d0c7e1aac00e87972e460714014958f006e01a203ec0070d5600743cb9723038a20b4204807d0af201a4014c60b005101a62bc849d0006027c2a780ef0106021c270806902a60762041c579093a000c04f80ef010613240448069a0e641d48369077209a1af40348196811305bcbec8ae325bd020e001809f01de13dc7998b6720ea419c826906f1f5e01a4699407d800e20b41fb873d0c4e0fcc1fa801d0f2e5c8c0e2857100fa020c34240859d2a0a847584083879a1a8c24086ab0be618244018493073a0a1c031c16f01de136405c806280fb1a8c24083f70e7a189c35580ef047a1a142f986091022124c0b780bd037e4e5c26c846900c70104826401d8072071400387270e461e543908729008a563c190801d07fa18fca45873d101a189c34040398f66097430f8826803b0c8421f955b2e460ac439e86210c4e209c416880f101a20041fa839d05ea000c04f80ef00764cc400e904280631c8439180071386573c3d983f708dd006e39e86270d09001e3c58006802b203440083f507e61652003c0150002563c00a800100c60f3c00d860b15c61e343c39723005e001c18880310ec2270cae78645014653c402387b307ea0fcc01c40318f1a1e1c003831106120054017800100c62b8c008801b0c165c8c0e282910ece020c3df8803090251443b3803100fa029c38f81e4810700bc5718011079e182c4138829102e18741f99879254200c203ec2150112023409b80830116116404240318006027c077906f20e241d42548083010a075c0a44007802a000403183cf0f0e1e3400d81c5005e01f4190803105f20bdc4e1882907ea4ddc77681d1000d01f600a800100c6006c305802f0f0e000c3c69723060e564c0a5861d2662045407d820702c9018e3c397230036005400081c502de01cc0318315318e1d94188881100f706fc873807b07760ee4093407b81a60edc0784063802a00040e287872e4601cc0b7801b005e00a428298630ec2270cae780a30f6600c440883f507e6001487890f306420e7437586bd04ca148438b872f0e8900a600081c52e4601cc0b7802f000603bc04f904c803700a400a80010bee07143c6801b00e62b8c1e7881d2b16528c0b2401b802a00bc001878d00520004148806306120c441e6881d0fa21fbcac594a30035018e3c68029002a00042fb81c5005e018c57183cf103e2074ac58165040a4764adf821e80c7000c0b780bd009603cc7e28fc3097e3f1a025c0bd0006030c08b808f1f7500a600a80010bee0714017878d00c613e42788003009611ec3b1854701de027c1e683cf0052019e039904c80970054017878d00c6142400085f709e25ffc27c871f093a0714026806730c61d94ae786450062584c1fa83f3064209941e680a501665e0c1cd816f0fde1c1402587390a6a527407493f5004a01cc87990f121ca43ac36488bc80e7057c034c157025d018e00a8001005e1e34383806330c61d943ad8761138619143d98031008a0c8439c83cd0a6a2074c1987ef28f9018e00a802f0006) (ReplayFast.packedGroup 6 0x71a005c0030002002ca45801b002e1e4c055401b80064e240004017800600044758015002e135cad5800b138606fc11180d729161d3c3aa80ef000a0f7c39484810172006c405833b0022562c2ef82268037000c00088eb0016270c0df80170446005426b80b9012256ac06b80ef000a0f7c39488151f5e00549ea8004802f000c00088eb02de001c31f800b10564e1ca458755138600141ef8729002a005c303880b0902006c3c9829d03e6007488284c32211007625e84b72225006e00095ab01de010482f906320c220cc75e401780060004005948b0e9e1d544e188eb000a0f7c39488150676005c24097ff009a15c426794f2802f005c00180010016522c3aa874f11d600141ef8729102a0cec0b780070c7e20ac9c389c304ca005400d85710435006e00095ab01de562c10f804120aa417c82e905120ae3af4360876f205d005e001800111d6001414283de8017000c00088eb000a0f7c1428003000218fc00288110f661efc003800b00aa011441683f70035002e0018001000e0014402863f102223ac1ef87290e2257dc005401381ae03546ef400d837e05bc0068013002e08847e384b91f81005e88a8fc5097a441a009c0ef037e135c048801300e240cc7da8fd506f20372009c1af1fae3f441c38fd8801b03bc0df816f017201040d9905a8017000c000863f000a204447587c102de55e49c486890342516c2b581ab037d0016002800d000600042b5863f002e002c3ca801d024623ac0b781bf0ae20054ad58309017a004c9808062803b001400680170016000c00088eb002a15ac2b883090075005e002800300021e4c79c400d800600043e085fd2e461e3c40f400b801a000c00088eb02de000c000866103d200142b581bf0ae2005431f95790d0a002c009940b28860fcc416882b0e9e0922009c9e5036206da005c00b029e082a006c003000200142b581bf0ae20054ad588eb0c7e001cabc8049002206840b78013017a1ca49c681230019004e4f281b706a605f40bd83b719ed0036190801902de068408a80ef037e0a4ca2d80fd0026135c00681ad20ca42a488c815d057a03dc50f4013a1d6429c2a190f4800b000c0008689000e001439487970006000400f806f002a56ac47586070bfa007400b802102de0064017899d28b64bdc00982a28043005c00180010bfa001c00287290f2e1cfc184831b003e005447580012b5603bc26b8115001a475a00bc00300560002006c1bf02ae06fc02983b11c85001600f81bf002a000c00095ab11d6005c30385fd017a00340ad801d004200140b781bf0046135c05c80910665008600b87910006000400382092915007e003875b00621e5a00ec003000217f43038007003900360018001002e17f4303863f000e00343438047003b12048fb86d32915003600e8003000201bc0d08015002e181c05e85fd2b5623ac31f868702de011c0df80ef00323f4c4f281eb001a157c036401d8006000400b85fd0c0e01bc00a95ab11d63ce4a0898632bb620340df81a1017a03bc0b7801903ca267410b800d1b1500660b780ef037e068469280b90082412a00bc0030d12000200ac003000215dc3448003000223ac31f80151e4a106415c4015800600042fe86070aee01bc01095ab11d618fc00a882d2b9e20ac11481bf101a0c3c18e95db0032005c0d08231006a53aca2d8ff68033000c00088eb02dd005e0008577063a0c7c0df8021034256ac2348017001a611c11892f700f1005e0f681eb21b1005600180010bfa181c2bb806f00420684ad588eb000e102420c816f002a1e5c3ad91f710460c3c18e81bf102e57f4aed80171fee11a400c800d03d6007a00cd84725ee080a00bc16f03420e8c01a8230802b000c00083f50e422034403948b00aa1e9c3128018801b11a40068015198605f4666401582f605e46b7400d9dba437a001c0150eaa1d3c02e80030c7e00a400695bb004a005c390880d10260154415832f07e60e741cf807f01d9005e00a8003002e1d6c012860723ee00342bb831d2b7601bc01480270086007200fc1e71a5618f4761401d8006003400b81c5004e56ec2bb806f005204a40128607002a1d7418e93ad02ee0c3c2ec95db0eb606fc18f87550e9e017439f82911d6202e431c801f027e00b41d38817003a53ac7fb8d531aea00cc6a2402d9dfa05a432d86551cc90076001800d0aee01bcadd8029004e04a4003830f002a1d543a7805d0eba1ecc41180550e2209641ca8121033e4fb400e4027801a000c00b81c52b7605bc00680150eba07140018577063a0c3c3aa874f00ba18fc012802729d6005c3ad860723ee576cadd81bf00de0c7c01680350172017c20a840f1b9100d6028802f035a03f2016c00d002a1d740e280030aee0c7418787550e9e017431f8025004e53ac00b875b0c0e47dcaed95bb037e01bc0148f25102200b40f289ed284600bc1668059096100be02b8076805b102400680150eba07140018577063a0c3c3aa874f00ba18fc012802729d6181caed806f2b760c7c00b875b0172017a013c279007d0096006959b0005007620380250565003600680150eaa1d3c001802d005e1d6c3ae801700ba07141488007004e00741e48320803b207430385f32b1e0072006c0150eaa1d3c001802d00ba001c1e6800d103a1ecc9c4805504a21c4486683a0804f))) (q (ReplayFast.packedGroup 3 0x20741cc86890a9e56ec0e995ab11d63ce40088007001a002c115801314c60324004861517e9001e00180010c7e20b41fb83f3000a182400794132af2075440e839900360124add81d311d6001c18482ff2fa64d540b99688801b00441908109010e03bc52f800c801f000c00080050c1218fc34286270d12001c39187210f1e18fc00740158036000c00080050c1261942b580471e2d003ea45882d0f660fdc25d400d801e01040428899113e4a1443f9367025a2e62005c15d0d4e2e6a002c00300024e2400180010c7e0014005941110220054ad59863100a203c18d95cb02b623ac0a89579017a068400c800d1286) (q (ReplayFast.packedGroup 2 0x522c415878f00aa00f43404009800a001c1ed80150036000c000863f0c1256ecad588eb009255e4008804f0012522c3df88050902002c0e381cf2a3e14e2005c0ef008241cc035906e8013172c00040078006000400286090d121e4c00d80030002012400a80050c12003c40f87bf0902504c31f957903aa) (ReplayFast.packedGroup 0 0x3000218fc0028609000e00243908809101e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39442 : (runProg 6 (evenMask 217) (s39442,get4 s39442 0) p39442).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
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
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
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
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h39 h42 h62 h80 h88 h103 h120 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u128 := (R u126 (R u124 (R u120 Z3301 120) 124) 126)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s39442 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3080 124),(R Z6805 u128 128),(R u1 Z3 1)⟩,⟨(R (R Z748 u13 13) u16 16),Z4065,(R Z7604 u128 128),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1493 93),(R Z4852 u42 42),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u124 Z2282 124),Z5520,(R u124 Z2282 124),(R u124 Z2282 124)⟩⟩,⟨⟨(R u65 Z129 65),Z3399,Z6948,(R u65 Z129 65)⟩,⟨Z1018,(R Z4286 u42 42),Z1018,Z1018⟩,⟨Z1759,Z4985,Z1759,Z1759⟩,⟨(R Z2482 u128 128),Z5674,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u39 Z320 39),Z3617,Z7242,(R u39 Z320 39)⟩,⟨(R u88 Z1228 88),Z4480,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u109 Z1906 109),Z5241,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2604 113),Z6090,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z531,Z3845,(R (R Z7444 u16 16) u80 80),Z531⟩,⟨Z1386,Z4740,Z1386,Z1386⟩,⟨(R u109 Z2115 109),Z5373,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2839 u103 103),Z6510,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u45 (R u29 Z3121 29) 45),Z6848,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4190,Z7734,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1553,Z4897,Z1553,Z1553⟩,⟨(R u109 Z2315 109),(R Z5552 u42 42),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z167,Z3456,Z7012,Z167⟩,⟨(R u88 Z1034 88),Z4330,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1820,Z5012,Z1820,Z1820⟩,⟨(R u113 Z2506 113),Z5720,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z360,Z3671,(R (R Z7299 u16 16) u80 80),Z360⟩,⟨(R u88 Z1248 88),Z4532,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨Z1956,Z5268,Z1956,Z1956⟩,⟨(R u124 (R u120 Z2659 120) 124),(R (R Z6174 u16 16) u80 80),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z561,Z3883,(R (R Z7462 u16 16) u80 80),Z561⟩,⟨Z1410,Z4779,Z1410,Z1410⟩,⟨Z2186,Z5420,Z2186,Z2186⟩,⟨(R u113 Z2927 113),Z6642,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3261 u125 125) u128 128),(R Z6882 u128 128),(R u1 Z43 1)⟩,⟨Z933,Z4212,Z7770,Z933⟩,⟨(R u93 Z1591 93),Z4940,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2360 109),Z5599,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z194,Z3503,(R (R (R Z7081 u16 16) u80 80) u128 128),Z194⟩,⟨(R Z1117 u24 24),Z4375,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1836,Z5195,Z1836,Z1836⟩,⟨(R u49 Z2525 49),Z5782,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z406,Z3729,Z7371,Z406⟩,⟨Z1323,(R Z4595 u42 42),Z1323,Z1323⟩,⟨(R u39 Z1987 39),Z5314,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2744,(R (R Z6294 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨(R Z587 u16 16),Z3994,(R (R (R Z7482 u16 16) u80 80) u128 128),(R Z587 u16 16)⟩,⟨Z1441,Z4802,Z1441,Z1441⟩,⟨Z2217,(R Z5447 u42 42),Z2217,Z2217⟩,⟨(R u126 (R u124 Z2984 124) 126),Z6754,(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3339,Z6915,(R u1 Z90 1)⟩,⟨Z986,Z4251,Z7803,Z986⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4961,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2412 109),(R Z5637 u42 42),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z277,Z3566,Z7182,Z277⟩,⟨Z1166,Z4427,Z1166,Z1166⟩,⟨Z1857,Z5216,Z1857,Z1857⟩,⟨(R u113 Z2557 113),Z5978,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z495,Z3767,(R (R Z7414 u16 16) u80 80),Z495⟩,⟨Z1355,(R Z4670 u42 42),Z1355,Z1355⟩,⟨Z2045,Z5343,Z2045,Z2045⟩,⟨(R u126 Z2777 126),Z6350,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4022 u42 42),Z7532,(R Z614 u80 80)⟩,⟨(R u29 Z1468 29),Z4827,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2260,Z5475,Z2260,Z2260⟩,⟨(R u124 Z3028 124),(R (R Z6782 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u124 Z3087 124),Z6813,(R u1 Z12 1)⟩,⟨(R Z771 u80 80),Z4083,(R Z7617 u128 128),(R Z771 u80 80)⟩,⟨Z1500,Z4859,Z1500,Z1500⟩,⟨(R u124 Z2287 124),(R Z5525 u42 42),(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨Z146,Z3415,(R Z6958 u128 128),Z146⟩,⟨(R u88 Z1022 88),Z4296,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1763,Z4992,Z1763,Z1763⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z5688 u42 42),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z334,Z3632,Z7251,Z334⟩,⟨(R u120 (R u88 Z1234 88) 120),Z4492,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z1937,Z5248,Z1937,Z1937⟩,⟨(R u113 Z2614 113),Z6106,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z542,Z3853,(R (R Z7449 u16 16) u80 80),Z542⟩,⟨Z1392,Z4745,Z1392,Z1392⟩,⟨(R u109 Z2128 109),Z5381,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u120 Z2872 120),Z6542,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R u126 (R Z3206 u125 125) 126) u128 128),Z6856,(R u65 Z30 65)⟩,⟨Z905,Z4195,(R Z7740 u128 128),Z905⟩,⟨(R u29 Z1557 29),Z4924,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2321 109),(R Z5566 u42 42),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z181,Z3463,(R (R Z7053 u16 16) u80 80),Z181⟩,⟨(R u93 Z1070 93),(R Z4342 u42 42),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1824,(R Z5022 u42 42),Z1824,Z1824⟩,⟨(R u113 Z2510 113),(R Z5737 u42 42),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3679,(R (R Z7304 u16 16) u80 80),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1286 93),Z4552,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1963,Z5276,Z1963,Z1963⟩,⟨(R u124 (R u120 Z2672 120) 124),Z6206,(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨Z565,Z3887,(R (R Z7466 u16 16) u80 80),Z565⟩,⟨Z1414,Z4786,Z1414,Z1414⟩,⟨Z2191,Z5426,Z2191,Z2191⟩,⟨Z2946,(R Z6707 u128 128),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3317,Z6893,(R u65 Z63 65)⟩,⟨Z957,Z4219,(R Z7775 u128 128),Z957⟩,⟨(R u93 Z1595 93),(R Z4945 u42 42),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2383 45),Z5607,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3527,Z7124,(R u65 Z232 65)⟩,⟨(R Z1121 u24 24),Z4382,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1845,Z5199,Z1845,Z1845⟩,⟨(R u49 Z2529 49),Z5802,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3735,(R (R Z7400 u16 16) u80 80),(R u65 Z440 65)⟩,⟨Z1329,Z4602,Z1329,Z1329⟩,⟨(R u39 Z2001 39),(R Z5320 u42 42),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R Z2757 u56 56),(R (R Z6314 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z593,Z4000,(R (R (R Z7487 u16 16) u80 80) u128 128),Z593⟩,⟨(R u124 Z1446 124),Z4807,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2230,Z5454,Z2230,Z2230⟩,⟨(R u124 Z2988 124),Z6760,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3353,(R (R Z6933 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z992,Z4258,Z7819,Z992⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4968,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2433 u103 103),Z5653,(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨(R Z294 u78 78),Z3581,(R (R Z7192 u16 16) u80 80),(R Z294 u78 78)⟩,⟨(R Z1171 u24 24),Z4436,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1861,Z5223,Z1861,Z1861⟩,⟨(R u49 Z2576 49),Z5998,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z505,Z3795,(R (R Z7418 u16 16) u80 80),Z505⟩,⟨Z1359,Z4690,Z1359,Z1359⟩,⟨Z2069,Z5352,Z2069,Z2069⟩,⟨(R u39 Z2803 39),Z6367,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4028,Z7546,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1473 29),Z4832,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2269,(R Z5489 u42 42),Z2269,Z2269⟩,⟨(R u124 Z3032 124),(R (R Z6786 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z3094 124),Z6831,(R u1 Z18 1)⟩,⟨Z776,(R Z4094 u42 42),(R Z7626 u128 128),Z776⟩,⟨(R u29 Z1505 29),Z4870,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2298 45),Z5533,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z159,Z3428,(R Z6991 u128 128),Z159⟩,⟨(R u88 Z1026 88),Z4316,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1811,Z4997,Z1811,Z1811⟩,⟨(R u49 Z2492 49),Z5701,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z348 u103 103),Z3639,(R Z7264 u128 128),(R Z348 u103 103)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z4518,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z1946,Z5253,Z1946,Z1946⟩,⟨Z2626,Z6126,Z2626,Z2626⟩⟩,⟨⟨Z546,Z3857,(R (R Z7454 u16 16) u80 80),Z546⟩,⟨Z1400,Z4769,Z1400,Z1400⟩,⟨Z2176,(R Z5397 u42 42),Z2176,Z2176⟩,⟨(R u120 (R u88 Z2879 88) 120),Z6574,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩⟩,⟨⟨⟨Z35,Z3211,Z6863,Z35⟩,⟨Z923,Z4200,Z7746,Z923⟩,⟨(R u29 Z1567 29),Z4928,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z5580,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z186,Z3488,(R (R Z7072 u16 16) u80 80),Z186⟩,⟨(R u93 Z1083 93),Z4346,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1828,(R Z5036 u42 42),Z1828,Z1828⟩,⟨(R u113 Z2516 113),(R Z5754 u42 42),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3684,Z7318,(R u88 Z382 88)⟩,⟨(R u93 Z1299 93),(R Z4562 u42 42),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1972,Z5284,Z1972,Z1972⟩,⟨(R u49 Z2682 49),(R (R Z6234 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z573,Z3983,(R (R Z7472 u16 16) u80 80),Z573⟩,⟨Z1419,Z4790,Z1419,Z1419⟩,⟨Z2199,Z5434,Z2199,Z2199⟩,⟨(R (R (R Z2972 u42 42) u60 60) u62 62),Z6717,(R (R (R Z2972 u42 42) u60 60) u62 62),(R (R (R Z2972 u42 42) u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3323,Z6904,(R u65 Z67 65)⟩,⟨Z971,(R Z4228 u42 42),Z7784,Z971⟩,⟨(R Z1629 u16 16),Z4952,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z5612,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R u14 Z255 14),Z3533,Z7147,(R u14 Z255 14)⟩,⟨(R u88 Z1133 88),Z4388,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1849,Z5207,Z1849,Z1849⟩,⟨(R u113 Z2549 113),(R Z5842 u42 42),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z455,Z3756,(R (R Z7404 u16 16) u80 80),Z455⟩,⟨Z1341,Z4619,Z1341,Z1341⟩,⟨(R u39 Z2031 39),Z5329,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u120 Z2763 120),(R (R Z6330 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z600,Z4006,Z7495,Z600⟩,⟨Z1451,Z4815,Z1451,Z1451⟩,⟨Z2238,Z5459,Z2238,Z2238⟩,⟨Z2999,Z6769,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3372,(R (R Z6938 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z999,Z4267,Z999,Z999⟩,⟨(R Z1733 u42 42),Z4973,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2456,Z5658,Z2456,Z2456⟩⟩,⟨⟨(R Z298 u78 78),Z3593,(R (R Z7196 u16 16) u80 80),(R Z298 u78 78)⟩,⟨(R u88 Z1177 88),Z4446,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1865,Z5229,Z1865,Z1865⟩,⟨(R u49 Z2586 49),Z6018,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z509,Z3813,(R (R Z7434 u16 16) u80 80),Z509⟩,⟨Z1368,Z4707,Z1368,Z1368⟩,⟨(R u120 Z2073 120),Z5358,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R Z2809 u56 56),Z6406,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4047,(R Z7556 u128 128),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z4839,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2273,Z5502,Z2273,Z2273⟩,⟨Z3037,(R (R Z6790 u16 16) u80 80),Z3037,Z3037⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u124 Z3101 124) u128 128),Z6840,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4100,Z7706,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z4884 u42 42),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u45 Z2306 45),Z5541,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z163,Z3451,(R Z7008 u128 128),Z163⟩,⟨Z1030,Z4322,Z1030,Z1030⟩,⟨Z1815,(R Z5005 u42 42),Z1815,Z1815⟩,⟨(R u49 Z2497 49),Z5712,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3647,(R (R Z7293 u16 16) u80 80),(R Z352 u103 103)⟩,⟨(R u88 Z1244 88),(R Z4526 u42 42),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z1950,(R Z5261 u42 42),Z1950,Z1950⟩,⟨(R Z2651 u56 56),Z6146,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z555,Z3875,(R (R Z7458 u16 16) u80 80),Z555⟩,⟨Z1406,Z4774,Z1406,Z1406⟩,⟨Z2182,Z5407,Z2182,Z2182⟩,⟨Z2893,Z6594,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3237,(R Z6873 u128 128),(R u1 Z39 1)⟩,⟨Z929,Z4206,Z7750,Z929⟩,⟨(R u93 Z1581 93),Z4936,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z5591 u42 42),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨Z190,Z3495,(R (R Z7076 u16 16) u80 80),Z190⟩,⟨Z1102,Z4366,Z1102,Z1102⟩,⟨Z1832,Z5046,Z1832,Z1832⟩,⟨(R u113 Z2521 113),(R Z5768 u42 42),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3716,Z7356,(R u88 Z391 88)⟩,⟨Z1310,Z4568,Z1310,Z1310⟩,⟨Z1976,Z5298,Z1976,Z1976⟩,⟨(R u113 Z2719 113),Z6270,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z580,Z3988,(R (R Z7477 u16 16) u80 80),Z580⟩,⟨Z1427,Z4798,Z1427,Z1427⟩,⟨Z2211,Z5442,Z2211,Z2211⟩,⟨(R u126 Z2978 126),Z6743,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3328,Z6909,(R u65 Z71 65)⟩,⟨Z982,Z4232,Z7797,Z982⟩,⟨(R u88 Z1637 88),Z4956,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z5620,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z263,Z3540,Z7177,Z263⟩,⟨Z1138,Z4404,Z1138,Z1138⟩,⟨Z1853,Z5211,Z1853,Z1853⟩,⟨(R u113 Z2553 113),Z5962,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u14 Z476 14),Z3762,(R (R Z7409 u16 16) u80 80),(R u14 Z476 14)⟩,⟨Z1349,(R Z4651 u42 42),Z1349,Z1349⟩,⟨(R u39 Z2037 39),Z5335,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u120 Z2773 120),(R (R Z6342 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z607,Z4012,Z7517,Z607⟩,⟨(R u124 Z1455 124),Z4820,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2242,Z5467,Z2242,Z2242⟩,⟨(R Z3022 u60 60),Z6777,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3378,(R (R Z6942 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1009,Z4275,Z1009,Z1009⟩,⟨Z1749,Z4980,Z1749,Z1749⟩,⟨(R Z2460 u16 16),Z5666,(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨(R u39 Z309 39),Z3613,(R (R (R Z7201 u16 16) u80 80) u128 128),(R u39 Z309 39)⟩,⟨(R u88 Z1184 88),Z4466,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1869,Z5236,Z1869,Z1869⟩,⟨(R u49 Z2590 49),(R (R Z6043 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z518,Z3823,(R (R Z7438 u16 16) u80 80),Z518⟩,⟨Z1380,Z4736,Z1380,Z1380⟩,⟨(R Z2078 u103 103),(R Z5366 u42 42),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u120 Z2820 120),Z6422,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z741,Z4056,Z7583,Z741⟩,⟨(R u93 Z1487 93),Z4844,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u124 Z2278 124),Z5512,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3043,Z6795,Z3043,Z3043⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u124 Z3081 124),Z6807,(R u1 Z7 1)⟩,⟨(R Z750 u13 13),Z4076,Z7607,(R Z750 u13 13)⟩,⟨(R u93 Z1494 93),Z4853,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2283,Z5521,Z2283,Z2283⟩⟩,⟨⟨(R u65 Z130 65),Z3408,Z6950,(R u65 Z130 65)⟩,⟨Z1019,(R Z4288 u42 42),Z1019,Z1019⟩,⟨Z1760,Z4986,Z1760,Z1760⟩,⟨(R Z2483 u80 80),Z5675,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z328,Z3618,Z7248,Z328⟩,⟨(R u88 Z1229 88),(R Z4486 u42 42),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R Z1920 u103 103),Z5242,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2605 113),Z6094,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z533,Z3847,(R (R Z7445 u16 16) u80 80),Z533⟩,⟨Z1388,Z4741,Z1388,Z1388⟩,⟨(R u109 Z2116 109),(R Z5375 u42 42),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2867 120),Z6518,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u126 Z3202 126),Z6849,(R u65 Z27 65)⟩,⟨Z883,Z4191,Z7735,Z883⟩,⟨(R u29 Z1554 29),Z4921,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2317 109),Z5553,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z175,Z3458,Z7016,Z175⟩,⟨Z1039,Z4332,Z1039,Z1039⟩,⟨Z1821,(R Z5014 u42 42),Z1821,Z1821⟩,⟨(R u113 Z2507 113),Z5724,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z366,Z3672,(R (R Z7300 u16 16) u80 80),Z366⟩,⟨Z1254,Z4536,Z1254,Z1254⟩,⟨Z1957,(R Z5270 u42 42),Z1957,Z1957⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6178,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z562,Z3884,(R (R Z7463 u16 16) u80 80),Z562⟩,⟨Z1411,Z4783,Z1411,Z1411⟩,⟨Z2187,Z5422,Z2187,Z2187⟩,⟨(R u113 Z2933 113),(R Z6651 u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3263 u125 125),(R (R Z6886 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z934,Z4215,Z7771,Z934⟩,⟨(R u93 Z1592 93),Z4941,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z5601 u42 42),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R u1 Z195 1),Z3505,Z7089,(R u1 Z195 1)⟩,⟨(R Z1118 u24 24),Z4378,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1837,Z5196,Z1837,Z1837⟩,⟨(R u49 Z2526 49),(R Z5796 u42 42),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3730,(R Z7376 u128 128),(R u1 Z408 1)⟩,⟨Z1325,(R Z4596 u42 42),Z1325,Z1325⟩,⟨(R u39 Z1996 39),Z5316,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2753,(R (R Z6298 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨(R Z588 u16 16),Z3996,(R (R Z7484 u16 16) u80 80),(R Z588 u16 16)⟩,⟨Z1442,Z4803,Z1442,Z1442⟩,⟨Z2220,Z5448,Z2220,Z2220⟩,⟨(R u126 (R u124 Z2985 124) 126),Z6756,(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3341,(R Z6916 u128 128),(R u1 Z91 1)⟩,⟨Z988,Z4252,Z7806,Z988⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4965,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2420 109),Z5638,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z285,Z3572,(R (R Z7188 u16 16) u80 80),Z285⟩,⟨Z1167,Z4428,Z1167,Z1167⟩,⟨Z1858,Z5217,Z1858,Z1858⟩,⟨(R u113 Z2558 113),Z5986,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z499,Z3773,(R (R Z7415 u16 16) u80 80),Z499⟩,⟨Z1356,(R Z4671 u42 42),Z1356,Z1356⟩,⟨Z2048,(R Z5345 u42 42),Z2048,Z2048⟩,⟨(R u126 Z2778 126),Z6358,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z615,(R Z4023 u42 42),Z7533,Z615⟩,⟨(R u29 Z1469 29),Z4828,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2266 u42 42) u60 60),Z5476,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R u124 Z3029 124),(R (R Z6783 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u124 Z3088 124),(R Z6817 u128 128),(R u1 Z14 1)⟩,⟨(R Z772 u80 80),Z4084,Z7618,(R Z772 u80 80)⟩,⟨(R u29 Z1501 29),(R Z4861 u42 42),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u124 Z2288 124),Z5526,(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨Z147,Z3417,Z6962,Z147⟩,⟨Z1023,Z4310,Z1023,Z1023⟩,⟨Z1765,Z4993,Z1765,Z1765⟩,⟨(R (R Z2487 u80 80) u128 128),(R Z5692 u42 42),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z340,Z3633,Z7257,Z340⟩,⟨(R u88 Z1235 88),Z4496,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z1940,Z5249,Z1940,Z1940⟩,⟨(R u113 Z2615 113),(R (R Z6110 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z543,Z3854,(R (R Z7451 u16 16) u80 80),Z543⟩,⟨Z1394,Z4746,Z1394,Z1394⟩,⟨Z2133,(R Z5383 u42 42),Z2133,Z2133⟩,⟨(R u120 (R u88 Z2873 88) 120),Z6546,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R u126 (R Z3207 u125 125) 126) u128 128),Z6857,(R u65 Z31 65)⟩,⟨Z906,Z4196,Z7741,Z906⟩,⟨(R u29 Z1564 29),Z4925,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2322 109),(R Z5567 u42 42),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z182,Z3464,(R (R Z7068 u16 16) u80 80),Z182⟩,⟨(R u93 Z1076 93),(R Z4343 u42 42),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1825,Z5023,Z1825,Z1825⟩,⟨(R u113 Z2511 113),Z5738,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3680,(R (R Z7305 u16 16) u80 80),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1287 93),Z4554,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1968,(R Z5278 u42 42),Z1968,Z1968⟩,⟨(R u120 Z2673 120),Z6210,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z567,Z3889,(R (R (R Z7467 u16 16) u80 80) u128 128),Z567⟩,⟨Z1415,Z4787,Z1415,Z1415⟩,⟨Z2192,Z5430,Z2192,Z2192⟩,⟨(R (R (R Z2967 u42 42) u60 60) u62 62),Z6714,(R (R (R Z2967 u42 42) u60 60) u62 62),(R (R (R Z2967 u42 42) u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3318,Z6901,(R u65 Z64 65)⟩,⟨Z959,Z4220,Z7776,Z959⟩,⟨Z1606,Z4946,Z1606,Z1606⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5608,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3528,Z7130,(R u65 Z233 65)⟩,⟨(R u88 Z1122 88),Z4383,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1846,(R Z5201 u42 42),Z1846,Z1846⟩,⟨(R u49 Z2530 49),Z5806,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3738,(R (R Z7401 u16 16) u80 80),(R u65 Z441 65)⟩,⟨Z1330,Z4603,Z1330,Z1330⟩,⟨(R u39 Z2002 39),Z5321,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R (R Z2758 u56 56) u62 62),(R (R Z6318 u16 16) u80 80),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z594,Z4002,(R (R (R Z7488 u16 16) u80 80) u128 128),Z594⟩,⟨Z1447,Z4808,Z1447,Z1447⟩,⟨Z2235,Z5455,Z2235,Z2235⟩,⟨(R u126 Z2989 126),Z6762,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3355,(R (R Z6935 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z993,Z4260,Z7823,Z993⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4969,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2435,Z5654,Z2435,Z2435⟩⟩,⟨⟨(R Z295 u78 78),Z3582,(R (R Z7193 u16 16) u80 80),(R Z295 u78 78)⟩,⟨(R Z1172 u24 24),(R Z4442 u42 42),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1862,Z5224,Z1862,Z1862⟩,⟨(R u49 Z2577 49),Z6002,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z506 u78 78),Z3799,(R (R Z7419 u16 16) u80 80),(R Z506 u78 78)⟩,⟨Z1360,Z4691,Z1360,Z1360⟩,⟨(R u120 Z2070 120),Z5353,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u39 Z2804 39),Z6374,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4030,Z7550,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1474 29),Z4833,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2270,(R Z5493 u42 42),Z2270,Z2270⟩,⟨(R u124 Z3033 124),(R (R Z6787 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3098 124),Z6833,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4095 u42 42),Z7688,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z4871,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2299 45),(R Z5535 u42 42),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z160,Z3430,Z6993,Z160⟩,⟨(R u88 Z1027 88),Z4318,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R Z1812 u103 103),Z5001,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2493 49),Z5708,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z349 u103 103),Z3641,Z7266,(R Z349 u103 103)⟩,⟨(R u88 Z1241 88),Z4519,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1947,Z5257,Z1947,Z1947⟩,⟨Z2628,Z6130,Z2628,Z2628⟩⟩,⟨⟨Z548,Z3861,(R (R Z7455 u16 16) u80 80),Z548⟩,⟨Z1402,Z4770,Z1402,Z1402⟩,⟨Z2177,(R Z5398 u42 42),Z2177,Z2177⟩,⟨(R u120 (R u88 Z2882 88) 120),Z6578,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3216,Z6867,(R u1 Z36 1)⟩,⟨Z924,Z4202,(R Z7747 u128 128),Z924⟩,⟨(R u29 Z1568 29),(R Z4930 u42 42),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2329,Z5587,Z2329,Z2329⟩⟩,⟨⟨Z187,Z3489,(R (R Z7073 u16 16) u80 80),Z187⟩,⟨Z1091,Z4350,Z1091,Z1091⟩,⟨Z1829,(R Z5037 u42 42),Z1829,Z1829⟩,⟨(R u113 Z2517 113),Z5755,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3686,Z7345,(R u88 Z385 88)⟩,⟨Z1304,(R Z4563 u42 42),Z1304,Z1304⟩,⟨Z1973,(R Z5292 u42 42),Z1973,Z1973⟩,⟨(R u113 Z2708 113),Z6254,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z574,Z3984,(R (R (R Z7473 u16 16) u80 80) u128 128),Z574⟩,⟨Z1421,(R Z4792 u42 42),Z1421,Z1421⟩,⟨Z2204,(R Z5436 u42 42),Z2204,Z2204⟩,⟨(R u126 (R u124 Z2973 124) 126),Z6720,(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3324,Z6906,(R u65 Z68 65)⟩,⟨Z979,Z4229,Z7785,Z979⟩,⟨(R (R Z1630 u16 16) u24 24),Z4953,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R u45 Z2394 45),Z5616,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u14 Z256 14),Z3534,Z7152,(R u14 Z256 14)⟩,⟨(R u88 Z1134 88),(R Z4395 u42 42),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1850,Z5208,Z1850,Z1850⟩,⟨(R u113 Z2550 113),(R Z5846 u42 42),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z459,Z3758,(R (R Z7405 u16 16) u80 80),Z459⟩,⟨Z1344,Z4620,Z1344,Z1344⟩,⟨(R u39 Z2032 39),Z5330,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u126 Z2768 126),(R (R Z6334 u16 16) u80 80),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z601,Z4007,Z7496,Z601⟩,⟨(R u124 Z1452 124),Z4816,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2239,Z5463,Z2239,Z2239⟩,⟨Z3012,Z6771,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3373,(R (R Z6939 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1003,Z4270,Z1003,Z1003⟩,⟨(R Z1734 u42 42),Z4974,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2457 u16 16),Z5662,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z299 u78 78),Z3594,(R (R Z7197 u16 16) u80 80),(R Z299 u78 78)⟩,⟨(R u88 Z1179 88),Z4447,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1866,Z5230,Z1866,Z1866⟩,⟨(R u49 Z2587 49),Z6022,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z510 u78 78),Z3814,(R (R Z7435 u16 16) u80 80),(R Z510 u78 78)⟩,⟨Z1369,Z4708,Z1369,Z1369⟩,⟨Z2074,Z5362,Z2074,Z2074⟩,⟨(R u120 Z2815 120),Z6414,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4048,Z7557,(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1484 93),Z4840,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 Z2274 124),Z5509,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3038,(R (R Z6791 u16 16) u80 80),Z3038,Z3038⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 Z3102 124),Z6841,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4104,(R Z7711 u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1531 93),(R Z4888 u42 42),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5542,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩⟩,⟨⟨Z164,Z3452,Z7009,Z164⟩,⟨Z1031,Z4326,Z1031,Z1031⟩,⟨(R Z1817 u103 103),Z5006,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2500 49),Z5716,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z353,Z3649,(R (R Z7294 u16 16) u80 80),Z353⟩,⟨(R u120 (R u88 Z1245 88) 120),(R Z4527 u42 42),(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z1951,Z5262,Z1951,Z1951⟩,⟨(R Z2652 u60 60),Z6158,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z557,Z3880,(R (R Z7459 u16 16) u80 80),Z557⟩,⟨Z1407,Z4775,Z1407,Z1407⟩,⟨Z2183,Z5411,Z2183,Z2183⟩,⟨(R u49 Z2895 49),(R Z6599 u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3258 u125 125) u128 128),Z6874,(R u1 Z40 1)⟩,⟨Z930,Z4207,(R Z7753 u128 128),Z930⟩,⟨(R u93 Z1582 93),Z4937,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2356 109),Z5593,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z191,Z3496,(R (R Z7077 u16 16) u80 80),Z191⟩,⟨Z1113,Z4367,Z1113,Z1113⟩,⟨Z1833,Z5050,Z1833,Z1833⟩,⟨Z2522,(R Z5769 u42 42),Z2522,Z2522⟩⟩,⟨⟨(R u88 Z395 88),Z3719,Z7362,(R u88 Z395 88)⟩,⟨Z1316,Z4587,Z1316,Z1316⟩,⟨(R u39 Z1980 39),Z5302,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u113 Z2720 113),Z6278,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z581,Z3990,(R (R (R Z7478 u16 16) u80 80) u128 128),Z581⟩,⟨Z1430,Z4799,Z1430,Z1430⟩,⟨Z2212,Z5443,Z2212,Z2212⟩,⟨(R u126 Z2979 126),(R (R Z6749 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨Z87,Z3333,Z6910,Z87⟩,⟨Z983,Z4234,Z7798,Z983⟩,⟨(R (R Z1655 u80 80) u128 128),Z4957,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u45 Z2398 45),Z5624,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u14 Z267 14),Z3542,Z7178,(R u14 Z267 14)⟩,⟨Z1140,Z4418,Z1140,Z1140⟩,⟨Z1854,Z5212,Z1854,Z1854⟩,⟨(R u113 Z2554 113),Z5966,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z483 u42 42),Z3763,(R (R (R Z7410 u16 16) u80 80) u128 128),(R Z483 u42 42)⟩,⟨Z1352,(R Z4652 u42 42),Z1352,Z1352⟩,⟨(R u39 Z2039 39),Z5339,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u126 (R u120 Z2774 120) 126),(R (R Z6343 u16 16) u80 80),(R u126 (R u120 Z2774 120) 126),(R u126 (R u120 Z2774 120) 126)⟩⟩,⟨⟨Z611,Z4014,Z7522,Z611⟩,⟨(R u124 Z1458 124),Z4821,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2247,Z5468,Z2247,Z2247⟩,⟨(R Z3023 u60 60),(R Z6778 u128 128),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3392,(R (R Z6943 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R Z1010 u24 24),Z4276,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1750,Z4981,Z1750,Z1750⟩,⟨(R Z2461 u16 16),Z5667,(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨(R u39 Z310 39),Z3614,Z7204,(R u39 Z310 39)⟩,⟨Z1190,Z4470,Z1190,Z1190⟩,⟨Z1870,Z5237,Z1870,Z1870⟩,⟨(R u49 Z2591 49),Z6062,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z519,Z3830,(R (R Z7441 u16 16) u80 80),Z519⟩,⟨Z1381,Z4737,Z1381,Z1381⟩,⟨Z2083,Z5367,Z2083,Z2083⟩,⟨(R u120 Z2822 120),Z6426,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4058,(R Z7587 u128 128),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1489 93),Z4848,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2279,(R Z5514 u42 42),Z2279,Z2279⟩,⟨Z3044,Z6799,Z3044,Z3044⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u124 Z3082 124),Z6811,(R u1 Z10 1)⟩,⟨Z767,Z4079,(R Z7611 u128 128),Z767⟩,⟨(R u93 Z1496 93),Z4854,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u124 Z2284 124),Z5522,(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨Z139,Z3412,Z6955,Z139⟩,⟨(R u88 Z1020 88),Z4292,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1761,Z4990,Z1761,Z1761⟩,⟨(R (R Z2484 u80 80) u128 128),Z5679,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z329,Z3619,Z7249,Z329⟩,⟨(R u88 Z1230 88),(R Z4487 u42 42),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1924,Z5246,Z1924,Z1924⟩,⟨(R u113 Z2612 113),(R Z6099 u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z536,Z3848,(R (R Z7446 u16 16) u80 80),Z536⟩,⟨Z1389,Z4742,Z1389,Z1389⟩,⟨(R u109 Z2121 109),Z5376,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2869 120),Z6534,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u126 Z3203 126),Z6850,(R u65 Z28 65)⟩,⟨Z894,Z4192,Z7738,Z894⟩,⟨(R u29 Z1555 29),Z4922,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2318 109),Z5554,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z177,Z3460,Z7017,Z177⟩,⟨Z1042,Z4334,Z1042,Z1042⟩,⟨Z1822,Z5015,Z1822,Z1822⟩,⟨(R u113 Z2508 113),(R Z5732 u42 42),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3675,(R (R Z7301 u16 16) u80 80),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1255 29),Z4550,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1961,Z5271,Z1961,Z1961⟩,⟨(R u120 Z2666 120),Z6182,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z563,Z3885,(R (R Z7464 u16 16) u80 80),Z563⟩,⟨Z1412,Z4784,Z1412,Z1412⟩,⟨Z2188,(R Z5424 u42 42),Z2188,Z2188⟩,⟨(R u113 Z2934 113),Z6658,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3274,Z6887,(R u1 Z45 1)⟩,⟨Z936,Z4216,Z7773,Z936⟩,⟨(R u93 Z1593 93),Z4942,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z5602,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R u65 Z221 65),Z3506,Z7090,(R u65 Z221 65)⟩,⟨(R Z1119 u24 24),Z4379,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1838,Z5197,Z1838,Z1838⟩,⟨(R u49 Z2527 49),(R Z5797 u42 42),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z429 u13 13),Z3732,(R Z7382 u128 128),(R Z429 u13 13)⟩,⟨Z1327,Z4599,Z1327,Z1327⟩,⟨(R u39 Z1998 39),Z5317,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R (R Z2755 u56 56) u62 62),(R (R Z6306 u16 16) u80 80),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨(R Z590 u16 16),Z3998,(R (R (R Z7485 u16 16) u80 80) u128 128),(R Z590 u16 16)⟩,⟨(R u124 Z1443 124),Z4804,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2223,Z5449,Z2223,Z2223⟩,⟨(R u124 Z2986 124),Z6757,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3351,(R (R Z6917 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z989,Z4254,Z7808,Z989⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4966,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2421 109),Z5642,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z286,Z3574,(R (R Z7189 u16 16) u80 80),Z286⟩,⟨(R Z1169 u24 24),Z4430,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1859,Z5221,Z1859,Z1859⟩,⟨Z2574,Z5990,Z2574,Z2574⟩⟩,⟨⟨Z500,Z3793,(R (R Z7416 u16 16) u80 80),Z500⟩,⟨Z1357,(R Z4672 u42 42),Z1357,Z1357⟩,⟨(R Z2056 u56 56),Z5347,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u126 Z2780 126),Z6362,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4024 u42 42),Z7537,(R Z616 u80 80)⟩,⟨(R u29 Z1470 29),Z4829,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2267 u60 60),Z5480,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3030 124),(R (R Z6784 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u124 Z3092 124),Z6829,(R u1 Z15 1)⟩,⟨(R Z773 u80 80),Z4087,(R Z7622 u128 128),(R Z773 u80 80)⟩,⟨(R u29 Z1502 29),Z4867,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2290,Z5527,Z2290,Z2290⟩⟩,⟨⟨Z148,Z3422,Z6963,Z148⟩,⟨Z1024,Z4312,Z1024,Z1024⟩,⟨(R u39 Z1770 39),(R Z4995 u42 42),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2490 49),Z5693,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z343,Z3635,Z7258,Z343⟩,⟨(R u120 (R u88 Z1236 88) 120),Z4515,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1943,(R Z5251 u42 42),Z1943,Z1943⟩,⟨(R u113 Z2616 113),Z6114,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z544,Z3855,(R (R (R Z7452 u16 16) u80 80) u128 128),Z544⟩,⟨Z1395,Z4750,Z1395,Z1395⟩,⟨Z2171,Z5385,Z2171,Z2171⟩,⟨(R u120 (R u88 Z2876 88) 120),Z6562,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u126 (R Z3208 u125 125) 126) u128 128),Z6858,(R u65 Z32 65)⟩,⟨Z907,Z4198,Z7742,Z907⟩,⟨(R u29 Z1565 29),Z4926,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2324 109),(R Z5571 u42 42),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z184,Z3465,(R (R Z7069 u16 16) u80 80),Z184⟩,⟨(R u93 Z1077 93),(R Z4344 u42 42),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1826,Z5024,Z1826,Z1826⟩,⟨(R u113 Z2513 113),Z5742,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3682,(R (R (R Z7306 u16 16) u80 80) u128 128),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1292 93),Z4555,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1969,Z5279,Z1969,Z1969⟩,⟨(R u124 Z2674 124),Z6222,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z568,Z3976,(R (R Z7468 u16 16) u80 80),Z568⟩,⟨Z1416,Z4788,Z1416,Z1416⟩,⟨Z2197,Z5431,Z2197,Z2197⟩,⟨(R (R (R Z2969 u42 42) u60 60) u62 62),Z6715,(R (R (R Z2969 u42 42) u60 60) u62 62),(R (R (R Z2969 u42 42) u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3319,(R (R Z6902 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z960,(R Z4226 u42 42),Z7777,Z960⟩,⟨(R (R Z1627 u16 16) u24 24),Z4947,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2385 45),(R Z5610 u42 42),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z244,Z3530,(R Z7144 u128 128),Z244⟩,⟨(R u88 Z1125 88),Z4384,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1847,Z5202,Z1847,Z1847⟩,⟨(R u49 Z2531 49),Z5810,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3739,(R (R Z7402 u16 16) u80 80),(R u65 Z446 65)⟩,⟨Z1333,Z4604,Z1333,Z1333⟩,⟨(R u39 Z2003 39),Z5322,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R (R Z2760 u56 56) u62 62),(R (R Z6322 u16 16) u80 80),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z595,Z4003,Z7490,Z595⟩,⟨(R u124 Z1448 124),Z4812,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2236,(R Z5457 u42 42),Z2236,Z2236⟩,⟨(R u126 Z2990 126),(R Z6763 u128 128),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3357,(R (R Z6936 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z997,Z4262,(R Z7829 u128 128),Z997⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4970,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2449,(R Z5656 u42 42),Z2449,Z2449⟩⟩,⟨⟨Z296,Z3589,(R (R Z7194 u16 16) u80 80),Z296⟩,⟨(R Z1173 u24 24),(R Z4443 u42 42),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1863,Z5226,Z1863,Z1863⟩,⟨(R u49 Z2578 49),Z6006,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z507 u78 78),Z3800,(R (R Z7421 u16 16) u80 80),(R Z507 u78 78)⟩,⟨Z1362,Z4692,Z1362,Z1362⟩,⟨Z2071,Z5354,Z2071,Z2071⟩,⟨(R u39 Z2806 39),Z6378,(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4032,(R Z7551 u128 128),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1476 29),Z4837,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u124 Z2271 124),Z5494,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3034 124),(R (R Z6788 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R u124 Z3099 124) u128 128),Z6834,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4096 u42 42),Z7689,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z4875,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2300 45),Z5536,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z161,Z3433,Z6994,Z161⟩,⟨(R u88 Z1028 88),Z4319,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R Z1813 u103 103),Z5002,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2494 49),(R Z5710 u42 42),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z350 u103 103),Z3642,Z7272,(R Z350 u103 103)⟩,⟨(R u120 (R u88 Z1242 88) 120),Z4520,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1948,Z5258,Z1948,Z1948⟩,⟨(R (R Z2649 u56 56) u60 60),Z6134,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z550,Z3866,(R (R Z7456 u16 16) u80 80),Z550⟩,⟨Z1403,Z4771,Z1403,Z1403⟩,⟨Z2178,(R Z5402 u42 42),Z2178,Z2178⟩,⟨(R u120 (R u88 Z2885 88) 120),Z6579,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3234,(R Z6868 u128 128),(R u1 Z37 1)⟩,⟨Z926,Z4203,Z7748,Z926⟩,⟨(R u29 Z1569 29),Z4931,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2331 45),Z5588,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z188,Z3491,(R (R Z7074 u16 16) u80 80),Z188⟩,⟨Z1095,Z4351,Z1095,Z1095⟩,⟨Z1830,(R Z5041 u42 42),Z1830,Z1830⟩,⟨(R u113 Z2518 113),Z5756,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z386,Z3688,Z7353,Z386⟩,⟨Z1307,(R Z4564 u42 42),Z1307,Z1307⟩,⟨Z1974,(R Z5293 u42 42),Z1974,Z1974⟩,⟨(R u113 Z2713 113),Z6258,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z575,Z3986,(R (R Z7474 u16 16) u80 80),Z575⟩,⟨Z1424,Z4793,Z1424,Z1424⟩,⟨Z2209,Z5437,Z2209,Z2209⟩,⟨(R u124 Z2975 124),Z6724,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3326,Z6907,(R u65 Z69 65)⟩,⟨Z980,Z4230,(R Z7790 u128 128),Z980⟩,⟨(R (R Z1631 u16 16) u24 24),Z4954,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u45 Z2395 45),(R Z5618 u42 42),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u14 Z261 14),Z3536,(R (R Z7173 u16 16) u80 80),(R u14 Z261 14)⟩,⟨(R u88 Z1135 88),(R Z4396 u42 42),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1851,Z5209,Z1851,Z1851⟩,⟨(R u113 Z2551 113),Z5954,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u14 Z465 14),Z3759,(R (R Z7406 u16 16) u80 80),(R u14 Z465 14)⟩,⟨Z1347,(R Z4649 u42 42),Z1347,Z1347⟩,⟨(R u39 Z2034 39),Z5331,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u126 (R u120 Z2771 120) 126),(R (R Z6338 u16 16) u80 80),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨Z605,Z4008,(R Z7500 u128 128),Z605⟩,⟨Z1453,Z4817,Z1453,Z1453⟩,⟨Z2240,Z5464,Z2240,Z2240⟩,⟨Z3018,Z6772,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3375,(R (R Z6940 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1004,Z4272,Z1004,Z1004⟩,⟨Z1735,Z4978,Z1735,Z1735⟩,⟨(R Z2458 u16 16),Z5663,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨Z300,Z3595,(R (R Z7198 u16 16) u80 80),Z300⟩,⟨(R u88 Z1180 88),Z4450,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1867,Z5234,Z1867,Z1867⟩,⟨(R u49 Z2588 49),Z6034,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z511 u78 78),Z3816,(R (R Z7436 u16 16) u80 80),(R Z511 u78 78)⟩,⟨Z1370,Z4734,Z1370,Z1370⟩,⟨(R u120 Z2075 120),Z5363,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u120 Z2817 120),Z6415,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4054,(R Z7560 u128 128),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1485 93),(R Z4842 u42 42),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2275,Z5510,Z2275,Z2275⟩,⟨Z3041,(R (R (R Z6792 u16 16) u80 80) u128 128),Z3041,Z3041⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R u124 Z3103 124) u128 128),Z6842,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4119,Z7718,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z4889,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u109 Z2313 109),(R Z5544 u42 42),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z165,Z3454,Z7010,Z165⟩,⟨(R u88 Z1032 88),Z4327,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1818,Z5007,Z1818,Z1818⟩,⟨(R u49 Z2502 49),(R Z5718 u42 42),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z354,Z3651,(R (R Z7296 u16 16) u80 80),Z354⟩,⟨(R u120 (R u88 Z1246 88) 120),(R Z4528 u42 42),(R u120 (R u88 Z1246 88) 120),(R u120 (R u88 Z1246 88) 120)⟩,⟨Z1953,Z5263,Z1953,Z1953⟩,⟨(R (R Z2653 u56 56) u60 60),Z6162,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z559,Z3881,(R (R (R Z7460 u16 16) u80 80) u128 128),Z559⟩,⟨Z1408,(R Z4777 u42 42),Z1408,Z1408⟩,⟨Z2184,Z5418,Z2184,Z2184⟩,⟨(R u49 Z2902 49),Z6606,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3259 u125 125) u128 128),(R Z6877 u128 128),(R u1 Z41 1)⟩,⟨Z931,Z4208,Z7757,Z931⟩,⟨(R u93 Z1583 93),Z4938,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2357 109),Z5597,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z192,Z3498,(R (R Z7078 u16 16) u80 80),Z192⟩,⟨Z1114,Z4370,Z1114,Z1114⟩,⟨Z1834,Z5193,Z1834,Z1834⟩,⟨(R u49 Z2523 49),(R Z5773 u42 42),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u88 Z398 88),Z3721,Z7364,(R u88 Z398 88)⟩,⟨Z1321,Z4588,Z1321,Z1321⟩,⟨(R u39 Z1983 39),Z5306,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z2731 u125 125),Z6282,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z585,Z3991,(R (R Z7479 u16 16) u80 80),Z585⟩,⟨(R Z1437 u60 60),Z4800,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2214,Z5444,Z2214,Z2214⟩,⟨Z2982,Z6750,Z2982,Z2982⟩⟩⟩,⟨⟨⟨Z88,Z3335,Z6911,Z88⟩,⟨Z984,Z4236,Z7799,Z984⟩,⟨Z1659,(R Z4959 u42 42),Z1659,Z1659⟩,⟨(R u109 Z2409 109),(R Z5632 u42 42),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z270,Z3543,Z7179,Z270⟩,⟨Z1146,Z4422,Z1146,Z1146⟩,⟨Z1855,Z5213,Z1855,Z1855⟩,⟨(R u113 Z2555 113),(R (R Z5970 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z488,Z3764,(R (R Z7412 u16 16) u80 80),Z488⟩,⟨Z1353,(R Z4655 u42 42),Z1353,Z1353⟩,⟨Z2041,Z5341,Z2041,Z2041⟩,⟨(R u126 (R u120 Z2775 120) 126),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨(R Z612 u80 80),Z4015,Z7524,(R Z612 u80 80)⟩,⟨(R u124 Z1459 124),Z4825,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2249,Z5472,Z2249,Z2249⟩,⟨(R Z3024 u60 60),(R (R Z6779 u16 16) u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3393,(R (R Z6944 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u88 Z1016 88),Z4278,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1753,Z4982,Z1753,Z1753⟩,⟨Z2466,Z5671,Z2466,Z2466⟩⟩,⟨⟨Z314,Z3615,Z7238,Z314⟩,⟨Z1193,Z4471,Z1193,Z1193⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5238,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2602 113),Z6074,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z522,Z3842,(R (R Z7442 u16 16) u80 80),Z522⟩,⟨Z1382,Z4738,Z1382,Z1382⟩,⟨(R u45 Z2095 45),Z5368,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2828,Z6434,Z2828,Z2828⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4062,Z7590,(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1490 93),Z4849,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u124 Z2280 124),Z5515,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3045,Z6800,Z3045,Z3045⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u124 Z3086 124),Z6812,(R u1 Z11 1)⟩,⟨Z768,Z4080,Z7612,Z768⟩,⟨(R (R u93 Z1499 93) u125 125),Z4858,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u124 Z2285 124),Z5523,(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨Z141,Z3413,Z6957,Z141⟩,⟨(R u88 Z1021 88),Z4294,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1762,Z4991,Z1762,Z1762⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z5687 u42 42),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z331,Z3620,Z7250,Z331⟩,⟨(R u120 (R u88 Z1231 88) 120),(R Z4488 u42 42),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1936,Z5247,Z1936,Z1936⟩,⟨(R u113 Z2613 113),Z6102,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z539,Z3852,(R (R Z7447 u16 16) u80 80),Z539⟩,⟨Z1391,(R Z4744 u42 42),Z1391,Z1391⟩,⟨(R u109 Z2122 109),Z5377,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 (R u88 Z2870 88) 120),Z6535,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R Z6855 u128 128),(R u65 Z29 65)⟩,⟨Z901,Z4194,Z7739,Z901⟩,⟨(R u29 Z1556 29),Z4923,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2319 109),Z5558,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z178,Z3462,(R (R Z7038 u16 16) u80 80),Z178⟩,⟨(R u29 Z1044 29),Z4336,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1823,Z5016,Z1823,Z1823⟩,⟨(R u113 Z2509 113),(R Z5733 u42 42),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3677,(R (R Z7303 u16 16) u80 80),(R Z375 u16 16)⟩,⟨(R u93 Z1281 93),Z4551,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1962,Z5272,Z1962,Z1962⟩,⟨(R u124 (R u120 Z2671 120) 124),Z6194,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z564,Z3886,(R (R Z7465 u16 16) u80 80),Z564⟩,⟨Z1413,Z4785,Z1413,Z1413⟩,⟨Z2189,Z5425,Z2189,Z2189⟩,⟨(R Z2942 u125 125),Z6666,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z3286 u56 56) u60 60) u62 62),Z6888,(R u65 Z62 65)⟩,⟨Z941,Z4218,Z7774,Z941⟩,⟨(R u93 Z1594 93),Z4943,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2382,Z5603,Z2382,Z2382⟩⟩,⟨⟨(R u65 Z227 65),Z3512,Z7102,(R u65 Z227 65)⟩,⟨Z1120,Z4380,Z1120,Z1120⟩,⟨Z1840,Z5198,Z1840,Z1840⟩,⟨(R u49 Z2528 49),(R Z5801 u42 42),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3733,(R (R Z7398 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1328,Z4600,Z1328,Z1328⟩,⟨(R u39 Z1999 39),Z5318,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R (R Z2756 u56 56) u62 62),(R (R Z6310 u16 16) u80 80),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R Z591 u16 16),Z3999,(R (R Z7486 u16 16) u80 80),(R Z591 u16 16)⟩,⟨Z1445,(R Z4806 u42 42),Z1445,Z1445⟩,⟨Z2224,Z5453,Z2224,Z2224⟩,⟨(R u124 Z2987 124),Z6758,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3352,(R (R Z6932 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z991,Z4256,(R Z7816 u128 128),Z991⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4967,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2424 109),Z5646,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z289,Z3575,(R (R Z7191 u16 16) u80 80),Z289⟩,⟨(R Z1170 u24 24),Z4431,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1860,Z5222,Z1860,Z1860⟩,⟨Z2575,Z5994,Z2575,Z2575⟩⟩,⟨⟨Z501,Z3794,(R (R Z7417 u16 16) u80 80),Z501⟩,⟨Z1358,Z4689,Z1358,Z1358⟩,⟨(R u120 Z2068 120),Z5351,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2787,Z6366,Z2787,Z2787⟩⟩,⟨⟨(R Z617 u80 80),Z4027,(R Z7538 u128 128),(R Z617 u80 80)⟩,⟨(R u29 Z1472 29),(R Z4831 u42 42),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2268 u42 42) u60 60),(R Z5488 u42 42),(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨(R u124 Z3031 124),(R (R Z6785 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u124 Z3093 124),Z6830,(R u1 Z16 1)⟩,⟨(R Z774 u80 80),Z4088,Z7623,(R Z774 u80 80)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z4869 u42 42),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2297 45),Z5531,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z158,Z3427,Z6967,Z158⟩,⟨Z1025,Z4314,Z1025,Z1025⟩,⟨Z1789,Z4996,Z1789,Z1789⟩,⟨(R u49 Z2491 49),Z5697,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z347,Z3637,Z7259,Z347⟩,⟨(R u120 (R u88 Z1237 88) 120),Z4516,(R u120 (R u88 Z1237 88) 120),(R u120 (R u88 Z1237 88) 120)⟩,⟨Z1945,Z5252,Z1945,Z1945⟩,⟨(R u113 Z2617 113),Z6118,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z545,Z3856,(R (R Z7453 u16 16) u80 80),Z545⟩,⟨Z1396,Z4768,Z1396,Z1396⟩,⟨Z2173,Z5389,Z2173,Z2173⟩,⟨(R u120 Z2878 120),(R Z6567 u128 128),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u126 (R Z3209 u125 125) 126),(R Z6862 u128 128),(R u65 Z34 65)⟩,⟨Z920,Z4199,Z7743,Z920⟩,⟨(R u29 Z1566 29),Z4927,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2326 109),Z5576,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z185,Z3467,(R (R Z7071 u16 16) u80 80),Z185⟩,⟨(R u93 Z1082 93),Z4345,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1827,Z5028,Z1827,Z1827⟩,⟨(R u113 Z2514 113),Z5746,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z380,Z3683,Z7313,Z380⟩,⟨(R u93 Z1293 93),Z4556,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1971,Z5280,Z1971,Z1971⟩,⟨Z2681,Z6226,Z2681,Z2681⟩⟩,⟨⟨Z569,Z3982,(R (R Z7470 u16 16) u80 80),Z569⟩,⟨Z1418,Z4789,Z1418,Z1418⟩,⟨Z2198,Z5432,Z2198,Z2198⟩,⟨(R (R Z2970 u42 42) u60 60),(R (R Z6716 u16 16) u80 80),(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3320,Z6903,(R u65 Z66 65)⟩,⟨Z967,(R Z4227 u42 42),(R Z7781 u128 128),Z967⟩,⟨(R Z1628 u24 24),Z4951,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u45 Z2386 45),Z5611,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z247,Z3531,Z7145,Z247⟩,⟨(R u88 Z1132 88),Z4386,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1848,Z5203,Z1848,Z1848⟩,⟨(R u49 Z2532 49),(R Z5838 u42 42),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3741,(R (R Z7403 u16 16) u80 80),(R u65 Z447 65)⟩,⟨Z1335,Z4618,Z1335,Z1335⟩,⟨Z2030,Z5326,Z2030,Z2030⟩,⟨(R u126 (R u120 Z2762 120) 126),(R (R Z6326 u16 16) u80 80),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨Z599,Z4004,Z7494,Z599⟩,⟨(R u124 Z1449 124),Z4813,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2237,Z5458,Z2237,Z2237⟩,⟨(R u126 Z2991 126),(R (R Z6764 u16 16) u80 80),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3359,(R (R Z6937 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z998,Z4266,(R Z7831 u128 128),Z998⟩,⟨Z1712,(R Z4972 u42 42),Z1712,Z1712⟩,⟨Z2452,Z5657,Z2452,Z2452⟩⟩,⟨⟨(R Z297 u78 78),Z3591,(R (R Z7195 u16 16) u80 80),(R Z297 u78 78)⟩,⟨(R u88 Z1175 88),(R Z4444 u42 42),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1864,(R Z5228 u42 42),Z1864,Z1864⟩,⟨(R u49 Z2579 49),Z6014,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z508 u78 78),Z3811,(R (R (R Z7422 u16 16) u80 80) u128 128),(R Z508 u78 78)⟩,⟨Z1365,Z4706,Z1365,Z1365⟩,⟨(R u120 Z2072 120),Z5357,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u39 Z2807 39),Z6386,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4046,Z7552,(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1477 29),Z4838,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2272,Z5498,Z2272,Z2272⟩,⟨(R u124 Z3035 124),(R (R Z6789 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u124 Z3100 124) u128 128),Z6839,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4099,Z7697,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1527 93),(R Z4883 u42 42),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2304 45),Z5537,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z162,Z3434,Z7002,Z162⟩,⟨Z1029,Z4320,Z1029,Z1029⟩,⟨(R Z1814 u103 103),Z5003,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2496 49),Z5711,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z351 u103 103),Z3644,(R Z7277 u128 128),(R Z351 u103 103)⟩,⟨(R u120 (R u88 Z1243 88) 120),(R Z4525 u42 42),(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨Z1949,Z5259,Z1949,Z1949⟩,⟨(R (R Z2650 u56 56) u60 60),Z6142,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z551,Z3868,(R (R Z7457 u16 16) u80 80),Z551⟩,⟨Z1405,Z4773,Z1405,Z1405⟩,⟨Z2180,Z5403,Z2180,Z2180⟩,⟨(R (R u120 Z2887 120) u128 128),Z6586,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3235,Z6869,(R u1 Z38 1)⟩,⟨Z927,Z4204,Z7749,Z927⟩,⟨(R u93 Z1580 93),Z4932,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5589,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨Z189,Z3493,(R (R Z7075 u16 16) u80 80),Z189⟩,⟨Z1101,Z4352,Z1101,Z1101⟩,⟨Z1831,Z5042,Z1831,Z1831⟩,⟨(R u113 Z2519 113),Z5760,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u88 Z389 88),Z3691,Z7354,(R u88 Z389 88)⟩,⟨Z1309,Z4567,Z1309,Z1309⟩,⟨Z1975,(R Z5297 u42 42),Z1975,Z1975⟩,⟨(R u113 Z2714 113),Z6266,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z579,Z3987,(R (R Z7475 u16 16) u80 80),Z579⟩,⟨Z1425,Z4794,Z1425,Z1425⟩,⟨Z2210,Z5438,Z2210,Z2210⟩,⟨(R u124 Z2976 124),(R (R Z6733 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3327,Z6908,(R u65 Z70 65)⟩,⟨Z981,Z4231,(R Z7795 u128 128),Z981⟩,⟨(R (R Z1632 u16 16) u24 24),Z4955,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z5619,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨(R u14 Z262 14),Z3538,Z7174,(R u14 Z262 14)⟩,⟨(R u88 Z1137 88),Z4402,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1852,Z5210,Z1852,Z1852⟩,⟨(R u113 Z2552 113),Z5958,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u14 Z471 14),Z3761,(R (R Z7407 u16 16) u80 80),(R u14 Z471 14)⟩,⟨Z1348,(R Z4650 u42 42),Z1348,Z1348⟩,⟨(R u39 Z2035 39),(R Z5333 u42 42),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 Z2772 120),(R (R Z6339 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z606,Z4011,Z7516,Z606⟩,⟨(R u124 Z1454 124),(R Z4819 u42 42),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2241,(R Z5466 u42 42),Z2241,Z2241⟩,⟨(R Z3021 u60 60),Z6773,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3376,(R (R Z6941 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1005,Z4274,Z1005,Z1005⟩,⟨(R Z1736 u42 42),Z4979,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2459 u16 16),(R Z5665 u42 42),(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨Z308,Z3596,(R (R Z7200 u16 16) u80 80),Z308⟩,⟨(R u88 Z1181 88),Z4452,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1868,Z5235,Z1868,Z1868⟩,⟨(R u49 Z2589 49),(R (R Z6042 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z512,Z3818,(R (R Z7437 u16 16) u80 80),Z512⟩,⟨Z1374,Z4735,Z1374,Z1374⟩,⟨(R u120 Z2076 120),Z5364,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 Z2818 120),Z6418,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z724,Z4055,Z7582,Z724⟩,⟨(R u93 Z1486 93),Z4843,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 Z2276 124),Z5511,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3042,Z6793,Z3042,Z3042⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u124 Z3104 124) u128 128),(R Z6847 u128 128),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4120,Z7733,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z4893,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u109 Z2314 109),Z5546,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z166,Z3455,Z7011,Z166⟩,⟨(R u88 Z1033 88),Z4328,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1819,Z5011,Z1819,Z1819⟩,⟨(R u49 Z2505 49),Z5719,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z357,Z3652,(R (R Z7298 u16 16) u80 80),Z357⟩,⟨(R u120 (R u88 Z1247 88) 120),Z4531,(R u120 (R u88 Z1247 88) 120),(R u120 (R u88 Z1247 88) 120)⟩,⟨Z1954,Z5267,Z1954,Z1954⟩,⟨(R (R Z2654 u56 56) u60 60),Z6170,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z560,Z3882,(R (R Z7461 u16 16) u80 80),Z560⟩,⟨Z1409,Z4778,Z1409,Z1409⟩,⟨Z2185,Z5419,Z2185,Z2185⟩,⟨(R u113 Z2921 113),Z6630,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3260 u125 125) u128 128),(R Z6880 u128 128),(R u1 Z42 1)⟩,⟨Z932,Z4211,Z7769,Z932⟩,⟨(R u93 Z1590 93),Z4939,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z5598,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z193,Z3500,(R (R Z7080 u16 16) u80 80),Z193⟩,⟨(R Z1116 u24 24),Z4374,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1835,Z5194,Z1835,Z1835⟩,⟨(R u49 Z2524 49),Z5778,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z401 u80 80),Z3726,(R Z7369 u128 128),(R Z401 u80 80)⟩,⟨Z1322,(R Z4594 u42 42),Z1322,Z1322⟩,⟨(R u39 Z1984 39),Z5313,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2734,Z6286,Z2734,Z2734⟩⟩,⟨⟨(R Z586 u16 16),Z3992,(R (R Z7481 u16 16) u80 80),(R Z586 u16 16)⟩,⟨Z1440,Z4801,Z1440,Z1440⟩,⟨Z2215,Z5445,Z2215,Z2215⟩,⟨(R u126 (R u124 Z2983 124) 126),Z6753,(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3337,Z6913,(R u1 Z89 1)⟩,⟨Z985,Z4250,(R Z7802 u128 128),Z985⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4960,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2411 109),(R Z5633 u42 42),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z276,Z3564,Z7180,Z276⟩,⟨Z1148,Z4426,Z1148,Z1148⟩,⟨Z1856,(R Z5215 u42 42),Z1856,Z1856⟩,⟨(R u113 Z2556 113),Z5974,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z489,Z3765,(R (R Z7413 u16 16) u80 80),Z489⟩,⟨Z1354,(R Z4656 u42 42),Z1354,Z1354⟩,⟨Z2043,Z5342,Z2043,Z2043⟩,⟨(R u120 Z2776 120),(R (R (R Z6347 u16 16) u80 80) u128 128),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z613 u80 80),Z4016,Z7525,(R Z613 u80 80)⟩,⟨Z1460,Z4826,Z1460,Z1460⟩,⟨Z2251,(R Z5474 u42 42),Z2251,Z2251⟩,⟨(R u124 Z3026 124),(R (R Z6780 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3395,(R (R (R Z6945 u16 16) u80 80) u128 128),(R u65 Z128 65)⟩,⟨Z1017,Z4280,Z1017,Z1017⟩,⟨Z1755,(R Z4984 u42 42),Z1755,Z1755⟩,⟨Z2472,(R Z5673 u42 42),Z2472,Z2472⟩⟩,⟨⟨Z317,Z3616,Z7240,Z317⟩,⟨Z1200,Z4472,Z1200,Z1200⟩,⟨(R u109 Z1905 109),(R Z5240 u42 42),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2603 113),Z6078,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z524,Z3843,(R (R (R Z7443 u16 16) u80 80) u128 128),Z524⟩,⟨Z1383,Z4739,Z1383,Z1383⟩,⟨(R u109 Z2110 109),Z5372,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2831,Z6502,Z2831,Z2831⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4064,Z7600,(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1491 93),Z4850,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2281,Z5516,Z2281,Z2281⟩,⟨Z3051,Z6801,Z3051,Z3051⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39442 ok39442)
