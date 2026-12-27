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
private def s40056 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 115457101795695841518534718) (lf 130851816718356) (lf 57349)) (node (lf 855771350710796430) (lf 783715955963707422) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564851) (lf 7379472332187444281368) (lf 1564851) (lf 1564851)) (node (lf 1008925627905540248) (lf 828747552714588168) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 7305658333200028598407) (lf 3375405) (lf 129753513033766) (lf 7305658333200028598407)) (node (lf 11342766217) (lf 1144008874291871788) (lf 11342766217) (lf 11342766217)) (node (lf 1026932878649893058) (lf 7895990176750040891422) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1990885) (lf 891803996086911014) (lf 1990885) (lf 1990885))) (node (node (lf 87420906365067) (lf 3424599) (lf 7969885242734605287460) (lf 87420906365067)) (node (lf 1433769) (lf 918844280247222339) (lf 1433769) (lf 1433769)) (node (lf 630859) (lf 7896125290236420390952) (lf 630859) (lf 630859)) (node (lf 15638012073) (lf 6125057697579801018376) (lf 15638012073) (lf 15638012073))) (node (node (lf 84023517546404981246148614) (lf 783705504496336912) (lf 8781713142954398154832) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855654) (lf 7527046280379342618640) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 679955) (lf 9371864819434403758126) (lf 679955) (lf 679955)) (node (lf 1675403390463279156) (lf 134149814779916) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 1204363) (lf 3482023) (lf 7969876226739257507860) (lf 1204363)) (node (lf 55528894308389) (lf 963859941058854942) (lf 55528894308389) (lf 55528894308389)) (node (lf 12685058221) (lf 7896017195049270280216) (lf 12685058221) (lf 12685058221)) (node (lf 999920077649821850) (lf 828747553117241358) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 79791760605869320014209028) (lf 3424567) (lf 127556503011396) (lf 79791760605869320014209028)) (node (lf 3154468875) (lf 1008901984982138926) (lf 3154468875) (lf 3154468875)) (node (lf 44535120453701) (lf 7379562407478526738462) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693637) (lf 972886379418288198) (lf 7315693637) (lf 7315693637))) (node (node (lf 44531361882121) (lf 3539297) (lf 8707800042780114944038) (lf 44531361882121)) (node (lf 7717953587) (lf 1144026468625399884) (lf 7717953587) (lf 7717953587)) (node (lf 12249124496039062568972) (lf 7896017206044386557996) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1639370194458083372) (lf 7305793433487435923464) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 7896026205551489900678) (lf 918813493921603600) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651925142) (lf 7896017190651223769104) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1531287650886631444) (lf 7896107282434980642868) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 17114783987) (lf 7969876222341210996748) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4630814725) (lf 3522835) (lf 130851950936086) (lf 4630814725)) (node (lf 30239724216359) (lf 878307491728326696) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575583) (lf 8265042148516679974936) (lf 12953575583) (lf 12953575583)) (node (lf 17114603743) (lf 1098963531162615828) (lf 17114603743) (lf 17114603743))) (node (node (lf 1006739467) (lf 3506497) (lf 130855843250256) (lf 1006739467)) (node (lf 11068532865973856059404) (lf 963869287243235380) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57730333810761) (lf 7084324435803647606824) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449944167) (lf 7969624018563054534664) (lf 7449944167) (lf 7449944167))) (node (node (lf 3422740499) (lf 3211639) (lf 1044936277210497080) (lf 3422740499)) (node (lf 93089501971846011145191444) (lf 7084234350616960499728) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7449747527) (lf 8265042159511796252716) (lf 7449747527) (lf 7449747527)) (node (lf 69826438291503) (lf 8707908112678497615880) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10330573028832560971784) (lf 774708756306296856) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115288719541) (lf 9371846788543219826704) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610110881991) (lf 8265042165009354391606) (lf 122610110881991) (lf 122610110881991)) (node (lf 9372058511608756486326) (lf 114358739402766) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 4764803079) (lf 3408159) (lf 107763145932836) (lf 4764803079)) (node (lf 31338833174565) (lf 819749701120606252) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115624304824) (lf 8264898036627138740254) (lf 106115624304824) (lf 106115624304824)) (node (lf 1013431976714764496) (lf 16510050422) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 774698310208405636) (lf 3391821) (lf 15972958318) (lf 774698310208405636)) (node (lf 11142112669538808283150) (lf 1008913531129298998) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128107132035269) (lf 9371756729744811786280) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781959) (lf 7231799291609604079624) (lf 16577781959) (lf 16577781959))) (node (node (lf 810731505810817156) (lf 3178881) (lf 1044942874280263748) (lf 810731505810817156)) (node (lf 9002857885867424759972) (lf 9371657637358869921808) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436416017) (lf 7379517380278345973806) (lf 5436416017) (lf 5436416017)) (node (lf 1958121) (lf 7674512144379207122956) (lf 1958121) (lf 1958121))) (node (node (lf 1302683) (lf 918823944382414872) (lf 1302683) (lf 1302683)) (node (lf 7084382990303170461848) (lf 8264852997332330070040) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 53332287348761) (lf 9371909865326282195008) (lf 53332287348761) (lf 53332287348761)) (node (lf 134155989614776) (lf 82473304375316) (lf 134155989614776) (lf 134155989614776))))) (node (node (node (node (lf 286739) (lf 140203706269886) (lf 6789140490831622602772) (lf 286739)) (node (lf 8191210140077751713934) (lf 810734798842003486) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1466523) (lf 9371720692151699734552) (lf 1466523) (lf 1466523)) (node (lf 680011) (lf 1071941932593037320) (lf 680011) (lf 680011))) (node (node (lf 40133315338247) (lf 3522861) (lf 11141120038) (lf 40133315338247)) (node (lf 128104447402121) (lf 810743594935025710) (lf 128104447402121) (lf 128104447402121)) (node (lf 1026932878448541828) (lf 7084360459103108497438) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892547) (lf 1044926383417786406) (lf 1892547) (lf 1892547))) (node (node (lf 96217938911371) (lf 3359067) (lf 972867688056160292) (lf 96217938911371)) (node (lf 1417385) (lf 963880284506996808) (lf 1417385) (lf 1417385)) (node (lf 1053954476615417994) (lf 9371909852132142661672) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040960235) (lf 8707601867903835865096) (lf 16040960235) (lf 16040960235))) (node (node (lf 100615985504407) (lf 878300893047848976) (lf 8781713147352444665944) (lf 100615985504407)) (node (lf 101717107957911) (lf 6641611572038928285712) (lf 101717107957911) (lf 101717107957911)) (node (lf 1089988771729391762) (lf 7084369478396991160372) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2007269) (lf 7231862344203410636812) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1597587) (lf 3178761) (lf 8560181044298291658772) (lf 1597587)) (node (lf 88255274414891845003001860) (lf 1008893184392585246) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592311) (lf 7379517368183718068248) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 1107970730014720014) (lf 1826911) (lf 1826911))) (node (node (lf 110511187370117) (lf 3211577) (lf 13154385988) (lf 110511187370117)) (node (lf 15772000427) (lf 1144009971319988270) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852103) (lf 9371810767442782191646) (lf 48933703852103) (lf 48933703852103)) (node (lf 6778560549) (lf 1107994370387132486) (lf 6778560549) (lf 6778560549))) (node (node (lf 1225023080250851336) (lf 3178857) (lf 1044926381605847078) (lf 1225023080250851336)) (node (lf 12282388627) (lf 1144031964036055126) (lf 12282388627) (lf 12282388627)) (node (lf 114912724033677) (lf 7379517379178834346028) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941733) (lf 882780302345797640) (lf 1941733) (lf 1941733))) (node (node (lf 31337759301653) (lf 963849490866397200) (lf 31337759301653) (lf 31337759301653)) (node (lf 1515577) (lf 7379517363785671557136) (lf 1515577) (lf 1515577)) (node (lf 48934106587207) (lf 8265060178308352278580) (lf 48934106587207) (lf 48934106587207)) (node (lf 17114783959) (lf 8781587004781436207116) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 13221568645) (lf 3293463) (lf 7969732112650693017622) (lf 13221568645)) (node (lf 100617059377319) (lf 918841537642201128) (lf 100617059377319) (lf 100617059377319)) (node (lf 17114325175) (lf 9371864807339775852568) (lf 17114325175) (lf 17114325175)) (node (lf 17114587295) (lf 11007123492) (lf 17114587295) (lf 17114587295))) (node (node (lf 1155085) (lf 3195205) (lf 130856380121176) (lf 1155085)) (node (lf 15906218155) (lf 1008905279020490804) (lf 15906218155) (lf 15906218155)) (node (lf 99135164195684672269221896) (lf 8264916056523206393896) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7986864231) (lf 6051198663690790535176) (lf 7986864231) (lf 7986864231))) (node (node (lf 14161207443) (lf 3342711) (lf 9076689904751377694788) (lf 14161207443)) (node (lf 93091568025198314593222676) (lf 8264825971336519286800) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7449698319) (lf 9371864818334892130348) (lf 7449698319) (lf 7449698319)) (node (lf 17114718443) (lf 1098953084459974664) (lf 17114718443) (lf 17114718443))) (node (node (lf 101715094462601) (lf 783709902542848024) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719513) (lf 8265105194513416765456) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804116066455) (lf 9371864823832450269238) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577798361) (lf 130851414065166) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 4764917767) (lf 3522847) (lf 127554355527716) (lf 4764917767)) (node (lf 57728185999399) (lf 900814494413422636) (lf 57728185999399) (lf 57728185999399)) (node (lf 614467) (lf 6715389548831227346974) (lf 614467) (lf 614467)) (node (lf 123709823844560) (lf 747687708499165220) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 918828891447050372) (lf 3359055) (lf 6789149506826970382372) (lf 918828891447050372)) (node (lf 11142328850567594819598) (lf 900827140743299136) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128106595131529) (lf 7896026211044618059816) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 91268592222216) (lf 1908841) (lf 1908841))) (node (node (lf 98966046916740) (lf 684626312694005776) (lf 9076734941847163109446) (lf 98966046916740)) (node (lf 9002857885867424645268) (lf 6715371526736136437776) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53331750395921) (lf 9371765740242601426990) (lf 53331750395921) (lf 53331750395921)) (node (lf 1941713) (lf 9076464693983683182604) (lf 1941713) (lf 1941713))) (node (node (lf 19059081228) (lf 963853888912908312) (lf 19059081228) (lf 19059081228)) (node (lf 1007677) (lf 6641584554839210524696) (lf 1007677) (lf 1007677)) (node (lf 5973286937) (lf 9371864833728054919240) (lf 5973286937) (lf 5973286937)) (node (lf 16443613373) (lf 7305586274501646270484) (lf 16443613373) (lf 16443613373))))) (node (node (node (node (lf 1138821) (lf 3162371) (lf 7231952420594004721684) (lf 1138821)) (node (lf 417827) (lf 878301993499017246) (lf 417827) (lf 417827)) (node (lf 4362575925) (lf 7527055291976643887128) (lf 4362575925) (lf 4362575925)) (node (lf 1810643) (lf 828739305504964620) (lf 1810643) (lf 1810643))) (node (node (lf 40133852274697) (lf 3457327) (lf 118759604551736) (lf 40133852274697)) (node (lf 101716168319113) (lf 864786790463569966) (lf 101716168319113) (lf 101716168319113)) (node (lf 127008023060679) (lf 8264952079822667284510) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990851) (lf 1071957876786708536) (lf 1990851) (lf 1990851))) (node (node (lf 783705509597364358) (lf 3490139) (lf 1062939680603734052) (lf 783705509597364358)) (node (lf 12953395345) (lf 963882476215304227) (lf 12953395345) (lf 12953395345)) (node (lf 42336231399437) (lf 7084333445201925619756) (lf 42336231399437) (lf 42336231399437)) (node (lf 1071986469458493610) (lf 8560036922513145774088) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 100615985488019) (lf 864780748316999696) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669479) (lf 7527055287578597376016) (lf 135802102669479) (lf 135802102669479)) (node (lf 7852417093) (lf 8264961099116549947444) (lf 7852417093) (lf 7852417093)) (node (lf 2023543) (lf 7305658327697637818380) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1409359877) (lf 3326217) (lf 9076843000750429503508) (lf 1409359877)) (node (lf 125906229502117) (lf 1144021518340046878) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228309039) (lf 9371765728147973521432) (lf 4228309039) (lf 4228309039)) (node (lf 6510338079) (lf 738671711003901972) (lf 6510338079) (lf 6510338079))) (node (node (lf 110512261243017) (lf 3473723) (lf 129755660517446) (lf 110512261243017)) (node (lf 1417261) (lf 864790088998453300) (lf 1417261) (lf 1417261)) (node (lf 48933166964745) (lf 9371846796239801221150) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241445) (lf 1098997066737025112) (lf 15638241445) (lf 15638241445))) (node (node (lf 9731956873) (lf 3342697) (lf 7674728341350577111096) (lf 9731956873)) (node (lf 31339638579237) (lf 1144037459110920259) (lf 31339638579237) (lf 31339638579237)) (node (lf 8117504253868195217548) (lf 9371765739143089799212) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941677) (lf 891787501600555016) (lf 1941677) (lf 1941677))) (node (node (lf 48932092846103) (lf 1008913528579162128) (lf 48932092846103) (lf 48932092846103)) (node (lf 35737953558569) (lf 9371765723749927010320) (lf 35737953558569) (lf 35737953558569)) (node (lf 65426781003799) (lf 9371954894725486215220) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577650871) (lf 1062926486464200716) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 11074183301) (lf 3424537) (lf 7674728322658879438870) (lf 11074183301)) (node (lf 127005338427527) (lf 1008913530189774888) (lf 127005338427527) (lf 127005338427527)) (node (lf 1581121) (lf 6346436652957855711262) (lf 1581121) (lf 1581121)) (node (lf 70925010280529) (lf 13288824902) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 5167521805) (lf 3211591) (lf 130857453863016) (lf 5167521805)) (node (lf 12684992653) (lf 1144021519816441908) (lf 12684992653) (lf 12684992653)) (node (lf 110514274869385) (lf 7379481348182792060968) (lf 110514274869385) (lf 110514274869385)) (node (lf 6912794663) (lf 7674512142180183867400) (lf 6912794663) (lf 6912794663))) (node (node (lf 172051) (lf 3416479) (lf 8707800059272789360708) (lf 172051)) (node (lf 103916265447589) (lf 6420178585559972954128) (lf 103916265447589) (lf 103916265447589)) (node (lf 12322920488879407054862) (lf 6715425586424339398702) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 17114718383) (lf 6124958620587021942796) (lf 17114718383) (lf 17114718383))) (node (node (lf 119307280490633) (lf 819738699561877528) (lf 119307280490633) (lf 119307280490633)) (node (lf 12416639129) (lf 6346391613663047041048) (lf 12416639129) (lf 12416639129)) (node (lf 9076770979996205891734) (lf 7527172407557188288576) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443580601) (lf 8707601871202370748430) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 11208302727) (lf 3309861) (lf 135250937036836) (lf 11208302727)) (node (lf 57727112224777) (lf 918828887084392492) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663171) (lf 7895981169550786134046) (lf 1663171) (lf 1663171)) (node (lf 827427) (lf 891802896575283236) (lf 827427) (lf 827427))) (node (node (lf 1140973575) (lf 3539279) (lf 747687706687225892) (lf 1140973575)) (node (lf 11745419407) (lf 963875879145463872) (lf 11745419407) (lf 11745419407)) (node (lf 128107668906121) (lf 7527136365566029725736) (lf 128107668906121) (lf 128107668906121)) (node (lf 13282128667113555558440) (lf 114358336749576) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 30238650343447) (lf 878288798419763216) (lf 972886379753832518) (lf 30238650343447)) (node (lf 31339772698647) (lf 7895963147455695224848) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709085556881) (lf 8265006131814288850990) (lf 123709085556881) (lf 123709085556881)) (node (lf 111830139851395719213236274) (lf 101164465455116) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1302559) (lf 1008913529116033048) (lf 1302559) (lf 1302559)) (node (lf 417835) (lf 7527028270378879615000) (lf 417835) (lf 417835)) (node (lf 15101272279) (lf 8265105227498765598796) (lf 15101272279) (lf 15101272279)) (node (lf 16376365244) (lf 91269397528596) (lf 16376365244) (lf 16376365244))))) (node (node (node (node (lf 1138823) (lf 3260675) (lf 8560117993903508357140) (lf 1138823)) (node (lf 1466531) (lf 900827138461597726) (lf 1466531) (lf 1466531)) (node (lf 499765) (lf 6715425574329711493144) (lf 499765) (lf 499765)) (node (lf 1827019) (lf 698140415144149006) (lf 1827019) (lf 1827019))) (node (node (lf 79791760533807327459983364) (lf 3391797) (lf 12349079608) (lf 79791760533807327459983364)) (node (lf 15637881001) (lf 900827139535339566) (lf 15637881001) (lf 15637881001)) (node (lf 1035937878814244998) (lf 7527091324072197799966) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315726437) (lf 1044942876092203076) (lf 7315726437) (lf 7315726437))) (node (node (lf 1187857) (lf 3408225) (lf 828753599491670054) (lf 1187857)) (node (lf 864786797510852752) (lf 1008918473160097859) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 59928551661581) (lf 9371729710346070769708) (lf 59928551661581) (lf 59928551661581)) (node (lf 1639370194860933196) (lf 7305739390291907379208) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 6715326495144419672198) (lf 900809545336029200) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802505322647) (lf 6715425569931664982032) (lf 135802505322647) (lf 135802505322647)) (node (lf 7852466197) (lf 7896071253637961613364) (lf 7852466197) (lf 7852466197)) (node (lf 13798732086116386390070) (lf 7231952416195958210572) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 2483134469) (lf 3408145) (lf 107762206408726) (lf 2483134469)) (node (lf 8412490009117514285188) (lf 878297596123529256) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523341871) (lf 8265006119719660945432) (lf 8523341871) (lf 8523341871)) (node (lf 1040479) (lf 891794098334777364) (lf 1040479) (lf 1040479))) (node (node (lf 7379454317793297612932) (lf 3375425) (lf 13288603718) (lf 7379454317793297612932)) (node (lf 59926403915789) (lf 900827139937992756) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120437257) (lf 8265105202209998159902) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 5534653800828964536328) (lf 16443547845) (lf 16443547845))) (node (node (lf 14026940557) (lf 3285391) (lf 936849886153408568) (lf 14026940557)) (node (lf 64325255864357) (lf 6346364587667236257808) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854109071898083468) (lf 8265006130714777223212) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906480301) (lf 936823497874341896) (lf 15906480301) (lf 15906480301))) (node (node (lf 48932092846089) (lf 734173610880778264) (lf 48932092846089) (lf 48932092846089)) (node (lf 35737953542169) (lf 8265006115321614434320) (lf 35737953542169) (lf 35737953542169)) (node (lf 103367511432038939215151126) (lf 8265006136212335362102) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310323415) (lf 91268994875406) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1105927) (lf 3473693) (lf 8560226081394077073430) (lf 1105927)) (node (lf 8486285992611741450374) (lf 783720904101576748) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1441222253865320508) (lf 7084306415907579953182) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 1585337444088922192) (lf 15570526312) (lf 1585337444088922192) (lf 1585337444088922192))) (node (node (lf 81000834017446539126980612) (lf 3375433) (lf 130857722298476) (lf 81000834017446539126980612)) (node (lf 8707709974640019669132) (lf 900819985864613942) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107668906183) (lf 7084360464600666636328) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257831) (lf 9002677715489687502856) (lf 15638257831) (lf 15638257831))) (node (node (lf 3556941829) (lf 3441023) (lf 8707836088069808390212) (lf 3556941829)) (node (lf 103915996881045) (lf 7379409277394614468624) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436448841) (lf 7896017207143898185774) (lf 5436448841) (lf 5436448841)) (node (lf 16040960233) (lf 6051198665889813790732) (lf 16040960233) (lf 16040960233))) (node (node (lf 972878684850667668) (lf 878307490654584856) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12416622761) (lf 7084261376612771282968) (lf 12416622761) (lf 12416622761)) (node (lf 6510288983) (lf 7896125303430559924288) (lf 6510288983) (lf 6510288983)) (node (lf 135256306679992) (lf 7969876223440722624526) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 13355835527) (lf 3260711) (lf 108862791794726) (lf 13355835527)) (node (lf 101716168335525) (lf 963877534184423468) (lf 101716168335525) (lf 101716168335525)) (node (lf 6778626117) (lf 6715398556030482104350) (lf 6778626117) (lf 6778626117)) (node (lf 942147) (lf 1071946881670430756) (lf 942147) (lf 942147))) (node (node (lf 25840603750411) (lf 3473749) (lf 9076626836764408348708) (lf 25840603750411)) (node (lf 8781505959233624260750) (lf 1144019869408149568) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8560262138234951729288) (lf 7527172394363048755240) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1908965) (lf 130851011411976) (lf 1908965) (lf 1908965))) (node (node (lf 30238650327059) (lf 774708755769425936) (lf 8781623070961850581072) (lf 30238650327059)) (node (lf 65424633258023) (lf 6641602564839673528336) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101206673) (lf 8265042160611307880494) (lf 15101206673) (lf 15101206673)) (node (lf 1108019665060905138) (lf 118756651761676) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 1288081174635470862) (lf 878294296917508126) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1564861) (lf 6420241640352802766872) (lf 1564861) (lf 1564861)) (node (lf 14564384921) (lf 698136016694919176) (lf 14564384921) (lf 14564384921)) (node (lf 70927023792239) (lf 114359142055956) (lf 70927023792239) (lf 70927023792239)))))) (node (node (node (node (node (lf 548869) (lf 140204243271902) (lf 134150351650836) (lf 548869)) (node (lf 999886538786652302) (lf 783713201077731358) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564843) (lf 7527046284777389129752) (lf 1564843) (lf 1564843)) (node (lf 778323) (lf 891797947497889800) (lf 778323) (lf 778323))) (node (node (lf 1122313) (lf 3391789) (lf 130853024677926) (lf 1122313)) (node (lf 15637749927) (lf 1144008871808360492) (lf 15637749927) (lf 15637749927)) (node (lf 918844288368394372) (lf 8264925058224903012382) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876163) (lf 891803993939427366) (lf 1876163) (lf 1876163))) (node (node (lf 96216999387275) (lf 3473751) (lf 9076689887159191650340) (lf 96216999387275)) (node (lf 12953444497) (lf 918844288233209928) (lf 12953444497) (lf 12953444497)) (node (lf 614411) (lf 8265060171711282511912) (lf 614411) (lf 614411)) (node (lf 15638012073) (lf 6789140484234552836104) (lf 15638012073) (lf 15638012073))) (node (node (lf 87421443301523) (lf 878297594512916496) (lf 1098992666878574672) (lf 87421443301523)) (node (lf 93696104730989123407855638) (lf 7895981161854204739600) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16309215443) (lf 8265105211006091182126) (lf 16309215443) (lf 16309215443)) (node (lf 2007283) (lf 135249326424076) (lf 2007283) (lf 2007283)))) (node (node (node (lf 1335435) (lf 3514795) (lf 8560172037099036901396) (lf 1335435)) (node (lf 29140078338053) (lf 963857187447791646) (lf 29140078338053) (lf 29140078338053)) (node (lf 1548469) (lf 8264952076524132401176) (lf 1548469) (lf 1548469)) (node (lf 15101305037) (lf 891797947900542990) (lf 15101305037) (lf 15101305037))) (node (node (lf 110512261111943) (lf 3473719) (lf 130855037943876) (lf 110512261111943)) (node (lf 7181033515) (lf 1008901980485607470) (lf 7181033515) (lf 7181033515)) (node (lf 48933166964805) (lf 7527136360068471586846) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693605) (lf 1044943975603830854) (lf 7315693605) (lf 7315693605))) (node (node (lf 1224988445433233416) (lf 3162467) (lf 8560262118987189125158) (lf 1224988445433233416)) (node (lf 12282405043) (lf 1008923970718318627) (lf 12282405043) (lf 12282405043)) (node (lf 12249124497688531337228) (lf 8264952087519248678956) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1941739) (lf 7674728314962298044424) (lf 1941739) (lf 1941739))) (node (node (lf 7896026205551422750854) (lf 918841536031588368) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076626847213796245654) (lf 8264952072126085890064) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1531287650483863572) (lf 8265042163909842763828) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 16577880279) (lf 7969930265536739541004) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 9463472261) (lf 3162391) (lf 134150485868566) (lf 9463472261)) (node (lf 88858040197222780681601030) (lf 900812295390167080) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 17114341567) (lf 9371846792941266337816) (lf 17114341567) (lf 17114341567)) (node (lf 15101321375) (lf 10403102742) (lf 15101321375) (lf 15101321375))) (node (node (lf 9597722763) (lf 3522881) (lf 135253889826896) (lf 9597722763)) (node (lf 90673421238057828838834188) (lf 963869282075697204) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48933703852041) (lf 7379472340983537303592) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986815079) (lf 78074452492296) (lf 7986815079) (lf 7986815079))) (node (node (lf 10109185075051545919507) (lf 3228023) (lf 7674737355146901635140) (lf 10109185075051545919507)) (node (lf 93091568025198314593337380) (lf 7379382255796850196496) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436399631) (lf 9371846803936382615596) (lf 5436399631) (lf 5436399631)) (node (lf 7449927727) (lf 1044909888931430408) (lf 7449927727) (lf 7449927727))) (node (node (lf 84122774184073) (lf 774702703288090648) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107974297) (lf 7896125277042280857616) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804250415303) (lf 9371846809433940754486) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577896681) (lf 118756785979406) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 1543626759) (lf 3440927) (lf 108862657576996) (lf 1543626759)) (node (lf 22542605918217) (lf 864785690750451747) (lf 22542605918217) (lf 22542605918217)) (node (lf 1597507) (lf 9371702681051725103134) (lf 1597507) (lf 1597507)) (node (lf 123709958095064) (lf 16509788278) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 918813498284261508) (lf 3457357) (lf 135256305746036) (lf 918813498284261508)) (node (lf 11142328850567594852390) (lf 1144014369366499382) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 114912455598217) (lf 7084369471799921393704) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 7674521149379438624776) (lf 16577781927) (lf 16577781927))) (node (node (lf 83572884127876) (lf 3211649) (lf 7969930297422576746566) (lf 83572884127876)) (node (lf 9002857885867424759956) (lf 6346436645261274316816) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510223377) (lf 7527091332868290822190) (lf 6510223377) (lf 6510223377)) (node (lf 1958097) (lf 7969660049559096819724) (lf 1958097) (lf 1958097))) (node (node (lf 1269907) (lf 918817891968114712) (lf 1269907) (lf 1269907)) (node (lf 516157) (lf 9371657641756916432920) (lf 516157) (lf 516157)) (node (lf 48934106505241) (lf 9371954901322555981888) (lf 48934106505241) (lf 48934106505241)) (node (lf 1040507) (lf 6051207677487115059220) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 548883) (lf 1148553160883421374) (lf 8781388850795878055956) (lf 548883)) (node (lf 303139) (lf 878300893987373086) (lf 303139) (lf 303139)) (node (lf 1400987) (lf 6641611576436974796824) (lf 1400987) (lf 1400987)) (node (lf 1007699) (lf 666609718919331852) (lf 1007699) (lf 1007699))) (node (node (lf 13745036271621) (lf 3359023) (lf 107764488110136) (lf 13745036271621)) (node (lf 12416524453) (lf 819750800632234030) (lf 12416524453) (lf 12416524453)) (node (lf 1630279) (lf 7379508364282998194206) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 1071947981182058534) (lf 1892515) (lf 1892515))) (node (node (lf 96217938911367) (lf 3391835) (lf 8707908128071660404772) (lf 96217938911367)) (node (lf 12953428113) (lf 1008916280780783688) (lf 12953428113) (lf 12953428113)) (node (lf 1679437) (lf 9371954888128416448552) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 738665114269679624) (lf 15906726059) (lf 15906726059))) (node (node (lf 118208171548823) (lf 819744752043212816) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015777091751) (lf 6715398548333900709904) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973368901) (lf 7379517383576880857140) (lf 5973368901) (lf 5973368901)) (node (lf 2007221) (lf 7305649320498383061004) (lf 2007221) (lf 2007221)))) (node (node (node (lf 7158066364012550996100) (lf 3211529) (lf 8560226080294565445652) (lf 7158066364012550996100)) (node (lf 99517413531813) (lf 1008913529518686238) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592303) (lf 7527091320773662916632) (lf 4362592303) (lf 4362592303)) (node (lf 6510338135) (lf 10403086356) (lf 6510338135) (lf 6510338135))) (node (node (lf 92919001391241) (lf 3359035) (lf 114362497499206) (lf 92919001391241)) (node (lf 11745452171) (lf 819754099167117364) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874311) (lf 7527172388865490616350) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906709733) (lf 108860242092102) (lf 15906709733) (lf 15906709733))) (node (node (lf 1225023080250834952) (lf 3211625) (lf 8781713119864653971494) (lf 1225023080250834952)) (node (lf 16308953267) (lf 1144031961552699459) (lf 16308953267) (lf 16308953267)) (node (lf 130306960629957) (lf 7527091331768779194412) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906676941) (lf 7674737322161552801800) (lf 15906676941) (lf 15906676941))) (node (node (lf 48929945346069) (lf 963877532305375248) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953558581) (lf 7527091316375616405520) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426915254343) (lf 9371864822732938641460) (lf 65426915254343) (lf 65426915254343)) (node (lf 17114783927) (lf 8707836057283482812428) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 10000375941) (lf 3326231) (lf 9076536757075279380502) (lf 10000375941)) (node (lf 127005875314855) (lf 963862690173468712) (lf 127005875314855) (lf 127005875314855)) (node (lf 12819226783) (lf 8265105198911463276568) (lf 12819226783) (lf 12819226783)) (node (lf 1843297) (lf 11141341222) (lf 1843297) (lf 1843297))) (node (node (lf 3020005387) (lf 3293509) (lf 135254426697816) (lf 3020005387)) (node (lf 12684992677) (lf 1008913530995081268) (lf 12684992677) (lf 12684992677)) (node (lf 114912455614661) (lf 9371720700947792756776) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927719) (lf 6789068426640514777096) (lf 7449927719) (lf 7449927719))) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 891820486949388356) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 9371630615761105649680) (lf 101716973740197) (lf 101716973740197)) (node (lf 7449665551) (lf 8265105209906579554348) (lf 7449665551) (lf 7449665551)) (node (lf 16040943791) (lf 5460875833932270125068) (lf 16040943791) (lf 16040943791))) (node (node (lf 119307280507017) (lf 878297595049787416) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953526455) (lf 9371909838938003128336) (lf 12953526455) (lf 12953526455)) (node (lf 9076798002144061571270) (lf 8265105215404137693238) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577798329) (lf 135249460641806) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 4765048839) (lf 3178789) (lf 129753378816036) (lf 4765048839)) (node (lf 57727112241161) (lf 900814488306475052) (lf 57727112241161) (lf 57727112241161)) (node (lf 680003) (lf 7084324430306089467934) (lf 680003) (lf 680003)) (node (lf 843877) (lf 747687706351681572) (lf 843877) (lf 843877))) (node (node (lf 918828891648401540) (lf 3408207) (lf 7969741127546529169444) (lf 918828891648401540)) (node (lf 11745452199) (lf 918839882200645667) (lf 11745452199) (lf 11745452199)) (node (lf 128107668971721) (lf 8264961092519480180776) (lf 128107668971721) (lf 128107668971721)) (node (lf 1621353597059760200) (lf 101164197019656) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 98966248267908) (lf 878285499884830736) (lf 936857582734803014) (lf 98966248267908)) (node (lf 1499191) (lf 7084306408210998558736) (lf 1499191) (lf 1499191)) (node (lf 53331750363153) (lf 7379562416274619760686) (lf 53331750363153) (lf 53331750363153)) (node (lf 1908945) (lf 82472767504396) (lf 1908945) (lf 1908945))) (node (node (lf 19059408916) (lf 963877532842246168) (lf 19059408916) (lf 19059408916)) (node (lf 516147) (lf 6715371531134182948888) (lf 516147) (lf 516147)) (node (lf 53332287234073) (lf 8265105225299742343240) (lf 53332287234073) (lf 53332287234073)) (node (lf 16443482301) (lf 7674521155976508391444) (lf 16443482301) (lf 16443482301))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 7305739396888977145876) (lf 1204357)) (node (lf 1351843) (lf 864777994370547742) (lf 1351843) (lf 1351843)) (node (lf 4362575917) (lf 7895990173451506008088) (lf 4362575917) (lf 4362575917)) (node (lf 1810635) (lf 1044912087619141644) (lf 1810635) (lf 1810635))) (node (node (lf 40134926016521) (lf 3506479) (lf 127555697705016) (lf 40134926016521)) (node (lf 128105521160357) (lf 878307492130979886) (lf 128105521160357) (lf 128105521160357)) (node (lf 118210990497927) (lf 9371756724247253647390) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990819) (lf 891820486613844036) (lf 1990819) (lf 1990819))) (node (node (lf 783713206245908618) (lf 3539291) (lf 7231952430489609371686) (lf 783713206245908618)) (node (lf 1581225) (lf 963882476215304259) (lf 1581225) (lf 1581225)) (node (lf 59928820162629) (lf 7527055302971760164908) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 8707610875103090622472) (lf 1941613) (lf 1941613))) (node (node (lf 118208171532435) (lf 864770297789153296) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802102669463) (lf 7895990169053459496976) (lf 135802102669463) (lf 135802102669463)) (node (lf 5570600981) (lf 9371765743541136310324) (lf 5570600981) (lf 5570600981)) (node (lf 69826975260727) (lf 7674593209172499939340) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 2483101701) (lf 3178765) (lf 90170020102166) (lf 2483101701)) (node (lf 125906229436549) (lf 774711505823563816) (lf 125906229436549) (lf 125906229436549)) (node (lf 4228309023) (lf 7379562404179991855128) (lf 4228309023) (lf 4228309023)) (node (lf 778327) (lf 747682760227078164) (lf 778327) (lf 778327))) (node (node (lf 6198790635083801870468) (lf 3506491) (lf 130855172161606) (lf 6198790635083801870468)) (node (lf 24741897609229) (lf 878307492533633076) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259986953) (lf 7896125284738862252062) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443613413) (lf 118755846742104) (lf 16443613413) (lf 16443613413))) (node (node (lf 114908697059465) (lf 3195245) (lf 9076680890955053170744) (lf 114908697059465)) (node (lf 31339638579221) (lf 1144037463741677664) (lf 31339638579221) (lf 31339638579221)) (node (lf 8707800064226900869260) (lf 7379562415175108132908) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906480301) (lf 7969930263337716285448) (lf 15906480301) (lf 15906480301))) (node (node (lf 31337759285257) (lf 1144003925214478352) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558553) (lf 7379562399781945344016) (lf 35737953558553) (lf 35737953558553)) (node (lf 65426780905495) (lf 7379562420672666271798) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310421719) (lf 81373390077966) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 13221666949) (lf 3375389) (lf 8560172038198548529174) (lf 13221666949)) (node (lf 127005875298439) (lf 1144006675268616232) (lf 127005875298439) (lf 127005875298439)) (node (lf 1441187619047702584) (lf 6420223629252828135454) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12987084341976450662480) (lf 13959913552) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 42334217707533) (lf 3260743) (lf 134155988795496) (lf 42334217707533)) (node (lf 15906218125) (lf 864791194952532022) (lf 15906218125) (lf 15906218125)) (node (lf 119311039013063) (lf 7527055300772736909352) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040927463) (lf 7969660047360073564168) (lf 16040927463) (lf 16040927463))) (node (node (lf 3556974613) (lf 3359103) (lf 9076734940747651481668) (lf 3556974613)) (node (lf 101716973625493) (lf 6641539514444890226704) (lf 101716973625493) (lf 101716973625493)) (node (lf 12322920488879407022094) (lf 7084360467899201519662) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 140203773485231) (lf 7674485122781442850828) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 119309428007049) (lf 878301993096364056) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115288703129) (lf 6420178589958019465240) (lf 106115288703129) (lf 106115288703129)) (node (lf 9076798002144061472918) (lf 7896107289032050409536) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443449529) (lf 8707610878401625505806) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 13355786375) (lf 3326245) (lf 11006902308) (lf 13355786375)) (node (lf 57728185999369) (lf 918841537910636588) (lf 57728185999369) (lf 57728185999369)) (node (lf 1728707) (lf 8264916051025648255006) (lf 1728707) (lf 1728707)) (node (lf 942183) (lf 891802894427799588) (lf 942183) (lf 942183))) (node (node (lf 25840603766799) (lf 3375445) (lf 8560118002699601379364) (lf 25840603766799)) (node (lf 16040452263) (lf 963877535526600768) (lf 16040452263) (lf 16040452263)) (node (lf 8560262142083443769540) (lf 7896071247040891846696) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1621353597059530792) (lf 118756383326216) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 47830836387863) (lf 756694357259911184) (lf 9076843028238220197958) (lf 47830836387863)) (node (lf 65424767508519) (lf 8264898028930557345808) (lf 65424767508519) (lf 65424767508519)) (node (lf 14027432081) (lf 9371810776238875213870) (lf 14027432081) (lf 14027432081)) (node (lf 16577896691) (lf 107761535320076) (lf 16577896691) (lf 16577896691))) (node (node (lf 1288063580368977934) (lf 1143997876692082712) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1007667) (lf 7895963151853741735960) (lf 1007667) (lf 1007667)) (node (lf 123709622509721) (lf 9371909871923351961676) (lf 123709622509721) (lf 123709622509721)) (node (lf 15839494332) (lf 101165002326036) (lf 15839494332) (lf 15839494332))))) (node (node (node (node (lf 1204359) (lf 3293443) (lf 9076626827968315326484) (lf 1204359)) (node (lf 1351717) (lf 918823944785068062) (lf 1351717) (lf 1351717)) (node (lf 499757) (lf 7084360455804573614104) (lf 499757) (lf 499757)) (node (lf 1826971) (lf 10403037198) (lf 1826971) (lf 1826971))) (node (node (lf 79791760605864921497911300) (lf 3424565) (lf 108864805060676) (lf 79791760605864921497911300)) (node (lf 15637749897) (lf 918829992434565166) (lf 15637749897) (lf 15637749897)) (node (lf 8486466154191170060422) (lf 7896026205547059920926) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852597349) (lf 1098986071620747332) (lf 7852597349) (lf 7852597349))) (node (node (lf 9346855575561) (lf 3473761) (lf 7969876236634862157862) (lf 9346855575561)) (node (lf 1466419) (lf 1008918479804039244) (lf 1466419) (lf 1466419)) (node (lf 12249124497688531386436) (lf 6715425585324827770924) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1639370194860933164) (lf 7674674271766769500168) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 7895918115861830975622) (lf 900799095143686160) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135801968320663) (lf 7084360451406527102992) (lf 135801968320663) (lf 135801968320663)) (node (lf 7852302357) (lf 8265006135112823734324) (lf 7852302357) (lf 7852302357)) (node (lf 13798732086116386258998) (lf 828739305840508940) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 4630618117) (lf 3457297) (lf 108861718052886) (lf 4630618117)) (node (lf 8412526037914533249156) (lf 810740302842593320) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523341855) (lf 9371810764144247308312) (lf 8523341855) (lf 8523341855)) (node (lf 778271) (lf 972862741596012564) (lf 778271) (lf 778271))) (node (node (lf 7379454317793767399558) (lf 3408193) (lf 118761215164496) (lf 7379454317793767399558)) (node (lf 11068316684945203691532) (lf 918833290969448500) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57730333745221) (lf 9371909846634584522782) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547813) (lf 76974940848136) (lf 16443547813) (lf 16443547813))) (node (node (lf 14026940553) (lf 3482023) (lf 9076770962947600744504) (lf 14026940553)) (node (lf 64325255864341) (lf 6420151563962208682000) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436432455) (lf 9371810775139363586092) (lf 5436432455) (lf 5436432455)) (node (lf 1957999) (lf 8560262102494514708488) (lf 1957999) (lf 1957999))) (node (node (lf 10330573011789929414664) (lf 711652308504789016) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 31339638497305) (lf 9371810759746200797200) (lf 31339638497305) (lf 31339638497305)) (node (lf 103367511432038939215052822) (lf 9371810780636921724982) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204310323383) (lf 101164599672846) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1006706695) (lf 3490077) (lf 972859991474765846) (lf 1006706695)) (node (lf 8486322021408760414342) (lf 878297596391964716) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1441222253865320504) (lf 7379454321087469649950) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1585337444088873040) (lf 15838961772) (lf 1585337444088873040) (lf 1585337444088873040))) (node (node (lf 112709673787531) (lf 3408201) (lf 135255768875116) (lf 112709673787531)) (node (lf 1433647) (lf 918841538581725238) (lf 1433647) (lf 1433647)) (node (lf 119310502125705) (lf 7379508369780556333096) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577847527) (lf 9076464691784659927048) (lf 16577847527) (lf 16577847527))) (node (node (lf 434197) (lf 3473791) (lf 8781623064364780814404) (lf 434197)) (node (lf 134702859460757) (lf 7526983229984559317008) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510223437) (lf 8264952088618760306734) (lf 6510223437) (lf 6510223437)) (node (lf 16040960209) (lf 6789068428839538032652) (lf 16040960209) (lf 16040960209))) (node (node (lf 7969822186296669536392) (lf 900809545872900120) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12416622745) (lf 7379409281792660979736) (lf 12416622745) (lf 12416622745)) (node (lf 5973401673) (lf 8265060184905422045248) (lf 5973401673) (lf 5973401673)) (node (lf 135256306548920) (lf 7969930266636251168782) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 11208417415) (lf 3309863) (lf 114360350015526) (lf 11208417415)) (node (lf 92919941079177) (lf 1008900885470511148) (lf 92919941079177) (lf 92919941079177)) (node (lf 5167947781) (lf 7084333437505344225310) (lf 5167947781) (lf 5167947781)) (node (lf 106994141370981130044981282) (lf 90168544419876) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 3154239499) (lf 3539285) (lf 828752499980042276) (lf 3154239499)) (node (lf 11745468585) (lf 1144019866924638272) (lf 11745468585) (lf 11745468585)) (node (lf 8560262142083443769480) (lf 7896107275837910876200) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241481) (lf 134149546344456) (lf 15638241481) (lf 15638241481))) (node (node (lf 30238650327047) (lf 774698305241579536) (lf 972891877311971408) (lf 30238650327047)) (node (lf 65424633258007) (lf 6715389541134645952528) (lf 65424633258007) (lf 65424633258007)) (node (lf 1008921229187940496) (lf 9371846805035894243374) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007157) (lf 127552744914956) (lf 2007157) (lf 2007157))) (node (node (lf 10551960982613777367054) (lf 774708756708950046) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1548467) (lf 6641602569237720039448) (lf 1548467) (lf 1548467)) (node (lf 15101272265) (lf 10402988040) (lf 15101272265) (lf 15101272265)) (node (lf 115457138711704186634747998) (lf 118757188632596) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))))) (node (node (node (node (node (lf 286727) (lf 140204243271870) (lf 135249863294996) (lf 286727)) (node (lf 999903581552459926) (lf 878297595452440606) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564827) (lf 7895981166252251250712) (lf 1564827) (lf 1564827)) (node (lf 778315) (lf 936833943771676680) (lf 778315) (lf 778315))) (node (node (lf 13745036271623) (lf 3457325) (lf 134151559610406) (lf 13745036271623)) (node (lf 101716168335497) (lf 1144021519279570988) (lf 101716168335497) (lf 101716168335497)) (node (lf 8412634141899923931268) (lf 9371729702649489375262) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876131) (lf 936839992360697894) (lf 1876131) (lf 1876131))) (node (node (lf 87420906365063) (lf 3490135) (lf 8560262117887677497380) (lf 87420906365063)) (node (lf 1581231) (lf 963880282359513160) (lf 1581231) (lf 1581231)) (node (lf 15772262603) (lf 9371864816135868874792) (lf 15772262603) (lf 15772262603)) (node (lf 1925227) (lf 7969732104954111623176) (lf 1925227) (lf 1925227))) (node (node (lf 118207768879251) (lf 810737552788455440) (lf 8781695132953935151192) (lf 118207768879251)) (node (lf 93696104730988573316399126) (lf 8264916043329066860560) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14430134419) (lf 9371909855430677545006) (lf 14430134419) (lf 14430134419)) (node (lf 16443662517) (lf 9396289548) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1597579) (lf 3547567) (lf 7674737328758622568468) (lf 1597579)) (node (lf 55528894341157) (lf 963877533244899358) (lf 55528894341157) (lf 55528894341157)) (node (lf 1548461) (lf 9371756720948718764056) (lf 1548461) (lf 1548461)) (node (lf 1843421) (lf 972862741193359374) (lf 1843421) (lf 1843421))) (node (node (lf 84122371432581) (lf 3506487) (lf 134153572876356) (lf 84122371432581)) (node (lf 11745468587) (lf 1008913530592428078) (lf 11745468587) (lf 11745468587)) (node (lf 57729259987013) (lf 7896071241543333707806) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564549) (lf 1044943973456347206) (lf 7852564549) (lf 7852564549))) (node (node (lf 10035389073414974177288) (lf 3195235) (lf 972868787567788070) (lf 10035389073414974177288)) (node (lf 12148170899) (lf 1008923970718318659) (lf 12148170899) (lf 12148170899)) (node (lf 121510062301381) (lf 9371756731943835041836) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726093) (lf 7969876220142187741192) (lf 15906726093) (lf 15906726093))) (node (node (lf 1253401) (lf 963849490866135056) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651826838) (lf 9371756716550672252944) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1531287650886516756) (lf 9371846808334429126708) (lf 1531287650886516756) (lf 1531287650886516756)) (node (lf 16577880247) (lf 8560226075896518934540) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10000343173) (lf 3211543) (lf 135249997512726) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 900812289283219496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12819292335) (lf 7896125281440327368728) (lf 12819292335) (lf 12819292335)) (node (lf 17114587351) (lf 891797948437413910) (lf 17114587351) (lf 17114587351))) (node (node (lf 11476787339) (lf 3547567) (lf 13959692368) (lf 11476787339)) (node (lf 11068532865973856010252) (lf 963877534721294388) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729796874249) (lf 7527046293573482151976) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274567) (lf 8707502788712033533960) (lf 7047274567) (lf 7047274567))) (node (node (lf 10134659219) (lf 3252619) (lf 7969885260326791331908) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 7526956208386795044880) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7449747471) (lf 7896125292435443646508) (lf 7449747471) (lf 7449747471)) (node (lf 8523735087) (lf 8781713103371979554824) (lf 8523735087) (lf 8523735087))) (node (node (lf 101715094462613) (lf 878296495538143256) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416639157) (lf 8265060158517142978576) (lf 12416639157) (lf 12416639157)) (node (lf 119311441649815) (lf 7896125297933001785398) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577896665) (lf 127552879132686) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 2617368583) (lf 3473695) (lf 114360215797796) (lf 2617368583)) (node (lf 57727112241189) (lf 864785697394393132) (lf 57727112241189) (lf 57727112241189)) (node (lf 565315) (lf 6420241643651337650206) (lf 565315) (lf 565315)) (node (lf 123709958095056) (lf 1269888) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 7527046280383705464964) (lf 3490125) (lf 16375611508) (lf 7527046280383705464964)) (node (lf 11142328842320922066958) (lf 1144021519950659638) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 128107668906181) (lf 7379517376979811090472) (lf 128107668906181) (lf 128107668906181)) (node (lf 15503777959) (lf 7969669054559328321544) (lf 15503777959) (lf 15503777959))) (node (node (lf 98966248267922) (lf 3244417) (lf 8560226107782356140102) (lf 98966248267922)) (node (lf 9002839869819446395028) (lf 6420223621556246741008) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53331750395977) (lf 7896026214343152943150) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906709713) (lf 8559955859918876213260) (lf 15906709713) (lf 15906709713))) (node (node (lf 1269899) (lf 918841536568459288) (lf 1269899) (lf 1269899)) (node (lf 499763) (lf 6346436649659320827928) (lf 499763) (lf 499763)) (node (lf 6510288969) (lf 7896125307828606435400) (lf 6510288969) (lf 6510288969)) (node (lf 1007731) (lf 6789077440436839301140) (lf 1007731) (lf 1007731))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70927023611969) (lf 9076536755975767752724) (lf 77978150488493595035746308)) (node (lf 319523) (lf 819744752982736926) (lf 319523) (lf 319523)) (node (lf 855787295240175770) (lf 6715398552731947221016) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1558312547588390986) (lf 10403020812) (lf 1558312547588390986) (lf 1558312547588390986))) (node (node (lf 22541666164741) (lf 3408175) (lf 108863999754296) (lf 22541666164741)) (node (lf 11342749833) (lf 819750794189783086) (lf 11342749833) (lf 11342749833)) (node (lf 5839069255) (lf 7527082316872943042590) (lf 5839069255) (lf 5839069255)) (node (lf 1925315) (lf 936849887965347896) (lf 1925315) (lf 1925315))) (node (node (lf 6420178585566483398790) (lf 3440987) (lf 1044925282094219300) (lf 6420178585566483398790)) (node (lf 1581229) (lf 1144024264971190339) (lf 1581229) (lf 1581229)) (node (lf 44535388921925) (lf 6641611587432091074604) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943819) (lf 6789149491433807593480) (lf 16040943819) (lf 16040943819))) (node (node (lf 100615582834823) (lf 819734301515366416) (lf 100615582834823) (lf 100615582834823)) (node (lf 105015777091735) (lf 7084333429808762830864) (lf 105015777091735) (lf 105015777091735)) (node (lf 7852466259) (lf 7527091336166825705524) (lf 7852466259) (lf 7852466259)) (node (lf 16443547829) (lf 8781388846397831544844) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1089541) (lf 3260681) (lf 8560262109091584475156) (lf 1089541)) (node (lf 99517145063557) (lf 1144003926154002462) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362592287) (lf 7896026202248525037592) (lf 4362592287) (lf 4362592287)) (node (lf 794719) (lf 9933119508) (lf 794719) (lf 794719))) (node (node (lf 110511187435657) (lf 3391803) (lf 118760544075846) (lf 110511187435657)) (node (lf 15772016811) (lf 819754092724666420) (lf 15772016811) (lf 15772016811)) (node (lf 44535120453641) (lf 7896107270340352737310) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443580645) (lf 1044949473161969744) (lf 16443580645) (lf 16443580645))) (node (node (lf 79724190736521) (lf 3228009) (lf 1062940780115361830) (lf 79724190736521)) (node (lf 16308920467) (lf 1144031966183538774) (lf 16308920467) (lf 16308920467)) (node (lf 130305886822541) (lf 7896026213243641315372) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676909) (lf 7969885227341442498568) (lf 15906676909) (lf 15906676909))) (node (node (lf 31337759301641) (lf 1008885487810928656) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339772813353) (lf 7896026197850478526480) (lf 31339772813353) (lf 31339772813353)) (node (lf 48934106488855) (lf 8265105214304626065460) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 972854493916626956) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 11074117765) (lf 3375385) (lf 7674674279463350894614) (lf 11074117765)) (node (lf 100617059360903) (lf 963877533915988008) (lf 100617059360903) (lf 100617059360903)) (node (lf 17114325167) (lf 9371909843336049639448) (lf 17114325167) (lf 17114325167)) (node (lf 70925010329689) (lf 12349300792) (lf 70925010329689) (lf 70925010329689))) (node (node (lf 5167489035) (lf 3342661) (lf 14496563288) (lf 5167489035)) (node (lf 11611185293) (lf 1144013272338382900) (lf 11611185293) (lf 11611185293)) (node (lf 119310502125765) (lf 6641611585233067819048) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986798663) (lf 7231790284410349322248) (lf 7986798663) (lf 7986798663))) (node (node (lf 1220629) (lf 3187075) (lf 7969930296323065118788) (lf 1220629)) (node (lf 101716973740181) (lf 6198817656675055681552) (lf 101716973740181) (lf 101716973740181)) (node (lf 12322920488879407054918) (lf 9371909854331165917228) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 17114718439) (lf 78074720927756) (lf 17114718439) (lf 17114718439))) (node (node (lf 119309428007063) (lf 810737553325326360) (lf 119309428007063) (lf 119309428007063)) (node (lf 101717107875993) (lf 9371954874934276915216) (lf 101717107875993) (lf 101717107875993)) (node (lf 8191327264458147414166) (lf 9371909859828724056118) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577667257) (lf 9530507278) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 9597689991) (lf 3195173) (lf 130852890460196) (lf 9597689991)) (node (lf 31338833158153) (lf 900827139401121836) (lf 31338833158153) (lf 31338833158153)) (node (lf 1614019) (lf 7379472335485979164702) (lf 1614019) (lf 1614019)) (node (lf 876645) (lf 828752501791981604) (lf 876645) (lf 876645))) (node (node (lf 1171471) (lf 3440975) (lf 8560036937906308562980) (lf 1171471)) (node (lf 11745452175) (lf 918839888039215168) (lf 11745452175) (lf 11745452175)) (node (lf 119311039013001) (lf 9371765736944066543656) (lf 119311039013001) (lf 119311039013001)) (node (lf 1621353597059760168) (lf 107761266884616) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 1237015) (lf 734173610343907344) (lf 8560262136579375169606) (lf 1237015)) (node (lf 31339772796967) (lf 7379454313390888255504) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027432137) (lf 7527136368864564609070) (lf 14027432137) (lf 14027432137)) (node (lf 130857723298000) (lf 90169349013516) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 19059408908) (lf 1008895936929988632) (lf 19059408908) (lf 19059408908)) (node (lf 516139) (lf 7084306412609045069848) (lf 516139) (lf 516139)) (node (lf 12691792317210438467608) (lf 9371909869724328706120) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16376496348) (lf 8559964871516177481748) (lf 16376496348) (lf 16376496348))))) (node (node (node (node (lf 1335429) (lf 3195139) (lf 7674674278363839266836) (lf 1335429)) (node (lf 1368227) (lf 878307491057238046) (lf 1368227) (lf 1368227)) (node (lf 532541) (lf 8264925054926368129048) (lf 532541) (lf 532541)) (node (lf 1810587) (lf 76974404886540) (lf 1810587) (lf 1810587))) (node (node (lf 40134926082057) (lf 3522863) (lf 134152767569976) (lf 40134926082057)) (node (lf 128104447385737) (lf 900815593925050414) (lf 128104447385737) (lf 128104447385737)) (node (lf 1035945575462789314) (lf 7084369466302363254814) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8929278100447367282850) (lf 972885282054144068) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 783713206245908614) (lf 3318163) (lf 8560118003799113007142) (lf 783713206245908614)) (node (lf 1384593) (lf 963882483530252364) (lf 1384593) (lf 1384593)) (node (lf 44535388872717) (lf 7895990184446622285868) (lf 44535388872717) (lf 44535388872717)) (node (lf 59930564993069) (lf 747672313524437000) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 100615985488007) (lf 878307490117713936) (lf 100615985488007) (lf 100615985488007)) (node (lf 100617327796375) (lf 8264925050528321617936) (lf 100617327796375) (lf 100617327796375)) (node (lf 7852466245) (lf 7379562419573154644020) (lf 7852466245) (lf 7852466245)) (node (lf 69826975162423) (lf 8781397853597086302220) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 4630585349) (lf 3195149) (lf 91269531746326) (lf 4630585349)) (node (lf 6641602578041397330052) (lf 878296496611885096) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523341879) (lf 7527136356769936703512) (lf 8523341879) (lf 8523341879)) (node (lf 8523604055) (lf 882790749048438804) (lf 8523604055) (lf 8523604055))) (node (node (lf 7379382255801213173892) (lf 3522875) (lf 134153707094086) (lf 7379382255801213173892)) (node (lf 59926403964965) (lf 900818892459933748) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933703852101) (lf 8265060166213724373022) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676933) (lf 1071984265065775208) (lf 15906676933) (lf 15906676933))) (node (node (lf 14026940559) (lf 3244397) (lf 7674737348549831868472) (lf 14026940559)) (node (lf 33538930286629) (lf 5829855753602429288464) (lf 33538930286629) (lf 33538930286629)) (node (lf 8707854109071898132620) (lf 7527136367765052981292) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676941) (lf 8560226073697495678984) (lf 15906676941) (lf 15906676941))) (node (node (lf 48929945329673) (lf 1143993478645571600) (lf 48929945329673) (lf 48929945329673)) (node (lf 31339772715033) (lf 7527136352371890192400) (lf 31339772715033) (lf 31339772715033)) (node (lf 103367511432038939215151174) (lf 7527136373262611120182) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310421687) (lf 82472901722126) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 13221798021) (lf 3391773) (lf 7674737329858134196246) (lf 13221798021)) (node (lf 6715398561535624495238) (lf 1144006672785104936) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 11806492703664705601592) (lf 6641584558137745408030) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1585320401457315920) (lf 14496784472) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 3020005381) (lf 3293511) (lf 135255500439656) (lf 3020005381)) (node (lf 103915460010125) (lf 864791188510081078) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035271) (lf 8264925063722461151272) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 8559955857719852957704) (lf 16577798375) (lf 16577798375))) (node (node (lf 204821) (lf 3383707) (lf 936856483223175236) (lf 204821)) (node (lf 134702591025317) (lf 6715326490739862650896) (lf 134702591025317) (lf 134702591025317)) (node (lf 12322920488879004368910) (lf 7379508373079091216430) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 140203773452463) (lf 5534689831825006821388) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 828746454143238280) (lf 864774695634100248) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526453) (lf 6641539518842936737816) (lf 12953526453) (lf 12953526453)) (node (lf 9076798001593970114710) (lf 8265042170506912530496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 15638143161) (lf 8781478919489890746382) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 10134610055) (lf 3162407) (lf 101166210285606) (lf 10134610055)) (node (lf 10920724715757726105608) (lf 963864889196724268) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1613893) (lf 9371720695450234617886) (lf 1613893) (lf 1613893)) (node (lf 843843) (lf 972867689868099620) (lf 843843) (lf 843843))) (node (node (lf 2080514063) (lf 3391829) (lf 8707691955289546227748) (lf 2080514063)) (node (lf 16040452239) (lf 1008911876090257472) (lf 16040452239) (lf 16040452239)) (node (lf 7969930299079227113608) (lf 8265006128515753967656) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1621353596925313064) (lf 127552476479496) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 47830433718279) (lf 756683906732064784) (lf 8560262142076933308496) (lf 47830433718279)) (node (lf 65424767508503) (lf 9371702673355143708688) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101206729) (lf 7527172397661583638574) (lf 15101206729) (lf 15101206729)) (node (lf 16443662547) (lf 108861046964236) (lf 16443662547) (lf 16443662547))) (node (node (lf 1288081172555022350) (lf 1144021517937393688) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1007659) (lf 8264898033328603856920) (lf 1007659) (lf 1007659)) (node (lf 14564384969) (lf 9371954907919625748556) (lf 14564384969) (lf 14564384969)) (node (lf 134156258083004) (lf 107762072190996) (lf 134156258083004) (lf 134156258083004))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 7305793440084505690132) (lf 1335431)) (node (lf 29140078370853) (lf 918821190502998046) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559221) (lf 7379508360984463310872) (lf 12953559221) (lf 12953559221)) (node (lf 1728667) (lf 738675560569667598) (lf 1728667) (lf 1728667))) (node (node (lf 79791760605869319544422404) (lf 3359031) (lf 114362363281476) (lf 79791760605869319544422404)) (node (lf 8560118005452542083208) (lf 918841538044854318) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1035945575395639430) (lf 8264961087021922041886) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047258181) (lf 107760730464324) (lf 7047258181) (lf 7047258181))) (node (node (lf 44531361898509) (lf 3490145) (lf 7674737338654227218470) (lf 44531361898509)) (node (lf 3691421747) (lf 1144026466477916236) (lf 3691421747) (lf 3691421747)) (node (lf 12248998395249496195084) (lf 7084360466799689891884) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 13429720636300764741676) (lf 8560117987306438590472) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7896026205551489900690) (lf 900827137522073616) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 7010591510958326464662) (lf 7379508356586416799760) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1531287650886631492) (lf 9371810779537410097204) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 13798700558169410289718) (lf 7305793435686459179020) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 2483200005) (lf 3522833) (lf 114359276273686) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 819747502097350696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575607) (lf 7527172385566955733016) (lf 12953575607) (lf 12953575607)) (node (lf 8523603999) (lf 1044920335634071572) (lf 8523603999) (lf 8523603999))) (node (node (lf 7379454317793767399556) (lf 3440961) (lf 127557308317776) (lf 7379454317793767399556)) (node (lf 11068532865973856059428) (lf 918833285130903604) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 48933166948361) (lf 9371954882630858309662) (lf 48933166948361) (lf 48933166948361)) (node (lf 15369543845) (lf 6051162634893771505672) (lf 15369543845) (lf 15369543845))) (node (node (lf 936828446616682632) (lf 3539315) (lf 972878683172438072) (lf 936828446616682632)) (node (lf 64325524299813) (lf 6641512492847125954576) (lf 64325524299813) (lf 64325524299813)) (node (lf 7449747531) (lf 7527172396562072010796) (lf 7449747531) (lf 7449747531)) (node (lf 69826438324271) (lf 9076770936559321677832) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10330573028832560988180) (lf 878288798956634136) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953443865) (lf 7527172381168909221904) (lf 35737953443865) (lf 35737953443865)) (node (lf 103367511432038389123694614) (lf 7527172402059630149686) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140204310192311) (lf 107761669537806) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1543577607) (lf 3522845) (lf 91270471270436) (lf 1543577607)) (node (lf 8486322024707295297670) (lf 810742501865848876) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1441222253865304120) (lf 7527028273677414498334) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 123710025179345) (lf 15973179502) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 112709673787525) (lf 3457353) (lf 15838740588) (lf 112709673787525)) (node (lf 34637770711055) (lf 963870381587324982) (lf 34637770711055) (lf 34637770711055)) (node (lf 128106595147913) (lf 7527082322370501181480) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911047) (lf 666607520231620616) (lf 16040911047) (lf 16040911047))) (node (node (lf 99516071190675) (lf 3506559) (lf 972885280242204740) (lf 99516071190675)) (node (lf 134702322458773) (lf 7895918111459421437968) (lf 134702322458773) (lf 134702322458773)) (node (lf 5436448785) (lf 9371756733043346669614) (lf 5436448785) (lf 5436448785)) (node (lf 1958125) (lf 7231790286609372577804) (lf 1958125) (lf 1958125))) (node (node (lf 972878684850667656) (lf 900803493190197272) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953526425) (lf 7526983234382605828120) (lf 12953526425) (lf 12953526425)) (node (lf 5973401625) (lf 9371864829330008408128) (lf 5973401625) (lf 5973401625)) (node (lf 1108019664322756792) (lf 8707800029585975410702) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 13355901063) (lf 3326247) (lf 118758396592166) (lf 13355901063)) (node (lf 128104447402149) (lf 1008900880973979692) (lf 128104447402149) (lf 128104447402149)) (node (lf 97926681079912863791333380) (lf 7379481342685233922078) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 828753601303609382) (lf 1892581) (lf 1892581))) (node (node (lf 25840603750407) (lf 3359063) (lf 7305793448880598712356) (lf 25840603750407)) (node (lf 11745468561) (lf 1144021520621748288) (lf 11745468561) (lf 11745468561)) (node (lf 8560262142083443753096) (lf 8265042157312772997160) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1908937) (lf 135249057988616) (lf 1908937) (lf 1908937))) (node (node (lf 47832447049751) (lf 878296495001272336) (lf 8707908152260916215888) (lf 47832447049751)) (node (lf 65424633159703) (lf 7084324422609508073488) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728595) (lf 7896125293534955274286) (lf 1728595) (lf 1728595)) (node (lf 7852679221) (lf 129751768203276) (lf 7852679221) (lf 7852679221))) (node (node (lf 105014031999119) (lf 774706001822973982) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548459) (lf 6715389545532692463640) (lf 1548459) (lf 1548459)) (node (lf 15101272217) (lf 738675560167014408) (lf 15101272217) (lf 15101272217)) (node (lf 115457138711704186634616894) (lf 127553281785876) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))))) (node (node (node (node (node (lf 548871) (lf 140204243140798) (lf 9933160468) (lf 548871)) (node (lf 999903581552459918) (lf 810737553727979550) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1466539) (lf 8264916047727113371672) (lf 1466539) (lf 1466539)) (node (lf 1007711) (lf 1044920334828765192) (lf 1007711) (lf 1007711))) (node (node (lf 22541129293831) (lf 3506477) (lf 135251071254566) (lf 22541129293831)) (node (lf 128105521160359) (lf 810743601377476654) (lf 128105521160359) (lf 128105521160359)) (node (lf 1026930679425286276) (lf 6715425577628246376478) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925351) (lf 972868789379727398) (lf 1925351) (lf 1925351))) (node (node (lf 96217938927759) (lf 3277145) (lf 9076770951952484466724) (lf 96217938927759)) (node (lf 1433745) (lf 963880277192015939) (lf 1433745) (lf 1433745)) (node (lf 13758980235) (lf 8265105207707556298792) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 8560027915313891016712) (lf 7449976939) (lf 7449976939))) (node (node (lf 87421443301511) (lf 810727102260609040) (lf 1044953869396541528) (lf 87421443301511)) (node (lf 101717107957927) (lf 9371720687753653223440) (lf 101717107957927) (lf 101717107957927)) (node (lf 16309182611) (lf 9371954891426951331886) (lf 16309182611) (lf 16309182611)) (node (lf 16443662517) (lf 6789140486433576091660) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1335443) (lf 3383707) (lf 7969885233938512265236) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 1008895937332641822) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564735) (lf 7084369463003828371480) (lf 1564735) (lf 1564735)) (node (lf 1810637) (lf 1044920335231418382) (lf 1810637) (lf 1810637))) (node (node (lf 92919001325701) (lf 3178809) (lf 135253084520516) (lf 92919001325701)) (node (lf 11611234443) (lf 1144009973803499566) (lf 11611234443) (lf 11611234443)) (node (lf 40136939708425) (lf 8265006123018195828766) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564517) (lf 1071965573368102982) (lf 7852564517) (lf 7852564517))) (node (node (lf 1225023080250851340) (lf 3309923) (lf 8707908129171172032550) (lf 1225023080250851340)) (node (lf 16308936883) (lf 1008923977362178134) (lf 16308936883) (lf 16308936883)) (node (lf 130306155323589) (lf 7084369473998944649260) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726093) (lf 8560172030501967134728) (lf 15906726093) (lf 15906726093))) (node (node (lf 13745439023113) (lf 963859940119330832) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 7084369458605781860368) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 7896125296833490157620) (lf 1761367) (lf 1761367)) (node (lf 17114783975) (lf 8707800028486463782924) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 11074084997) (lf 3277079) (lf 10067378198) (lf 11074084997)) (node (lf 88859811120682653817520134) (lf 900827139132686376) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819292319) (lf 8265060162915189489688) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 1071941933532561430) (lf 14967038111) (lf 14967038111))) (node (node (lf 13624270987) (lf 3178821) (lf 127557845188696) (lf 13624270987)) (node (lf 11611234469) (lf 1008905283517022260) (lf 11611234469) (lf 11611234469)) (node (lf 57730333745161) (lf 7895981175048344272936) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274535) (lf 81372987424776) (lf 7047274535) (lf 7047274535))) (node (node (lf 12013723795) (lf 3309943) (lf 8560181070686570725444) (lf 12013723795)) (node (lf 93091568025196665124454420) (lf 7895891089861657165840) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 7449698375) (lf 8265060173910305767468) (lf 7449698375) (lf 7449698375)) (node (lf 13503584176538450182190) (lf 1062924287440945160) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 119307280507029) (lf 783709901133471768) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115288719529) (lf 9371864802941729341456) (lf 106115288719529) (lf 106115288719529)) (node (lf 118211661586583) (lf 8265060179407863906358) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577896633) (lf 129751902421006) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 2617434119) (lf 3490079) (lf 118758262374436) (lf 2617434119)) (node (lf 31338833174537) (lf 878307491996762156) (lf 31338833174537) (lf 31338833174537)) (node (lf 581699) (lf 6641602572536254922782) (lf 581699) (lf 581699)) (node (lf 123709958062288) (lf 1048699) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 918828891648401546) (lf 3539277) (lf 16509829238) (lf 918828891648401546)) (node (lf 11142328850567594852366) (lf 900825483422752832) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119310502109321) (lf 7527091329569755938856) (lf 119310502109321) (lf 119310502109321)) (node (lf 9076870068535266164902) (lf 90169080578056) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 810731505810817156) (lf 734170311808974864) (lf 8707800060372300988486) (lf 810731505810817156)) (node (lf 9002857884217955877012) (lf 6641584550441164013584) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 44535388905489) (lf 8264961095818015064110) (lf 44535388905489) (lf 44535388905489)) (node (lf 1941737) (lf 8707529812508821061644) (lf 1941737) (lf 1941737))) (node (node (lf 156134677839884) (lf 963859940656201752) (lf 156134677839884) (lf 156134677839884)) (node (lf 499755) (lf 6420223625954293252120) (lf 499755) (lf 499755)) (node (lf 6510288921) (lf 8265060189303468556360) (lf 6510288921) (lf 6510288921)) (node (lf 1007723) (lf 7231799298206673846292) (lf 1007723) (lf 1007723))))) (node (node (node (node (lf 1106053) (lf 211114890608704) (lf 9076545763175022510100) (lf 1106053)) (node (lf 352291) (lf 819741998096760862) (lf 352291) (lf 352291)) (node (lf 1548349) (lf 7084333434206809341976) (lf 1548349) (lf 1548349)) (node (lf 1827037) (lf 9396248588) (lf 1827037) (lf 1827037))) (node (node (lf 22541666230281) (lf 3440943) (lf 114361557975096) (lf 22541666230281)) (node (lf 15637749925) (lf 864786796906020910) (lf 15637749925) (lf 15637749925)) (node (lf 98531217821732469624815622) (lf 7896017198347805163550) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925283) (lf 1044936279022436408) (lf 1925283) (lf 1925283))) (node (node (lf 711647915559436422) (lf 3473755) (lf 8781713118765142343716) (lf 711647915559436422)) (node (lf 1417361) (lf 1144024269602144328) (lf 1417361) (lf 1417361)) (node (lf 59928551710789) (lf 6715398563727063498796) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 7969741112153366380552) (lf 16040943787) (lf 16040943787))) (node (node (lf 118209782161559) (lf 878301992559493136) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107859607) (lf 7379481334988652527632) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973368853) (lf 7896026217641687826484) (lf 5973368853) (lf 5973368853)) (node (lf 16443547829) (lf 738667313292935180) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 872488965) (lf 3293449) (lf 972858891963138068) (lf 872488965)) (node (lf 125906229469349) (lf 1144001175226966046) (lf 125906229469349) (lf 125906229469349)) (node (lf 8523358271) (lf 8264961083723387158552) (lf 8523358271) (lf 8523358271)) (node (lf 8523620447) (lf 738675560972320788) (lf 8523620447) (lf 8523620447))) (node (node (lf 110512261177481) (lf 3440955) (lf 127556637229126) (lf 110512261177481)) (node (lf 8633859947400709554314) (lf 864790095440904244) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745223) (lf 8265042151815214858270) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241477) (lf 1044953871208480856) (lf 15638241477) (lf 15638241477))) (node (node (lf 9731956877) (lf 3309929) (lf 7305793459875714990136) (lf 9731956877)) (node (lf 1482805) (lf 1144037461594194016) (lf 1482805) (lf 1482805)) (node (lf 8707854109071898132676) (lf 8264961094718503436332) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941709) (lf 8560181037701221892104) (lf 1941709) (lf 1941709))) (node (node (lf 48929945346057) (lf 1008895936393117712) (lf 48929945346057) (lf 48929945346057)) (node (lf 31339772813337) (lf 8264961079325340647440) (lf 31339772813337) (lf 31339772813337)) (node (lf 65426915254295) (lf 9371909858729212428340) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577781943) (lf 1044912087954685964) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13221601413) (lf 3408153) (lf 7305793441184017317910) (lf 13221601413)) (node (lf 127005875364007) (lf 1008898686447255592) (lf 127005875364007) (lf 127005875364007)) (node (lf 17114325151) (lf 9371954879332323426328) (lf 17114325151) (lf 17114325151)) (node (lf 70925010329681) (lf 13154607172) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 3020038157) (lf 3162439) (lf 129757942218856) (lf 3020038157)) (node (lf 15906218149) (lf 1144013269854871604) (lf 15906218149) (lf 15906218149)) (node (lf 128106595147973) (lf 7084333443002902364200) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798631) (lf 7305577260705321746440) (lf 7986798631) (lf 7986798631))) (node (node (lf 3556941843) (lf 3219847) (lf 8560226106682844512324) (lf 3556941843)) (node (lf 99517816152213) (lf 6346391609265000529936) (lf 99517816152213) (lf 99517816152213)) (node (lf 12322848423588385046542) (lf 9371954890327439704108) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16040911023) (lf 6051171644292049518604) (lf 16040911023) (lf 16040911023))) (node (node (lf 101715094446217) (lf 810731500307120152) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416639145) (lf 6198817661073102192664) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571222) (lf 9371954895824997842998) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443580633) (lf 8560027918612425900046) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 10134560903) (lf 3227941) (lf 134151425392676) (lf 10134560903)) (node (lf 57728185999397) (lf 918828892922937388) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630403) (lf 7527046288075924013086) (lf 1630403) (lf 1630403)) (node (lf 827459) (lf 882795697320525860) (lf 827459) (lf 827459))) (node (node (lf 1140973579) (lf 3457359) (lf 8707610890496253411364) (lf 1140973579)) (node (lf 12819226791) (lf 918841539252813888) (lf 12819226791) (lf 12819226791)) (node (lf 128107132035209) (lf 7379562412976084877352) (lf 128107132035209) (lf 128107132035209)) (node (lf 13282128667113555558440) (lf 108860778528776) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 47830433718291) (lf 711647910458277904) (lf 8707836089169320017990) (lf 47830433718291)) (node (lf 34638441930791) (lf 7527028265980833103888) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101206733) (lf 7896071250339426730030) (lf 15101206733) (lf 15101206733)) (node (lf 7986913395) (lf 91268860657676) (lf 7986913395) (lf 7986913395))) (node (node (lf 156134677839884) (lf 1008889885857701912) (lf 156134677839884) (lf 156134677839884)) (node (lf 1007679) (lf 7379454317788934766616) (lf 1007679) (lf 1007679)) (node (lf 123709622509769) (lf 9371954905720602493000) (lf 123709622509769) (lf 123709622509769)) (node (lf 16376496316) (lf 90169885884436) (lf 16376496316) (lf 16376496316))))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 7969822183543728963604) (lf 1597573)) (node (lf 1400995) (lf 900806791725080606) (lf 1400995) (lf 1400995)) (node (lf 4094074925) (lf 9371729699350954491928) (lf 4094074925) (lf 4094074925)) (node (lf 1827027) (lf 698139315632504846) (lf 1827027) (lf 1827027))) (node (node (lf 79790579942186610048679940) (lf 3375413) (lf 135252279214136) (lf 79790579942186610048679940)) (node (lf 12416524425) (lf 900815587818102830) (lf 12416524425) (lf 12416524425)) (node (lf 963880284776317062) (lf 7379517371482252951582) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1876069) (lf 972885279906660420) (lf 1876069) (lf 1876069))) (node (node (lf 783713206178758790) (lf 3375457) (lf 8707691956389057855526) (lf 783713206178758790)) (node (lf 1581201) (lf 1008918477656555596) (lf 1581201) (lf 1581201)) (node (lf 59928820162573) (lf 8264925065921484406828) (lf 59928820162573) (lf 59928820162573)) (node (lf 59930162339885) (lf 7231952413996934955016) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 118209782210711) (lf 900799095143424016) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642742935) (lf 9371729694952907980816) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973254165) (lf 7527136372163099492404) (lf 5973254165) (lf 5973254165)) (node (lf 69826975031351) (lf 747674512547692556) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1409392645) (lf 3375377) (lf 101165136543766) (lf 1409392645)) (node (lf 8412526040113757855906) (lf 783718705078321192) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228243487) (lf 7896071238244798824472) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 891797948303196180) (lf 6376054815) (lf 6376054815))) (node (node (lf 7379454313395251101828) (lf 3350935) (lf 135253218738246) (lf 7379454313395251101828)) (node (lf 59927477723173) (lf 900818886352986164) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729796874309) (lf 9371864810638310735902) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676901) (lf 5460866824533992112136) (lf 15906676901) (lf 15906676901))) (node (node (lf 9731940489) (lf 3162479) (lf 8560226100085774745656) (lf 9731940489)) (node (lf 31339638464533) (lf 6198790635077291409424) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854107422429315212) (lf 7896071249239915102252) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676909) (lf 8707800026287440527368) (lf 15906676909) (lf 15906676909))) (node (node (lf 48932092846101) (lf 1144021517400522768) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953542185) (lf 7896071233846752313360) (lf 35737953542185) (lf 35737953542185)) (node (lf 103366625961301253300994070) (lf 7896071254737473241142) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 135805995245751) (lf 90169483231246) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 7231862348606289805445) (lf 3440925) (lf 8560181045397803286550) (lf 7231862348606289805445)) (node (lf 8486322024707362447522) (lf 1144021519011135528) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 11806492703664705601592) (lf 6715371534432717832222) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1585337444088922200) (lf 14496522328) (lf 1585337444088922200) (lf 1585337444088922200))) (node (node (lf 5167751181) (lf 3342663) (lf 15570305128) (lf 5167751181)) (node (lf 130303739076749) (lf 878307492667850806) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455614601) (lf 9371729708147047514152) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 8781316786604770230280) (lf 15638257863) (lf 15638257863))) (node (node (lf 3556974613) (lf 3408255) (lf 8560262135479863541828) (lf 3556974613)) (node (lf 134702591025301) (lf 7084261372214724771856) (lf 134702591025301) (lf 134702591025301)) (node (lf 1712209) (lf 7527082325669036064814) (lf 1712209) (lf 1712209)) (node (lf 1144045712696983726) (lf 81373255860236) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 972861642219094152) (lf 864774695835664408) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 101716973658265) (lf 6715326495137909162008) (lf 101716973658265) (lf 101716973658265)) (node (lf 1777753) (lf 9371846814931498893376) (lf 1777753) (lf 1777753)) (node (lf 135256306680024) (lf 7674728318260832927758) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 11208351879) (lf 3211559) (lf 107763280150566) (lf 11208351879)) (node (lf 11342766245) (lf 963864884029186092) (lf 11342766245) (lf 11342766245)) (node (lf 5167980613) (lf 6641611579735509680158) (lf 5167980613) (lf 5167980613)) (node (lf 876611) (lf 1044925283906158628) (lf 876611) (lf 876611))) (node (node (lf 3154255887) (lf 3424597) (lf 8781478931584518651940) (lf 3154255887)) (node (lf 131403384971407) (lf 1008913531800387648) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560226109437932765320) (lf 9371810772940340330536) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908967) (lf 129751499767816) (lf 1908967) (lf 1908967))) (node (node (lf 47832447000599) (lf 878294295977984016) (lf 8707836094666878156880) (lf 47832447000599)) (node (lf 30239992635415) (lf 6420241635954756255760) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027399313) (lf 7896107279136445759534) (lf 14027399313) (lf 14027399313)) (node (lf 16577880243) (lf 114358605185036) (lf 16577880243) (lf 16577880243))) (node (node (lf 1288081174635470870) (lf 756694358199435294) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 11585104751533025017898) (lf 9371702677753190219800) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 119311441666201) (lf 9371954913417183887446) (lf 119311441666201) (lf 119311441666201)) (node (lf 2089087) (lf 108861583835156) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 7674728321559367811092) (lf 1597575)) (node (lf 29139809902597) (lf 918841536971112478) (lf 29139809902597) (lf 29139809902597)) (node (lf 1581245) (lf 7527082313574408159256) (lf 1581245) (lf 1581245)) (node (lf 1663131) (lf 747682759824424974) (lf 1663131) (lf 1663131))) (node (node (lf 79791760605869320014209030) (lf 3408183) (lf 118760409858116) (lf 79791760605869320014209030)) (node (lf 3154485291) (lf 963865983540813870) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 9371765731446508404766) (lf 1646665) (lf 1646665)) (node (lf 7047258149) (lf 972886381565771846) (lf 7047258149) (lf 7047258149))) (node (node (lf 44531361898505) (lf 3514795) (lf 8707755006783841157158) (lf 44531361898505)) (node (lf 3557187603) (lf 1144026463994478659) (lf 3557187603) (lf 3557187603)) (node (lf 12249124497688531386380) (lf 7527082324569524437036) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1639370194860736556) (lf 8707691939896383438856) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 7896026202252887867526) (lf 918823943845543952) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 7527082309176361648144) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1531272257321074708) (lf 7527172400960118521908) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 13798732086115580952630) (lf 7674728317161321299980) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 4630683653) (lf 3490067) (lf 118757322850326) (lf 4630683653)) (node (lf 1368103) (lf 864783498371137576) (lf 1368103) (lf 1368103)) (node (lf 12953575599) (lf 7896107267041817853976) (lf 12953575599) (lf 12953575599)) (node (lf 15101321431) (lf 1044916485665652756) (lf 15101321431) (lf 15101321431))) (node (node (lf 1138699) (lf 3473729) (lf 129756331606096) (lf 1138699)) (node (lf 11068532857727317475340) (lf 918841538447507508) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57729259970569) (lf 6641602578033813061672) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 6789032397843495747592) (lf 1892455) (lf 1892455))) (node (node (lf 1543675923) (lf 3195253) (lf 8707908139066776682552) (lf 1543675923)) (node (lf 64324987297813) (lf 6715299469142098378768) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436432399) (lf 7896107278036934131756) (lf 5436432399) (lf 5436432399)) (node (lf 7449960495) (lf 972852294893371400) (lf 7449960495) (lf 7449960495))) (node (node (lf 10330573028832560988168) (lf 756694357796782104) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11511025036863824265240) (lf 8265042144118633463824) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 119311441748167) (lf 7896107283534492270646) (lf 119311441748167) (lf 119311441748167)) (node (lf 135805189939383) (lf 108861181181966) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 2617319431) (lf 3359007) (lf 101166076067876) (lf 2617319431)) (node (lf 1384489) (lf 810742495423397932) (lf 1384489) (lf 1384489)) (node (lf 12953575609) (lf 7895963155152276619294) (lf 12953575609) (lf 12953575609)) (node (lf 123709890961617) (lf 16375832692) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 112711552868493) (lf 3375437) (lf 135255903092846) (lf 112711552868493)) (node (lf 61026049777679) (lf 1008906378532118582) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311039013061) (lf 8264952085320225423400) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040911015) (lf 82472499068936) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516071190661) (lf 3539327) (lf 9076843027138708570180) (lf 99516071190661)) (node (lf 6936804533563976614036) (lf 8264852992934283558928) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510223433) (lf 7084369475098456277038) (lf 6510223433) (lf 6510223433)) (node (lf 16040927441) (lf 7305577262904345001996) (lf 16040927441) (lf 16040927441))) (node (node (lf 972878684850651272) (lf 900827138058944536) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12416524441) (lf 7895918115857467949080) (lf 12416524441) (lf 12416524441)) (node (lf 53332287348809) (lf 8265105220901695832128) (lf 53332287348809) (lf 53332287348809)) (node (lf 135255501242552) (lf 8560262105793049591822) (lf 135255501242552) (lf 135255501242552)))) (node (node (node (lf 13356032135) (lf 3457321) (lf 127554489745446) (lf 13356032135)) (node (lf 12416524455) (lf 1008913530458210348) (lf 12416524455) (lf 12416524455)) (node (lf 125907840344261) (lf 7527055295275178770462) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925349) (lf 882796796832153638) (lf 1925349) (lf 1925349))) (node (node (lf 3154370575) (lf 3408215) (lf 7969876235535350530084) (lf 3154370575)) (node (lf 1433773) (lf 918844286085726280) (lf 1433773) (lf 1433773)) (node (lf 1663051) (lf 9371846801737359360040) (lf 1663051) (lf 1663051)) (node (lf 1908905) (lf 9127854088) (lf 1908905) (lf 1908905))) (node (node (lf 84022336846697872777953286) (lf 783715955024183312) (lf 9076843033735778336848) (lf 84022336846697872777953286)) (node (lf 93694038668630720082395158) (lf 7379472327789397770256) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 712787) (lf 8265060175009817395246) (lf 712787) (lf 712787)) (node (lf 7852564533) (lf 130851279847436) (lf 7852564533) (lf 7852564533))) (node (node (lf 122606218043535) (lf 878296495940796446) (lf 122606218043535) (lf 122606218043535)) (node (lf 1548443) (lf 7084324427007554584600) (lf 1548443) (lf 1548443)) (node (lf 14564270233) (lf 747682759421771784) (lf 14564270233) (lf 14564270233)) (node (lf 115457138711704186097745982) (lf 129752305074196) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))))))
set_option maxRecDepth 524288 in
private def p40056 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48e68d7882890db21b491bc94f105548d68d78928a467233c4a68828a463006c010810e91ef252c47b522f88da139c0248486a45b0034435894d10211156215845488fb119423e522b929a233a914c20b044d489e03780b4967f2d1c59f817d16694896232869d096e11f23bac7750c41488e19b869f007a08a2910c69d09761bc2453c3bf10ea2534453521f828a058a90ec5010a39486e0c58647041103ae324844f1011039e073801101d548662b48126a42f111c8da5215928a195a906c6450f7a201a8f8c43302e207da8f7c43701fe07e2721c659128b116449bc91d123e2302102c1e1040921463208816903b179432948178886202240ac5b91027207c43142918c4e1fca0b5c7f10fe61dcc359869482cb0594009816a817b084c02386bb06aa0a4411d40bb817a003c05d479380a6120a2e3c82b0a4b003440b8814818f01f4063449d8f42201c30b8778892f19643ff828792a6245a08ac94b10a1031e23785c90dc21272044c6af0901021e10a838f050e096a002c05d00be018402d8119011202140438121018e42ac7df903b20f201641788215092e1afc37186df2166001412a8397022907fe34f8226822b04540ff818910162f9c3a28bf6800b016490790af000a000413b85c6892f016490790af042a0014000825904ba09dc1cd9063216e1a7c3618524818f046402e805f00b6016423780c71c863ed481a82f10dca045424e91e10c8e111c10240c788de048408c805f00b6016406387931f8241ec24b86e5126e47823c9c0c7010e022408c805f00b6016424b879321061b748f891eb099641da3c9c05923de1d8c7e44497892e3ee417a9082892f0bcc1788fc8818f0484043808900be016c02c80050002031c7e0907b05e20854372920f23c2096485e838f073609dc360908f20ca1a7c40e86f1213a24ac40b886d04520cbc19b8ff9028a014c0b381c70fbd031e04380850112046402f805b00b2031c3c98497241e47bc7e24793a3f241fa24bc2150dca0bc47e284d505061e4c90640c788de031c04380850112046402f805b00b2204c4a28fb923e2045483b84cb092e065c0c58c28928b046402c86e5128a47be8f086e508de24de08a81970939204e36080870112017c02d805905b648548f891ef099647ac3b486e12102421c38386990dea24a440989370e8e1fe4844521585e21b9402c8945928a47aa3c9c79304b5251610a84d309963f0c7de881d128a165c7db85191f6609dc7e38051059e1adc11c521388922012908c5c30935483e10a86d905060962906c46f09aa1b5c24d48a9a3fe22a2905c94d125148260a2819e8f27063c5f740c780ba017c02d805906d61e4c0638fb5206a0bc48f0479386d60484043808900be018402d8059000a00048558fbf20f20bc410a825d04aa1afc36c8277215e171e831869f0a4b1bc4495881710da089c15c87692161031e09080870112046402f805b00b211bc904907b1c963ee43c98115022207fc00880c723e241dc26591eb092e19f42e384850a4a18823c9d20900be0164090907b00b63ee48fc907f010e022416d82f5210647c48f784cb23d61da437090810f26421a8fdc46f23f547c602c91f920fe11bc905849d0dc247c2905c05923f241fc2e491f1a10e47c428c8769210148261b5812100b601648f0920905e23f02904c05906d64784372805f00b648248f784cb23d548261b58059042a1b9412d91e1010e022402d82f305e20a0c13b8fc91f8a20747db452b8d6a14ac2405207899e47da902d2010de1480e4a68936a40347fc49549238d7a015424247938d92001c00286990e0e1bc44948813124624dc33d87930e8d47fe4a7886ca3fb0eac5f451fb8b8a134c24b51f989aa47de36b91ea90e701441ae8166903b1b0434e80050002251437880d31262089c40e887285d70bbc175840c920f24e448351f588de125a8f5c46f0931479623791ea904b21a432c88251241217e8f2885ea3e7153c8d4c82110c923be8d488eea3e31b0c8e951ef9f7a0bc483b51ed84ba1b7c371880aa3d71b9424c51e9842a09728f3c145033147964aa8916a3c711bc24e51e1842a1b9412e42bd8e260af24a2c6c123a523a64aa88e8926b251449a4965928a25928efc94f11914776372825a91fb255447e51db90aa2462410c82111dd220e4a88882904f209c4748552920b247c482481f903e2402452c905123e22928ecc8cb122a21c28ebc70309f9475644d894b10ad474e00380010d3a11f48e8c6f1239f23244a7892aa39b07840f2810ea397085c10c840ca393109439c87f4a38f099483851b7885246da8e2c8211076049a8e1c8bb10ab254442a51c1917622664a88898a37f11c42398620a37b15fc2dc51bb86460a961528421081946e621584291ac146de18e8382879b0f340ee51b583c2062410251b38d72121a8d8c86b235f253443a41138226006408a495f92be1154461c825118546b61738895904a22528d5c813124619ea8d4c93b12b5469e17391a592b6224649d88909117255444551a3828a00aa103c1e1040d468645c919f92aa217a8cec95d10cf247c433495392aa254a8cdc42b233310548cbc459019e23040f688239046216a8cac0cf03da464e093919190aa254441c445d8c5a196222dc45d07c6116a8c7c41503d54636318842d03ed462e1d9842908b5) (ReplayFast.packedGroup 6 0x243e03592b683ff082c0ff490d8ab64872114c20b045123161d591b684870834121448f88ce123a122c20d048920063f188008ffb1f8c3fe47fb8fc61fea3ffc7e30ffd050e462814290d32314434485d918a217241ec8c5107922c648f88b09033247c40c48e5923e247245bc91f11c920c645b88309037245440d48d5922a2352424c9151091238e49d88e291bb24ec46e487f927621fa41dc93b1075226e4a5889a915f2544457483f92a220fa470c95111c122ce4aa88b2913b255444e4835929e20d2408c94d10211dc649e87708cf7249c33d460d92261832485c90d0c192426487860c9167242430648b192221832457c90b0c190fde45983f6915b22bc1fb484191620fda41fc8ad07ed050e4208142903320fc0a1400d90320032408c8110019206e40d800ca5df1b7424a529d80d64a721d2c46f07490da62378368a4a3084c92842278d46089a92cc64124b1486e0f0921aa3df18ec8f7522384de488a3c9c46d0f2547ee03e91fa8a5711b4295408988da02220a5c1e302950abe10b82ae84b3085412c4257842a095a284c4710a1108f6109823c8477084c11d4237842608da11cc2130471095610a8254890711b4241448988da122224dc46f093516262398588846b084c11a420383c2080a104c1e1041108060f08200890b11b4242448188da120243cc6e110f1021e03d80868593085c164520f80ee483a906c4492419478603f91e0924711b449151c98c4e4722976c52909094bae015868904b14ba60c1802aa5cf0a0409880b6a5cb0a5c971c1370165091e363820d2592091a948c14525214b86038821505020bc412c52df89a247aa96ec297026202ca96dc07323c54b5630683f725aa244296cc131252d4b5e039920b8dba47aa43ac6c510ea482c92a51bb888a46ea42dc85b07ee4b5648f88b2a5a70cbc0b348cf9232195243ec8b710f91c2e134870a90eb08342338875119e091c247836b0b4e067a968c5070a690e1e1c3840c91970124273927a8ba7174c46552cf833e008408852cd8d361baa24bc62f092d49be134926e9203183448085b8a59709a405092c9a46a1bc2366c3750d990e4610a83910dc6095a12dc21504b609641c382ea8b871b842e152c7923223d64a888f4a3bb09fc8ee52c580be1bc493b92c2a583470c229477588ce4b020a4c7750c4205242c452a9841a091a385c20d0d8e4aa2164c70b05910e6e08d809a84bb01ec10a839b04b9477610a91dca58700c40da809ca58316b424752bf8b6a4af630689019202252c48651dd871e477295cc69b24a924c641889310ddd49de49888309293073c95c492580fa49da43cc46f00fa172424d484b80ce21e23cec6d7093311bc039849880131b24383879d128225244a788b7124a212c33d8009030124ce4a78932a577074495cc045017148de35792369273190433248ab92aa22ac1fb4847908e24e4416482f88ce20c441788b7122a235c43d848f02ee4a72955c5ad08ce099c36892ab256f0dc494e52b583a2011405a52b388de1b5c26e8498a56308548ee52af8f620e8a956c1c30171121e2368486a5574a3c2474843929a210a954c371048d028610680a0a54f1c1c38e52a5827e060293bc6d708de136493b520f85e2483a951c6890d1600aa950c2db02214a3e94788d4a42311bc36a84d924210b2617682c9018a0aba94fc7a10d294a6e4a789250cf5490e10a825a8e8f1fe43a346cf818604bc08840a18d9e490a04fc09f00020282904c1c5241148de236929a91932154430479f855a10323cdd237119119ce3cf86730f354a6e029929aa53b08343688246810f1b64043529b89ca121a94cc2f3241d4a5e0e9829701754a5622792938c920812937c3710676229c93752878d8e0dc49379235250d4a461ab8166a51f245443d528d91aa174e2e986eaa5171994944c6190a5d14b6169852d01c94a1e34c86f08ba7245449742d185a2493a2e8c5d10c2e174a8f2c07f23c9234e3b986b90d291b362328069094a16cc36688d303014a1635c922ea36711b48d9528386fa49ba469d26d11a51b3636685b3091d4a0692a8061125e49fe04e927d922a20ba93dc1cb00de02e21d2c6e100e6126a1d1c3a308020e9293cc043025a19a2911c20b244549be106926ea4ef171424d52758026003c0cc5273801e066a938c20d04ce091491c809ca4df1b1c0338246892b11bc24a4879841a04fc0d48371048e060443c926d9272211a1b4c07909310d961b483fb06c9477603f91dca4d7062c32385ce8b87170c24a52698c1e499e2248806834306847f981b5212106860d981b91ff506760d0801b0339484e3d59212a4cb4994933906904da424a933c27104e6417a932cef51dd609bc77352638426013411a5261885a18c490a525fa4be3fec84881a9207d497e92f8ff303623f8292fc1b7035640da92ec14502c1496e2ba85fb0ccd49661fc8808910b24ec4424889918a222292bc3010221495636286f0a4a70a7c17352518d7a08f2927c0c301c13e9e0698fa6a49b2f645ea83ab17ad492e222839ca49305140cd4931916e24c2113c20b00720ae4113524781860442334c0c301c90976371825c8ccf19a43078666916b0fdc46288b4a48b2564450c94b114124fe4a7893ea4870dcc1235241803a1a5291fc46700d6123a91ec323081948ee10a86df0d29)) (q (ReplayFast.packedGroup 6 0x1ec8f35453883a1182a28c78b06c1513e44982e6a89b0f54230544b8d6e08daa24c7ab100d224e4338892a88f09041705445883a4f22a21c887104607baa20c41f27e950fe3978290a87b1d14400543b8ea2484aa1cc5010a3d50de2fe8666a86b1904a19c5790cc90936126924aa86310bc3fe53d98ae24f62a17c48b0b95507e212941ea85b17f4a0a542b90421542a14c6190a69509e35a8486914b22941c154258a02146aa11c6410cc550864508862a83f1894a06541d8dbe095aa0dc9530ffd23ee42e88faa833110c32084610f8e201aa0bc241070150562bc8666a82718949f954118a021542a07c8911145503639887f2a35346a42a8540b8c86485a420c31d04822104a04c89105c5501621e9404a80f10f420f9405879611829f0c44b27c1500e21d87fd233a07e2a00c6e109294fe631c850127f14ffe3a287fea7fb18ec0be848d23e607ea9fdc15303d54fe63ff88ef0aa14fde3a293f10f2e241440053f58f161fc2458c8b112b94fa606b93e8a7e718fc2f88662a7e318e424687970bb64fbe2bf85b4a7db1e5c3fe53eb863a22aa9f4c47727ca4f7c29153e7a7be14729f2c41701ae4f8e0ad81eea7c3041c8804895912a23c29efc8e310b12416482895ca7bb1b8424c53db8d7608da9ecc5090c41213e42a884ea7af47541a453d580a208d29e9c79107414f46410854ea79f1ac411b53cd846e08d433e800f04b14f2e03e91f4a79310f41e48460a433034c07981f924324f1e41d8864a78b017c25886d1013a48cc24753c3967603fc59a53c18d62011c11c52e789ba4b9a9dfd37b06720efa9dec1b326ba21b404f51a380ea468a9ddc6d104894ee634f8033105620a48ff91af03fe08a49828417053e4eda002c09d000a027a9dbc6c700be4c14954831d08624eca9dac6c726614ece41f888d05cd4ec63208806a75f01e490553ad912a18329d5c6c70de148863639220a75322ac44082c092ab20a442191af105608349ac8371027e19d4121895502fd4e4635e93908527014414952d38d524b4a9d3c04b02d14e9635e805523754e8e02886bb06ba08ea9d0c62b0afe4afa9cfc8ff0b69120e0278482a73b1af402a8488a7371b14259803327331a7c2e0470f8e1e0aba9cbc03501394c1e93e9306873700bc02d839aa72b171426691b6a7270a2c1aa823aa7230154243538f805e1b0409085c19262026a2dfc5c10b7e18829c6c2f10d9d4e2e0dc809e923f1abc270891ea71301549a5538780a646ca48fc04f123d4e1628f938391c624229a5c27d26950a4e14986b127030d4c11d537f80fe481a9bdc33926f54df6354847ca6e31b5c9b8537b8d4e08a2965c6a925954de6282871091530c8c1d043bf91520efa9bbc6cb04894dd61d1837119c94dce03f825aa4731b2c02f811f05be026c91c8244a6e313541b4536f826a04429b6c07b26954dae9b4825b0cfa08ec11c834b058e0bac206838b04a94da6165835104694d9e3728258a6cb0b1c20642d586a20b529b1c0710171489e0e59226a6c3474423e535f80da04b4061904aa6bb00fc19b8228a6b713c4023829524f54d66033837125514d5e47b890aa6ab4cec4955321a64202da9a9c323088a0e820c2c60f0b9d037e06f8532829706140a5535180de072405c534f852a011c038934aa69b1ac411c42d585aa08d29a5c6d90d6246ee9218259047646ec11c53498d7a08e29a3c2cd04714d1603781c901654d0e0238234a6831b1c99fd2230d3e481299ec071050202ca99dd1ff04514ce603984dd016d4cde8ff892b0dd94cd602484e9016d4cce1d481d8a4f3010434f86ef1256477c8ff847d2452142c1589278a6631a7c378532f85ea1b3a969c04125a608a2982c6c704d6091229cc05f04d64b0a299c5330c2614e2950d1af20964a740109304a0971b4403591af25420912824d0490b5a412a95bd2b7250d4c6622383a0a44b24ac8ef855d244905fe09f81a902fd1dd634e931880d301a43ba532d8f061a52995c88510814ca632b9327915e2462992c80d24c14c8e1568694a64317fc059531f8a264892938d2711f6d4c7631287eca63721548c753158d321baa938d271262a3eda98cc5d3250d4c5e1c4819e8e17019c385531580e641942a291e30dba41b2971c04325c54c4e4598852a62310fc230530f8dba478a986c92b0cd54c2e22793098c92081a983c92f0cd54c161b5819ea6071a6c378528780764a1a980c54320c932b69808cad02e236fa980c17702e6325a97fc3f9074d4bf602486af09094bee29a92f98c321992883c4410401412e2d99106a09341242d5904aa5ef0a2403880b6a5eb0a0403890fe8deb1a744a546f387a20e8a335c6f50cd61bca979c643040549c69389064a5e301c414080b6a5db01cc8fa52e780e64652972c64904114b767388620a597145423e52b99f6e04747b652b7a39e4aae34e86eea50f145491252818fc21dcc3ef52718a86418a880c643040d43fe17986df04b143f687e9101094243fa87ec4b5095243f290ec69d24a947b634c86eca36f1b9424d51958dae126a4aac0f90a4905268df814884b709fc12d495180be49c24a7c4b32501253620d919492971b1c965493d80d64aaa49dc269250d249e10a91ec923f11b4976491d80ee4b9a48ac04325c9244e03692dc922312bc95c42d1825e0b42469c46d11a5) (q (ReplayFast.packedGroup 6 0x38ec7584409881239042ca8e348813165c2cc8e9a83c7078c2048df90d5638a26fcce011c32381a204c1e304be39fc3b48dff04be003c87f93251c050ffe0f1825f07fe10246fc8dfd0d6e39fc1678051046e0d8c3e78dff264a38126ffce1f1c0e37fc1348e009c0b1da46fe825f1cfe003c6fc81e321fe1d9c701ce091c0a380c74682731d59381674882731d69380e2a28e2704e638826fecdf903c637f47008e190ece381a6fecdf91bfa1d9c7144dfd83c61d9c3554df98ed2078c7178dfd0faa37e26fec25f03ca078473f804d001e1d747278e5e9bf3097c6fe93251bf243fc7048e791c3a15147224df99bfa01fc7118e051c06150c6fc4e239c3a388c2a18e45a0ca09c47564e2f84be391473f804d1c5d39163ea8e249c67045c09e4e2583c638ca704ce051bf215147044dfd9c4a37f47034e339c6637ea71ec7d30fe1387671382711c39388e75182711ce1387e70f8e229c6739241388e589c533a3c1388e6c8d5709cc3554e259c4a3a241318e769c4b09ac1388e689c473a3c1358e7c9bfb37fc1328dfc9c3f09cc1338e889c3309bc1398dfc8d57381c1368e768c3b070c05944058d6e0b5c11c41e38ece078c12f8e4d1cb209bc30e41e39c3e073c0e984050d5608540f18e328d571d9c35544059c3e07240e9806d00e201cc20286ab84be392c30ece3d1c91101630d861d0b9a102c20284090d561f2c17c83a71c323a2c7128e231d523a9c74f82df06fa16bc6b24e25880a186c4058e5d0a96389471485ad06fa35943a28dcc9c333864722854b1c8d38f60238e7e9c3f387c0078043008a012412f81e503c238f43ae8e5f062e393e1828e53021a547271ec13b017613b4719ce551c9e165c7154e1f84be387c97180b31c5f0c5c72f4e1f922638bc03980711c661d9c73a8e3d1c3e150c7378e809c3f389c1328e1e9ceb186c30f86150c3a4194a8492dc9c97392c1328e589c7b3a141328eac9c67097c73f4e2f827653a412f80bb016613b4277807129da38cc73f8e2f1c7a165c73a82651d5d39be75182651ce138f673782651d3138be71e82651c5d39fe16794589c673a1c73f85971c654e4e35d9392aa5b21b491154fd8d7253f2a95c2f50225549e30f861503ca039c070804f0a5d4c961789324aa4b098c04d52b78d9612dc13292b6aa3f18f40fc538f8d3209ac377532583ca07849924e5f83ca0784a8f8e5f05e24c9603b81169cbf1da4a8f87670eba4c9418781311bf6383472e8e591c96394c262805f04d64e3ca8c86970d3639241aa8e5ea64b547c3b487670eba4c94a9395251bf554a61329064aa4f185430d86651cca383472c8e4b1ca6395413581210ca22dca992c6150c36199420288090bae54946fd8e0d1cb2392c729826b02424c92a92c06d23994c960f08b4d16ea2dac5b984152649548e8d08456aa4315dc089551f8ed2394c3ae951d9c36151472e536780fe4d9aa8dc8bb08a55466262869f04e24e3aa8bc5f50b9d39e673c82711d691b4e06b8b6e8d57007400f86d30d55545628888b2aa271ea42e5493d896224f2a88c1af0b5a4f12a74c6b50092138ca7454dfa9be393aa87c4a5243954361e8818f0f620e82a85c4d1275d078e0f181e508da012401555098a863872a83cbbd01ae2dfaa82c6c509564adaa81c1510a4954063c18778a9ff1bf48fb46ab8d56102430e87090d2a1f443e58778a9fb137c2404e8b9d163a042a58e1ea9f7393c2538e509c77166c2ca8e3aa9830144a6054f98b4e123aa7bc5d9135553d606b8b76a9e7137c2938480a73701849cd448f80c2123aa78c35d02d153be236846f09f153b60f18162a9d71ad4a74c5270909539e25b92b6a9cb099c0dc809ca547078c0f292a2908f211c0c054dda9ba089aa71cb7f01a234f2905c4d3241553868d88226a9bf39442528e58a9bb21c493e8004a9b718c4a4d52a58b4e0dac02e81a72549536636c8258a9af49dc95554d5815e1c0427b54d3885a115aa68c17303e90de6400837905c5533e37294cd80fe4e921aac355046d532e06b81eca9931c943958694a98f156c06b81ed27be50e2a62c6470f62065c2e748bd914222f2a61c62f0fc622baa60c35d291d1e3e39487230d291e1e3c3878f0d2952fe047812aa97b111c3238197040952ee315862f1bc152e62238189040152de323818b040552d62a794b39042240aa58c64703160812a57c447032a0802a56c72f0a6d52aea4c94a9a3b6195aa53c5630c5a5296a4c94a3a3b61962a50c0f50ac607e442f865aa93f049c41ec83d12415276049812aa93707e4162c85f0cad0afe16283e7057d526620d80cf03d9525e31786311951453e8a78f35094e4592a4ac4b9096e3d0a8b0d1551e5213148b054938afe17742d054918826521a885cf09221609ac877548f8d7608f2a46c6090a1a167aa45c44d29131ea43228806a90f0a7c16054858e5e14baa41c57f1165520612483a2a8fb1d44a3e547f8c8251f62268808a8f7189449c547981fe51de3a282e6a8eb110ca3254738c4a1fca8d3c745234e2002a38c6e304ad506620f862528321fc2a37c045016d51b620f93c8a8d70f742305469883e1fcaa33c6110b9d519620e83d308c1518e03b8254a8c310ec31e87fea8bf226c1a1545d88861182a2dc645102d516635b8238a8af0b9c44a8550a8ab0a7c9d451e7871e) (ReplayFast.packedGroup 6 0x33c2118e69287e56ac389957ea39310543c591c91bea396c42a88bb08a60ec49fd530982321e2c21187f10c4e571407386151cd21ca4ad88853233e5344738844f26121e848e59538ab8b1cc4734422f8f1a08bc1b24e4f81d61d2472755c381ea4712ae0c8e12871181e2b3949c86ef467c07983770c0e07e2adfd56b1cb556f64648e5aab7746fc0b555b9919253b2adbc22d06c956d642a95aaab674b0472d55b18c4e56aaad7c0f51e9954beab28452a9a30464089952f29a203447a655ad882a114aad5c4151cb652646a355a9882a396a9ffc63927fd569e0e68204ab4b1c0c3f055a38ace11dc29155a19172467ca76559f885a53b2acec85508520ec4a8d559ba33a07daaccc2192a9d50a63079428ab2f0aa42065595884208c43c6836086ef467c4458377115554d631e9534a5d3046418c4187830e4ba2ac9c48d2155564622780ed2611563e3c68364a38b4714432558b90ca218c410881f2b16123430485bcab1b1db437f8318ab171584246854eab13114c8d081f6aaef22744458241076255daac3c1df03b201bc05b5585886e07e21c2c2e107e20e12aadc10b2ab5560e81d903d0a824102a6ec0f3086e5372ac0cfbb28c641d2abfd4912afb221442c557b8ada1ccc3b6557981da3932abbd41707e20b82abac207018654aa396c4210e5a08c416c553981d61d343a48e4f1c0e54e2ab9c07b04b155c63249216aadf112419186fd093a484c3d5954b0fbe48343a4874d1ce20e7c1d085ff1c0e48ec014819aa9a332d431d94d0aadb18ec8f8556ba3861162a68d4d1196955a607a894caacf15fc73745078a0e54aa493c92700ee4c22ab2c8b92ac7467c8f752cf9ce21eac967556188fe4b6a205c40707fa102c991555f989605f45f0555d880e0ff41b0555b821200aaaaccc2f1b9605cc64e5557864e1de2aaac031036609cc4a7555386c20d8c0288238aaa334bc1d98c06893b0c9c3c2849caa9f0c94015554d95c20ec4528554b8f1a1f62a27d1ef086e513a1bbc2e106ee07caaa4c8e328711eee8cf81f88f6b1eec3da5527a5b6003c02491e309f5187e30a861f2a4e14d2aa3d0bd20ca099483d55459f723edc1328fc4a647472c991840caa8703d47425541885a10a464e553f999233ac68184291d5154f6026934caa7710aca9d54d1885a5342a9dc4291acd54e60128110aa6f11b423784f2aa6b03cc0fc553382fa07caa98c93510dd54be07b80f5190554ae102820700ea0442a94d52922414d96210834b26c94b3e324844f1ce2081410387a900ea4b3aa8ec021033d54260908efea9e7177481f52db89fa4b6c27954ed81ea18ec0fc54eb8e765396324844f10151d563aa86948f6b1ed434a54398aba50e2a6ec63703f1534607a81f8a997467c45c8452a98f1cec07554bf888e1032a5ac16d03b152861548710a68f01349a3547382fa18dc0fb546b877a116aa2ec69528065166127839ea8071e943d78694a7fb0b9c44588b8a7f70c24685531986464c629f6c55d01a652fa9e0c74b0e9e1a529dec3a908a525560338954a77710cc9fe5219886e48629b5c27926d5125e3f184969c9312947244e278da2389a9c7c6c7271d4e6e31694a0a72b106ca63538d80be53929b9c03929b94db6372937284fb09f49b64e758c5639d298ac6c1262938963538e24a6fb107ca3553698ab650e29aec63729a14d2631394aca64b18f4a01531788324fea002c02f0009488613492208a73131c29c530584e24e6a965c03925954bf60a393168a5b013c29647718fca1dc2937c1a924dd4b9620d94ca9d4718f47514e9f886a3a7a734c4231cd14b8e03b938ca5bb04d4a9543558d760d52969c04126f94a7e03593baa3cf107ca2e41c5838a479a947c62528450b5602682d4a4ff0a2c9b4526780fa4e522e1c46f0b850b4602582d0a4a3110488042d78d6e0b5a71ac6b91c69490602a9348a3b3107ca3951b7852a4f0275ac4e925f93ac603f91b69d5f01549284ead888252c2754d2c129953a9e22b91c329953a8e21d87fc849309249254e9f8c6a4fb274dc64124cd3a66311856f0cc13a5620984529d2318f48cf895303ee0dd43fe4e8f901a18bc32b4e8d8f560e82745c62b0cad3a263a880ea902b20540fb4e878762116a742c1f9278e04a2740c63702e607da73ec5e10cb539e632186649cef195c14387fc9ceb17648de4e718c92113c4034e6f8a021832736c189088e0e72734c78b0fdd397e20f844128d51ce639c82909cb703440f64e59889a1d444024e558c76201c40184270e7646a40fc4e538f4e4a7a727c44f0c9203ac403874d253d393622792e49c97011c1468e7e85af013416b823c9c9300d434e894f0d8a1a7492a8929245617742474e478c6615fca5a85b69c8b00cc34f894e9c83017c9824e3ba3fe4b4a71ac053091138be274879c9c5301bc0a281c3033d389e034928f26b1389619f82289c471ad4a79435585160d52710d2c90489387e1b882469c3b01d408b4e058d5201047024e1980821aa49144e0984fa1012703c01f2481381623e91d92451380670081b324fe21c2701c6a927793806354935c9bff056c0aa8b3c9bfb21ac42181809bf31a749d546ab8d3a11f2204c4cb29d51016026840483c7396c3b381e287ff014473f41e39cb6389435b825f059e078c1aa83ff1cfe015402884091d2a)))) (q (q (ReplayFast.packedGroup 6 0x214c42c88ab110a5972b39c23f05c559761f8833105751acea5c81890d6639b2b2dc43b29d90ba6358823a85cb0ba41f682e4ac971ec40c792af26ce57cab14c21d2c5122f645e88c4ac13011c0ed48bd917a114aae6c76101d5572e20c815b03d556c62148456a8e710cca39553f90aa07aaa10c85711360d0293ac17d0c6e0e0ca1081f6a383114c8e083428eab226c431443f887e36441db8db8887f0eb41d88d9a880f47541a2434d8026006c05942ed80460054071424d849a424a116c43f080e0bb4ae2822c864f09947bd422d8646108c3c583c52b960d8c1b08249045a487a176c3270f1656c43aa840724ea112c0f084232b8a554473487f12b9a183c103964b07520f643b382ed05e23dec2068f6f069a0d2c7ab8f6d2c12099420a953eac97101c3c584232b8a554419395b12cba0c049fd4327ab621d5419355b1880e49d4225966eab5b232497252758f161d54b2d843f0846101cae295510fe2573418093fb24ea5504ad688bb10aa56c293ad3fb1ee20464b2596731d7649d47b55673994e30e40b88db8ace30554763566f8846513221fc755087e0c9eae283271a72033c1ed878b08465544b3687f11cd2376c2958dd508ee3dca3aac1192b8a1c84073443f880e10fc9be47538ea61d52b36c78b2c4559ae1b1805106c159a600c800f01c9599e012801701c13a4621a8e9110a5599631e843b03ed598e21d8e908087010c978551f8876547ab30c48d2159597e2ff84fcab43568422946bb8d76011c1af565d8232039cae68f70a7f74fec6dc8c39076a33d2b2dc305080d59662148452acaf05dc0b88cb892bf257c3ff437fa8420dfa35dc35f0d7608e2a9cc5ff2a7159563cb8800832b1ceca304191832a06440155653886653b21bdc4350c7a3a8c1bd81f6aca3108c9fa564f9dea3ba41328ee6ac9b113caba5649801e0442ae6c0cf01a2351a387c0c50e1d101e203964907b25732b25cc39011e33d2b24c3d5080d56ee31382910e4e56eaabcc16d2af1591e2098458ac8b08fc1ce564390c6590608a81bcabaf111caeb563f962e2c6c01554498892512235dc35f0d760d8ab1ec6c70dd958ee223839eac7310e407b87450c721574b1bc50128ad52fe19194beabeb18dc2ee95f4a34f18e48d3563592ba2002b16c6fd0ada1db29e3d3c7024555463139636880f58b420384230f16571408c87ef0fe21c4c31380e72c6234e453f8a7b1a8e0c9c0688f710ece58d4aa856378e5e1fd2b1ac7230e52500c3ec440788461e2c3f787f10e26183cb169631080e58ce3ae8816ac63106c067829f2c5f5264ae0d57d0581101eb16878b08461fbc389943f2b8a353c21c95c110c257f420355c1ab8a351c06895c0ac5b1e2c21187ef0e2650fcae28d171afe033caa4d549293156de0af95b6ac5701d40cc5629819e589e14f82baac4b18cc47488fd0aa218242dc56238bfe588637e87e0ac3f1cec9095477887203dca3b561d8a264b4ab0dc647032e0822af5c55d12993c46411895c8b8f171c04e437786ee214a786d57d05751aceaf583a08d5b1acc356876c9e033c34780826f1e2158663a68804ac2f214c21c919f2a69579eaf38eeb20ea09ac849561583be07542fc81a2ac271574b065611a386115ab07c57f102b18dc40a560d81ee049ab05c713287158260aa8c38909f213c0e05607926a24b2b02c4152c0705540f5424d84ca41d20c6c18d049956ee73880eb0c921b6cadd560182aa524aaffc0170052058aafec44108c157ee06881e8abf31d147e455f78f2250f23c2c5830f461e14aab55f58afe20521b9d08906e64262af9c5f90ba157c62528f2aabdf0c8c1ce55ed840a01d41034f43808602d278acf431e2957ae371807704b1566e31b843b1d3e05f4acd55e9abd209b4133905cabd33ba41308ee6abcf579c13482671de9579e83f82731dd157962fc95ceab6b10e4ada55e3a2323c5413690f0ab6b1d1431c95b5234a2002af0c3230f560e7aaefc70305395776037819ea83b5074a388804abb701c4921484d913a2132aecc7ab1ce149d693a9344a37b17748de55b58e8a56d2aebc7b1032e0e82aeac1710705574e31e91f0ab9f51c48f0825500f617427a1cf0b04ca3d0aadac0f705d156ae21483b308ad5536068866ca7f74fec1de83b319d54fee61783b117e9249e324844f124d47263de880a880f31cca9a8d16864f0f6cae293fb064e0c8c18095ca864f4724ae293fb0e4210bcad595b510b220e445d888511c656b4180878b1cd21ca438995cb2a9a08642008407064e1e3c9e086f70fb21f8437185ff05f2573c07680cf0246049c15f826d0aba340aae8c7670fc14feeae295cd084650fcad5885911c61e2c37f8e690fc21c4c2ff95cf019e4fec6bf95a31af1573e6a38d4101a2568aae6d5c525d1572e211878b1cd2554e3949552ab8f1c4c7344721884650fa38fd2c103cd19b6390866d0e3d0f9e1f384528e4b1c949bc54d18db61f028e4d1c929a21e2cae38d4f019e108c73487f10e26189cad88df52a93552442c55c98bfe5692ae3c4230f161fc4307947caa731bf427d54d185fe47261ed91c906461e2c211836306c205349848d87082a07ac42c88851cd21fc438986271bea0344a4882cf1a9d4c263d592690fe14726a9d878b08464c246e78d872392353c0678e690fe21c4cabf95b0a7f7) (q (ReplayFast.packedGroup 6 0x5e0e82f907504c63baabbed77d1e7d5e062278204ad3b55ac8c7546f8bb23a2a82dd17110f24ac482d8371224925764ae9430a3070fe41fd88791d620e7287ad69d08a543beb72946e9e1343bc7848f1f04c23c4a877d0f504da099c87750f5a1ea098c88b5139a0ca460c19c9138aeff3ac43d892b0aefb4424136913caef71074b978460aef307a4bbbd1db0ca95dd620f87ee8e8f1b243a354938c56524c9638654aee70f74b115771919207dabb7d31711923a02b7bc78b2ded5db620f943eaed71134402576981fe46a2bb3c41903d55d9603b94d8abc310e473b55c98b965d52adbc3c52bc155be1ef95c8aa670f14ab74e4584e2391239bc4250e6d4ffe2199532808704dc02143d787ae56da712c43927fd161e01e8e24865b0cb42c353b784d64eda9dcc26b277121d60358874aa071194a81484188622102950c07525415d8e51085e113715d862f285e718655d7e21a8d5eae9f1054ba7541b8c5e506c32b575d885e10ac2148d68aeb7106c0f65759884e1032babcf11231d5d562f285d916115d4e00c800f01d14bae10a92eaaea34b94693574fac2207b20a5c15d02955d3631786310c5632eaba5c6b909115d2607996f2ae8f18bc3188b60ae8b10b47405743829a0752ba0cd5f1ae6566c6b7558581e65612b9fc9190cb15cf600c800f01c15cee60485eb1a853c6678b84a51e315ce62f285d919f55cde2f28cfeae335c5cb8c57358c5e390ab99c4151c855c6679297191e755bde21187f492bb5bdc4ae541ba836245ab98c5e51bad5cbe20083f906c15cb6317842f1c855cae49b845aae5314647bb57278bfe13eab92c4f708da11fc34a5723885e125a062c0c508195c86608919b180552fe0f094be9d4f106c753571f809e121ab8ec41503d95c5eb8b9157094e45b2b8dd7171e4a5c662528f2cae2f12cc25f9144ae2b2f1c2b28bc0addf179c5a0414b8b0a052a875d0eb2dde2db2b89c92309021e4c35c8364ae234684b23570f9bba03445dd570d8bce176461b4ea988363aa273bc62f1ced5c2e313852eae131ca43978488ae0f084c10a829cae0b035c7bb57039de242f4855930520c95c065a792e516b50c969728c6a81bb0374015414b864a052a867c42d08b10936126905ea1034204867826520d55bfe2b48dd0adfb23d42ce56fb90aa4b9288ad16322ea12cc79951058d6a1202879cfbb211e04747b84f079e0e43cc7bb811b1de143ce08e811f1d7543b60398047016d43a642f81f69e0f3f047a681211d850b1631882c503ed3c0e06b8b5a9e033c1c8748f0304ca09c478050e99e0e09cc1348f009e073c0c13590e89e0f3c1c876826104da3c02876d11504c63c72783d0f321da099c78350eb8ad615945b74f05a20a3c1413282711e1d3c16782826b21d544168828f3b04c6448ab7cc173207d17de0c585f70b99553e8e5954f08195bde4728658adeb18c4216865910be07e2b79c43729b5212e365884aade315ac2b48d74addf15a467c54178862505aa4dc631085a526ab76c3bd07662da2b75c62b0b69547600c951cadd3572cb73c8c928e55b9600d800f02d15b8e97291c32c8d56ee22795baa1f343dc3fc90f8adc310bc2168cbcadbf0a7c17156dda482512cb42d2630a65078e30a968503c55b5e9eb95caadab056ca1095caaabf0c74b595559aabe5562b5bc4332d6d380601a8e00acaf5aacb6a8694847b1adc11e562badae58aaaafd6572abd10fe21f8ceb19be0eac67a422f87b208bab6dc44f2bb252240cf48bd885222f2b24c0112c915b66008800f021d5b5e010801b02195b56703802502191cde39b96b18f121fbaaddc1e1239656ea1c1c31d08320a7c21882e7111a223c42a8883114207bc15d8337070549d618e843324e9595631c80f72d61491621a87972caa4914a0b53e388324f8ab69c3df03b959d610e8cf4866759d419981eeada31dec3f656cf886a5952a9ac4392a695b363bd8406ad974f6ca2587eead931ec40cd56c7863a101ab62c41106895b0e1598340ad8310442098d22ad7f072c3ef56bd8ef61f5a283c6190a0d5aee2b3812aad73055ca4956b790c62284aea5639853e58e2b5ac4330876373ab59c29f082e20faaeac31d075e5752b58c7452d2d5abe1d78344878f10f41e384608e73109439c55bdab7a53b2a65c3ab29955ab6212840c917b0eac45e44078832101cae556ab80460074086564587e20c6cb2282e0ad530ebc1c153eb88624faab53c8591076584ab52c41902a6508498b4343863a0d0a4afc42f12bd161e2c38778ad473dfc7ba85411eed5a861d78340acab18d4b2a55bf882a56fa8e0c31d07564702b4fc8552b955a768e195caaacf18d4ab3569b8772584498b56998bf21ec43ef56978a0215742a8440782b6101ab4ac16502aa3fcab49c11104115a4639787ecad1f10a42178dceacff216441d967ead1b02c40ed568b879e0e7a4a8c4b10da22542a2fd45f11595a2623684712cce4d22b43c86110aa079a39ac6270e694d7607a935cad0b1c4ca3451d5a3aa079a39ac7352d071e243f651c988924722996c62705221fc4393873526595a061fd83a0ac3715fc2cf532b888e586a199c33706664cac15d5675882e59d2b3fd591024d57ae07b95eaacfb226c4565641ac82215ab3dc88d28ed59e61d58dceacef10a474a470f881a0bde17b870eaceb) (ReplayFast.packedGroup 6 0x2c0c4ce8fdb01a23f627edc6670ade15e400b8025283e03927ecc667042215e42ba899d0aae11bc3b18fd914da25347ba854b1efd3f664ce801f004a0bfc0888a9901ee3d3225ac01f002e02d418880b8852b062c2e64211852a08443b584b508de3f6425d90ae9fb311bc236909a896b11b425184af21410a56108829508de128c25a90aa852b11bc2368211213a12a484d421188da3f6c10891570dfe0a52108c2950dfe3f641088fdf1fb61d8c8ba4fd99fb6129423682111fb21d8c2a5915aa2eb152c8c246218c8618828b7c44b2961084600f821102660a540129256a1fb11dc5774fdb88de42b214ac0170d060a5411c801f0422127c18780b6852b11bc8568017003e127c10880b708da0a5409d9156852b005c00f849f042202dc23690fd052a04c409b87610ece0c3ca0a853322f229fc53985651fb50a5624f8017003e0a5410850fd893e005c00f8211016e04ec108846d21fa04dc3b0876722ea0ae48b74fdb8a963f6a8bacfa309423e8287ec46f08da43f48325157a2ae45342529174a2af12ac2509156a2f345e4250915aa58f4b1c2cf57e7ab962b42bf2c17102ee2892b8bd7170962131c25e9146afc7128c2578f26aa2717942ed8b26a28b1914a894f2581a229ca108c46d1e4a451425884a3042212bc3b58f26ae3712ec79751459e4a08448a2846f08da131c25e876b228d4516237846d1e4a084479084bb0ed63cba792cf25228a11b4237876b2e2d4516237846d2e363cec3b58f2588de11b48a28f251e5a1284799514588de11b4bf184ad09724512bf1c46f08da45342539162afc311bc23686fd0bfe02b427c57df8bf249aabe3c1731fc146c622582068edf150486f446381ea28621b9d7c708de42e4bed84a31cca433214ac13b016d002623790b92f8e127c231801f002e129c25190c5219a3bfc04487cf0faa439c87290990d4a1dbc14a875f0eca02dc05c927b21c2437409981a5208e3f3403183750b66002214ad09904be0a54144907321120dcc020929d23624deabeec46f08da5f7484d84ab21415f7625084b7215d5f6e237846d2152128485c57c582aa3fea108c21108de11b4be255f1897e57c2be2d7c51e4212a479157c5896a128c7954211897a5f12107c20f042220fa8aec41d22b9164e2c988b29ccb399486254658aee5192a89c46f08e6544abecc46f08e62894a898a30a7cf03449f357d788de11b438180b109f15356237846d29a95f5642b88f70b3d5f4e3168656afa310bc22b57cf936208b456557cd8aae5e8abe5c56312e15f2642e8e6e9ccb399432e865f237d5f1e23690a8af8b11bc23684c30962450aa9bc46f08da15b427a51898ada54da8b7c46f22ee46242a0916e92031bf405b45d3897e1a74480438ba50e12dc2e9438787160e1abe1c15517d15f060388948af7f046c04b57bd80b6047c262809aaf77017401981ad04da0272bdcc6430cc55ec602491b280771a8401d50bbaf62431c85d84ab21595ede7e18fc10ca23f32bdad7b5207616bc85b57b58b5a16ac82257b38a863f2a916c13f24595ec6bd890bd095e42aabd8c4c1095242babd7ca2701fe2a82bd6c62522f5581e34c86eb2c0e19b2788cf111c491c6638c892a8c3b01bc30e57ab84d6017c71057a985b63902bd3c4d7027643b2bd2c92b12661c6a90ec5d300751dd63628774a39f4c7c8e7921ca8cb1bf4279403b80765192bd1c6fd2a6d5e861b585a71c5124064958929125e477c915927d12015e7e48b979d91d25952480c6c5006a5e4c247847d0afe18cc2808900af37018401881b301390d361a68166af33151c459538180a24e02bcbc4ed03a25e5609d80baaf2701740d69396a4ef19ac93b9396af2300d498f471992661c62bc3cde10e8a35ba16bc35d05ad5e1602682cd0cd304bc334577f8d32253aa78c05529e158d601781210135578e3639302a8cb146423e5397897e4e5a9fac69b0dd94ab62e293caa2f7107c3f8517180e2011c13d80b68b7f197c2df516b901a50c28aec3d526211ac6358828f059e08da38ec70705721c72710c6c71c414556b27827104d64172433c63d087247bc3a288672c69452e0aa96412c0544e621686311c85416e07a85632de93d26211862527e93cfe22794649e73110c4034f318c8611041024f2982e247c41d796429e17098471348a780de0114956486d90da4dea044c6ff01111266453929c8113127c37c86d50f92126400b800f002a3ca40248f0b2efe09649218f3128061d943af82ad26f20222785c7c92f0e1264794805300921f0c3e58055001e1b548a5876b22aa0d9424f8f31091621e424d81db0f622fa45f5913920b6130c7a483391e153cc67988f3922e212b48bd4f398962130c8b54f319e7e3ce42548f30a2ab455479f81b71db945560dc81b3205d452eaf1826704c23c2a794c499001e1b5424f87c90ed647acbc2916b229612d48b844998f921264bc8876b22aa3ca479f84b51e7145568ae84c3097a45528aed15d097245ea24cc7c92f2212643b59785af0a4574250917aaf0b122c254978489335e443e48499229645c425a876b2f09126636a849f09315e4637c849f090d5e3e2828534af1b28f451f83ab14755e2e03680b4a66b1bfc99a553d851e54f2a92c0332a495e261669240aa7b0b34a9e57878f96426291fc6d1247d5e168aa84a322d5))) (q (ReplayFast.packedGroup 6 0x2ba439985d70bf2096431680df0baa15cc2bb8f8b08de11b45778af30a0211dc2bf848d1d264e84457879111d6201439d854c9f17110c2278449089a2bbc5748af3142a2b5c549850101fe4eea399c2590baa15dc325873304222a943004a5b889e5222399c577062e2ba22eac259062e175450a844f0c920814738879101d61cec227948915e6096431680df0052007c0b696db1cea5f844818ae92616208424680ed0aa5175689d82590e6607c406f846f0baa2bcc52d97e12b262ba252dc1f10baa2bcc2eb862d01be192c30095330caa2b5c48b919f28e51cce12c80df14a21ccc5774a4188e247ba399c1f108de11b489d85d515e61cccbf08ae9091a11dc8a1473395e62acc0f88029003e005c4ec819b02ce055c0b98fea8bab17e42ea425981be1ccc7c5854714820964186830513fe281451cc0f7129909663168025003e043c3448683002e0c34182823904b2296c51c8f511469296e182830d01ea3e540948e85107210dc42a949914b53e567dc826304d641943b58fce9f23098c8324a418a8e18b4012801f021e3e2c39980df1482285407a8f9115263e542eb8a41003e005c17f8a6720362bbca0680b715d2024c761540d8ada3f0280dc0d3293e19527cac0df14823e44549875101ea0bfc5338f95106e467cb29921315ad3e561088ae90252049c04180d32a6e2bba7c8c0f508de11b48f78437233e3a1448b808301262ba47c694ef0ed613d27c6c5d70ca93e2e399801f004a0c4c180830902222a4c5338f51261628527a8d1ef1e9f2184593c85529312c6e014801f004a1924744844f2db65a4a2a3c0250a8d25de0ab8f288e67037c4ca8313004a005cbb680e31346107c221897703c61cca515c655131f476c98b473392ee1a34344868308de007c00b8025061a0c1411c897d0222260c12c82af01ae10343998241131e0c8c4c4821d20ca3e2c7a787630a963e32399cf911ea23e4c2a587631f2911c642f865481bf11c4515855708da1ccc06f830d0ac62652238ca2b08e2158c52889948a6305dc8a54471862e005c2ab847108da009407085310a66183cb194a2b9456156c2b1831713452bde1da821d063a5a9253fc21d1fdd28ae2ad8aee93e347bc28080ff0ab646a24d8c7c50bea066c1d145478c925ffa14ac46f08e617e43238294839b29fc4d897cf0a8e27c40e6847108da510c20c8af714560ee4c0388bb10aa079c72d80c926922c6a53fc54713e2510c57b8a7f075257fcaf34a7f964e510c57b8a2b002e00a4012801f14a258fc5998ea914fd2cce21287310fdd2c9ea218af71456073420a81eb10aa22ec229944315ee151c4f883a90f1659f4af34b0b884a5032565c42b08a529462b988fb8c4e406a2a3c029003e005c012854715965f3c21195c5287e29fcb1f92e511f660122a3c54704222c2cbeb8a5128861064ae58af710aa28ac1db951a8a8f151c2fc8b270afe175c3bd81cd15c3572c47d85a08a8f10640e681eb10aa22ec42988fd12a62174a218af71456601c1d483b70756588c5288ae116161bfcb4c87d9164e544c3c887ab0afe2ccc3f18635100218342a385b4b00f510c2298af6b00b0734238846d2fc22c2c10885d70bf22c9c2bf859f08ee2c6c39785732e15600e37e94eeb00317a4bfec09503815fde23b8ff4954b522422785d588de00a400f8473241a19143d481990ba928ae215842f085a2a945998e8914555fd645d8e94afdf0a7ca27c0ff289d5f5e2ff97d6acfb00a400b8168abcf0ecc1dc8ae11596537e19190a4a9ab59f41a05443860a2a94a6a8acb083207341898317061a29444d88a7f2c52033ca2154d5865e0c5cbe751bb883a5fd20e6c1cd2fdd44be3e787d31e39434e20e97f6a16b113ca5850a58f16410e21183629d1b0c8c2248e8c9e333c6425984bf225d40e62bb94d4839b600cbfe846f0bf217fc5938b0b039a072c81c97dd091a04ec855503988de11b43e787c92086166c81c909b0b66429a0e6d7fd039a17fc58590a514a20c54c0150a588de11b43448683003e005c12f90b50b3642943e795e729be46ec93250b588de11b484d8eed096612b4850876b213907360e697fc9deb129c77a50a588de11b477d980121690736852832f039a1a0c00b846d0bf217fc3e983df164e2c2c821823b0b360cfc83050a587b62b2a821c46f08da410c85290b5094a16cc86987c921c5600e0ad97ceb003129c85257fd84222c2c0a6815b15960f6cbfe57ff9d12113ca9557fdaf9e5fee05681deaff3183c90b57f786460f041b157f588825132bf9c5fb13bd002623790b90012129486b57f19606035c53657ef82aa27c2bf6c15513c9422677f826321115fae3b180eaafd35a5cbecc8e910a55f363bd9772aef342a42cb9006ab6f57a4bc155af943e47bc54e548592e247bc4c1445b876e116a92bc6570cb25f34baa51898c5218bc318862b2fb1461622495b6a2f315a432c5175ab62115c2178ae4a2d718bc8b5515b82aa5de2143c2870ca5455e088930aa2770844bd18ae88bef0844574846f002e11b401286fd09e646242bb8aef132a038c068899504222ba43078fd915ee11bc00f8473004a3de42f385d913b22bcc2fb8a15021e56ba80dc47108da5212310c62508e211cc3104fdfa03644cc2cb913a9fb7189432086608c4307843104fd98422199c2bc856f0aea) (q (ReplayFast.packedGroup 6 0x43484789890ea2044498581991346260ca4289710a02219407f863b2855066656881cd004a007c3a88111261619047ec802901a2287ca2485fd03322b6c4f2817114f1262659080d1136d04364b589890aae009400b80e315a207347ec801f2bfe157459087510bf62c6c08680b51e0d57fe56891b1839a29ce2fe8fd893132b440e68fd913461564aff496b95a207347ec842f236229cc31085fd0be23d244b8896b13565dbc4c443739fb20dccaffc5fb133929ce56881cd1fb217f456881cd1fb229cc4f285672fe529ce5689633004a005c0718ad1039a3f6400f85fb016a2c0caff97ed012229cc75b5633882a1f8c0e68fd90bae159c72d885310ae23dcb6d85f12c662c22b6dc1cd0bf63f62b19c1550c6a15fcaa1d48d116546c6012801701c62b440e6908f14e6268c06b941f12f929ce56881cd01a2033ca0f8a72a11f3f647bb865f0cba38348df4ad18e7623ec3b18ad12a8658cc8d896db004a005c07195af211e2bbab6dd5af13295a4e10897f11f4558fe2f389deac67037ca77c68d0d1253baaf3d0fd0d9a450a87ed0fd15d156be4069722aa87037c346868929de550aa7dc55b29f5550e47d85630ab6268aa9bc46f003e005c23697a30dfa13dc1899320aa2747a42b48aeea9f7157c58154f78bea5e8a7f3cf550a2a3f9a568c76311f6037c59094f70eba156c06f8683002e0c541878a5704722a147349065043a2b4280dc63108de11b427985ff0bea27d480d8b2ca9ef1d7406f88fb164226dc2b48763002e009473480e315a259f4068815b1ec153be1838756a26344dc89884a52269527e3b190c4a363037c8d854958c5a28aa559d3272cfa11bc2368ab3101a2c845688b2d08ee056c246901c956711bc2368aef15661b3423b815b2039520657789d928cb03449d0c5e722b54c9e574880d161d47a64ca880d136d23ee3b188faa3631a3434483050ead462608391b0a2c3175cbd14a498bfa29228a2ca6725ca2bba864c42b08b1423e0688f76a0774274b9490bea05f52548b0473388de11b43994f8d8bce05548174f238c5e18c45184b15a38a07e255fc10726152a961e79480940b28144ef4a4dafba11bc236909d2156129485e4a058bc22c224f5c4152271274e221937c937b5ddcae546cd8d9a2bca004c46d001242a2366c48d15d1151e237846d13a6453c252846389663c8a06fc0df0d9a118c8a285470c5a26f44d58a250ac603d421681f9233e245c7c6842d04222c244f598028a8f1b342a349bd88c6451436680df137a281424f864b08de157c24690ab1f1615ea502c42d0c5628142eb85ff133a53b42b18470940b11bc2368f8b149a1bf427998030aae020c3158a0529ee2afc4d14a05885a18acaa149f981ea27ae0418e8493a711bc23691432be245924dec6cd2f9625c4012801f021e118c8a2802913a626f490981a2937b1b34012801f021e25c4be589d308c611bc4de89eb20763ed42a5904093d7284406f86cd004a007c08789712f96274c231846f13d651f472c860f13f22814855965114160eac84687c70ed21fb2502c5ad091a152c50c85ff219127e62378fbf0b5a12347e185ff143127ae5088689003e28148f480f71f720dc41208fbb07be27e24e9c751140a03dc3b18fc0937b11bc014801f002e009490987ab07a21d441d18a0525d603dcbeb8fbf091a2862231c6cd01be00a400f8025154a2c6c0cd810f08c627ac4e989712f9626f458a8a0501ee3f047da81770ec6484c5084b158ea2396490987cd14220eccbf2903693a72c6c012801f021e2a94014819b08de29e40b9817d12d6274c07a87ab1f7e16cc7e54a7988de40ec7da854b01ea03fc8208751130527ae23185d70d9a2c6c31680df154a26ac512856301ea10b423881f888c7037c55286cd1636118c8c48557042200a400f819b004a29e42b6810f13d6289450f85d9157f15fc2808e57264e19524f5cabf12d627ac07a85d91f852afe55f85e12df12afe4d580f50bce3f0a53ccb0913be406c50c446384221b3400f80251636043cbdb97a308c62672366c0df08de11b453c8aa50d9a08445289465149b105455c46cd94f200a400f93a10d992926b6d82048d9b192c53c86cd154a18042bb8017004a29245288b3313ca03a44e2855b2e09292606f864b14f21b34552860120721bf431686890d06007c00b8a51166608e455f87ab0f9a490c58a8a4913f229342ad901a962b0ef41264abf94f22a9432586010d9a037c20a846f08da15dc37e84f70106175c3ec83a9109d2a762ad9546909f580c0aa884e8d9b29e4552864b0c0215dc37e95ff01be00a400f87d30f8a39c472c819b0d9a156c54e8a5113c92a76528878b162a2a7450f8abf08565dba366c46f08da42ac81e908f217a42748618ff9027e06a43664ac58ef62cca53cd7e1228a294406f841515725d54316855f0caa245c48c8855293e2c5497295cb14f25714562549f94a2123447e919f0afe16d43c88e711cb256bca21c46f08da140423b8e9311652ae6baa8b09160618ac2ad8655123221540f695cb2fe2571455c51458bf24512a06c8e312354e8632496db2f0144ee246854ca037178423897449f9f24dc22b4f9581ae3e127c5ca510e725a226fdc55b0cb11ccea7d8dfa8bab179c32a8259a3b6580a06fc259062e09642ea857715d2084412c85d50aee) (ReplayFast.packedGroup 6 0x20743cb891715ae254ca5c8e25020e2a4a399c10729711b360cc8ae90422002406f86cc802f00240cc873315d2084400b86cd8bfa073200bc1990e662ba4108800908de005c23680251f1617e457790fd1312571453380e901ae1b347ce498983321ccc57480df1f16002410885f915651cce01497e1001118862ff80088bef18d43f1857f0ca6245c4a988fd0ff65e642da437386e60022239ca7300110dce06f91b080533e2c0cc8995002e00940718aef01a206640048029002e11b47b990fd0bfe3de42fb85972ca204360b48f56801306640048373021a073406f91e91f1611cc317880d2a265202239c009021a073406f8025002e3e2c071802902c611cc4c48f56821b3f64004801f004a1884086865d0e6504363128009021a11bc00f91bf1ca239748e6854b1c351cce087873286e727640e68fd91cca0dcc4ec81cd1fb217ec54e437393b207340048372953b27640e680090ac21574581941f2d1129364a98e24926f3a3c49b8e78940b03447ab49d9833200a400b8163140a27640aa9006940b00a400b816308da5de4014801702c6037c4fa8473200d27d6217862f13bf105490a4775a6362462364c7452835151e8ed8e8e86231ec455242598c8e4622004c259093e06642378029002e11b40b1800913b205547fa8ff721fa12842b98ff8801300a400b81630622073406f825908da00244068a51164211ccbfb400980120962239c15513e90c4612c82110c4a50cc32e8a4d0f9e1d9c3f6425983320434014801f04b207347ec85fb0be2175c57489df161215fc3108a19033610b40b9881520821e4482387f9161e19044014259833211bc23680df04b22bf457483110aee1bf427b84730e8a28145494473821a11bc23690b32146430486884730eea3dfa188c57729ee066450a89d9021a11bc014801f03362bcc0b9958284b309642a38a1901be0664993810d08de438485c831115a1151e2bb8adb01be203437e8a5114622c842ad901a84b3037c12c86290c8e151c36489f5165a178406f8a9d0caa156c5288b20953b037c4fa8a9992322154b0246c994a21b22524c6570bae495a364c42f101a043436485770dfa1cc43b646c9802e0094074846d0aee1bf48b08e77283642a486290d71f0a1b2434e838a940b041c399454784b2191c06f8199264e2c3c502842f28361d141838a9884b3037c2a38b0f13be105452482591d1d151e8c481e101be0434014801f002e00948df86270a8e20342bb90390dfa2c849758a570eda39fc54e45478c5a3a1448b891912a62154b0285469d0b196432b855722c10026bed80089cf31054be84e018a82430a58dc26d1c012b6e18890c495a3152cb7a4a85ab4e57f251ac649102d287e21e8a34938b421c86f82df1f95066618681988d0718bc8bc44b5907a19520ccc4b5039a5db434183170332155c00f8017062602cc568862d0caa246442a8a85138a287c8ad4ad18bae600c5244a8588364b94bf681ea94db106cb014a498bae0844b1f4a35878222a24ffc43b1d0126760478e8492fb3c54131827122511a4684490728d1b4bf420646898dfa1f7a341ce5f062e1a2434686910d060c14b2b8313003e00a400b802525d606643b587692cce08e420f8e69279205a44ce9321149225f451a89ff01ea5512524c6890d1a1a443419657021a11bc23689e5148e152c7de8fc30b2e3eca523cf7f20da0ae486c49e59eea418c15c90b0939718bc3158b2c933b0f74014801f1cbe59f4b0a48fb888620122a3c9f51c4a272a239c12d021a23ec4f24311821a11bc85c854121c10666bb684b5039a2924a7d8a4908de007c00b846d08e6151c8b3915103320c5c05b899d094e3cda0ccc199053611b4239854722a211bc8b38a491e6e0c44253899c8a8f1d9c0ccca490052007c00b802514da0c4c18b83051cfe039405b92eb20ca151c52397f1033129b62398a4908de11b48b3915122fa12944ce846f22ce11b48a884a50d0600a400f8017004a0c0c18892eb047254a4523499d960629b400b802501ca3e9c4ce4473821a1c4c3b68713149212d40e6846f002e11cc012831701ca5dd4a3487cf0f86183cae4969294f32c849728a8494930c5ca9b4a1f9e4a25f24c1ca1f25ca27fa25ac625096916c625584c51e4112d67ec89830cba15e401280170ade038c18685750aae17f425a908f0b625fc24c1c9830e671ccc4f2c10d08de42ac7df85452165260e73c801f004a0c5c0874733821a1ccc47dc5430a823f22399cfc1021a152c86045b18e6646fa086c8fb15a20734086875d23b1043656881cd1fb2005c012810d15de16c4071899501a2423c2b385fb15d116c60868ad1039a16c43a88a93130628548f7886110aa0c3c8a249838c823f64014801f130525ae95e91bc8b6304344b58a1515fa2bbc4f28a49087618f43f18ad1039a3f6439d885310ba467c4a981f7100215642808ae90c1a17bc2d88af293cb2bf44b58a15087618f456881cd15de3f6439d8a4910a6467c4a988e903ee20044f285ef0a0215342d98af294932b440e6941f2289279656881cd0af23f64237846d0be2579a4b5cad1039a1a3434493e10ead04364b594ef0219268ea3087ff0c6a28924b5c96b0219260e2278a4892e304c4938496b95a207342bc947a83333e4c1328fa4821b2b440e6873b003e005c01280e312d6))))) (q (q (q (ReplayFast.packedGroup 6 0x23cb27876b0ec2478c7788ef90a823bba874c25f0232085400a801d0432084c1d495e9016639b412f8119002a007410982152bd202dc064802321d2097c08c8015003a084c10a95e9016e008c130826f20fe13bc83d811d021e3ee2874d05d04d241a42779065021e4ae2126c25f0192046410a8015003a084c011824d2f0602dc277810f21e5435e0678a32a183033c4e050b3863a5aa2858c3ab24e9202639190b11012183c30c87f307fa1c42858c3f908061fcc826c6130e2140561d596c690171d444054ee3a02a3b8c82681b31fd540568588ed1035a4052858c1a9034e3c6a851c55b16b53c861168bbe88c35f8c79042c98882190caf68f3124a2078420f91d908c20b24346508faa4607da844c32307860d8a304c15503d211dc42c885711c623dc28e86090b3d418e21596e2a0c3112c8805041afd2396a81dd56310a51c961568724a07353b42b195c28cb715ac32d503782e6178416241078896041c10041258a02157441d88e31042049428e854f010611d424584f890bf11dc29047b9acb6217c22e416b82d6201a2c2c1010011064e2c281930b9d1ece3dc87b30d291fee2f08e8a8a771f8c29d8541115e255c3fd501babba004c9134fd9819e58ba7cec80d1f393f0e3208f38892f1d1424b4a4d949a22e27d5d19f23193e9e2168fa5ac8607da7d1c6410c4a201c0b588089f435da48f74f9d885e39da570c15b15c13e2e0b995f49e4b12e43cd47778daa1ddc34a4f238ab640ea742c7f10c1e185440391cb15ad399632890669c531ec40c795f292971b1434e84a50dd524ee34e8a5720c1172613486991276252c123903320e20dac03781451c5221d42e490629cbb030c02580089caf12f49c54e5382a62ad2096c06d025a4ad20b5c6db0fe61c240b54e518f563a6a727c03d0dde24ac0ab933a9c431c2436e8694965b016c01797be9643430c7e5811f1df92c3e31185710cc92c2631890e90ca92c0e36f82f3070e095a3fac6b90fe9002600491a295fb0024acc4af38012553a0c8c0090321061e004818695df0024996475380121d4a574c0092ab52b960049322881700242054adb8012393a3dac0090f692b5e0048e5295a30024a2e4ab980124f02559c00928051e3e004878e954b0024a64478780121e1a54ec009247505ae004816a8d2b002434a402b801200aa549c4b92c3919a6363805f0d3e09b4019866925522a4c04e83af26aa4eaa549c69f126119a6363869f04da4b22169c2d30cd129e68f586870a1129ce02f93b9136d299e32287a91005295e03992de94a301449a54a4984ee533a518c28d2f4d289636193f49433343407f8c66942b00cc02e809c9423230cb234a0b828a070c0228e3a93f31b0490091ec93b30eacad8495183722542144c07105124aea4e5c6d90512576a3cdd2cb0f3658d24dbc05f2a4926ae02f824693471a7c123499585be01947104983826e4a5a49bd6b311751b365bb80f518c918860e985af852e5e5222ec56308b90afe21684152ad607b20f4c15503d1078e0f1840c81bb087415f40db8012036c06e4473a06e3bac0d38ff288df054cbe1446d82a63fbc80183391fe508ae11585e70bba341a115cbf50bb22fca014d70d005108460099272839b1d943f740df81be07347d185131f41073628b85192299037e8bb8fab0a2a4562014cddf0bba30e2012c5e71811002623981cd01be002200fce25233a47ba00bc3c326a5002600488b9002e00a42178473039a20343664009803e005c014842f08e60734406822b1e460024237919f12a645ac3c88025231a05b4af9841504222c242d7921486e7463c73c814d2665084600485ff08e6073400b8029101a08ac791846d2f46155c32c891910aa43348548597231d00964a980250456002400f8a190bfe005c23981cd0052254c8b5879108de57cc37e980303921f7a012c473039a08ac00f8a19001217fc00b8029101a3c8c92b8a251232176474f8855126e28448c795cb07520534a6f8a0a803f08ac00f8025123221541088a512b96260cae28a0a8423005c23981cd0052203424f821129f627aa108ca51003d009600482110bf211cc0e68017005220341158f231491007e23981cd0abe0dcc3108009042217e41158a2508de007c012810f091a3efa310c22b001208442fc8a250afe11cc0e68029002e203421785d70cb6245c4a989a312321524a61437388e6073400b8029101a08442eb865b122e00242fc8017005210bc8cf822b08e6073479181f9101a254c4d187e327361524a4189aa805300a423981cd002e08ac518842d1e46002458786212fc25e8cc0189b70aae27e2014c473039a3e2c590822b1e46002410885e50aca17e432a8b2d0052245a14ac4150ac6390a115c373002e002414a8473039a272c1158f8b101a2c8459685010ab610542ec857f0caa245c01488b31572188472b422b88e6073400482951396292400b891910aa2484461822b131310bc366c41508b108ae00b80092fce10548c783db08461e2c0a6836306ca0c8c57291750762295c115955114f106662238189078622a2014c57f091a510a00bc02900125f840cc86cd15fa00244c48a1508762ba410885fd039a17e4579857f13961f8c2eb80172652536c2a4941a931300240cc8ae9042217e436685fd039a272c5798afd0bae005c014855f0bee) (ReplayFast.packedGroup 6 0x2b040cd817329e5048e31297b8810b189404297b9140d0216312868b003a009c34981f127e6508c5608085159a0f4455587c103461e5c0be904481cb068c1cc87650fbd0216312868b003a4fcc56091e3211a123492d8ab480cb20fca8d403988325a6a000c119042a005400e82190426008c1b58039010a0f24032877b01ca0d6c1af839d02460d9407081c31eda3dbc05a849f0d4e097c3808f7b0cd6091c49580012675048e10a83c904320d7c1ad80e5010601943bd80850072046400a801d14ba126473680b50b920934543829f024620dc41c888b11061c041898aaf292210ac38982e70e765694276876c8b9303dc1808a868933085410c839d02da0e7c50380f5278e547c0fa8acd0c6e1ef4560435f86b6039404180650ef60f2401c82130892111c222972f159a281c43c8a87278e54d21adc065079200e408c80150426008c0708f6d06723dc2126c3010109090e07b80f5140103961e480850143084c10a80a080cb0f24042821504260194050c6ff053901960328039010a0f244e0835b02320fe412f868b042a005400e8023016a028412183a303b24abc3e1938709360934a1f80e4849b3dbc7b88f791eea3dac7bd8f730976389a121c0650232005400e80b5034a0dac01c808507920d6c223844507f2097c34582190426070c0c7835f0936090c1268f711eae3dd47b683370931090e08c96ab042a084c83a905d1f7229d47f840a1842a00543e292270745019604283c913820d6c2238215003a009c57280b1136204641ad8445079202141b58039088e1c0c57280b12d56097c10a80150426008c032907520ba3dbc83e907f1f720efc0728ff10ada172483d84d10a8641e2032c11906b611141e4808506d6111c3818ae5093e5aac12f80a109c613440328fc5217a150c85740658d8e19ac49491af253a4aa40328fbe81430dac01c808507920d6c223844502321c0c92d8ae50162127cb55825f002a008c05086c70cd624a48d792a900ca3d347de80e50a16474a050c015004e084c1b59093218e41a47e290a114d2019471d88770142090c86a80f30f625d8c51345c9893e386c032893b09e61da44d185c89c37085400a80270426417483f90771c764c3249dc68b04261b1c95491af12521bbc998893a95cb085410995de934701944d145c9842a084c82f905d20d23edc83580650b9129d619b887886b727041e480850072046410a8015042e0864011836b073e0e740708e0d081a3dc41098f6d04be00543e287c31ef25c1c7bd83bf1eae0d6c0e1925c877f0cdc91181b7077d29a686390a10b2e3ff24e0c023002a046401c80e11f0121e650380f3150d0f261e78085823200e40428879075228cc87e83c913f521e64e08a32810b00e410b821914d221e47068085147e10f420f840c810b00e404288791ee2383453481190d161a14349821908a20c642228ae5084604361098f6d002a009c51d8337021929a604280390232270600a802301c2089610a82131eda3dbc1308f70810b00e408c8215002a084c43c8f6d1ede021413282631ef63aec99c876b0ec25a8a042c3c5042a00e443c8f6f04263db408c8015003a0dac51d822507a202cc4df8ebb0122021452182470dfa3dea43cc119049b005401180e08073033c01c42499f6e0ae47e34039849a28cc1e782490232270452c8039088e27ecb5580f31f7500e610a824920ea084c82f824d146608641b5839f073a00e443591ff235e24ac94e908d10f2127c38093b5212500e601c922903fe1a9c84987c32129270612683011465092612680cf14660c0412680cf14660ea410a8219049227ec2238e6d073e2704534831314c929a652c8215077229748c28a8122023d2453d4249819e29641d48119042a0074013821903e203ccb558249138229a453283b914ba45141ce96c9073d29a64e08e1b002a009c21e91cb083a058452e81531f6509260678a5901e604640f896ab04921c4c1268a330752032453487b10ed21d747e08f071f9202c41d285411f7d29a608c81f114b203cc10a8219073e0e8c7c896bf2e0d092606783a9049a046410a821904263b9c73689fb04920e7c2228a592d5603cc7e38fb7044e21bc49a954c8493033c1d482151dce09345198213049202c4aef4249819e08543d88a750d160074534849b0492123483c42498752033c7738215043239b44fd80f50752086412680cf14660dac10a8ee71cda007434587b109363ba4124816d14d227ec53a86370f22562c0fa4ee993f604641098a592d5603cc7e38fbf1f6e538494e4ee7849a033c51983a90232085400a801d04260dac4e09151016a29a414e80911dee3b9c774822710d646bc94e8eef232a52f48ac887924223b7c0d88ef2a2b327ec10a8ee9075208641cf8efd088a028452c96ab01fa3b0a8a8c0cf1382093451983a9042a0864180831314b229941dc8a5d230a496c5408a7b228a44041cf514584261e2cb975101901a1e443d88a750bc25782874c3f9287d3e4622296ab0ece3f1a126d0e9019e093277ccf9120f5093608c910113f609341e4c3c91382023c10a821304be005400e80b32c9e1d8477f92130f963be454087f91df90f261e183c914ba299421684112b41440612f8119042a005400e8219042643f4bc18e6d016543f6a5e83d104be04643458215002a007410980b31382)) (q (ReplayFast.packedGroup 6 0x10bc5124a4b882e08741db82bb07da3aa2516c4191cb504360868aaf07622aaa513ca4f147e28cc5298413144b2034b9a4a21819e0344532873915d92836217842b154d28067bc8f7309763dea042cf4901090cf60f0833c93db1a9c07991c493cf0854109908320da099486849e187a2592a4edc3b31d51273606780d114dd270654d8a1b01e6267a4dfc7630ccd26e63e687c506c90ace45c88bb11562154159975a93631904a3e49ab8bb248524d3c63123e1268e20a96112c09266642992e492cf189cb48493b8822104c52e48798c5e1ffa417c5e70cad1c06ae5949914b91bd646088e508b91a9e318958488db255c712435f90b64f92072c4b726c1028610a821301421dec072835f08da077c2eb85f90f9e5c1c7808a4b0cbb15fc570446d81ca021410a821302b611b4ae58ff31fe23b1c42b88f70cba3fec0d089ed137e179414e870313b5197602f877b0bae1f3c3e285a51ffa401425f86f488db085410995b6867b110419e435f814203943bd821504261f4c3e8839902b60ea410a8213080e3ff47fd8fef1fe23b1c18e869f098e26aa072c085042a084c56380e50fa61f4419f89cd07be0e6451d40e5810a2b1c07287cf03be273419fc5e72f89039610a82132e0e039219ec41f23950286236833d067e02841ef815b13990286236833d01420cfe10a821306be56dc109821507321f5419f906f0b32419a19fc215067e42141318efa86bf056c51d433f842a084c19f859914760e643ea907d04c63bca19ec21504263fbc7f890030e021a9c4df8a3b06720cf4ae58ff310aa0f441af88bb2cb228f2236c155010a085432e86a708da3fc410987019fde098c763446d842a084c52785e7083211b47f890032f8a0ea43ea87cd22963ff48028a25246a4a0a353c215002a084c011825f0dfe0c5418480e11fde3fc476390031ffa3d5c02f86a70d8e1bb449591ff044e3ffc3b4875d1ff25464800465d842a084c7f78ff11d8e400c01982630d4e08a451d91ff0dfe24acb1e8ffc8c371da43334589842a00740138219033658ec0cf449b842a084c1ccd1552c9e41fc131906886bf0f7c1ee8a3e82c352d4b32410f8f2e42ca042c68b0d0a005400e80270d2602142eb85fd0be217ec2c484870936043c0b0839913ce273400a802702ce18940ad848d1c6e40741af84770cca278430c872f2e150e6604285fd0be217ec08785d702c21a1400a84870d26009c2c481670c4a055400e868b09360e621afc68f00460d7a1ccc68f00463fd47fb8e2b09423fe41afc65d27b1058608c8015004e059c1098ab513b62c140ab857f02c210645708fef0672213a176c63702e63e9a0b0cb050afe276c55a801d0d16126c00a802702ce10640ab821504262b847f78ff11fee0ce44db805f04c61b44417914a821f021434280150bf6121c01385fd02ce007410980b50346043c4ed8e5313323fd47ab8ec71fde0344067808f1c09043e04285fd004e17ec00a801d016a1a2c2f8849b0d0a121c0b38213021e27340ad8160821f084c087815702c305847fb84a71fe905867678ecd1d92129476a87d50f9e3b2c19c8ed8821f2614048967081cb3c0451d4085810a005401380e502c20bb420c815b282a043c1af8ffa821f068c0ad81f1003a008c4b395cb10a6467c087839901ea10948608f4a86bf580c2ee8853233e0d7a1ccc217043203d4a768e172eb10d7e31293f32846269cb2d8b2885db0bb431286630c8650544b642ed804e00540728161010a189417697b913710bb6176862506be0344bdc8a1a86bf054c08c81a31ead0bb608c81a30c4a1ce4bdc89b913f6054c0678f568347005401180e10e720bb2072c6252f72039410b82192846198c30d839903460f44a36835f0e021114a16840d13221094000470195f21a3c345801d00462a3c3ab81170e8a03fc7ea435f873210b404284110c4a5ee407281a307a20d7c00e93f30d16198c8f18629212242342d6958886bf18949f9942306bd068e1cc862528464fcc04281a306bf2ca420c862527e6198c3148667284610eca16856f06bd068e31293f32f72508c34586930f82009c00e81a323c65ed485690cb0b6640fa1ccc01d0c4a4fcc345866323c6186c33394232f7203940428217004e1a4c10c8213144228b41cc840d084a27ec38083df07a227dc50681a30f8208743cb904922051c0631297b9010a039400a8027093305a40ad8ff28733288400a802707f21fc43f9816902b612641e881d903be404c80b839929d216ac7ef4499945a288434582150d26084c50684990f821e5c1ef87d1201a40c4807826513ed17260b69664821b0eb41db8ad281cb0ea4072942d010a18943458215042e007410c93f30cc6199c30d840d23c6109408680a1016212641ce80010386269c4cc848d02b63fda24cc015003a009c0d1816903b1043600a802301c2085410984992bd2043486b89728933007400a8575016d03961d48625002a007401383f90fe605a4a09866701ca07621afc35f133e0f26adc95ca86bf56f428089b3134e572c3f1857f262509360c792ae810b02141d4862527e6508c56686250cc6190c333862904990d6e2809384849b0934560857f140e10ec3f18015004e05a40ec816d03ee21a4737856f1575093600a801d004e27340cd816724bd021600e8027010a27340918a072826) (q (ReplayFast.packedGroup 6 0xadc77e826300661abc007807500f2411485b95112196139424342d1825a435415b8efd04c60b4414c90971a0e127c25684c3216e432c8ca93af246e17142d390df200a212c8224d07825a435415b8efd05a20a6484b852d04c600cc02f809d105620a48ff937b21c6341c8029387099e42dc82580c32005341e09690d505a20a6484b82b71dfa00cc02f82630a5a027441591ff066e08a43518a738ece436a43ed207216d14b60dc81b3219648dc80242d1825a435415b8efd04c6017c2968a73099e42dc16885a7247e235c43e8831253e58d416d86cf1f050b4609690d5056e3bf4131803314e6133c85b84e521965444822852d1a0e40140a2805f1cc240c44149635013a3e0c0d28e5305a249240cf8447239540c609690d5056e3bf4131803314e6133c85b84e521965444822852d20964a8406181a5200715047c190df26e6400a683c12d21aa0adc77e82630066432ca88904500be053496181b5105620a49e291ff0b4e161c95090e30fa2077a539c12d21aa0adc77e82630a5a1abc5b681212e3e3e0a296c49f095a130c85b90cb275e465449292370faa437c2d39045200a212c84b42b780da04c499a412d94e63e0c027812f056e3bf4036852d093e130405b90cb052e4a14913812d20be425a296c06d025e013c13286c70d3e1bbc495892923fe46bc9af90b709a202dc05a8297212e488c9ac9030856f29cc7c1812f018614b486d82650d3e03b47318033098a4e3cbd5892b12520b6c8ff91af03fe08a415b82b5276e150485b8079248d29ce0768e631a0e3bf402f84c5024254645394d0784ca1b1c34f806d0262012482490b7095641a427390cb1a0e244c84b8f0b267e4114802814510e9341e8658265216e12ac2ab80b120ba425c0e485d12f6a439c33386511a0d41a602480b7016a0a5c84b905d21964a1491392b520bf438c822926f2009417613286c71e164cfc818504980920994a8584d121be1c74a1390daa06340140e19044a02f1f5484b50138faa432a807c7cf21c5400e3ac90da826715042a590c302663f2a505c59b0b2e438c3e790ca80d71b440358a0b10ee234495497a1247d3f7e1398efc9dd34bd486f90971dd23e4626d84ed1c0242da774c26f20e2392c86d849f25ea437c14086e909c65e24920931521863e0c158892b0a2e24cc58246e9a196097c374849f214e3e4485b84f30d8a04ec7e7908725ea437c7ef909704de41c472590db1dd24c527efcfdf008a3f527efd33d039e3f562cb90049f23135c8618f91210e3f3e132826920e2425c05e8fa78b2a438a7c8d2f50dca437c9708f818a8a3f2a7a5c26f20e13bee0988ee79dce3bde362950f1dd3165c49490052456187403490449dcf1a7414b828d0502425c838908700ce165c9109045200a282c4954ed98f362c6c7c18ecf9cba4012746c07500f25ed2729c1b5035e401472e90449c6f1e9419583a081131f6c04487e09c5715bc333433b867606cc5f440138026003c0cf4e27827e0dd40d481808e3b145c35182272a621c7270fcce11a1634245fb8e1ba62e476c3fd4e17829a07ba555c415117222ec8cf8855231a06ac0f54aa788222aaa033c067154d383621895769c0b158c51c4e0389625f8a594c2732f252c1634c92a695f312dcaf84ae58d8247b2569c6312431273621189cc8eef08643bb424d87a2093230ec0450c39064e323819290171134405428989e20a22205c3c51d190a1614297c08807100c2054ad189ae4b5a199c41b06652b0602f93b895770facb22438588620e1255ac44515a12abe01f9502955710a48e04aa784d2387a45ec41111790f961f2965c8c0f034c3034a8f8872469a545c26d1c052a1e21995d494c30f44b4c4a5d922e467c9ae416b82d6205a51ec443291116169498585261528ee7e78656944f558c48b4a218e8a43824e6c21904265142050c015004e028249dc42d299651ca050c169014124063bd90148e0302144d7433d87560c74b624327a38e421a15fc85512321172121c415021b056cb4e40e3803a008c8ab400181c6021408c8015042e0864011824305fe038419e8001139a3834180890108461034213844d089604342b48a1b15da2c7440682be821b084c7b682151ede3ddc513876b064d000651d824301c60c043908a2104860bfc86b800101c6043452e893b0852114c45d88550e0128ee12182ff0e5e189c07183012dee24061098119002a008c0708f6d1c1e08547b78001003a28ec13182651d7624047bd4a3b947e28cc51e8a3b2f1a1054214831d056659da19ec119002a008c0708213045a2b1c53d80cf1eda0c0410e8a4e848704640d1824301c6021416c8001067a03b49858a610c5a03dc5478a8b154e10a4406829494c303dc550466d87563aa219ec2d90486046400e8023067a27340888f4c867b0b6408c868f0d16007410980230e5e04447e3930b1f6e3d3415c8757150257e452c42438232084cb55833d04be270416c8a61139a142c39782431f6e3f1c12482272a6219b2530c119067a2704b5582431e99270600a80230612038219ec11903460464071831905b3085c10984250e620b62071c0850232005410b82190046107c19e976d060a5aac18680e3139a0c4c7068f4d081a270422f8225149e28dc53089f694eb03444f64a69882a5a72530c56913d929760678a60944b) (ReplayFast.packedGroup 6 0x12ac0249227048f04ec8614245816e42dc01e9097006201b486a90052aaa3bf414688ca816f00c426680b704774e448384227a55a411205bc059007a425c03690d5200a1a7c911826f266d016601e9097006201b486a90051cc21b1436386c1216e421c86f84cd1492499c75892f505e641c482285a71dfa4784911805d034e04fc1b58dfc807b01b486a803d00ab1b1429c90b6807b398401e908704fe016483880550d7a49fc524936b047242dc03b82c71f96025e58184e480b300f4843827f0062025c77e806d21aa09c402c40978092139c0e9936280b300c402c87d321c5016601e908704fe00c403690d5200a161c435884300b2025c77e80490475025e24f827f096642dc8ee92b11d624a948224059a00a161c8ff892b00da4cc486a403d80da4354802820d016e41c41328097007a3bf402f80590022003c0278f83044e438c2c3886b10e246bc93e8245136e0e6c16d811902223f2a113c7d30061016610680b720e201b486a8265012e00f477e805f0062398c02c8f83044e438c35c8487099a137c85b90c30a82150c5609634844f01b486a82650d3e089c8024059816e41c403690d504ca025c34f900500b2438c113d2050b0d016603690d500621ae424484870a52133486190b7025a5eca01ed005007a00c402484e7250a0a5c96c81d3119602e44c18a4521c63f2c82280591f06161c060922c812f02dc838803100da435404b8efd00920a5c11d4097893e01b486a8265047e00c402f84b3098a42dc86180970022003c027920b1f06089c43591af048a0b6c9b789c4844f00c41138e2321b5025e20490db012e0ae47c185290905025e20490db00da43541329005007a08fc0ff886b10de46bc49a82450ec6437c4e28b05012e142c33e8484816f02dc24f93908477127c0e980b92f2a01cc86184ab216d02de02a828b006201b486a80b704d63bf427392d903a602e4bca8fcb03fb01cc16540b780aa1af414582391cc208ec9b293471f064e4c871803100da435480280b71dfa139c1879296816f1a6c02f80370de2091c494892f06d646bc93e8245013a026c1cd82db034a069c08c8fcb208a07f4b15403180da43548028e61219602dc77e84c7067642dc1df90970a7200c483880552726292487190870d3609ac962403180da435419d90b7077e425c29c90cb016e3bf426390050d3e09c401892c5210d00c603690d5016e3bf4138869f067642dc1df90970a72401486581b5098e00c48ee827f208a075c5f7936700ba132c1788b210b8114e636386c1210e437c03f852d84fe43fa1dfc33b216e01b486a90cb016e3bf4263900504e614b48388669267e0efc84386c106d6437c17991e08a5b01b486a90cb016e3bf4139833b216e131c8028e611492421c98385388677401486580b71dfa01b486a84c70676425c28bc273260e5e6a19dc06d21aa401486580b71dfa0cec838805527261664871433b836a391205bd0cb067641c405b90b700da435436285170d3e4014296891f212e4a3403690d50d8a0124034904526a24d14271813112475ecc861491f84de4cfa296c25f052e4cfc84b40b7a1960cec838851700da435480280b704be0a0414b90872682425a05bd0cb067641c4802806d21aa012428b84d1016e425c137933f0d7e295a05bc073016e04dc7c181311f96030405c869f007a082c9a89045027e018c29682650daf4794843452d948a0f4429292b112564eac8434517809201b486a9005093e12bc26090b7218601cca74813b15a2436c05b90df04be0a5c84b89f924450cee865806d21aa0cec25784c1216e28c4861433b867642dc26893908677392c86d86bd051a4d1c7c1833b009208e4158806d21aa1b14b03433b8a16145c49184e32185031608881fd0189025e26583688103479485b406d80da3f2c3b590c301023bf471782d08103401403680810ed6430c7e5809706760b4473086d70faa425c133826d210e5334838433b810240140368fcb0ed6430c04b80830a8642dc3ea89250ece1f3c84b81d521c639a419d4097823e00c402d825f05320a0c84b90870a5a025c4aa9045124a0b462a190b6810301b47e5808105a23bf243ecfcb05a338bc168408180da02043b58fcb2186150c43e408180da3f2c040904500fa0b423afc28f09d31d7c272c54b21bd020680290cb036a00c40368fcb00b6020c0b681d70102097c14c8283212e421c4aa8b2d012e3e0c48f8b208103020c865811b20e21394843808104c6133c5f7876b0986430a272cfcb00fe0b463b582cba16e0a3e2a190c28237020c8658fcb2a7a3e0c08d828f0ba25ed45a3876b02790a3e267939080db4014147807500da01e403b90451dfa42dc84381a70062212c83882cb21963a342589031246648fa147c2d120e20a3c86582cb89ca4e42147ce6105a241c490390b72712421c02a900509d23bf401881b509620a3c73f953d269a0ba486d8f8305620b2c1639031105620a441a922b247e5ed43b590c30242150428b90df01b20bd405f811703fa2bca818d53d1f06017c04c8121202513a6274939085a30b4490790868e3b1f4484b42d1856e3bf41319031216e133c9d7937121be430c168812f1f061c7453950319a0e404e3b590c2a007404c84b4d07856e3bf413182d1095a046409789b70a823e0c41590df23fe1d6411390da9097)))) (q (q (ReplayFast.packedGroup 6 0x13a47e541038036429c01a90172f7609b443640b78db201b486587cf21c6027c77e801b214e00bc2d38eb1216e129c3b28e61010e01ecab9909714a2019c83883391cd2336a036c09f1dfa006c853802f0b4e3ac485b84a70db21d9486d82151cc25ed4043807b2ae6425c528806d00ce06e48388fcb26e608ea04fc02f0b4e0a2427792e72196229cbda40818fa2438a017c02f00df006c85387d50fa23e9c8654059a186047c00d90a70972027a017c01b214e425c0178efd00b2483c7e5806f21862c8425c808100ce027e1838b6c81034d9c168406fa41e3f2c02c806d89d2020202cc02f1dfa425c24f8059216e136426a93672196019c907801b214e3bf40dc90c31642395c416890721ce19442f64059805e3bf484b86d909160164bb294d92ae6095c7e59045295e06b414784eb03ba174460980ff17bd016690780591f95019e730826d20e201449a682e905de0d3c15240598a960bcc86f402f842a01c402294d9005e229c0a2861d09de13740158103007b430cbd990b6805f01c4a6c86d92bb64d4c01784ef09ba430c03690b68063483c7e5402f808a01c4a6c8e61269e41c414490cb0036429c97b82fd0102122c25185d119f6368410e8d3e803700bc86a801b1dfa0adc43e402f80b200bc85b803d20e200c446a892f0d3e127c36286ea8063019c00d8efd00b2138c86184e72196127c01790b70d8a00c40348543208a3f2c098861c80cf00f4838801b1dfa016427190c3005e42dc2a18fcb025a0a04843403d80b2006c77e8031007a438c1ae93a30162059201ec059093e00bc85b86c500363bf427390cb007a411403488d5125e4b3201ec01b1dfa016427190c3005e42dc730806f007a421c13d93a50dbe1dba01ec01b1dfa01640188145038621cc871869b00de127c01790b710ea097c134803d212d00be00d8efd09a2016200dc01b21aa027c822802f216e01f4903402f8062006c86a806720e20a4c84b8e6100a6027c822827d210e099c02f820d246e432c0dc8213029a398c23384b1016e3f2c72e80091f0602fc01780050b8e25449e2882b105216a441a91af253a0dbc1b6881927224e74270850b2186048406c841b053e0fda05bc01b0ebe435204fc0310036435491b90cb00ce41c414990970372020c730816d03ba027c85b893d210e294403b811a813f00c400d90d50d5e014c267848680cf006c86a8067216e133c9bf9087013e212c8fb409f9f96006c86a90130062006c86a8067216e4dfc8438263006648dc86584c324721d8486f4067803643540338263013d019e00d90d500ce027e843920f0ebe3f2a036d20f2f65019e018801b21aa1abc0298067218613842434067806600c400d90d5246e432ca8890450a863f2c03a8d06803700c402c849f00ce421c09990b70d8a006c71a90e300da137c865809f20e209c47228911037206bc4949097208a48ac03d838f29f2482204fc01b273901b604f90c28037019c8438133216e006c03690c2813f019c8438133216e01b62a18fcb00ee071200dc059093e00c426f85290a4e432c7c190db003641c41389373034a01b200dc05909be11fc0339087010600c402981c5048a006c03d81dd02c5019e02c827708fe019c01880b7013e41c205bc0b724fa24bc13586c700b2127c9984277816e49f4497826b00b2127c0188e352bc6438a05bc05f04d6016424f8083006202dc8388033136e02740d2827709be432c036c1af00da411213bd0c3025a2c8205bc067016e00c204fc28b2701019e1358059093e00c484b866920e2084c13c82771f060b34a6090e30d36019c8228e5d013e14a409c80e6813f3f2c24f808321862c842a1809f216e06e426690ca84f31b1c02c849f006220a493e91af125e1c2c981904521c60514a784277805e017c24f9635271a09da099c07f026509de86184df2195091613c9380838b00c40298e61038a09cc138909726d641c20e2c133216e01640e290df05e643fc2968277212e41c412290cb09be430c2a18fcb260a046409092471f05071609990b70d8a016424f803100a6398419d90cb048a425c13f936b20e2071482281af00d248cc50a41c5842a00c40298145038a0e3c12a8ae9077f152c7e5433b80b2137c7004245806206e472290710d7a09dc9a383ff1f06436c017977e8267085402c849f0062398426684cb2196430c09990df0d822924838827100664cc4497927d2f7a3f2c178936704fe425c0dc97bb000a411411dce5d1f0504ce099825f21fd04ce099852d212d04ce02c84cd2196127c0188e6103722924838869f00661d7486d93730cd63e0c495892f23fe49f411497bb065e41140a293a6816f0a2c01e406d80a6487a02cc03100a61e4c39a8486807b1af49c0403180da435401e9097048a00c4137823a806302dc85b824500b2411419d803d212e01b486a90050062438caaa926f1dfa421c02492f525e204cc86f4031848a02dc85b803d212e00c403690d5200a4a1477e939109665e6ca969070848b02dc85b803d212e00c403690d5200a127c27385171df9016601e909700da435419d82451e96016219dc06d21aa1a7c11d4059816e42dc01e9097006201b486a9005048a41c4911887124fa016487192851dfa12ccbcd4059807a425c03690d5200a0914838922323fe24ac05b90b700b200c4aaa93031dfa) (q (ReplayFast.packedGroup 6 0x1b1c36b40598012435412f8271080a41c202ac05f00ba421c8ee904480a3002402a90d48087016403390b700a2421c14080431f0601a4865800921aa006c8538ef72a0a091a034c00921aa01448438067216e01a483882810d8a01c495d900500da247c84b406d80a2421c140806700de42da02cc067216e002486a825f00da41c4137909700b2432c037c1d325b25e54491405980a2421c00490d500da41c41379097050a0162036c067216e01448438069a2e2011c48e806e80cf1b5c028c00921aa006c853805120e2011c033825f04d2425c05e90e300d242dc03980b903a6165486540698036429c0289071001243540338e4b21b601b47c1803b118e48ac12f804704d2425c9a890450d8e01a4865929725b201be09d892280db002486a806704d2425c00d90a713063f3c865406780ce436c028806b9c9641c2033c05120e2002486a86c70036429c34e86ef1256477c01d8f8300ce42dc146813721d9019e00d90a700124354363869d0dde24ac8ef803b1f0624a48d7805120e24a7c9af8fcb01ee0a3409b8b6c80a3002486a826500ce24ac028406780124354132801b214e01048ff81ff0562477c35580670012435413286c70036429c34e875d0ed2437c86192b7132a3e0c93c8fca80cf142c00490d50036429c86d931f0a32430c7c1813b01cd014600d8df9214d00be0e5901a8013002477e806700de4014022802f039e244c7e5805112925e540fe405180123bf40379005008a00bc0e789131f9613bc26e82ca805f01bc802806d20e201440048efd005e421c00d90a7212e098404390cb00ea137485b8f0b00d6411203ac06d20e200bc843909704c201bc802805100ce002477e88a700e9021e0369071005e421c84b826100123bf40379005008a014403384f124f601d69ba904480df006c50590a680db01b4865806f200a006c853859b201d01be0048efd00da432c9ad904509e246dc0288067005e421c14981d1212e0e8c05d8371185233941de830b1b6501b602c80670036429c9d18fa680a3019c0048efd0036429c24f80512196128c3ce90b680cf002414d8efc80a3127c0048efd0036429c03390b70942430c3e7979700a1019e00d90a700123bf403992bb0f9e0146802859b21c5002600d90a700a23e9c004871c80b3006c7ea90a680a3400c004c02f210e017c00d90a7006a398c133806720e20144004887710f6477c93e88d5271a027486581a5036606b48029045028a249443990b721c648fc352863308fa14042c8896a80a3006c85384b920250026017908704ce017c00d90a7006a002446388cd245620c49c6809d0136432c0d281ad023201bc8228925216e48fc2d392a08013019c838801b214e00d400490b700a24114492807d219647e42ca90c321c6016435090db0d620d747ea40598036429c23e85970a26145480290db05ae3e0a028c06720e200bc84382670036429c9ac86cb21be1d6486d803b2a7a3e0a004c06720e200bc843826700be006c85380351cc2243c94f929d208a0b6c1b5800911ae20c402c809d013640140d2811900a205140b3834f06b201b4037c02f210e099c02f8761010101b603a80c52c550026017908704ce4a741b6929f121e019c838923f14e618cc02f801b214e00d41068e630d4211f42bf85010012242c415881f271a16e2004c5010c664114109801b214e1194731857f1216207c2dc8597200a021c0288525017e03ec0048fca80cf00bc843826700be006c85380351cc61aa40338b1b200a01b4415882923be47fc8d7922b25a63864114937b06620cd403790c3013e4dc485b929f253a48fc14f836f0afe18cc28092d4813f0ac400d90a725a6142c91591af005e421c354820d08ca398c7e580810eb6436c01d82b50e2a3e0c09c966923f242dc368929f247e46ac16e857f116a1dc2043c581028639ba040d08721be27149bb406f8036429c969850b005e421c02f80350f362a4c7c190db00961d6416990df24723f2a036c02f210e017c00d90a700ce2c6c8028267075200d4041938d2f76027404d90cb208a06940a28925216e1dac8618b211db200542c48e3b0b4e234491f4067805e421c133801b214e00d425384bd216e432c49290450f9e06b41b893bf21c500be141802e80b3129cbcd402f8ed600bc802801b214e016477e90c3097201bc0369097151641c4033803f241e54f47e58f8300b6030428a80991056477c23e8671155d01be9078b2080db006c853802f200a166c040406780b23bf401790050366069c84b8087208901669078fcb00e2016495990b680b3152c018d2f521bd00be01785a700623bf4144804525ce432cbda81c3243d00c603690c30036429c7308083006a12e402c904500ba00c4838829314a24e8c84b807721c606b459086a5013220ac8ef847d0a26145486d8e091f0500c602c904500da430c018806f212d00c600d90a709725eec41591df1526436c3ac90df0a8a00c202cc02f0b4e1b6403d805923c642da02cce6100f629448388087212e1b64ab98067028a006c853806d218612e401a8083042a122c0308f251db23e0c7e58b210096016404d84f51056071c71d406d805e01b427584d5219642dcbda807b241e4a642728fca80db027c77e802f0b4e006c8538e611d6242dc253806d21961f3c87180b7208a040c8388a5100ee) (ReplayFast.packedGroup 6 0x146208893a808f39a4023404d949e20345294047941a011c4068a53163a2a04566804b876e3aa2023ca4f158e0edc53d8ea9162d010e06b957f25c9010610a8213225a44441318f46807b0984894403ba282446413290fa806b299406b8aec806325f478a90f104d64432016c0cf1f09009e321856f0cc9002607f8f4c80031a3c34586850d260004004830106260c244bf8979004e25b4b2b89c101fe00041098f4d0492035c397899e804f00044c8897f01c626cc000801b101a1c0200dc42b149a591a004c02700360022013c01b000225cc00a8023061a5db44bc80e1133e035c112401b800225cc10b82190036107c22f81e280370214000899112e6085400a801d042626bc00d80b3004e0e6418c8691101a26cc3e58e58804f068c16c401b80022644000841507520f441ed898b130a006621490f4801300044c8800112e6000400489cd1309002600a8027065e0edc24c40058036429c00490d5000a127c25284b7097e42dc8618efd0032479451883268033002486a801b214e001425f8efd096e430c25290b7003228c483840198032425c002849f0036429c00490d5096e430c25290b700ce12fc77e80730976432c8f2813b210e4ad4802922310d646bc9ac82268033002486a801b214e001425f8efd096e430c25d90cb093e1882002c00921aa00649838009003600b401d800509fa13dc86190a71dfa00d400c90d52f7a3f2c03c803d00be421c3728030807b002401d801b005a001427b84fd1dfa00f484b90a721aa2ca482285c5006a006486197bd1f960274b1a81a503663e0c2c48ece807b002401d801b005a001427b90c3214e3bf401a801921aa014402a803d125624bc8ef927d0d565e44943809b0a16436c7c18087164100f6004801b00a2429c00c92ab21a9001600d90a70032002486a869d000a42dc36291d1005a3bf400290b700c2006400d90a7006a00f404e809b0012435472486c50d3a398c35586f112521404915848f0afe18cc737890b10ba207c2dc81a72bf500f600490d5000a42dc362801b214e0064a6b40058036429c0168efd003200ec00490d509a6432c00286bf0d8e1b0429c908721be425c179807f037247848f194bd25ba3f2c02d9276800b006c85380190012435434e92c90076134c865800921aa006400d90a7005a3bf42ca90e3007a3f2c09a80790082010c7c18005034a06e40d781b5212e4114802835723ba421c72082db0222004492e4043805a3bf400490d525c61b3cbd490868083006c85380190012535c86a403d8076134c865800921aa006400d90a70b2a438c34e8931005a3bf400c800921aa006c853805b0b2e40141cd93971f0606940dc81af0096425c9489044806301748f185c5208900b600c801b214e002486a869d0086436c01e90c30a2600c437780e529ce24a4016803f00823e0c8d7900520e204dc16694c1051a4d0c871861d06a61654822909721961c2c0e8933d210d00c600490d50d8e1b040189086807b006401d800921aa006c01e90a68087010c3ae90de8087006c8538e4b20e2006400490d50d82010c86194e71f0649e47c04043803200ec00490d50036429c27684d7219642dc77d83be807b13b409d84d721963b9c85b40198032436c021803d1df9010e021908704be002486a8e6104e609c484b806d20e100f600c90db007600f486f800921aa006c7c886e88087002402190d4807b002486a803d210e010e135826500d63bf201ec25f00124354730804300da4bd483882711df9006601d801b0012435400c908704d609941348efd20e2425c374804703a6136c27689130079006601d801b214e002486a869d00860064028907104e23bf4374807103a624542768f830716430a00cc03b0086097c00d90a70012435434e8e61003243fc86f86c126d6013490e8f828087002486a90971dd23f7a00cc25f001243547308019001e01dc038807f1f963bf485b8273212e49fc02182c7012d010e93f823504720d2c33e867f05d6095c15783868077006c853800921aa1a7473080431dfa00d4034825f04e609ac1389097210e41c40288059218601b486d86eb1256477c355803b0a163e0c02682cd027259a49b5406d8d6e0b3c73f82370022003c1a8834b04b60bac34382af070e095202cc06d216e002486a8273212e014400d90a7006a1a741c5894b1f0624ac02c91df263e436a036c00921aa09cc84b805104e241c4135908704be006c853869d1cc24db416a838b1f0501a6036806f216e01a400d90a700863bf401a800921aa24ac49791df24fa1aac28580751f060204861931f2f7a436c7e593af21be1b04043c01b214e002486a869d00aa5e14169939720e2012c72790048103010c77e806f216e002486a801b214e00d449591df0d56142c03a8f83027224bc93e806900aa4e5c0438929235e1d8c8f28080810f398403c836901861a2c8fa857b14f2394c2df90ca80eb002486a801b214e24ac8ef803b250e436c3b490c280df01a400d90a700863bf401a800921aa1a7403086c5129e3924a8781a5219624a4497922b24fa123c04d85a7244a180486187d30cbe01bc3b490da80df1c4c3f64069a12e006c85380431dfa002486a8e6300da24bc03490b724fa2ca482292ad0fbd01b600d90a70012435434e92550de2019c85b40699c92174a033c00921aa))) (q (ReplayFast.packedGroup 6 0x12548fa867d001e121205ac1ff0246296c091864128fa02d492d81d083ff048c320947d016a496c10981d1a82a07fc0e8827d12de26042ac82288427048c05a925b1ce21e44a009415042611ac233846903fe176c31985b51d424af20ffc1ff1335084e4d481d1160d071612d8a16824702d4333812324b615e41224123824602d43334123816a048c2ab87e324b6507c2bc863904260a244bd846b08d20712144c42f039d059e2f18166848b09145864285885a073a141c6e106d107f63f1846b08d207f213dc6250cc509160e889b48427084c50b41cf81ea073a109c1d112dd02d605a82450bae1904a3e85fd1e9209ec00a821284fb10ac2168a0284f7496c0e889dd152e2adc13cc42b047509de3c885b484db045c9cf41d18ace0742131c46508ce0244264416ba6ae167a05ac0b502d6098c2f885fd0bae1f8c235846925ca084c429801d116618d451142638bfa175c109941f003a27f20b5c5fd0bae074492d8567041a277205ac7e30c7a11ac23488b310a623cc2fe816b283e4b944e14073809201cc05a425b84522a5a0b3c63702ce204cba242498fc611ac234863511623a7a123c18b160d09162eb85fd041a27ca11dc415077208d69609316845303fc0e742278bd20832112c7b1141d08662fd9422842f0a6414b84fc842b1dec570420d88ca11ac106421388ca11ac4b4820d82aa5f54b0241ff8aba07420fece250c7222c20f1c11711fe16da0e9c623004d0746232846927ce56a20e7c46708d218ec8f981f8838b4c4c97241c3a70614720dcc46b08ce1e5c2de41a388d611a4306886903ed064620a95bc823b11ac234860d10d221740fc811d03d9061e9e8890882d7175c232846b02aa167a0b3c46b08ce05cc2db41638ef65eb20a2c08f077607020a1c4230f164c2209dc62d118204e6472865480df01bc1044065885e1f8c14f841300c904ce1919042825b1a0c090d1db1459046e2189446822f11a423588ae82071bf42b684fc81f7422c84984a52119038e31287d30f9a1fc41fc93b081b734644068d10818b189406196830901030e2939104817f10e42b18496817b10ac72140b9875e0c74b6640b788262892000c443083e189c00040b39e42368a050c5fd2f71027e0ad815518390006000816a813b00042c2409b8002388204bc0010f65021e0008fa2810b000406d408180025c9203fc001032101de000818680eb0004577407180021d4a037c00115d101b60008ada80d700043da406980022b5a033c001156901860008ab880bf0004559405d80021e3a02dc00115490166000878680ab0004469404d80021a52015c0010055011e1fd87e90ef100d63a297ee804703cc7a6401d8c860056312943280030004011813102760c541838035146e0c3c519868b003a013402389f701fe5fbc7e08541002a478c7df4047809a0004011813702620c541838035146e0c3c519868f0d16084c023930b0eae0184529404d8002008c09883070d1e1a2c02a930b0eae013202ac03500020c545278023026204ec1838a3713ee015407f8fc10abe1504bdb8a4309b63efa011c001062a0c1c01a8a370232085400e8213004601643b4876700b6293c02e811713ee015407f8fb71d863f047e28fb90e8600cc02f855f2731017602d80590eba013202dc0590ed21c4c0008315062e00d451f8307146e0c3c519801d0046011c08b89f7027a0324a489563110101560008315060e00d451b830f14665fbc4fb404d80020c541838035146e0c5c51f80eb14a601345104035806a000402a81310eba1d9c3b4805c80ab00d43b3849a808f1da4020c6430c4a199201ac05b00aa000401a930b026257340374035808e00d402a8001060e1a3c34582150eae0104895404780aa000409d876b00dd010601a805500021a2c10a801d224215142a08fd3223e04c48f586fd00dd00d602a8035000203b4035813b060e1a3c345805b26161d5c034403580b601540008215042601b43b080eb00e23c240358041025e3df40008317061e0c541838067010a011c01a407182623f1a035c05500de1d843b5806b00e2098c76285451e8901c61098fd10a8a443a037c215042601ba035c2150426448483282631e6d016e0008307003a008c08b806b00da1da402d406d80aa01b2037d10b00de449c1318f4080df09c41328f1280db0854109908080d70004183801d0046045c02a87670ed61d847e38069a17e151486c40678ece189c3e887ec80b71d7402e40558e26015402cce69014101560428055000204dc098813b0e260c3c183821314b22a8402d8761148e01642a2906505723dda02dc2150426551caa2855b0abe150c54d8a9513ca13442994055800204dc0988713061e0c1c347868b0426015453d805b26161d5c0308b2e80ab000409b813102761c4c187868b0426015431394290a660a443f683f908464a141038a572f6e03fc4fd8a0713ca08749804055800204dc098813b061e019c3b68eb500d201547918a6e80d3084c2ad855f14de2bfc2788a470a8a5eda033c001060e1a3c345821504261d5c3b0930b2a8e55142ad80ff143501863a28a4680bb0854109954713ce1514aa2405b800204dc098830f060e084cbd78a7b00b309247a64015802a007433385f30bde02e202ac2150426419402a82b91ea63ea416f8f9280ab460489082df1fb9) (q (ReplayFast.packedGroup 6 0x2cc41ae87e308d611a4313872f2ca21fb4564877b116608521aec027028618e4598421591e60d620a1c02706ba2bd4221836f164a050c2ee937d13dd050e013835d15ea110cb37802702862b7c1b78b251592572cb748853070e28a20a1c02706ba2bd420f846b02864c2410a8ac886bb009c1cd8a29085a0dbc5928637077e2b7c0a18ac92b96214c8cf81f723de0d7455143bf877e009c1b78b25073628a431b96e9044e2b242eb85dd0f161f6c1ed89ee877f009c1b78b25073628a431b846b08ce1e443d5835715bd0e6e01395d91ce22b7c3d087a708520e6c58c806d00ba1cdc7348a7d0cda2b221cdc0272bb22b7c0758e710c4e1cd4b28806915921c241ccd6d120290e2e214866c870f18cc235846708d223a447e85b702da39342da80ed0f2253ac2aa436f8f521914013880707f2110c2268af515460dbc01387f10c4e2c643f780270e26010c5998a7c86df009c3d48645100e110c57a920d15be1dec80a878b15910db63a4880886d310acadf435d889a009ca448b2502fa50ec56f435988ca11ac0ad85a286af05f4a3988130b790d4e3c88f38866b179c19a43518bca285a1a7c5e713ad0d2e232846b0b450cee2f389f3147a0cd62ec89e8813b113c04e4331a3de2a42193c74900d10bbe2ec8b2a85d7177c586806d142d0ba62ec89a885bf176451142dd8bb22bc20f1c1e30ffd0b6618a83e085af284449042d588ca11ac2cf42d388ca11ac963865685a310a451d42cd88d611a431893288597119c234862d0a990b1e3d48645101639c450140018c8a000215bc74d14cd0a9647e96eb0f2239c214dc849128e1e6214cc79105270f74147c5ff0d110a2e2ad8654820b0414080802a844f11ac233822682d71194235846902d50a263bd96fc850b0414a57426388d611a432b8263122e0fa4459428388ca11ac2348e9d2651098e235846914760fbc99442458682295410e8a8282370a7c08d4133878a04ca0dcc80d08ad058eac88554818b031c85c407382da4a52013c0c5004e504c03994191655038e0ad859e80e70314039863701c60a0c0b181b902e627ca0dcc027018a01cc07182830c6e058c0be946d15c5058e013846508d6119c2db88ff11ea058c2ce40e3804e496c2ed85dd161a2774a3a8e51156e5ba456c4073818a009c92d8073161a285c42880e30bae26fa039c0c500e6009c2ed81b901c701cc013846708d249440718f30837328bc42882891f850316013846508d61f8c0628635051623cc13181b90bb60914136859f0b3a05b43cb814d02b61dec7988a0f21a628220dcc6350fc6045c47f802724b6285c798816d048a06e42ee8ad928162772131c0c50c6a1f8c08b88610516214c013925b08763a0413189dd28e6572c56c9445156d098e21d80c50c6a1f8c08b88611d020a2c47988d900e6009c232846b08ce176c264824504da167c041816d02fa1e440a6826307ba0752062c7e300e6009ca09846708d218e408b88eb0a9a1d141828a9e80e7155c92d80c505062c34a09925b160e18d40394283a832009a062c557004e189449c80c50ab25db458f40c58aae18943328643018a199431480738cce175ca1b87e3004e0a0c1368073087a0f2ca02879102da5a02141c7e308ca11ac234890b04da23dc3cb859f02aa2742062c557004e504c51182830189098e01389d102b6287c4e740c5a86e27a2013d413004e496c235846708d22b9c57885db018a275c1318afb0fc618d41428a1328162b543cb92be850b009c06289d7050a504c578826315f618d43f1925b15ce176c232846b08ce11a445782450516236c1474285804e03144eb925b15ce1584142428f82da05f447984c915aa167c04183d12e85098e0138263142651ec2ab941315e2496c57385db051e03fc548844d28fe4ec4144c73b0f220a22147d413004e2bc41318a130c6e51ec2ab925b15ce176c235846708d2153c9dd88ed15aa207c13b8e9a84c7009ca3d855728262bc492d8ae70bb6119c23492952616038e0b680ed1c8d0316013941315e20554232925b15ce176c235859f11e60a2c57d88f911ba0694a3d928f0aae098c4c98e511e92038c2b88ad51562059406283af20210a2e23584690fc618d4459428988d6119c23486330a9a52cc2da426d88d6119c1364285a85a264a141c43b0c7a1f8c23584690c1a068c42e8171262e2b74561825b887a0f04a2942458fc618d403940c3818653f43f641cf886e08a20c3c46b08ce11a40e780f50c760fbc0c341ffa8c2078e2a2951e83871194235846901a2070a039c46b08ce078a013c073285a01cc01381ff0419089e0be9473102616da109c78300c102d69a989ce804f01cc05a89e30c4611ac2349435004e2c3c4f989bb0c521f8c457886123de0c1c4e441ff8bae5052039c0b500e6175c0e885fd041a278a0e8d25b02cf15bc311872f0e6a199430c94292e3e5c2a091c04f236501ce0398e2b016a496c5808b130bb6048a039c073016a18fc0b38e991342287431286610aae0a120b3c63f24b63a644f197b9031618442e785cd05064bca039c0730c8602d492d8e99044e2c02039c0b524b601cc4cd89a112de3a6431f8167135101ce05a925b00e638ac5804073834a02d492d80910ac20a1450e856f1d3201cc31f85e3144501ce23284671e66458c039914c8247119423390ad213e) (ReplayFast.packedGroup 6 0x8a60c38143039e08a419a4225830e050c0e78335044a08a620a822793a60b72112c14d028618c40b1846b08d207ac4298e671165073e05a82ef0285070e0b18e66830f050c0b182cd0c62195c48c885511ea245c47e80b50cf211ac33a8467030e089cb758799128224fcae5867908ca11ac33787810b39061e0b1814308ce0a94b288e6905063aac75984cd0a5505860a18563030d02d60b1846b08d2050ca6189570c5e073c42e8161029a07ac1f187fd0f22070c05a83dd0fc64ca42eb88b311e61f6c3bd834a82c3070c05a83dd028618bc0b1846b08d2530c3f193290bae218472f822502c20d42112c1c3016a397c114846b08d2050ca61895702c61f8c31793290f223a8c3fe82df086a0892114c1c3016a0f740a1846b08d2058c3f1862f2652175c34440b582c611ac23481432986255c31780b50ffa1e4411481c30fc64ca42eb81cf10ba572c2f289cf13ba0f5434440b58452070c0e7885d028611ac23481630fc618bc994843b087210d44dd89c913a20f2c19a95cb032e1ec405a4229828611ac23481630fc618bc2f393288387050c317816308d611a43f19329038608a41a741fd8dee01720e1c14302c611ac23494c31176070c4c481430c5e058c23584692986246432c886112ae07fc50941c3828611ac23481630fc618bc99485d7039e2174a6188bb03fa0624123810706e6058c0e142478286058c235846929862464114845d132508a60a1816308d611a4a6188bb131107f60a1862f02c611ac23494c3123219643f193290bae073c42e88bb03fa11742af8993131a266c20a842f08ae463c12483b1075205344d4897503165a320fec16303fa08a41838a8c8453050c317816308d611a4a6189190cb2157c0fe824904522a4412c8af08453050c0b18249086a11ac23487e30c5e4ca42eb81cf10ba530c45d841508ae463c1d4814d2ff6091c0ec41c383fa2a420b5c7292ee9058e0b58163038621740e7885711ee08a40a1867908ca11ac337880f06ba258c49f8265159e1e041c3833b0b3909960a182d506b2179419d877b2ee62c320e7c14308d611a43f1862f0c19070e0b195cb03862b3c73496510c4e2c7c97287311505070e0a1846908d618bc3f188b311be572c0b584652eda073c328839b0bce09940e1851b0e2639a418b898684cb278c1c38abc839f5db40a1846908d618bc3f188b311e6530c48c84650caa16743bd8b33039e29c418b94991341073e0a192e50ad20c5c4bd416b82c608a40a18afb0fc618bc0e28af105ba05ac136879715a905ae234846b116623cc429846502d6572c2ce814d02aa2ac43bd89d7084642220e2c46908d622cc42981c502d6572c0aa8ab1070e275a0e2c143069e572c1c38ab082c7050c316828906d608a40b182eb039e0fbc0e241cf84521fdc144836b02c6203c4b09203028609940e783bf05be0b54504426584ca21841df885506dd073e0a18677044e51cc1ab865110ca073c410874705950bae3fb846b08d222cc306891710d20cc41f986f90dfa050c132947305d6285c2af8654866328f4a448a13089a0cc21f9c143022e23ac234846b0c1a21a4459891710a60994a398a13062e25bc2b181c3293219541658a1d13fa177c39d957b142d09965118af12ca60c5c4d441638fee119c2348a5b1ce203ac744806d0f4e1cec49386f90782099408b88eb02c5099623286750cde119c4078965125a3a4c75286bd0dda3a0c1328e728783478c06380791c990d5e0a1862b08d6119c1ab428984520a221b7d5cb15850a260a1827d15aa28f41df8add06de2ab213ec7ab2892185c122926924261d343a4805d2d060132122c32b2a0108a60a1880d045210a4215842d048a10a4215842d04fa283c7448a8c84fb57643d58e5904f909165178aa915c60d74995820d021627cc53094ff1c5108a60a1880d082a11ac234820d051208a44f98387159e0b54ae5815b0c9a17944298857161a22cc44d88f70dfa0fcc1ac8a610ef62b8c599956f075609121c3c5f90f0a39a43c583db00ba1eb43ed422985120716a44844d07f2296c3d48143077e50fc11482d52b96175c32885e510ae071447b86fd2d7a0d62114c14314122a2455e855b04510a260a1880d041a0d74144838707360f0453b95cb1666215c3bd88f706b10f061c385d902850e1e1df8143054a18ac16a8a5f16161cdc307806d289228241138aac854b0b545614289877e0e1c1cd8ac3077e050c31582a5051239c472c8a091512089c14f8aad2c3e513a144c14308ca11ac23387910f421e9cb75805d11fe0a243f642a5828618ac23584670c1e189ca248abd155a4b941138853054a28221dfd6511cd2108c3c586110c1e1ca43918e8500d210043bc88030e9a01721cdc143066a050c2ec85e515862c1c1ed966c870f050c1c389e92b960b5442b85e511ee2c1c1ac877b12ce588c58983a91d510e1e0a1836f8bb20b56ae5815b10ae23dc16a435d828611ac59585d9070e2a0c1ae8b1f0c4e1cbcb28836f0fd90e1e2358b332b8a0dbe3bd8ae1159d0d76232846901ae4b9442c885711c623dc29082d50e26056c7348ace842b1eb43d1804c841b050c2f3820c82870d74013814316621f8c232846b08d2085458c88b310a6237c479836f159239a4ae2871314fa035c290436f804e4f9453e8b330ef60d6210ac0270286)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd6612082e5070a1cec3c888fa86af03d407b8c8086a303440678d44869f03b4830434bab520344b53429b8aba03d414d433b81763c0219ac6ff0fb10cc621784291b990c0e217842d1975000600085c6801b000400642ef80022042175c0010cf50ba6000929a85bf000440d42ddab7a320216ac42d08563202169cd151c4a3532166c5fb2c410b2eb098c80859313fc29a42c7a3de35ba161c0d10ace17a430442a581225aea14dd1c52a3d0a2627986e125b50a0e2148d64817b18b405e426d88563612132c42b122e248444588c307ce0b9a131c42b053e4ff474a42498ac62892123c31d282d08ce6c28e051a9908a6221944c844f32047028c70844b03cc21b899c8437518c12a807b220d08362fe942283c7189405041c38e8a156c9fc41438e26010a003c143176e105400381c31ca22eb421481e317420eac87a41e39e92001a0e1c007283e2f2c5c18143176e10bc0e18b93000e3d245d0841306022dc40e2c3b721e9070e0038bb71e922e842178625038600d45ae41c3800e028411d8b468287001c7a48ba12b96214c8cf816316ba47bc0a1414181fe3ed2003c007179605040e18bb7077e09f45998ba112022eb20e1c30d0283001c5e58b83083605045db83bf04fa2e845d695cb08520eac9604141800e2f2c20d976d077e09f41898bc317422eb45b880b5a5ca056c18e821d075a5082003cbc9000e20345db80b51792001c4068bb70282397c5a3976d178618bc0cfc0d70ab64e820a0c007179220345db80b516ba10ec0038bc9101a2edcbb68bc3083e1f8c20d80d725ca214c42c919f110a5994a8f819f168e0f740a09311172505060008b4707ba018c4d2829f01f222ac18d814103862e8418e8181108a149411182ba8387107c734878b03471c4c1b0821b0585067e5ae8007179220345db841f2ba650145d641878c5e156c086c50123de03fc3a291a8816b0c345c14087ad6e47c2003c0b516ba04345db8087000e061a043c0870c722f2a086c087016a2d740b1810c830f021c086c62d1791021e05a8b5d021a2f240b18bb7030e2f2c003c007168e113c043842317420ee44d88b930856268a0c3c0b516ba04345e48625030e02845a34187821a2f2405a8b5d02c62edc2178f4900722e820b1c6430882107c1648a8504f5051e1ca814700f6067a086c10d0e722f0c2ad810d0e62196448c88552b9639a45d0413d8ab61d14ad7410d816a2d745c1810d176e04f45e581631786418c7448b9282c704345db80b516ba04f45e595bb08462e847448b930856090a09ec10d176e2e0c217813d2dc62f0a09ec10d176e10bca1f842304862e82086d76d021a2e0a05ac13d17260bfc31d8163176e2e0c20d80b502fe2e4c4d88751179243842169647227222e42a287ba82ff10b4b8891ee82c72e0c05a9419179218c4a0c8bc92eda2f0c9728161a3b637ea0a1c305172504f60f882db01fe047e0898fcc816b2f2c05a801f1725047621d87e3233e254c1bd88aa821b2f0c0738f94816b02d45d08bcb08761064182810d176d045e8cf80c592a6078a05acbcb05fe2e0c21d8423287e0c145e196e3176d026621d974f1d225c72003c0eb0bfa26fa001c6e10781000600080b500062bec10689f3028618b4235846906ba0e1c56795cb000e214a013c2332b1d00060009295013239c2003c1c3116500060008143000e0b7c01380b5000228bc0018a13082a058c86482c6804f02d40008a2f02c6050c46088e50c5a37ec50e943f07f25222003c001000e009c51140078002000c50980b502c6050c33c800708d619d4233862b1d16098c48b891911fa21542db96eb231e0dd414d817e804f000416a8a090846058c0a197d30002000c50980b5145e4834507842905aa282420a816308ca11ac48c892110aa23d4461918f0b3a115c0a6877b07520d8c2009488800703140018001004e0b541df8a08818b00040138003028628f416f409982c6119c06240278006110c324820502c6119c0628f38800702d400180011cbe28ba005c2412239000e0a1862d000602640b18143004e11ac233846926520a0c7598eab099a28f43004003813202d40b1814313e6055431682d28003050c0b180011cce0b32000c16308ce42e40b184652152050c31881630386045c48c865908d211ac30688690bae04740f8800109a2002c00183e3082a10640d181f9038a05b477f811f013205840ee830307a60c2c50c4099816a0cec0a14003828618c40e1846908d618344618225028618c4234846b0386183442e81ed019207ac00084d1093e058c08b89190cb2155c434811d0b4e000c0a1863102c6070c08b89190cb20474a84816080070464001400b8002134424f81430c62058c0e18117123219642ab846908d6183442e88c310d204742d3841b29325d6c0f580c9044a0584001c13d028618c40b1800b000e000c07681f903ea3bfc21981ab108e02620b0c161147a264a000c1430c6211a423581c30c1a2174461811d039e061c20d92e5044a050c2f280b5161a2b9c0008b00844b058c86741cf884a1ce424091050d721fba0c3c1430bca29aa0b0c0b502c226d208ec1631cce08a4112818702860cd42eb863102c611ac234860d022e21a446189190cb2073c216918d08ae04740b683a905d2076c05680ab2e720edc1cd41cf8286061c0e782270669) (ReplayFast.packedGroup 6 0x134c1668b6689a70edc1d88b9889a315ec862424d9c52479412641b9885e245c4909663118606e2267c5e516b113362ad8b44830b18440c244c98e220132118c2312aba1cb225ec7bf0f6e381a24dc0f71ae5118e8a78af908c6450a247c42f090710e4baf43c9879230c41d58c2488f715ac2b48de880df112c03743c987660ee46c943c18ad65bfa1a7c3290739063e2c18778802f063c00b434d882227621a5c56510390c0e2ad8bc6838710dc07f81c285bb10e40e142cd87562da2165cb3316161f1ca3341d1811e213a06fc30d000102a631888250d4d0286034874d11f50116022834c80d7179c626400180020744050834b000e0004a0f835101ce0b2c18182dd078201ac0548cb31e9e53b2054c7e3283e0d441e08ea92b52216447183a910a6507c1a885fd069e037c37e82cd0fbe1e2414484892a4e02a4370972681bf1894330862928721c4c3f687890902037c2ae8f9f0a1e123a1a7cf492b522164471883b283e0d4431285570aea1d8c4a6812b01da0d5cb0587ed0fe61e241fc83fd09020be4758876b06025c5c67d83b71b4101ae050834b000e0004a0f83510596039c1e4806b0ccd0b2e6ec8ca505363782050c0010c860d2c003941f0c4a0d3c0508007283e039c31283c90cc201ae2fd806b06a23d240b295a910b220ec165842f08f6159c1528f6102b630821e4c007283e15d42ab8f49079201ae6f9806b18890f261a883c92b52216441d812b059610bc23d80910c0e2fccb1c8301182511ee61f823b1b410b2e1658c4c879335346028d21085e08ea1a7cdd91a6e0f242ae834f12990fde2b393e88697001c000941f06a2039c4d883f70695102631287630ed249643f943f780021894075876312710f266ec8d372bd635ba1e0cd45053631c216ecdf31976125c6a642cb9be60a946f6423381a60a6a113c72700bd06461dc81530e3d03be1d983b91b1d01ae2178f490476369a000c06b1bbe001c1168dad000203bc65c842d079103c6b4f886081df08b46d680ef1b063a246fb842f0e5e189c39a943f0fda0fec3bd8783202a018411d8dcb0e4a0b7462540ef845a36b4208842b01ee1ce46a5829f019e120c6fb87e30e8a51dc9d98263111a220c1f2400180d6377c0038df10aba0344ad4885310b2467c41d960d1b0600046fb8e890811000606895a910b2238c2ae883b2c1a360c280851d10ba08b46d68b230fc610bc31c860d05fe352c754894d08ee11ec2c0823b02560edc07880ef000101ae00383c100d61ce4a1f842304660644113880d08ce35341818cbb019e40e2113cd37194a158cab44191844e0d5c0c8842d0c6207e44068861164e0fda119c6270e5e1fb43bd943f08460fec39c82331d120b2c4068d4d1b5e1cd43c1862d0ac6033c030901527421c946e68c4d05bb0f4403342cb84663a24a1f840f0c4e1cbc3f687391a6e52ec06781ed0ac6215448c87350f06195403085e52c5a374a119c7390322203439a806d0465064669b8e051add01ae1e0800700d6203416580e706a20b741a5819108cf1d44404947d0c1e39643d387a108ce0174b41434b86de001a16ec0070ac60f04165835101ce01ac40682dd1d1237cc6a695a90c5a216442a885d1076238c48c812b121a195423b858b1bda39bc37e83ef1c263aa418082731a110b76003856305960f04035880d05ba353451c8d8485bb001c03582cb0ac60d44b3f971c85970f04035880d000e2c2c307834b059651f40c8cdf30606064465d42cb800e0d2c2b18b3305aa0d5cae282cb1be65d3465d80d116290b2e3bd827d0596369c80a8dc48597105416a856301a256a416e885913da20ec16544858e6e01a21a5cb3305fe12146f9834b1b091266b5395a8890b39c407587730e9a1d243c4804c88d703dc820406b800e37642358ca500d6378421d84851a6e125e20d95bc80d711ac6528631000e37640688569092e039c69b8f7729322b4c429885910aa35bc8cf89191cb21d4432a857b1012175c07a9653024a1bec0358db6892f2c2c307947d1ade1a9c4308855145a57146cc446b800e3764068856908d63784a5d87e3090a34dca4c885310b2215447189190caa1404486848f8b1622ca242d5c51b320bfc516837b1add11ae74480eb1ade1cec3a687490c5a381407b8d3720822ccc20c80591b3111a6069903887ef0b546a68d1518e2348413e91ef0822532c69643e38bca11dc32a940d0a450f061fb846b07c6001ca5383c087cf10b481c43e388d60fdc00383e70ac60f8a1f3c46b07ce001c234848392ce39c407587730e9a1d2439a804c88d71ce41f343e38fee02dc1f14469a94e3532233c0692ed50f9e1fb83e7000e158c20a8a2487cf001c1f3846581ce0ffe1a88f8487cf0fdc003856307fe0bfc003856307cd0ffe17f800707fe5fac86243ff9be60da46c243f7800e0fdc6ec873907fd117e3b490c48813567c65c43f787ee001a202c0f7083241021ffd4a71a6d0fde22e83f3922e246442a88e10c5a034472d95fb121a14041f4859287cf0b544f595bf196506060c0800da4da00321f1cd4d082a5cb21e0d05b18e101c63d080708737055c0de4395885a56f21c2c3c526a50e0e37187c086f75e7442943738ad229d21b7c11306c30d5c7a642dd85ba35f21aec4770a3909b6217826c850710ac14142eb8f220e0a16fc2df05d5)) (q (ReplayFast.packedGroup 6 0x19e460b46718b8a02f44068a5b0ce2312433cc62d0bce197a338c5c5017a296c40680c10ce119de32a883d0c1119c6338862d0bda19d6012865e8ce310ac60493950e263aa473494bd0791053e98b814e8cdf30942a78c428cbf2a6432a46218856591a05ec5c50c4202f4608864d8c5a190654c8658817b105405e462194b6171406086210c5a37ec48c88552c0a188e9728bf88c4318b409e8dfb12322154b02861da0c63022304c0d32c25174e21c8745100215343c8942e81830c3c06045c58b8a174c31685e70caa28ac48c8d9710aa57145368d348ba717142e9862d0be7179c9d08a2b01ae178e6a995c51a21174e2e28a5b0c8e178c1ca85d28bc70c3c2f145ed81ae4e822f1ca5b0c8e174e2f385010c5a195451589171232254c474885511c24b9469d8d1d08721d14a6188011cd215342be87910e26122ca1285cb08ee171e2fa8d328b8b303c2e28395168238145ff45c5a97a309c61a8c0f14b630ec3f185c501ae171a2e7c30f17a117361878d3a8b8f10c414f841b06be306c734871326d2239c444948686bf106c18e835e8b8b0c3c5ff4287850e38920e1cc35181e2f640e18c3a8b8334440698d6c8b7f156c5da45bd8f0a1e3402645938b262e5a2dccb6516ea007c5a645a393c257922ccc165200d0e469b38391071e1742024c0490911164e8f78b608b23572c5a945399df23bc228cc62d282113a6307928884bb09742e6449b9b5603440f48c24807b1f8427984fb00925d2a01dc03b007a09a413790f0890703dc547403d807a44320d6c1ad1d8d06860d08ec71dd606dc7794479a15a431c252909e872b0c34060437b8c6211c435340c1ab8a1ce406042a9a076572a060c2a901821cdc59982ff0f06161c1bd8395176a2e345ab818717750e564068b9716c240ec274437b85521cdc59987830b0e2c2c30882ff06f62e6c5da8b8d177610e4316855b0e8a572c429885512a6246440086550f225f7cb77437b81820aa439b8b330f06161c3bd880d174a4054a5e8bb08553192c1ca95c50e721cc459982ff08f218bc2b182a90a7214b4089857b1f8e17d437e837b2b96056c42988591f66467c71a951f1f7a328c28c812486f7365c64481871aa50aa639c83950ac611e43178b0b0c26183c30895c505fe1cdc398837b0bf2062cbef94c50b9a1e4410a848309160aa4388873b1002256c41085530a9a03dc2808d6c86f7158c317837b0baa4e8420c80d11b2d10163a2840486f7306c61a8c0f06f628b223cc0c10e6e2ccc3c185872b8a0bfc39c839505623774b87880f09fa35cc4b1885310b224cc47488e3093618b4b4b890d28721cfc23c871a8a9f17944de424d94c21bf4126446b863a054cb57439581820ac4325880d2b8a1ce4398873716660bfc3c1858708d6044c2b1837308220e5407b8fc11f8e15ec3b58763093e3f147e48699262a1cfcbd243959b020e5464243739b56324c1b98d5c88d7030439b8b330f06161c58586130c221decae282ff0e621ce440685630a9e17e4bef94c5042a0aa4388873b0b22104431690151b9211ac6b445919b56357431680f7082a41022a7c77b297a5d742a7858984764054618454f9b56153c6124587856e0db402645858dfa04922c0c5eb161115c63bd96c48ac3140407f8e548a9f18b4a32454381fe536a29cc1131f8214b607a80f718f514963c585248a5313cc02484fa802f0c8c3d88445078a005c454852586c659ac90f45218f1a1be43f0451d885210ac5c5451b975215945d542bf8dc21b5427d4159857e5c7206cc15518910306ae280d901822e6c31695cb10aa24646fd8739176903060ac852301b203040ac862d1bf6572c42a88bb069a1bf439c84e114c22eaa0acc0d902b22d4c28e8ba5003e146a28ec73929122e7c226855b171207d607f96f482b3036452d8ba505fe1ce45c4813d173d036627380c10bea05642b1862d0cb2246442a891711d2467c28e8c8901ea594c0fa965b1b1205b427e864501b114760ac8a5b1b3a02fc17f8d5281b31ef48e480d90ba1143e076921a82b30564273c52308b91366214803882b3056482d845d12322154ad487391919056622e891910aa56a452d87391b5602fc17f84e6829f580c61240d98e76122c2a940c18a1e03045d98b9b0abe1492060c50f0a3a148426c862d0a4e10b401c80c1069a157c5a1824d1751030621682b1117222ec8cf8855231a07e4b8e918f00c603040ac814f0ab6157c06c899705de20ca293c55f16b11366287851d0a42155c32384d911760d345858b3309c2073c30885f9031617342e794c527ba1f0c8178ba889b321542af84d88a43157c5ce451d8a1e14743188659122e467c8c689211186246442a8521082244e2290c16d082a463ca69814d0a420ea40d481d916791476287851d0a4b18b432c8523ad3e2462290c5f91bfd14765a9862d0cb2245c4a98a5b174a389428dc2ff1711145eae58c888a1f158c325873909a113f6ae58d9c89ef18bc4ae44f582aa306a278c9e10dfe2982277d5cb1b2913ae3c8926a89d32e940ad918e89cf56a46ab44e59bba28b46ce44e182ca37fc80340a98ad202a226ecc49145a3092259d0ab217a1294259909d00923bc226dc5e717b51366ae58b9c89af135c26c84a51de9136685784bf1ddd135e84d90a109663bb226ac15b1b49134e8f78b8c859b) (q (ReplayFast.packedGroup 6 0x147c35b85a081b3043435783950dca35246248bc7001a0c0c2f3829f2932178c42b88550e2623dc48c97750caa1dec30180d90b411b96357810d0dca1baa33bc5690c5a19da372ce050dc91bae006810d0d5e1b9420f839501ae039c3648313174a37fc0b28b750dd35b2c36746e5872a2e1c60486952c2620e442a81e88d6f1c4c35b46e1a5ca035cae045cb8bea172a36fc73b0ba51b6681d93168daf156cbbb46a98ab628aa2e9c63113e10436006810d0d5e1b2435486d7053e107c1ca84390fc60c4c0b296cb0db22d146158c1f063a105c2e946d9872a039c36c86df1b1a33742f3808f076a106c42746df853e105c36f831d0ba51b7e6738157019e1b3a36ccb9f17562bdc5b746d7872a15846018d2b1a3e179c1d78313198a10640e846d58ac60dea354d4070019174e42d94988b031afc43091ee896b15942c042a58bd612d415244058aca15a45bf410d801a1b24357810d0c8e1aa41ca862f0ba62fec2028b388d53156c35446d181ae1b3e10e8f588d53043435783950c8e18bc2e9946516f2179c51545d3a5ca214c42a885d12a623a448c85d2821b1abc1ca800d083e18bca0286c90d520434365c56909991b263c587851cd20f5402e87670d951aa635783950d91043621c87e30d9e0a7c972841b10a6467c45586a9063a04345eb46cf821a2f42365c7ad0fb11b262f3855b0c5e1954515891910aa4b9428087451f42319a363c8c92ba51b062b2854e8d7f10e43f1955e8ba718bc3f185010ab6183432a857d0bae174a35ed7d90aa100b6073802c8d6f1decbba46b1a62e347a344c82f23b629b22e5c7b107961a22245c0d11f090586316816087df245c474851883ef23a48cf85010a9a122c2e585d10afa05b445983ef03ed1abe18b800c8d571b7cab946a9a3de2f52352c4012aa51a862f385e518851a7e9728d3084bb09742e5469d8d2a3e1234dc0d129e91a5606880d7170d1a463168dfa8d1f06a43ba45bf8ac616fa23dc47b2e290e461c895ce8a33156c28c446b883211aa050c6870141043e21a810e883b0e5406f42458f4a0912114c41d04510ace20d82b28a7718e429d4679885a423a2fbc5d90bed193e2f09492821f05dc08745e388363f62237c1a508dd16f625091ce89b710ac2148d62838710ac217842d190900ce215842f172d00360e1800d09b600cc2de864f0ca220342af8c3d1bd2296c90683bf195636f44bb8d9e8b7b070c00684db0ac600cc2af862d177a30f46ba85bd195647bc8cf8917105d16f66ba8a5b1bd2006c1878d3c8ac30e545c044db806616f4406800d0386158c2fa86fd027e136c2b08c491b0236ac8f7841110c221540a74561801a158c53385610e760e545c897ef1701136e0e184db001a428c2b08cb68b7b070c26d8033001a158c2fa86fd027e16f42a286790bc61a44608467997ba31fc2d28cb68b7b17d437e813f0ac2138204bc36d012d158637e85f50c8a1ea440187d70fbe483415b87490b7a0b6204bc4230ac2016430887ef0e52017404b95568c83476c41745f3901a0c0e2b1830289b7070c0198a5b0bea151426d880d18921bf409f823b1b55136e52d84db14b615142fa86fd027e178e01c8d571b5616962f386c889b717d46088c491c4a1bf44ab813f09b51516215842f1b0103962ad855f1ba10336171854505c100ce06681c31bba18bc6b68439186a00342af87451ba217d437e813f0bce05546cb8165205a4c5c20c885310ae254c44d88f710021e4436187df0fae0ea43bd884f0692169434f803304e203922b0c42300b21fc20e1c55b001904fe3c587851cd21f5c3d6805c819b003452d920d077e18b405e855b194636d46cb80c18bce25da05ec55b1869003600680cd101a030405e813f190a158460b413f819a030405e813f038615862f386310cbd070e1df85e7292a31da09fd48907f2299c9068c0d077e04fc60540cd818202f46b68c0f18f618c42f940c1801a02f4066880d038615842f185e70181178e0e186410ac103064068c4923de218442a880d01824b9460445618cf22f8a0e1c1c30bc61582320c631148115863d48645077e47bc2b0886109b75a7c60f41c38c821ea434785d70bd6136c37e81c30fad1a3e316865e8d0b0ee420884528c9b18b432a4641a41a2f5c5339489077e0fe45ea813f82ca40540ad877b1ff21d6c3f740cd817a033409f85e38c6247bc8cf89170bce195227bd2e51a7504fe05e80cd194604fca4b85e70caa246442a8692827f02f409f80cc83871e24342413f8bce0efca4a8c88819b2f6461a80cd030e30ea066c64517b21ea42b0400d8bc61904216863103861a3c2d38659122e2464490919f10aa230c0fb80cd03ea0032066c1f5182d003621686311822271c27b86592dea245c48c8921233e215446181f7231e5c7473c813f00c6389c01b80cd001919062f181c30d1e02f45e98c850c5e19022f1c1c3017a1a3ca4b8d6d0cb2246442a92e52b96178a0fac415231e06a4a6941c383ea19340e146938d16571419241f58d1e07d405e9497144e19620fac0bd0d1e525c32c891712a6389465441c38d1e02f40e181f517ba04f45f14691803e31220e1c68f017a070a347d49f14cd1a2e98b8c888d0b1e0c2c34683a3de325233dd2e501ae216444294868ce311dc7eb45c5a5ca4c5c68e40bd8b8a296c05e880d0ce2) (ReplayFast.packedGroup 6 0x1a321f7d30b01da192440b873b07dd005e0cf800d062e1c7c23380168e3f36642ccc1530b311a3e48b8919233e215434746f191d2531c28c46838d06357a347d1ef0d1d07a600687710c56178432b89171232215447a81e88d3f058434f40178c56178432b891910aa4c5c64480171aa51ba63188a271bf50fa607f96f283d315fcb0181e902aa0fa234fd3171b31108615586f086630c0467042fd9a6218846b442fb8826104469242d398ea1884642419f85a61144006819f023215a4000871f1cf9067e3a982d3001a0bec17e8415033e1fec48c892110aa230cad5869e833f0cc46e6819f1a990bf63a982d3001a0bec17e862b0bc2195c48c88550eea181217ecd4d0c5a190497242fb85f61dc431585e1082a4854214975d05fa2ec217dc2fb084218ac2f087810cad10860d88cbb054f0c8c22381e12d5a0a9c21095970dd10bee3cc878f0c56178432b891910aa1e6c32582fb1c3e0ef43ce47a1a62e2e923cec62b0bc25cac32b479ba62e35723cccdaf02c24c5a3c7c42b0f1e18ac2f089de8f1f00e46d747818f0224623c3d18b1a591e0642a8775a31e05340994771861e001a3a9c2d30bce2a64747469d918223946fd44e587e20d02169c00d05a61a7400085e129761d4c5dd85690caa246442a84f7001a0b4c34e80010ea62eecae285e1297615a432a891910aa13923b7d2e516f91d7e2f0865712321d6e42a85c482671e2c099469d85a61d4c34e475782ee05cc64f41bf82ee06fa34ec30d01ce1a721f4c59f07d25452327c1570c9d1d4e16984650c5e178432b87099232144647a88550bc215fc0aa81e9298614442cf4465801a1192375d2e51a291196003841d08c91ba61e2878b2b2a59ac02f807f11511a4e5158d588d1f4c5c64742d3860e0b4a292c9190dd61ba2169c00d062e0b4c6f087fb1232215434942d38d1e0c5c16987fb0bc2245c48c895310aa3a7c972830f1a4e34442e295e1078a108c19187910a4a4c62169c31729760c3c169882e8d270c3c27b42d3922e24644a9885525ca0b4a347d74d0d1e0c5c6548d73002e3782347c3170d1e1fec48b8919233e21544ff86928d1f0c5c417891910aa4b9434747018fbe0e841cf86ff0dee55ca347c30f1a6d005e21b9036801b003400b87090d1e30d4380880d29163122380c00d2916005c3478c490e020e546018b450e1230d43a3c413085e465a3a1c7830fad1cfe21784291b911c761dc871c8d7322e48cf959e8d1f005c380868f082a003435c880d29162f1c18085e71a0a0ef40e846b9802e1c041ca868f03621cfc3a18a5b0d722f1a3a1c68f0e4f1054393862f105d1cfe1ca8b5b294e31ba347c7090e020e5400b8d35083616fc31685d483631054318842d0362195c51d868f05891cb698b8d968d13377469a862f0d111c9e21789448e3b0ecc6c641bf811e0ed40df46b9a94e35222f9d3171919005e38480170e3a0034a4586b9060717cc2df40178d720e54006948b002e191c22583030e5a30243938b4a8e5b0c0c384871d101a005c00686b9072a18bc225864b16822ffc069864701ce081c7bb92e501da15ec42c85f50b090c0e2f683028e4f081c33ac0ed129917b631685ec86071c2435c8395001a522c181862d0ce90c0e35c83950e3a0034a45870b0c5e0c0a1cdc3af07351c7e48c88552b510fbe31683ef1bf51c762ad86b9072a039c24586b90c964314270857b0e2b1bf42fa813e8623065c18846cba62e2de235cc0170c8e4624006419f87663a9a00bc017033e1c245ec800d0e020e5459a8bd10ad202dca458be28d6b104cb7183ed0dc10f9e35a86b92ee9067e006948b002e1c040cf8b4b072a3024069870907ce30ea0cfc43b033e20343808395002e1c245ff84971681160eae58bfa83eb160ca80419f802e1c2438083950d9618c432c891910aa4b9459c905b17fd005e006948b002e07d438083950e12039c35b80d1033e179c1618f790bea32c20cfc1f5101a18bc0cf46b796c220345ab4017801a522c00b8631060715a4a32401783ea1c043848395001a039c38a871d0f0a1e2c2118e6900ba005c3d680050d6e1d3c7bf87f906051ade734878500ba1eb400284230f1618c47bb81cd0eb604fc7bf85d70ff21adc32a471d9bfe1c6e0b28f568e2b035c385cb7d101a2e1a384c305001907d60fa948b00191bc6222923c83eb1c041ca80e703ea122c7c280d7169d07d63188dfb0e020e54073800d122e2464490919f12a6215446183051f0a1a5475196650f2205b40fa8631122e467c8f8891910aa5d441c286f0833f003417f819f18d51c06183800c836310543808aab29a6214c0d88faa8e03463c20a8aab036e534a378c9211186246442a8917233e17140fa918c8ddf4b94b028d3a8ceb19d469d40c18c620302375c9171232467c42a91f1262e4b9468d46e990aa1aba372c55b119d1ade48b8919233e21548f8869e8d5f4c5c9728c668c0b4c5c9728d248bc710c412096de81b303b416e400d81b200342f186c9062e0e54301cd13172230446ab8157083e039c1898165019e1ba466945e3801a1b2406c86af072a178c59d8bf901a6302c5fc841f01ce0c4c0b296cb17ce056c36745e381b20e5400686c901ce059434d81551ead147e97285652eed03660068a3d01b104362b480d102aa4e840f486050c06216442b88e311ee)))) (q (q (ReplayFast.packedGroup 6 0x1d6c536408d896a07a42f0862b00e6005c0778ddd1b2e28ac2df8d970e5a214c42b88f7113604540a984190fc62bac0df84251a6a0c5467883bb043a06f40e0834902de05d404680950afe1dfc459859f08fa231c28182ee837f365c3968853113a043c6da844710ae23dc08a815303c20594b5c877b16661fbc3f88d35062a1ca4391944b0c1e33c402f83bb043a40340de96a50ff205b418d900b0e1e0822077c3170626178400b80ef1b562f1c6828419028b0eec0e840ef8bc2005c27680ef10a6215c44e8115028a36345cf81bf19b905160a9810f1756051467344ed8fc6059420f85e10c56005c18683cb01ce5b2c9888603087202bc42b8855022a246432a84ed0ac62e7a276c15309da051466280cf053e1a72276cb810e122dba25ac1e900e6005c3fd891910aa12d4ae291bb0d1112d6077872c89372eac0678d2a83d301cc00b800d1bb20c5c20f841d0626039c00381551a8a46ec68096cb06a2369c0b286ce80e7005c0f48073054a328a039c1e900e6178400b81732b8a0cd41528db50afe3774219879710290a96734878b084657141ea966f06261a920f4c073002e07a46518cb70be63234429889d280e043c64c41e9802e01cc2f0800d2e9a07a46ee8dab280e054c7948dc883d310ec4ff976f10c2365c42a80ef861a02be53686b080e70034ba680171bb232cc2f38155280e37144d38f2910c2369c42a95c514da351200bc017021a0034039862b0bc2156c32f4073877e0594233827d08a2055407780af0bce463c42b811500e606f2057c001033a0a947f98fe10bd60f840d78cad015e3b1a00bc55b021a005c406800d093617843158655123221540f484510ddd07a60068017021a126c2f0880d16660c3cae2877b03d1126e2ad880d093617b46a6449b88a20c3c000440b88262b2a1e2c3b30a610c2eb12891685ef0c2c17b436f8dae4b92145d213230a1aac205414182a65902086c141021a0a2c73880eb0e9200341df84852e1a0dbc31584ec86df18b424d416b8f1205aa145c317091505060868467001a0a2c0a080010bc218ac08685bf0caa0efc2924141821a0a2c114830d01ce003406f84b506de06747b583050282034485183c48283044c0a0869a86df110c3d59213280a0f2c1b78e590e9a0fec1cf83132ae512d62f0862b02da05dc0b9836f0d52321a1b7c4430f5650141e5968081bf037c00380e706a20c141b7428b860e0a2c18b800d033a12d42f0862b0ab6195448b8919233e215434191f1061e0c9225acca51b6e05c421984b51ba615dc2ad903c8a2305dc0b98c94854b156c15243c58bc218ac32a891910aa0c34357428b821a003432583c5051511262ad8a40878b0c8c22487ab2a660f1472c86010e010a2e18b862d0f56484c72c873b0a2217841458525922e24648cf88550d163a0421b93171aa5144665285d31add0a9631686930d1e1952138c1770f2e46f2086c52d001a0a9408694bb04e2149473487130a224e5469d45118bc21444372452584e2003429682a5021a52ec2f084ed8dae1712138c00d0a5a0a940868d3725ca215448c94bb0a49043620f8313001a46ecb65831701ce04342f0862b04e21a5427685690caa246442a860489db05946ff8b87174a1b3c5ba4271883e5b2c138816509da15a42888dff11fe1b443cb81771ce91b465bd8b690da22e62138c3cb060a09c2384c21d07764022138c1650fc6178427685691bfe09c45b38b6516c610e414f80d70d3b0ccc7ad42718c9609c406b8f631eb23d6c300826f0dfa3d92138c569080a2de437e84190776213c80c8271201113b631785e10e121952086c31701ce0c4c00680070ad20d44086808f237605940aa8f611d6e02ec27685e71ec50436325822b02190d8687f8f00854b14b4006974d054a1a746f0836109ed1a7634e871f0ea63254192875b8f2e05dc429875791fa46f23a9c43b13fe218442a97510f2e3e2a38fc5e10fc60cd43a983251912215c42e8153145623dc38f4753866a27fc3ad8860866b108c3c58e69078a0c8c39487232aa6017c19a46cb80be1f6234ecd3725ca215448c8525ae1a0a2a1b0c5e10dad0a9620f800d2e9a0d8418b869501ce0c14a02819d1ed61d5c1524361883e003418b8313060a50140ce82a506c259bc3c583d50d4a39a21b0c69d0a490a9607380070ad20d447b58f77054a32b4a908360873721341cd45258bc21f8c357852510ae217432a88f70afe0554365471f8afe1b2ea46860c8d3b27fc28888608c9f08747b6452d801a571418694bb2e1a126c2ad86551232215428884fc89371aa46cc41e983d215a432e8ba483d318ac32a891910aa1e84327849a833f197464440178a5a005c0cf800d03d2576434f83ef0f0e18b434e41e9836207a434fca990ff507a60b081e88a5b067c232c36d16162ccc3078737090a1e0c401874d0099005e0cf801708ca0464245ce89259d119600b85690232119431585e10caa246442a848b0a5a0c9400b81190d3e1192296c01709160bfc08c852d023d122e186848a8d3f17842b4862b14ba1952245c11901ce122a346c317000d0fbe0b092e4802f005c1df819e83d34b94638401783d2003400b80070c56178432b891910aa4b94365401783d2003400b83ef0d3e18ac3af43ef87de067a17bc649089e57b494a930b03c2107c51a91e705ee) (q (ReplayFast.packedGroup 6 0x515c2ab85592e4e368a2e9c32f0b051716076816d0f221cec462940f24a5160e2c18ea88b770efc6ad45a1862a33522c1c315087d025e15b80968b0305340ad81331b3514c63f1857f11625b3a0e2c415038914b62e8818501361fca0aec15d02be00aa292d6791b611426b7392e48a07035c69c44dd81ee03d45e944b591c60d7224cc81f0b751216280890911c6217a23ec307181d1026319948286bb14042ac835c86ab18cc280855922750c2e1b684851ce10bae9f2857f2f9107a6076816d0e760baa06ec1e9061a03720b7c745063a491206ec1e906160c1418b80dd180630445a2829f0931037618b847d01ba058c5e8840917a5058e312816281bb05bc7a491d90e260c4c1aa8be717f2188c605957d01b90d561aa85832c2e2ce224cd419189259ec20d80cf11060b0438991d8881310248ec447da83247646048c1708131c4c1aac41b0cf50ce619c83b123f90ce65f583b7183107a6185941f03d10cde70688b9053710ac10cc3b108a507a618581e913620c1c14d8c35189210bc1808c03168a033c0738bf1186a18947a4925b183e30f405d83b7043a086404987131d7e3af41aa87ec85370a6c4d88c3b0fc60c1c5a08bff25ca216442e883b06022fb43038c330aea199c2f782d1aace000214dc30705362ce40b7925b2b52300442c8567107604ac049830117c90a6e183829b24b605bc073842f1e920b44180833717d2307497291910c0d0cde21787e31e921894aa487130fda4f6c0b2846102b60ad47ac42d19e922cf40258301166d0a6e7a4830713622d2c61280d309ba21644428a4b04c70c045fb421981ba0edc44197f483d30c2c0f4829b18062d1461a8c11043231242a280cf0fc6104c14f80f70e8a51dc13193b3111a220c7a483e5183d0a6e10c82d1181e2fe460b8b3b0fc610bc069862310ba3aa47a48c0b0756303428086390aba0a6c306894d17a603b4995857f00010b4610c82d117fe30ecb1c8b4085a30cdc0b78219067208647a4963905a2137219cc29f08562d2c31280431d521f8c38983330fe6108c59e433782de126459c42d1a322182210cc40928f507a6185801d061607a410c8c0318222f7401a8c4884333d2410c8bd917a22f8c5e98bd5038613b210ccf490432303c5fc8c0b085a0c540258be684333d2410c8c25006a2fea10cc4b5062a104421b821917ca0edca974219886e0a7c23e8461076e1f8c5fb41e99e9218942bc8e511fb608649f985d703d230d45ee8c1f1856014462241e983d22f645e88bd317ae2f54214833683d30b4419c81e9184e5ba461b433998323074610850101fe15649dd41e9886e07a419bc411053e11849728ea90716182c42b8339066e23dc2d044ed853e1f8c23044b585de2ffa23ec419053e3aa41c5821d17d90c2e185830d06160c1418584b517c211f48dd8c2288fb301c20b830b182a0a7c623831308f912d66038c150616311c25a8c23045a0c5c5a444b5896a30bc2768581189d13b651e96e9189512d620b841f053e0f1c23ecbf5043a0e2e06b8f0d25c90c2e18582ff08fa30bc1858c39188e301c25a8e89189e0e2c61187e31cd21c4c06b92e510b2217447185010c7239bc42f857f18821c5462544b5980e11f46238be1096a313c2768c231cd2594438987290e46184430780d725ca214c42c919f11c61404b32885f02da556462082152a2d13b623e8c39180e311c1c58c2e89b310a475444b588fa30bc1858c390ea21134a45880518961e4485884b488fb0c2c61c8c4705fe301c23e84b5984608b41838b4888fb0c045fa943b189e10bc025430b861630521e2c42b07560c7449b840a861730e4623847d185e0f1421584b5189e1f8c185829f0856118225ac3bf0cda308a23ecc39085611f4ae28c230822572c42a88bb08a60c241db8bf488fb09f462787e308560cd46038c23053e118606b83331d510f1660395c516662404611430b9846050c734406587560c7403242f790c2215451642efa0764b920b1d3f302c50b466058c0d2dd2304a0f4cbfd00a230120e8cdff1fe507062848148837f5c64b8b8460837b056c60d416f81a2035c59c40df8bb6583a057c0df00e6005c00681bd02de0efc738879108ca02bc42988fd252a05b473a8dd91b8a22f46d341bd80e6005c006816f033a06f40ba83bf02ca05547f041bd877e119c0de40df80e6037c0b5c16b00d9037e0398317002e003406f91e7060a0ea41df85e1037e05cc0608b9f0daa355a0dfc62d16b632342b18a2a837b32cc6be86d91b4d050618586548183050498b408d811a01cc0de862b018205dc73887910ff61d5c48b40c1837a03040b780170d3e36d20dec0c102de005c0068dc51bb210a41d989a2811b03040b78017001a06740de808c818303041148072818303040df848b00e506fe0b78073002e003406082f7037e17843158e1b1b1a365c20a871d05a106fe6e28da709b23762060c16f001a067400b80c1037b05d482340c19b8a32cc0608da682eb05dc0b98c9882df09f4039408d9bb206c4659407380e6005c006808d101a37cc2f0841502de36acae28335078a37220b7c3b9262e215c42a88f7117605bc6a4840b1b020c04682821d2d4a0fac11d416f96661decb5c40efab8a0cd2046c00d002e01cc34f87271be501ce0f4862b00e6005c04691bb1bba571419a8d351b6a) (ReplayFast.packedGroup 6 0xfec1fc877b0d5652c40f4843f03f636e46b88de319ea05bc6ef41fb882e54ec0fd87e30446359c66a8d83063a056c10e834120ca225c4a984090a7a5b3a111c7e3082e0a7c111831d115a226c0ad833c84471f8c20b8ceb1b96056c10e87450a7e41920fdc4171b9e361c6858683063a0a7c0ad821d28be38c412a8e6a83d30f443594185830203f418b81851bb607ec6dc81e91bc61f8c21a835f053e0db20f4c3171b72119c0758e7126164a546b8850303d107ee18b87332972485ca5e95711ae203b43148ddf1bc610e428a4185830203f420b8317034a060c0c28dc707560c74214815b03f61abc3f18223073645bc0838df102da1e5c462889f10aa226441f96c327c5088e21483ab082e0a7c35f88bb08aa17b418a8d0283f710a423380eb1ce24c2c94a85c51afd06160c081a5062e060c1e887332972062422395711afe151407686af053e1d1454787e30c0a4eca07ec417062e06143f181fb0c4e1cbc18387ed0ef603f42478315087e088c6dc8d7119ea0c7414f821d28bd088e18b848f0fc6088c80a8d6684470f140e28cea81fb07ec313872f0fda1deca1f83f907f60c1c2b981850fc6105c0c08317062a543407e8ca71ae233d46ef8581087618f414f821d0afe088c19980c90a6a13fc9d6868884470d24111889681fb54341e8842f01fa071466a40fd8ae61aac173821d076e03f40ad8745201243dcb72876106c10b9e01a8c6083f7105c18b82e703f6376c6dc831d062a33d421f83f085cf06143f18417062e07ec6538ddb0c7a140c9f28859110a0b9c67a821d2c4e0db61838d7085cf060418b86ff14c20bac6ef41fb8302061418b81a5030632d4154830705cd061618b81850c4e1cbc3f6877b03f601a41fa8de280d3189c39787ed0f0650fc1fc873506da01a4b0c804c83f70c5c13e83151bc65b840e28d0a830b060418b86af08ce09f43588ca71bb635c46dc84370c7603fc9f28853233e4ffc0fd8ddf02da17e43d49489056e061420083f90d4a1fca358c41703020c5c0d28183196a35fc0ad91ef2a7e2182357c181062e06946f181831be91aae75796848447222c34440fda68625c207cc29f082e1b841c5951f0e2e088c07e80f905bd0fc610e83f08d2722ec20545a1a85214cc02a8806873735c42d08d7e85cf35c41738d7e83030c5c0c04259919259920c0c259180e348c69c81811a5e10a411d4259830209646cd8d91184610a41ccc3b308264b04536425983021a4c1cc8c391b720c741d784170736378c3f18435021e377c12c8d71053e22ac1af88971bb61a3c235439b88ce296c73892951ae2377c3c8816d086218cc45291bc873306041cc83b9046a1aaa087c10f02ee17741cd46ab8772572c42a88bb08161aa61838d668733037461786270e5e0e62349c1810d2636e418e8c39075e5a9410e831519e91a4e0c086928d4b1c8c394805d042a07d2349d5410d260ee416c86a48d270c5434946a582ca1a7e0a98ff28d3b574c3aa833c83030c5c18381808d1f189c39796d08303060461c8d9b02a634e418a8cf5043a35c41dd829f082e0e2c6ed86270e5e1fb43bd96d68a7f0d2444b888b081214fc9294181862a1a2c13e83150d3a1a3c0c08d5b0d3e102a0c0c27d0d3e1a1420581808d3f22ec42a8a6c8d3b305462784390d27308c0e28bf48d1f0ef41dc8cde8d17348c68b8cc908560712344c43928f10f3605583cc8d07361c6e782411a1519ee3139440846b10a420982348cbf50244ad43798c721d143f1895311160de4455460586364f4a2f9c21d18c114de757944b0a6d06062178d8682a305440c045ef9126494a2e9d19f2ad916ee2ee914a8b075b3c477835487eb40546e74255adca09521f8d3e502b650820d1c31b07e2108c0d187ee83070c1c06e818307ea361c68b87e30b06035c2d08d5b07b61e2c73483872c461c4c6c186051af116866b38d1708260c741d593e502b6215c44d8341043a16822c1c2e7066a356a173c42f05ce345a1fac0dd03060fd42dd85d30b0634bc69183db0f160e1cb118d4b1a825c4c3cb84770be60ec42f745f39a5e17cc12085ee8b0703741fa85bb082a060c2e987e308560a7c06b858307b639a438982c12752221c18d88231c2e4292305c5e3234a5b3a302c6350c0715fc24245f3a266444c18a94708ba7353c6d880d707b61e2c73496230e2637bca488887116e0d722ddc3f50b76174a2f7c3151991174e21585d31a5d17b618e87e3108222b43fc88a1282d174e1d5841121e916ee19783f50b0710ac2c14555843a33aa1fac0dd03060fd42aa83351a451556215829f0aaa1f8c17783351922485ca5e94b90c5236b4076857f0e8a46b473745559b620c8c1e182ef197a0a140c494b9088e1acc2a8c101015605740ea43f588560fd46a782a918e6485ca5e94b90c52352c07685158e8a118628087e302b615fc20488af10a623cc4ab88eb27c620042a885550a2a16ac2cf43f588560a7c02584610fc60c54685418384fa060c68b85bb2a760b9e02585a0830709f4a9d81831a5e17b463990b526164a5473880eb1a9603b40b687910e761404319857f0ba6231444f88a3115e22441fa82e68bdb0aa42e9c3bf1a45060e13e953b053e174c17783bf1922192485a930b252a113c73880eb2bda01b42808dad01da04040c180c70e7600ac37c8633014a))) (q (ReplayFast.packedGroup 6 0x604088801b101a30940a7831510aa338445d83bd08a5006e20a81810c5a006c6128641029d006e20a842b00361d140db873917f506060c081110e4217842f5802708a2166c4068e691b025714389939501b5166e1ed84230f161fc43f7962321ca14ac85485f50b36180e42a85f28b37166c8c745f59afa11dc6bb45f3923251ba2f5c5e1015e30442f583bf182d17ae4068c130b8a3a2c48c88552b8a188a2f0c0fd0019009e2278649004d17162f385d91825154629e88788a8f4b94602440b888e0c8ca5c83c303121acc142855083030efc0c04027a6164a54af6810102ba01dc03683db004d0dd62ad8c3c83030444ae285c50a8e108ca1f880d03020e1c3c58e6907b61c4cb11971306ea35246a1855b08ee1da484e4375808637246f98de90c5615fc2ec855f091a195448b892111fa230c2db96eb06ea102a2e2c5470e421e2c1ed90e52c465c4c854842b0b3629a22a3c547101a108ca1f80af08bd151e2a38721011a187462445478e4202342a3813d180503f62fc80fd02be03f40c580a503ad1606601813d1811151e831801b189106de317941b12be21e40db97568a8b1764bbb42e58f2e3a7c4828e748223044417285452b8a2e222a2c11105ca571439c8465173e04f45d242e58222107417295c50e7211946ab85d91aba151cad442e5883a5714315873908ca0b944068dab0bb215a4bbb95a885cb10ac31582658bb2277a088c11108a209941728b89066a0efc1c3851d17162e5c0008797101a14562ec8e7685cb099408882e516f2114428a8ba514b601a40008b9f0c5614de2ec836e8a2b203400d42e5882a11441df8721070e39a400087130a2a20343858043178d0996088826505ca3434228949910aa24641b88d5d14b60004281c5d9063d0dc6406874685cb11441c380010c561e2c1ed8451066a0efc39096231cd25bc438982e5101a036c6c08d7b019e0f8a172d75d0c565cca132c11106e20b9440684510a6e000428195d901d639c439d87911c0a346c2ec82648a7f176432a453794b6140a1b8c2e52ca2189c7348713101a1e2c1ed8451070e00043159631077e3524b1185690d2a0f8c6a142e5882a1bd4864426581ee158c18f891704ca222cb12837105c908c632483db00da1e34b2682308a2b10ac31589aa8793239418f411182220f24406845f0916309222fc3bf2b8a1c847348c171812050c62443c987922cf4ae287211cd22ce45a287130d690f261e48c0b0856117cadf8c1e88bf1ce48cc8bfa879357143908e6908be15a4b90411182220f24aec80af0a2a20343908ba48a2b02bc39084e08793044422384510c96576405787390e5e1c84313943f0fda05941fd94bd000217841e4880d1aba140e7028d248793433480387d30f8a1f3c300909907420e7c2b681b300f61db487f82811dfd044608880af0e420f2440684e08223140c08880af09fe354439c842923323432088c1110a07203427f83c9815e01a4397862702ca0f243f6833f02aa1f4c7f944ff8e4202ba18fc5630c990446057872102222484461918b0c421ce468d4111815e1c84228831f0222158c73e411180021074323872f0c4e0594a1f900707f2027c10395ed0ada0444b24924f25a10c8622e8bb0863f17ac32d40f98c7a1f8c21b829f082e4b94429919f12a622acb32831b06420c7c0b683a10f2220043a0873d01f111562bb965e87eb077ca6087e087e315dcb9343c5863a10c4a6a439b885a07121ccc5732db90db6931853686c303b455d43498bfe46ca1a0cf1b1e3a12dc78b433d87f64bfa173c135261509ae098930a84cf09ac133826904e63c4a133d12704ce3d02135d13f1e3e09ac88b42719ff63f840d78ec683f73cd488a84af1e550616a93974a802300440078e32830731cc2f98c90825f04bc98540df861e037a09fc35d27be5c7208ec0ff0a2903f6a5b814b0209037e07e872101bd035620d829f0c4222e408e841b117222ec8cf88552a3e5994b8e81eb00c60354065815081bf0c5c0c180df01fa34e43c58e69066a0efc39187291a5e10546a783b32c0a214c47e82551a961e1410a805d0dee04fc3ec85d70bea0f644278d41012a33220c1c0df1a8e0c5c0c18d3881bf03f415280df01fa0efc19a81851bb6371c39f8398830b037c0c280d7083607ec21a815503de214c47e82550836035c07e815503de215c08a8e690e521c8c3c582710f0a085402e86f70fb21f5c1d483d90bea3aa46ea980119e909c64ed8dde84ab18d413842238d8e58120fdc0fd1cd21c4c19a8db900861aa206fc18501fa594430783350f1603741c383db062e588c0fd843501be462431c82231be2379c9fb8d7e8447060c6ef8dd51ae21d142c140df830a03f419a80dd062e07ec21a878b07b6588c1c38223196a37c46f3817d0f2e037a111c0fd030a037418b878b07b6588c1c387e31cd21c4c06b8183194e377c6ea863d0c0507ee6dc81831b8d061607e83bf066a37d46e78185062e378cb4789da830b03f41df8df5062e060c6f14181864652e40c48285078604040ae81d501561aea0b7c70d153903f618b80fd1a720c1c18a868a81fb060407e816f060e50fc03483151ab60fec1fc8db119be1d1401a8c91296207a46d6860b1b2105be0c083171b3606940c18da881fb060418b80fd030a189c3978573060e50fc03487ed062a) (q (ReplayFast.packedGroup 6 0x588c73487132e820604132959b0be6343cb7d8d6284cb34646c08d7b03d3035c0dbc56507c506066be8d851a2a359404cc0d70131045e08b88b8829f31ec0c0880d029d06063c5842318ca55441c38c7f1902180c9724151971a20345cb414f877e321208bc631022d032e3758d7c806f106cbad80cb03d600dc0a84111862e2e22040c0812eda0442040c11108a20204605810d1aad04f6bb680ae822302046058d53022220346ae8069015d0446005808118ee354c0d88c0a81030a9404084ff181e03f6406845e8103002c0888c0f077e105460b80810e4200342e2408197a618c432b81b901de3032013c5490811006e2b18b8c8017006c0058081029e009c18b8d52804f0c5c07e8d6f0c56009c6b987e30e425714734857f1ada3444389813c829f006c0058081029e397c6a9414fa37657141ed8b8d0e4235b468885c125ca21643c58e6911c61c4cb1195a31ad504be74f879712b2207c132409da3b65262040c12f062e04bc04e800b00360204607412f89160276005809d2376302cbb68072813b002c00d8d530302303a005c12f013a053c005801b00d24a54985810100ee02940b680ed0c92113caf690b5036e03ac03683171ce21cec37c8d991b2e1e441f8862b0a32365447685df091a1262097c09d062e006c00581e9029e0274325812e83d3306c00b8d96829f027418b809d0016006c0a7830f1a39053e005801b029e367404e81e91b2e0b2c6cc862f0ab614043a2829f08720c54a2b8cd901da52e419c42cb813a002c00d94b701da1d1428c8895059507a6a1f874507f60fe418a94b119b207a46cc83398c16362206cc0d9296d0cde223830b87a20c5435942cba97a36242f1831519b1053e04e83170016006c60d80730e72002c00d8c1b00e6367421c8d1d053e50fc3978627081e1fb43a2877b2c06214c42b888b06f223dc9298d892c0203b49958d98813b002c0a7801b17360c3404e414f8016006c04e839508ca0c346ce8d9929761ce46cb85d90ad25e7c32a409d829e002c00d809d1cbe2e6a04ec14f0036002c72f809c829f122c0a74257ac925e2a0a7c01b0016053c186801b0016053cbb6800d00e6307c6108b3d17f608c62b4822f8c5607362a29498829f306c0398739173602767028d1c8017002c04e8027029d06de001930f29c9053e005809d0462002c04e8f3f001602741ed806d0a424a540e3822f06310276005801b029e0c3c114929502da02045ff8a5b2bb203ac61b8c270e7639c43c8831517da178c447881f1ce9020652d80af089e1924af692950c9601b4aec80eb0ae61a0433e867f0df2004c987809d04d60204300833e83471becab0414f8916002e00d814f036e0c5c0d180fd081617346f085d90afe52ec1ed84230f161c8473496512c463774389852b1bae039406b8501091a11dc0059385039a3a5c74985c30fb1002e6f096231bae123400587d9280244d48b2831519ee51c4134911c801737846eb848d1b761bdc37f849504ae002c67b41a381fa52ec20581a3061e1f8c1ed87450f161c8473496230e260b2c6938db51b6615fc06b848485975b3c4ac881f0a624fc42808dd084cb15fc2ec82650bed068e21c87e301fa0f6c3c587212b8a39a4b118dd91a6e1c4c6e980d70a02106c14f81a310bd099629d85b4836f46ec0db41df8bb252aa0dbc01b036e57145dd8e051a7506de0a7801b036d068e46f88e7115622240d141b7ab8a0e1c00083db036e1d14390878b066a2ed4b118ba70b062eca0dbc3db0e8a3814211878b287e0cd4b118d351a4e160c69941818e4201ca0a7c01b2376594473486270e2600340398c35297630dc61d95c50afe1f8c5ff813d81ae156c1ad40cd8a020332088c72101190336a6185a90a99006e0c0801b029e355c08880cd027a35742ad92952616040403b80a5089e1924af690b500da03ac37c930f07e2355417384b2829f006c0c0813d00d2357209ec42f101a060400d862d027a09946ac413d885e20343f18181003604443168415297a354418a8ccd07623a1c53489df2e66257c461858f0a7a1832066c01b0302302c057811108a2192c066812f94b604ba066c4150222006c0c08c0b015e15cc6ae880d085e06dc39d8c0b0e5e189c3b681650fda1f3c7c6401b8302044400d80cd252a4c2c0808077014a03b4ab8842b082a03ac738873b0f2201a4316813d0ab6146447588f110422154461891b231e19540a685d7277a077a09ecd8d062a0cdc66e40cd819a006c0c0813d101a36ac08881810c5a156c0a78daf05960c3c69242cb8a8a4b920a7c42b0c8e062ca5e94b70bf2364c076831519c20ec41208ea92b020b2c692413d83020334316841508561164b9988b90ab6254c7128daa819b044400d842b030204f440684150c5a0c3ca1f8d25062a0fec1fc829f19c252c40f48daf1b26176414d82411172230444588e5019a195209ec72f0222060400d830f0ae610ac20a8315287e437435583fb07f241cc0f4813d0c42115c65f83b11a3504f645c88bb12a6215471281ed0572349200dc1810222006c09e80af183e5764215830b17f63aa418a8338827b006c0c08111027a1144325812f8ae6113c075806d2bb21d343a486810df21cac7389295062a031c097826b07c202042d086010fc104f652d801b8302006c0398c25027a307a00dc4150856) (ReplayFast.packedGroup 6 0xdc06a85d9065e00dc1f480ca837339a43c595d082bf51cc8d0862081135bec5d54059a0b62e1a01bc059006e02240af83bf18e9057e02c8037011201ac0af8c6b085e0f6c1c381fd18e21e4428a408980d61e2c1ed81b90bae00dc1c380892c46176469f420f8bb235320f4c5d91a6d06e6318803700d60f6c1c38335077e07f43c88657122e467c4a98ea31a9a51cc69840638d2a352201bc059006e108c03580630372175c1ed878b2ba21fba0dcc05900d60f6c1c38721077e07f4ba687910cae3e7448c96fb196d018e035815f00c617641c38ca480c701ac0af8423287e328c316825c806f108c03581e907b61e2c1c383350e420efc0fe87ef0f22121439180370bae1f8437f87772aa500de82d86310cae3e7448b8919233e2154972836528e637ca013c7e3085a106c31886572936506c1628917123206e40318855041e009c01b4365860e2ec20f4c06b02be18c41b2843b07b60e1c39081fd0f2239dc2ec81e9055507f6211878b0fe218443f787d92aae07f21b2c3bf00d6057c1b285d9070e37821b2c06b02be18c4a5583071775057e21183d3262104ce1ed842302be04ca191cb7d0bb228f400340c78aee031a155c5d91bb109863dc8d3a847303440678c6e83cb05f433c418da56208e4921415f864606340ae81e5084101661838e8900b1052e17a876c80df44f4884826f04c2461c4e5912480b301ac211806f064606241e1818d297e492c155824f02ba0162037c30500d6192c1ed878b00de1c840af83d706ca052c86285630ab6157c5de4365aade15ea0afc78b00d60f6c0af85bf2c4642642b190eb0762146a0afc78b00d60f6c325962309a1052e2ff80b10e06475c3ee8485091101be1ed8647031617e40a5806f02be58241b243d989ee37721c2c76f1769081e3b487ee8133034424d406b80d60cbc17f80fc80d70cbc07e846700d61c84057800d040e0cbc07e915d066a0264086840b101a3124604850918610436626880d186d02665f1880d17b101ae19780fd08ce1c84057800d040e0cbc07e915d01322f8c61d8c4d00d610b4162817d066a30c204cc2070e4202bc0068385065e03f48ae864b00520cd4006852b021a1764602809918590e16390800d040e5d3432b891910aa245c4a980af065e03f426e836708760b14751816d0f220e1408692e507b101ae2ec806a8a5717645ef452196c2526463a410d811a003408683e289ff10b42198c2689bb00342a3840886cf2f749728bd084731b8c2e84207865e03f417f8206813b027432a42078e42003419780fd040e042c084844b08461e2c19a87f11cd2183c39482050026487c57e90a504720d9a103c32f01fa112c103860f2ca11336a9f8918837f5c640df97171c065c6a259c4ad22d906b60d481ac87b32ff474f8c0884730f6411c44998ac6133224bc56317650d8e20d81ea80b3112c0f0879f00b20d8a07ec2a501f91216340867d0f8111c626e93c2829f110c24e83d511f61d243a687612a96013207ec4ff08e203f423884ff01aa0204242842b2b8a0cd40a74485810211c427f80d5001651bc49088c30c4257145e8447189fe0354005840b8e42571419a8c3517fe56b45ec9473184d053e31585d9058a05f44ef8c26821b30acacd8c4881ab03540a7810d01aa0204005840b062e001ca3a974d08e25614430919f10aa245ca4c83391a7e1e2cbb9447198e2571cb18440b81aa043400580812eda1024057840b180a2b4c346445f836e2f0212ed4a925c904361c3810c828718c48f7855f08e1045e9bc804c821b035433d800c81ab0204005872104ba043406a845f02860f6c211878b2b8a0efc3f796230e26010c6a68d3f082a203408b4143802e108c3c595c50fde050c602445f88461e2cae287ef028631c2205c01717bd035600580810e4209740868cb30812069458895c5077e35146f9880d01a910260578c44821b32946ec810d0c6207a61ed84230f1657143f796231a6e1c4c0f48dd2821b043461b43e3811a311212ec721070e00320edd1e104b9031e37e85ff015a5c9c3ef80c703b50de614f944686b7179463641178bca4982088c5e70a85020600580cb18ee18c40408d530222356418b8b89022e0d6c6ab85690a7d0d6e06580812eda354a08bc0cb0102354c18b8b891232215418694991a19044606580811aa6002c63b8a3d1aba10ecbb683171aae2e241ca84971a190206088800b019631dc3188081085a20346ae806904fa355c6a8855b022e35640fbc5d9030305f4584411788ca34340348d570bf2299c3d486450e7607dc4cc41118196044408b830d1aa5053e18b841c822f045c00580cb18ee416c5c44117861e044606581171aa63434a538110822f002c0658c77085a343408b96e31aad045e065800b18ee10b40348d5d13d6045cb2340cb8102002c0a78181061a032a19cc5e50ad61952132c5632949032e19c83170c6239a43c5867b070e0cd4389977304ca10ec318835b01962ddc5c881e9171d032e31896f11612195448c88552932032c0be8d0e86b717642f28d76867331946428e690f1619ec317871318fe035c0db977318f90606114814fab8a02040058181029d0b2e37e83f0830318c41ed84230f1606043f88e690c4e1c4c1df962301b60b2c4068264859735b40f48d6a83031e2c211863107b655441c38335077e))))) (q (q (q (ReplayFast.packedGroup 6 0x2140188037082a009c124905b00b203145bc424998ea09245a7402785ae00c401b829520b610540d28ba5058a009a16bd4a7010a00c45b0842f006e090c5a942d398d6529c5ab416187b205846ee41ff8abe32aa0cacc6725ca3232066c55f2b2500c60ff80cd006200dc2f281950622214c42a8919060e467c8f786911ad9065601b8573060e0b4cae5885312a6467c8f7872f1ad61bf40348d73032a1db2169c081003e01a46ce41ff819a00c431886571232215448b919f2b960bf2018c085006e145c42a891928de329431686590cae155c2f28ca1015a1bf4a9c845514c212442498eaf062a31649218030819b03340ff829505a503162168631018a572a169c03705a63494183801f01010b4e01b80691a3e0c1c374808083ff0a540ff40c590a621548cf8919018a196214ac42d048507fe0bf829483cb0c1c9b3410387560792066c085019a040c29181ff0d2231ba0ffc5232b96215418388bb0d22188463f4103810a0c2a066c1ff00d20334081808505a610bc1214103810a00dc63385d90bca104c6478c8b015a1bf40818eaf062a31541628c932916168c01842c5858a2892066c2c9019907fe04280370bae07fc16b83210c62195c192c91910aa0c42190c5d71912572c42a89190bf23a2c65243118622572c68e4311a5ca0d8c0ad8d9685af0c442eb82d6862307fc2eb808505920c2e01b8c67191a418c14a42fda3de0a5216ed1ef010107fe03481fe8593148cbe940cd8c5a033414ac307010107fe2eb8085006e0b2414a94970cae245c48c885509fa572c4a9919f006e07fc64442958bae0a5416b82dc85cb467c4a981fe85bb021416985231d1d0b4eae5885511760c1c16942958bae021414a82d78c6210b44ef42c98ae6431214ac03713ea324a113c6270f8a1cd411387ec850b5d446da41dd970e15a46a44193806e2e1c6a48d250243048432c4107a94a2e7c5cd80d729465c7206cc695178d033621589de819718ac0664085810a296c0834085820e113c324808503260364315946f122e246447e88552b96032c0ee4193820e0214228800128de246442a95cb02973a2400540cb840a05b4065412f91160d82083c085020e064c317812f2b96214c42a8953123251bc32b86590bca052c06c8ead08ba38945c6414b8aae112c06c8ead243616fc24b872f0dfa052a097c1930c5e0a140ee946d025d0a1601b8ead1736077ea538d1c825f00dc0ef812f294e3482097c62f006e1764a55812f1a35077e142800683bb00dc0008b9b03be34720c9c037020a215448c81931d5a11745dd4193806e041442a891928de0362083c085020e002cae588551232056c22e803314d1041e0428193020e10bc31789f5058a5cca083c037020a041c42a88bb12321174228946f0002116c1888b748327064c2178243085e18bc14a862f006e2de44fa81dd0cb20b16217862f0fc6105453484590b1e22e445989530aa1077621782d6832700dc082885511762464083834d0641041e01b8ba5294e3492082d5cb174a526469240d99cbe0002042c085157e002c85a95712b96215445d891928de0b140348691020d0216183800b2b961064429885512a622ec48c808501b251bc005810504da0b1422b921703120ea41db86290cae175c2f282c8810b0c1c18b800b2b96215448c88bb10a6254c20c82dd010a0416a588427031652dca5e800b069a115c17e83a90c5e50c474787910bae064c0ee80a502090b7600595cb10aa2464a3788bb083218b432b85d70bca02141368457058a0ea41db818905930f340ee80ad19f50b161a68d650c4234b20dcc00b1a6e4f943788852820f397c6ec40d9862e041c0dc87e30c5e0b9406c94b9297a03b46ec82dd1add036601b82c9058a0c2c69b80d91a210c2e247862f27ca214c42e89530ffa21e43c8862f0fc65e1c737857d2fbd0b166da8d35058a35b2172c037059245bc6ec8d3701ae4f942ad850110a6216442a88b311c62464486858b0ca50b26005916f1b3106e608380371bba378469d8d9d297a52dca58916f27ca36ec07684271ae6214c4458379062a33da083c1b9020e00dc16487e30bb218ac1728325050e111c21c8107006e0b243f18e250ab6255c69a96b306360c2a192c5d90c560a1c315855b025e36d2172cd6d05d63442083c03705921f8c31581070e6605b41728db505d6349a164c62b00161ccc0978d88837315fc2ec862b0b4e00dc6ee8d3b1b3a4f940ad885310ae215447b89190372194c1a5850d1bae22cc2ff8eb2858b1afc23642858c562e940978b9884530874b1340cb86a639d2042c5730e5e032c90b8285010906e6b0d8de081971cbc2b9862d0016189c0dc822901960b14693812f1a6d0b16712895710aa1afc6db93e30afe032416494c2845336ec01b83151a760a7c0ad8419073233dc1d6821d1cf60f120dcc62d1ae6357c0978d6f019743a4a584085a85202141948336806f0cbc01b80d50bb20cbc0dc835b058a00dc06a862b0016032c32b8919124221544618621064a1c8465141b9862e08a4162832f00d60f6c01b80d50c56002c06581b90bae195c48c8855066a14821adc32f006e032c162800b06ca31ac215806b07b60354315878b2c460d6c4ef4365858a0cbc01b800b06ca08a463a4365865e01ac1ed803701aa032c2ec8335abc21e440fe42c5865e) (q (ReplayFast.packedGroup 6 0x2ff406b82eb02b6382a001c0770fee18ac2d383bf08ce1194034880f015e30d40b2896313aa2f6416b8bff000601b40ad82eb0d2e1be43f287e71c7e38e436282e8818f0a7c13b944e80ef0efc233846500d209f403b81010bb210b40a085570ab6157c0af86fd015a17fc063965f2e4e0f7c9ce91e11e0a3374b748ce682bf367cb748dbc828318ac32a8b09122e24640be919f10aa47bc6b1808127ca343a080c2850bb218ac17e855701ca1bf405680c72cbe0f7c9ce82e680ef01a413e846508ce0efc315815f00ee04042ec865503fe156c06384db191a0f7c0e28c5c8203246442a918f02b6065203bc06904fa119c2d38e7101d6002c985929500061e4439d831501da04040b68077014a0b2c2ec81410ab6157c67c84db03890506315814082bf01a41df85a702be15dc37e80ad0596031cb2f83df273a000c62c85d90241000e0018e7082bf18ac07285d90caa246442a85171ce203ac98592950f221cec076816d02bd09de39d854104ee201217ec62b0caa245c8cf94731b6a11246af42e78caa04842ad8cf0850b245c48c919f10aa51cc1424287850e07dc60642e58c5609ac6154249815e169c3258029184e09240c0426b8bb211220c0c433030109262ad80af1869057e3158e751206208428c8553091a3742081c57f0a0218ac3f188af11d623fc2bf85d906aa12343fc96ea817b01a405bc317056a023405b847d056a023405b8c350dd202f205bc10308ce02da081c2b5017a0034046810318261ba4124410384d60ad403580b7017a023413e810301022fec0af8c1882070ad405e80b704fa18c4046841105ca040c61542e5817a18c4208810304d602dc04682b504fa30348318bfc84d7119405bc307061e02da05ec317056a023405e8bd904d62f4c15a808d00d62f5417f836710aa22ec22d82fc84d70ad40468bdd20c6173a05ec2b5011a0c3c18a830705ae0c8420880b705ce09ac73895cd001a023431680bd000610ac721921505ca175c2ef84fb06e90c8661a8bff181e2fb40b0c29f0197087412e40bd811a30441f78bf8816f0ad404680b70196058419080bc82c3023445c89530ab6389462440cb811a18b432c89191242215446184dd064230d40658160864302343108580816f02346078bf9182e0a1c05b430ba7ca2ffa17ec315179d0b962ad8248850f156c60840cb8e8a0a1c0658e2485af03540058bd485a70bfc01342958b162432065c95712b6208406540c7ac4602b414a8e35018d0b262478d73086236ea0ffc55b03fd070e21381c3296209b203bc0771c390ad618780268133046404c428f801a1022134c4192da90996216804a84bb106c1c5413d834a04f2124c00d07c507d6187839883b7126406e40c5885a03120c9c7a303e9028633e80a081fb02046ad40d5865e03f2061c32f01a901ce0d28072811b069404640178a16005a057c1a5015d01be00583728077137c061402d880a2e042b58d3c804f00b401d82d3049200b401d82d3004e5db431880850bb2076c0c9825d0f7201bc2e5802707ba01bc5bd95cb2c460c74429877b2cc6101a12ec007025a35120edc02d00760b4c01380850bb25db40738451147a0ffc0ed419383ba064a124c0272eda00dc5bc8d1f060a0bf20edc323010b1064132406f96fe10642f28264807700b40428027062e2d3c01b84e718cd00b6169803b004e5db4016403b84ba0b4c03782490bae17640038027083e021401b83dd051e5dcc37e8305147a172c3b987ad00ba51a4308860f03b60c4cb65803b0b710926124841704c90976169806f04ba009cbb680e7059217642eb80272eda039c04280cf1c2a092420f803707ba0a3cbb986fd060a3e6c3b98faf07fe28f42e587ad00ba51a47d886110c1e076c1898f972d9609a47c78c5718c6317415a843506bd0b2606785ff1f5909761698085004e5db478180e71f090926013976d01ce021401b824904ba009c16485d9004e5db401b83dd051e5dcc18287910ee61e2404083ff0b0e03cc05493251b550b26ba483050101097612e8b9f0bb2035c972800710a60f7451e85cb1f362e94b318b98849300dc1248b5285775db41f3848084cb056c15d406f804e00dc04282d307ba01bc2f2841f2eda4c4407382c905ae28f4172863104c90bf6054808085cb322c658812d19550b5e2ec83fe85930b4c0738085004e0f7401b84cf173a541c5c78e151f360a7c21b833280df0b4c01383dd006e107cbb6931101ce0b242fc8fad06265b2c4f0806f019e1b4a164c0272eda0b240738085006e09741ff862b295509765a9825d173d01be037977c85a70c5c01342c58c625dc4ae542bb8c62133432b425d8c62097214ac6fd08a9048618a80ad0dfa0fc42ff812084c302b437e84551d5e0c541f885ff1b3233642ec8120820f32540838c5883cb1f8c5dd4107882e0874083415989ca0aea090c1e51e09041e1d68342818b10ec21b8d72815702acb6940318ad20482013c031018a009c2df862d0cb2246442a83852932077c5168d34804f009c0628031010a056482d8631020e148c3488b8102fe119c5c8415982b218b485194a32e01041e01b8b79173e156c0834159847205620efc03703bd092601b94a718cd03160348027810a00c401382d3018a529c13040c5810a0b4c316803717762e6c02cd5cb10a62154172973e804f) (ReplayFast.packedGroup 6 0xfe41fd81650f620e7c3e980ab067e2fb2086c673101e25944a140cd87f61ec40cb95d7067a1f4c1c84077820200a400680770102357c60780b912cd01de00180c300520c3c0868077183632246c48d1d134e057c464836280ef00a408680a50592000c0618101001a0c3ca1f8967081e1dec03b87e3019a325401a8d26821b0294164800301860404014800d061e002ca1f896702ca103c18a877b27b60f8403b87e3019a309c6938ce302a61c22066c31d02be5d9c42988571156226c14f846b17fd01de6dd8c3b075e5b1a014c30f00522034052810109e217e400180c305f60c5403b80cd0102324c6708d932aca0a6a066c0a50052203408084f1062a033468c8d6919ae0c741d5821d04d1033605281010bf213c4014831500ee20340668c750736332a066c0a50052203408084f1062a5d740e280cd19d901deae7975d0006030c00594b1296e0fe44068077038a332a03bc80d287e5b2c03b8ced0cda341203bc21d20ce04d409886510a7100a618780a50202000c0618029287e0fe4a58807701023674065cc89006a347203bc003018604042788029287e0fe4a5889670ef617e418a81f500ee333c0658d5e80ef01dc0558d2701970c741d68406815715cc10e8e6520c901de1548c588053029400180c3015600a40408d9d1912061c6cb4029820213c418a80291a22333c03b8d5e805302ac08084f1062a029416480291a7631ac6938a632b96330420c87e3063a214c1628241075a2274455817b02f209a4203838105420a8c110821f0efa1e5416f4029814a040427882c9053e105c0658ddd1b6a00a467840cb814a04042788315053e0b2408680cb19c5043614f816119ee1f8c1af40ab814a040427882c90bf2002c0c580ab021a34446b68ccf1abe046e20b80b4821b52dc076810d1a76349c69a8cc10e8a0c742808241075a146447588ed298622842be84eb0701043614f8417021a37746da8cf10fc61d14420410d853e03b4316810d1b761d142ad9636821b105c18e829f25ca214c44588ab02361f8c67b41018006030c0528101287e0c3c4b3840f062a1dec090810d02aa050c406826d047636ba0a1cd991a6e33cc98b83bb043a4f5a090c003018604042b980a5062a07d41878121101a070c6d781c51a1104860018d991a6e33cc10e90650ca2157c0908dd28203000c0528101101a37cc0618daf00e604340e18143061e35320a1c04b062a3422080c0a5000637846b78dd90202061c6524101800602946ec8073021a0c3c00180a50ab634dc6b78de108721f8c0618d9929765e1c2808101297203b435e93e48203030c6cc8d371ade0a7c1af8db6814b0c1c05240e9986e005c6ec40a58006030c05280810016119403480e51a42369c1778c8e814b000c052846500d209f407280e90c5a0404ae5885310b2467c47191ef1afa34546b2836f01ae40542ca890c82030b5464d8cb30cda31c2074c0c3194a0b1c464831081cb0adca44840107f2064c35296b10b0d03361d580e92b9502b618e829f10b6572a052c00314b60c3c03495d91ce24c2c94a879101da05b418a80a5050622f46e28d2d009633a2052c1b91bb1011e30b804680ef087418e83ad04d100a61d685ec8027176432e4003862e004c001830701a9000e00180130052203473487132b8a1e2c390862b07b6588c0fe85d90f22029403b85570caa245c47e848d27dd02960808dd0805339a438995c50f161c84211806b07b6588c0fe8207005201de2d39401019900a66a193951bd1004e014880d000618ac03b80130aae15dc2b980af0cdd004e2ec830f014a1bf400986270e5e0c1c3f6876d0ef61cec32e8d250102002cbf78c92802717640b2862b015e31246128c0927ca15fc0ad885510ba004c48c86550a1a38b430640a58bb20654313872f060e1fb43bd819f0cba02040058143192501de2ec80a50ae615dc2ab800300522034315830f00ed02960018029101a169c18780e50c4e1cbc39a83150fda08dc3c180a50dfa02b42ff97270eda4c3cb72807d03ad02962ec877b033e157c31585a70232195448c88552e3a03242998535090e141400780a5009a47d437b9702833f19746d240e580060c3c014880d032a1bf4056965f08ea4e742ec83150242341466580e519c106562ec830f0c5601dc2af855b1bd101de32a891910aa463c26a854f1b56147c692402980ee000c2d3864b00520c3c0a08627287e1cbc20787ed0ef6057c0f5885711ee1974b008c1a82bf05540de41418b4e192c014862b015e30d461d8c1b037a0c2c3f1857f01c7214c42b8855116623dc48c80e280f347d49e58079040104069ca8d3280ef01dc313872f0fda1dec39c85a7060e04042ec857f15c20982080c77b0bb215fc5708d950102002c0a1819e81c7523432a40778b4e01dc2bb86fd015a0c3cb2f84750622215c47b85d90afe038c13040e58afe004a03bc62b0bb201dc599877b01ca195448c885511ea13bc2bf95cb0b3a11dc6cb40778bb218ac18888551232039432a401382b65f549f2400380ee000c035846708ca01a413e80af09fe092414382e528e6218442a8051183e4b945fd400380ee004c00140e990aa1a4a009c62b077e119c232806904fa02bc16b801317ae49345e884d917b9004e1df816504fa01a423285a71ce21e4494a816d2a3a004c07488bd1856))) (q (ReplayFast.packedGroup 6 0x3c4028815f026234ec13c8c0882bf00b402880030262057c6a481dd02d7034407b811a82bf03c40288d3b0006259c3bd9015002634c40a8c4f1000104c6702802c81e30c3407880512eda01cc0168131001a2fe460b8c11182618bc0af41318626397c078976d0006039c20f802d00a20cbcb6581310d3628b4429919f02a23464b2d8c6482a328b4429919f0c9e335cb2d8c528263344c66980cf0c9d03c6189830d00a25db401680f1001a01ccae5885310b2215c42a888511ee24640988151181230143f1862f02b606020a8c5690c960a7c12e821d17ee08ac317809c82631064601962917e103c6bb6802d00a2397ca0380f1047210649f1885310b220ec44281510ad22274095816b18a231a40498131053231b20b5c419053e097410e8c6318ae1f8c9f540f1805a03c4353415198ba08a463740e3ae7a3d0a016c05102d601cc01680e302f2054400184192b96056c429885710aa23dc48c817b0fc620343178bb50302000420e84f10e1604ec0c9c29f27d506062ec857f2a8619520bdc051005a05ac071807302f205440018bc7177600cc0bd8001083a13c4385866d027505ee0018051178e572c42a891910ae23dc0ad862b0bb215fc00986550b3e1dec2898b330e162f1c0218bba81c7014403980031cbe00345a28b4b000e1f8c31785d90afe0cbc6ff80e32ecd05ae016805100065db4a1f89670e720544207877b0e16004c14f800102d652f409d416bab96214c80a81e527d503ae1e8805f0fbd02b622f8bc6805b01440b58073005a05e40a880030d6e5d1c0758001083a13c4385813b2b9602b4429417980062d044068b4a82a3000c0a840ad81ce106414f80ad27d6036470740eb80a2000cae5815b0bb215fc00980eb2dd2215c42e877b027623dc1e8962308f61f8c406860d291a2ed2016c05102d601cc0019747065e00b45b08b3516a22d6c21c85910d82214c5ac89532bee0a4a016c05102d601cc001802d1676003421b9407167e0b12016c16b00060144ba3802d172e2e443f186c1171e5dcc3bd8013083a01dc5bb402d800605ac22880512e8e10dc0168007083a13c40bc80ad8fc610dc0c384190ac202b45d541798006039c0288bc7101e2e1c06c8bb108321b044b2829f016a2f04496835f0dfa19ac709402d82d6000c0289747005a05e436096e903262ea20bcd6e9175500b600180512e8e05ac0bc841f061a0f1c0bd830d087a0f740c080eb005a064e09c977283030a7c07c820b04b905ee0018b8116de105c14f821d0bb21974ae5877b10b25dd444282bc82f32f1c36085d90cba5f345e0416b80060144bb686b72b96214c8cf8593101a134a09dc003176220345d341358b56001208dd19327c503ae31585452b950146028816b00a2000cbb6827d147a119c232831301d6046c11c93e310b204d441d856306ae049a09ac8551232140a08dcb4f169a2d5408d8b5a81d718b4075813506a2158c1ab89ed162a10cc6b24135826a04eca4c8853233e51cc0bd413badd2343a09ac0f12b0903ae316800701d65ba45c540ebadd205e2028c0eb1d120144197800301ca119403480010c5a16fc09d813516fa14dc5da413b9a2214dc6b641358c5a0c9432a8e0503d103ae028800301ca119c232827d00d200042df813501d62d5c5d385d9030104d62df8c7b0bb20bf2075c5bf000203ac17e81e915a60aaa075cca302c231aa028c00300a2039423280691d1209f4057806d000218ac3c4813b01d61cec7388791032604d45bd85371755064e00181db0abe156c5de956f063104e63bd801280a304ec00180e508ce09f403480010c5a14740288b9116a22e2c2ad81f680a314740bc8051214604e20bccb5504d62eaa09cc4110756114c09c88c08277000c07280010c5601a413e846508ce04ec73880eb0f221cec0bc8563026a343c0bdc5371ac504d645e9579026905e631584110ac603dc09a8e05208234aa09ac62b075604d4086415f8bb215a404e413b80060394000806904fa1194233813b02be31e46878d63085a11a20afc3ab021a17641e488c08277000c233811301ca0004034827d08ca158c07b813b02bd05862ec867682bf039c04c8f4c82770eac028810d117e20ec11c960c8273176409c4135917a22e409a813a828719f42b685ff034504d62d6882682630eb4123412188220edc565410d88225962080d123223612fc78740e98bfe15ea001c317000501de20d80d703da2164471885d00ed01d639a82152be6124403a804d07f6064a066cde90c5a032e2af854e8157035c97280a510b212d467f40a5809608741f6825c80ef0dbc14a8e6e805300340744003860e02940808029001a01dc40680030102305c4b383b9062a1dec2038cd707d60712001c0a50006030c014830f00ee203417d80ab00163094649903b2c0502ae03b842b101a0404014800d014a50fc4b383150ef61624066823b17c60e6c5fb40778006030c0808029001a0c3c03b80811a22303c4b3831502a605949ed8a7f199d01de08080770f620dac00180c300520034187943f12ce0c540668005021a032c014810100ee0034a1f89670006030c1878315019a057cbb38853233e02ac8f78c6a8157000c0618029020201dc0af976710a6222c3d8800506d604343fc8439053e59cc014810100ee0034a1f89670006030c187831527b6) (q (ReplayFast.packedGroup 6 0x588c00094bb07820732009c0770e4201bc02d80510026002c061862b0112203465b95c50ad2176404e8c74811301dc061862b0026002c390806f00a2005c65195c50ad2176404e8c6a80ef01bc02d8013002e01dc00582ff012e033c044880d0896000c2b1862d045e4e844a680010a1e3092044c01300b6005c6ce862f00ee002c17f8097089601bc00180cf0ac64e841178c1b000219d490d407780a2005c0098c93101a3222037c05b002e000c05595c50e421e2c73480af0e2605e41ed83872c460004315806f101a0364056406f802e000c5dd8bb502062eca02dc467002602041df80030026014402d806f002e119403480e518ce32340b0800080df0efc5a9405180de158c037865100ee005c00180ab01de01ac09d838707b600040fe879100a101be03b801700060224037872100d65714734838701ce000405080630ed23dda050c631039901be03b806f05fe025cab48088812f005c00980ca80df004c0448003010201bc050841c80df01dc0098081018e022404b880d00dd031e03b801700261ce406380cb9a4a203468e40c79ea2022603b8017000602acae2872101de1c2c039813b02f210cc1c380010bb20222055c0170026000c5cd880d174901de03b80170026000c23380e50102158c00080a18bb20dea04bc0170026365c5698d1c80ef0efc31880170026000c233806901ca02045cf826b000101462198096802f0a9403b80512eda01cc0098017060a0b5a00bc30d002e01dc009976d1cbe3234182808100a2324cb1c8c66802f01dcbb680130006005c72f8b5280ef0a9403b409782fa583a044c6310caa2c2448c817d011101de186807700260c14040976d00a23d4468f81871a4901de1868013000601445d28b790fc65db45cf863100ed005e0098003167a005c5cf4051877e016c009809700a20c346334051812e0144009846508ce28f404080751a41025e028801308ce381404040758d4e467c48b850280a3004c001976d015e01440358b3c80a3000c02d8075000e004c23283bf062601445bc4075aeda016c0098003012e522ca2d8b53173e1b7c040405b8026052a028c0a1147a110c009800300ea155c182808100a22d4c8518527029e127402d86fd02860c9c3b6405180a2218c40f86510c56110c2bf80c680eb18ac009800300ea2d4c5a6915d029e17642bf808105161e4432a829f16aa245c2188241111623f417082e30a9616d203ac62b00a2467c48b853e80a3004c001947300a22e648ae82dc80a3004ca1d82dc80530f3c365401380a2004c03a80ab005203340658072819b0bfc09840cb805202ac03a801300a21ce439789670c5a1cd43c180610e4a013437b876d0aae15b4066880d2e7628ac60440298156004c0288029101a032c0398c49014a098a065c029101a02ac03a801300a21cbc4b387350f060184392804d0dee1db42ab856d0d4205440784029856202ac03a8051065e032c0a08028819701d431680ab00261cbc4b387350f060184392804d0dee1db42ab856d2ec2027407840ab80260bfc0288075000602ac385862d0196018c083880d1a9256a4429885910aa467c48c959f063e31d42eb844b041e1b0490d8d4301da1612083c62d1a7634d43f18a2d0a02214c42c88551166238c48c890d0b160c7a031c0030e16041c4068062820f034469a40cb80a202ac00982ff0c5a01d439789670e6a1e0c0308725009a1bdc3b685570ada033440680cb1a8503362a78d32815702ac406810700a201d40b5817b0026033431787e300ed046e1178000819b5264429919f0c5e027406782ab2cb6328c225921b01da046a055c17b00060144009807505fe041c0b581812932215445d8127045e000405586fd14c23724052830119d902ae0668301015506060738ddd0c5a5c3c707807682f7014403a95cb10aa246445d8003020e18b40b580f10caa1bf42ec800114c204ec0bd87e3101a01dc5da417b824e2eea0b5c0030605041e009807500a2000c397829112ce1cd41fd83f907fa1dec3c180610e4a0c0402686f70eda155c2b680f102be05442eb816b101a17640009499129a214c42b80ed233e226c17c921b04a206342e4810682d75cdcb9880cf2932087442c8aa7107652746e1415f87a2017ca2c41518c5a0272078c051000618b42a78bb3101a2f0206dc62b0c5e313203ac3050027000c009802d883a006e09c8b3280270144016801b101a03c403a80db2932215c42a889b1176004c60b807307721a140a9896707d615c2009c07500362034028802d01e2036ca4c88551176049c6b48003002613c46c082310001049e1d5810c8027006c406805101e201d400189670ef6405400981511ad1006e028807501e235cc31780db082e000c0938c0f00361752093c05101e201d406d8d730c5e1f8c09380771ad9049e016805101e201d406d949910b220ec429919f019e000c397829112ce0fe43bd8013000213c46af801b2ca6049c2878c7a82632ffc4068c0880eb03c40168051065e000c0af880d0c5e01d40988bff00e64c5c4b3885710aa1dec0b288f71232580419f83390b8e000203ac15f101a03c4016813100ea34d42b4816a80eb03c40af880d026218bc01680030e5e0a444b3862707f21decae5801310a62154000919f12321a9c19c8c6b1a66062c90d856d00ea5924927978e82bf) (ReplayFast.packedGroup 6 0x18943218153083208120e9c6430c4a058c2fd81530832074c1dc82059fe638f41fc820502da452a0e9cd3303a60b0c69a414584ee09cc0a98063029e0514189813d07723fcc3e989670282039c5024145829e10640a2812c84ef0cbc0d2816484e7054c19781a502ca3fea136c063029d055e1dc815705d902d618280b484d73d947ad82731d6d099e9e6944b279e4d0c133415990b2215c442889b02b102d618b80b481b7054c8ea8242816b07dc009940701fa0c340fa841b062604c40ee976d016a036a131c12b2322079a130c43701e617bca6e425da0b244dc0d4902a84a305fc1dd8102836711cc76f81b31fc109261898102848f0c340a74243863a054cb5040ff833e03fc07e4231834a5a52001c0030a4908be001868281bb000c06e40b3800602ca116c0032ab108ae001843e8453000cb70422180065ad210fc0032d1d083e00193fa8417000caa04201800654ea0ffc003135907f60018bae83ef000c5ca41f58006345a0f4c003190507960018bb883bf000c5e241dd8006359a0edc0031b21075e0018dc683a3000c6e041cd800636e20e1c0031b9d06f60018d4a8373000c6f541b78006377a0d8c003195d068e0018c9c833f000c64841978006329a0cac00316bd06360018c388317000c6ed4187800637520c1c0031a4506060018da882ff000c5d1417b8006308a0bcc0031b3505ae0018db082c3000c6174151800631020a7c0031709052e0018d2e8287000c63941418006351a09ec0031a7104ee0018bf48273000c66f413180063352096c0031991048e0018c60823f000c675411b800633d2088c0031a15041e0018d028207000c5b940f1800633f206fc0031691036e0018d7e81b3000c6b840d58006378a066c0031979032e0018df4818f000c5e640c38006361a05fc0031a9d02f60018dee816f000c6f340af80062efa056c0031b4502ae0018d788153000c6a040a1821201fa04ecff91ffa12ac7fb4097a03e023681584a5204902262cf84a703750216312866081035bb41da8ba680ef1054960960480e301c422693b080e301c4a3f407580062ee45d783ab174501ce02f803080df000c0378797202a36c2037c0030cba3642035c16503a1018e00180de80b7176c32e4059a79647d497696e503ad0146397896709d2048ca144039800634e4b3a8d9a806f000c0c1402d80065b02013c0031ae2329c6ea8ddb01e6159c3384025800635c465388671bc5007e2ed9660802f588c2bd4013800608b2006c29f0905002e00185551a5d000e001806b00160c1c0058305002618bc0068025002e007c013802d082a158c2ea402d802e007c012800303bd009e60d837117f5007e006800309c1004e00680250016004c0018ba51b3a309400f845c804b0034016401f9242230ca358330803738f41d1401785fe002a006c00b00060b4a005c025002e007c0138c13001a5db400f8027002e004c60b8c0f085e006c00580030485009e0018027056a107200fc01b003e002a00bc01b0016005c0018038806306243794017802e00960d2801b00160cbc0018598802f005c012801b00160cbc016c16502b6000c803402580061ce401340178036002c00180b7002e00b4013401f8006180cae540178006004c05b801718922d2c06d80308037004c001801b056a007c01b8081190a2f4c3178024806f014401b843900061692028c037003e000c00d82b501aa000c15a8bd500733c44ae540378c5a007c001801b056a03540098c9317c600964c7882e803f009400f80810c62000c02c40258006006c15a801f0026305c0d8813d1ae5007e001801f0036000c05b82b500265db4012830f036205fc6044025800610dc15a8013022230ea00dc0250026006c6428b51000600dc0138c6517a604f41b88c7a806f009400d8b510026321404080030e7204b463f401b806e000c012801b01aa10e405f8003166a2d4c09e803916ad00de00d80250026000c5b0803717c604f463a919b1951006e00180270e7200940018027083a006c02895c50006009c1868523191a0da4644401b883a571400d8b52806f1074012801316c200dc39c8cb6806f18ac001856907e61962012c00300b6018c0128739006e009c0b2900700de056c040402580265db406280030e72009c0128081182e00e46b940258006009c00997491ea20092031c05b00061ce401b802709c1016e001808d002e016c06a807300c601dc0548075051d01de001808d010204b46084063800e018c59e405b8006009c20e84250e6201dc02d808102721fba02dc003004e1a9c8cf8917061a016a03bc003004e107403b8063010101de001801f0006009c20e801300c657145d24073800602340098c49182e02a45a5406f800602fa035d5c5006d004e001801300d20232009c013000601ac05e848a8027000c05e806b08ce004a035c00308ca009a031c0030bb2021202dc01700020146001946e802f000c0068395004d004e0018471023d000e00b800300b601dc390801305fe0144406806b0f1639a41ed83870e26588c000862b00de018c6a481b71a8501be001805b00a2203403b872100de01ac3c583db2c4611ec00b83870235014603b801305fe016c3908073002e1e2c734871300a2018c69a80cd1a760f6c3179623036e34ca028c0770f161c84037805b002e000c03583db070e)))) (q (q (ReplayFast.packedGroup 6 0x588c0ef80e7058a5c4c05784771f3101de04380c300c601dc0fe81e5032a0ecc21480892b8a05143908ea903bd022603181a50916031c3f181e503fa10a41d9817f063a055c14a840680ef030c0438013041e036c04481db076610a403b408981b602240d1814b019e064410f8e890401022606d83b9002608d404440db8026018c0e6813d02f2105c067815301b6079c01c885310ae0c0444d819308d61a3c073420f834a004c23281650612083c1f0869f02f2087c03b422381ee0362072c0d1058a0502061c0630186004c0fe83bf018e0c340a28a6d10a623f407240c3861a030a0f9c29f0169030ebb680c303e6075c0ed814b145a216441d8609016907ce061976d03e6060c0a08a2d01a2216442b88e3113611ac3bd960b2ee907cebb680c303e60604972885910760c4c9f6813883e7018cbb682c501ce06940a9871a8187018c0fe817f063a0ebc0a984192ece215c44d83450ef62ccc0a78af70491021e0438317018618f4bb6830503e608848f88861061a088c0a781f70d7e05fa111c30d0fee5db41118181058e060a111c30d0c7a088c8f8886110aa0aa2111c63d23e2218442a976d0d7e28b40a0422183fa075c0ee81db05ee54d20f9c0c30c7a004c0fe91f110c6207c072c2550d92001a061c30503e206940618171045a03940e140c3862607c40d280c303fa031c0fb810308865224120941d033a40d2061c3132eda004c06180f503e6075c0ee811f0aba18ec11241f38866004c0f9886510c62244450822101fa0d6409c422188862a1c3c888fb100e1d34307946922f61e0c02e40c38442070c061816b045e07cc18e83af06fd021e031807f80fe0a1c04382ff04460a2c04482b101aa05e4ae98153082e033cb4342b184460eccb3b88b91176467c42a95d3020902260448182851707940a7817f00ea08d2111c01303ca088c06340878866021c009828b03c9021e1438433010e05e4145c3b300ed021e0d2816502e207c41d781531fe63f841f0962b0dfe3ecc061863d2ba6021c79488610f22175c42a87d705521dec079869d03c9030e06380f301850a1e0b881a503e20efc23380e5022605940ce8fb51fc2054c07f407f839a07c40fe801303b6082c35c8684805701fc1a7802a850b004c516817884f31f3c3b641b78c6618e40db8a5b01a906860d080dc84e33f147e084b71f7907ee0fd8287050a0a2c796408d811a44c2135c2590ab205d212cc279096e12ac827417584e205d46e2424d833a027c6568fe0834305940d041ef8c4a018a0c7d0f921f504c60cf818102d609649724111831e0cb40cd40d3849a034c0bc8ea9085a10bc215819f02d63a2407e40d3849a034c0528ea9085a10bc215812302223a2409840d3856200e4069824d02b6056620b815903dd0936069850b056204641d4801301ce0b2c20b824d007209ac0ad81ef1eb2216442b888511360f941a3877b2c461e4c0c384771f1109ae08d93d526864f3c0ad826a849b0b2c0098119076e08ac164943b02221f8c126863905d60002165c2c9002608ac08c813925ca216442e883b0c0e02cca1d86fd02d61f8c53082d085930ac497442c782d658e407e42c5819e035c0ef41b58562033ca8341af835e06d40d58eb8835f3d540d78eb6856b0ad480e90290976409a15ac2b5205a128c81142b5895e0ad215ec481220a1fd215bc1af098e06d47f642b5894a408212ec25d056a45fc250915e856b12ac252915284bb45a48a484b722e5023612e808d203e06a4828408d894a12dc04681a920a90ace12f833a85570aac06c843901a90aae217842b018504ee04980910275064e0e680d9027a383c0c942a9ab9603f2151cb990ace3632150c415018605ac21590f4806707940198103038a05fa14dc4152b5207ac0ad81808533062c0c083ab03ad0a56562814e821b470c0864293838a02ca148c1c503b50a3ead481d6810b18fc2f8808485170a1c2558f3a850f07ec14284c109523cba142c4c5098612ca03ec07d074e12f4a0041fb83f6445426384b122c90a0e7f78ffd08e63b1c7f8809d0cd109ee956927b046100462fd922f0022121a118c23108c62be42d84279a0b2415c250905284e73b3476884b71da909c60ba8171196509b613683bd076a36d2136ccf10766339a0d3c27104da069c0da903e84db3bcc0d58ede8463118c11884b909423cba118cf27095a451a10cc20b01b210dc0cb42058c264be20e9c77b0bba19720c8c415032106f6214821882af0eac18e82690566049a0a2c01304d902fe2ee81568113051405f925b02a6022463681bd0bae17c4638857f0cba572c3bd885711ee259c2cf847718dd06f60448153065e0694a0a8667169e15bc07382390e35022619781a502ca054c92d95cb10a6215c8cf88fd022a23dc10281d31ca209cc7fd85f104ee06f4118863702e615fc04485b684630cbc6638313079e34dc1dc823084ef350c4ff8d3e84e7496c2eb85e9282a350cb2d8b7e840b572c2e9885283a7069469485e91ff617c40ce97c71a5902fe0a281432b96214c8cf8063029e074cb2d80be83a709f4ab6814a837b0eecbfe4145828a074c2ee81bd14b652f405f814b0fc60c741d78639080e572c3bd858d10ba259c737814083a7190c0a285d704f505161398277028a190c31281630cca074c13c83b9040909e62bc8b7c840b) (q (ReplayFast.packedGroup 6 0xae14f8639048200b2012c48b0011006600c80092bb2012a00cc14f0012031c3f186390032112c18281e500960f4418081032962001c90b94b90c1e18640858109004a05fc1db821d02b60bac0ac81df01920db480482f1295a014c015402583120f440cc95ef02ba07640ea89b90bfe45c200cc0090032077c0fb814f004a00cc1fd943e80670f440c48447053e031c31c8e6d074208fc3c8802d8e8a007e21c865f1001006606381f70872053c14f87e30012142c06b80e7003e00b41ee8018805b031c0fb84390fc6053c20d81e529225154001888129720f442238189025d007e06386390fc6053c38980031cd213c40bf82eb000d006618982a50206053c0bf8267043a0ccc7c340098012031c00f81df0032065401683dd0066091c0ff804b087a03bc07c817e806702d4016c1e5032a007c0ef8019005a07dc00182ff0266053c0bf82650602040a016c1950012031c31e843b003e077c00c82db000603bc278817f023a001a004c01f03be00b416d8465029e039c06b8008805b007c0ef819503ee522c17f943b000e053c28481fc803f01a406381950e4200b40fb8739003d00b616d80b503ca05fc180839b0205007e01a814e8033007c00c81df01be00b420f867b280e05fcaa880b903f900b639081e501be08ec0bf4019803e037c0ca8019000e3a04bb7886102fe215497295c5029d006600c920d000500660ca80df005a0794285803702fe0ee403f806b079e00cc17f8018806f031cae2814f01ae5d6c429919f2ba603bc0fe402da80e28f40fe80c72ba6218442a92e5262e053c0bf83d50f1639a4167977a803f065421b8433087607dc0fe943b018d00260ca81f70226002200cc14f03ca077c1148ea88027004c0578f6c802703d401b400b81ce3c1c0a781df03ca05fc08182650329000e03b800301ba1c8406e976d031a05840bd83ab08220062001c04b00060094005830d0096004c00f8023883210540bc401f8006012c0128013003e008c0eb818b030210a40e240238096000c0128013003e008c0ed81792b3a56a2011c04b000600940058013003e0bfc01181cd051e077442a88bb0241008e0688e5b10b2215441d88bb037a584c06c401f845604e408f81070236043472d400b8026002c09c812d020e034c05a812d053e041c20b811f1cbe10c409183771cb5002e08c800b0632119c0098023003e08ac01680d30316087c0e2402d827a050410f95b28047060406981828017004c057811901ce107c18280b52d963db4011800b1edd008e10d9463004600da005c2410016076a012c0690e72000c025976d005a004c00f811904561cbca1f873512ce00941fc83fd0f06082c22988b9117622fc8cf8855107621fc082831900c21c9402686f70eda155c2b6803905220a4c049812901da0be411f92b10dc609d400280370f2e5994000816d2be500e6acf8122805b1cbcbb681190e4208ac0168739287e1cd40348967003e0fe41fe821f0ef61e0c22988bb10aa041418c80610e4a013437b876d0aae15b401c8139202a047a01cc119003e114c45f887f107622e444e82910526024c094812b01da486c17c8001047e1b8c3cb827521b60e0415c831d030500b63908025aeda05e40e6831d045609a439c80388007012c012800300c9007e016841902f1000e08c976d287e0fe4a58800112ce0f7c37f830100ea15b403c85070aae1e0c3bd806905561ce41fe840f0e6a1c8439780030ec64de402686e70f221f140378083014e121c9a480c92aea04ac3148837107220ec4a98855117e0aa4043801f030d01be1ef83f50539000e08c8001055608fc1c187df0bae022403780b300060a82059c7e32b6a077407e815703e902260e680d501b21e5cada408788a650f4001407592ce1e0ca1f83f900d21ce439786272eda5634a58850729a214bc29a87df009e0d22032c301004a1ce40258119004a5db4009872f022601b47e382190a16097c1ef86ff00d23eec7e280650c7607e4430886510aa2244154807524a604f40a583ab030501d634c87070e322b92036c0f501ee07a2032c1a3028603340cb819f00ca07a2012c04b00da0f7c08c80250612039a012c309062602cc0098119011202bc37f808700ea00042fc87df0f220c0408980251e9a0eac07f40b3802604640598465011202bc23381131e9a03d407f82230756068a059c11908ca039a057c11901c9022608c80e701ca3dc2043c0130232068c0e18301044101d603a83ab033e060c0be813080eb065cb74817880db012c18986ff00da062c0db80d1050a2164471835d030e17fc0928301044501b603a8313002601b40eb8299053610a480a88550ef622ec5998e95028101b60688075145a215445d813f00da049c0e8406d945a214c47483df2c461dec3c4901500da0c040e1965503b901d608c831300260f7c0c0817901a256a409f8853016623a4b11878900da0c040b5965501f9012e03b804b061a018c06f82a500c6053cbb6841f03fa05fc07382c50626040cb6583ad043a0f747c3404b80c601dc06f806303ca07f40258075076257143908e690206053c0ef871300860c040fb404b80c60794031808702fe012c4808b328097018c18e80af03be10a40a7808900960f7c08140afad9a259a044c063029e10a407382c51c22055a043c0632b8a05143c5872107b6) (ReplayFast.packedGroup 6 0x963c182450c221fb2009c319088a4f3c15687110c2618643f687f30fa21f3c3e183fb073e0bc400380af01ce00ac90b80131e99007e37b86f90016259ca1f878307fa045a008c7110c32198a005c761001500363e787c307f60fe4380400b8022000ca038011000601541e8800d0bfe29843b1875d00c6002c184801f0e6a259ca1f8627044e187c028878307f60fe4012401f8ec61d74005830906020044031800300aa2984000800d0bfe03bc13e873b007e1e243e2848125de1cec00f802700624bd4118403f80c6298400083d10bfe1fb43f787d90c1e0fe48c191b5003d009e15580ad017a061c05480b709da02aa00fc007015e039c7ba8f771ef612ac05480ab04c206c2005c011000601541e8875d0ec600340778063004e0c6400f82f505e6259c3f783fb249639b40e5800a804f0044001805507a200342ff8a6100c61d74003876301de09f417f8b330e722c2c0e782ab0f8a183c9779217022601b40138fbf1f7a3f1c0388fc51f6609c47e08293007e16f2038c1c72dca43fc1d14055801a004400180ef02ca01ac02a830d16661ce418487d300cb03747f98065077a0eec0bc406582360ee409c40558022000c077875d00d605940068063007a142cbb6873512ce50fc1138783003e1f4c1fd83f9000a3ff47ff8319073e1b0c34c825f153a1bb43828718807b000c077806b02ca018c00380e7015e3d5a006c03d0022000c077827d0ec61cec006806b14c20f443f087df003e1e44a0090bb00c900360088063000e1d8c01e800304fa01541808309079e1f7c3c887b1280242ec00640558ec600f4008800301de09f4031873b00aa29841e887e10fbe007c3c8940100ca07ec87797b1056901960318007015a02f40dc80ab001a18e421c80f708c21ce405b4055800e059405d804502763b4c76884c11da9011605d800701e205440478ec6807b004400180ef00c61d8c03284fb09e6001c02a847f0e6e00f407380af079e0f44022806980d63d5a02ac01100c61d8c0328529000613ccb8484fb25ea127c077804900d25db439c943f0c4e007ca4783fb07f20c6412f83cf014602c4b45839d02ca1ec436d80550e1a14d499780e124e200840358fff1ffa3fc47fb86a310e901ae0aa815b02f50196008800300c61d8c36e80652eda1ce4397873512ce189c3c1801f009a0c6438683cf0a6a1f7cb9e87b1261d01960088063000e000c07780650f121cdc3eb87e101ce02bc1c983d101ba05947b58f7903563d5a032c6dd0022000c031876300ca01a43c1801f009a01ac3ef83cb079e0c642128b0b0c2a01c4296838d0712565a038c18525b501ae3d88185051101a6008800300c62ccc3eb87e12eea017c1e7874b0631019600880030e46026c02f874280231d8c33380110eb21f3c98e401180221d7498e40618bfa03742fd85d7283e3d2408c801d006a07ac4298857233e04540308fe91fda3f8c98281ba80c3014c656827d02e609dc6e98da104ca33ea029cc5b191632840528c6c8097012c81484a12045012e255804a806f096401b404f801232b40bb801d0001003e007823c8073354468d8d8d0086362201bd05920a2129482a40118bfa17ec3b18085283e3d2431287890f06007c3e287d325de1d740b291d90fe60fec1fc803700220c540008039050248bc1cf825d005e013c0718532809f037404682590b6605dc15181532052012e25b901c807308c475791b309020a74027816f0a6900463b18f49010a17ec2fe8789003e1f1401b86250eba1fcc8ec92ef283e0c6400e8011026e199411880510901004618c85fd02ca17ec97787d30f8a004411880330a664bd419e80dd04d6023201bc6250eba175c01b91b30902013c97d40378c4a1d743f9840f25de4a2c04f91d902ca507c06e803704be0c54000802d01ce079c7b38f611ed23d7c7b28f5d10ae16cc28985bd022a06ec0458bbc806f4764a0f8319003a3ffc01a8ff90a263fd201acdd11b3e32ac05f8de48067084413d402d836a538a015c0bb034100961cf83a1153a1c340a4400d815602a400680bc803f1e2410940198dee1ebc3a7824f0dcd00260e88625003e36cc004801d286a006464b401f862e00260e8941f001236cc0e894191b862ea469483052eda3584b1c8dbc8013002464b801f003300646e1401f8012325c21681d11e92362c2088ba900d256f46de400983a23d246c58ba903c630a4004941f1a5100260a98411019e079c0c8885907da46e40048885058201c43898789263900660e8801f03e250dc00c401f83a215bc2bc941f1b7a2ea41198d288033074400c8f491b15006664b8c2903a2021405f8dbe801310a42178dc2800f012c00c8009054e05fc00f80df297a001c0e98b32803f002400c84250e625fe43f940198032037c03b80ef00320094063801f03ca10bc0bf802b038a040a015c01f03ca006406f817f07720f3c035401f8032009406380df0012110400f87910056096c189817f029e040c128821d079650141fd8305073e0e849e6807b21fe063a015c0092376053c00c8025018e07f421a80df0fc6106c0bf831d0626040c10e8243112e07cc455401f816a0c4c0a78019004a031c21c829f0012110431c87e301be106c081802b03fa0f2c0168801003e255c4ac823f107e207c18d95d7073a001c0b691bc805b00640128745018d))) (q (ReplayFast.packedGroup 6 0x67400980150bf602eca0f8f490c4a19940b2805101ba039c00c8ee308e609b400685670101006e0028003002a17ec0428013283e3d24a0c91d92f5a5db4a2587cf01ba067405d80e702ca00641188eb1056600346828cdd1a02043c673401982ca039c06e819d195a027c0168f54802b001433380028027001400185790cce00140018f490c4a004c71e841f05b1004e00280030bf615e4042801d283e3d2431280130fe650fc3f882bd01ba1f3c18383152896006400a819d049a00a49b392ed1e01006600280031e92059200ac0030af20c5418b80dd003a0674a0f846f002a0034ba9824d23ea027200ac17504da3f92009c005000617ec2eb8579010a00740ce941f1e92002c207841f02ca004c3b6872f220a1fa4183831501ba1f64a38944b002a3c042378019001a05d4136914a80335d4c8fa8282802b05940ce83a500520932009c00500060fec37b87cf0f924c7402e87790c2e0052006c46f001a004c62b817718bd004e0b9817119d100367f38fea800b0034394872300be00143128023002650b401080190dee1f3c3ea805d0fe20cac1fc839f074201ec0884019801a001439780210bf644140098579062a50b40428023003600cc002801301de006ca168579010a008c10880210bf60034398831524f605b418385d728961cbc06e83170e521c8c02f871304fa00d404f8053018a00941d487d900324d9c7808cd119de010c66140259f4a030431e86371b5d006600280130af20214a168023003608440058307001a1ca4391805f0e621e0c3f4805d0dce094c1cb814703364a8c00c401b80260014077942d02ca004c006873101de00142bc8315060e1ca4391805f0c4a008400d93670e5e17ec882944b285a03740428317004a00a404f8061083610546994029806e009c0d480fa804b004c00680050af20c5418387290e46017c312802100364d9c39785fb220a50b406e8e3d004a0554013c04b012d00962078013001a1cc407780050af20c5418387290e46017c312802100364d9c2fd944b010a50b418b872f013e018200dc33d003500860099415000900662068021055d004e014800d0e521c8c0028025004e1cbc398805f01de09f4005801900260f2c18c40138fbe17ec2f89407002500a600687290e460014012805f00160f3c01487df0f06496c02e824b0dce4ab41d14019801a1ca43918005004a009c1808018804f17f40754019888a00940028625001a1ca4391805f0e621cbc077827d00161da4182808524b6199c33280131c7a185c1fd824500ba0064127807d23e900960028625001a1d9437b805d048a185c3324023801a1d9c0068005003a058c3988023079e0c64011800d01de1cc41e7944b000a007439780e703c6059422386430c4a1ca4391805f00161da433085fb1c7a4a5c8828057004a0e3c1788208804b0ff4223833d01420be2011c005003a0034397873103c603bc0b1864303c21894394872300be09f400587df0fb217ec2f8878300ba004c12583a302921da41024013800244143ec877b0fbe175c06e81650e26512c05d80131bfe005c01280230cba2e72012cedd1dae3b6c7648ed50ff209bc5ba4023812a009a00bc0e71eb63b2c80c9011097e00b2009c0bb01ce03740b28007002611bc7ad8ecb012200b2009c0e701ba023c159912f1d7e3ac478c802c800f001c1de83bb1b2a0b0c6cb4007800e33741618cda800f0ee46778cc107ee33c2002d40701de008c031800d0e5e1cc4394872300be09f4005801301ce001c05780051efe3e143fc80cb01aa033411495bc802703bc006873100c61cbc01f83d10e461ca4223818900e638dc02e824b049e0c62006c0ef04fa002c0068013283e0c3417f87371616184ca50805f002e0ea41e8816500d6401c80080050ff20a8406a4017801600340098737004a2c2c30994a1009a1bdc3b6873900be1f7ca0f830d061203bc074816500d60192006c00b060e018c0f78579263a1fcc3b687d10019004e01280ef0016004cbb68735287e007c1fd83f907fa1db49bc856f0ada013402a800700b60f3c2d7816500d6011409d8ec68027019c3f98625007a005c3c4800b00261db4077803f01d203aa033c03d004a005c3c4804d0016004c3b680ef07f60fe420f87eb00b600fc02a83cf06320064127857500fa4fcc8fa4055809a017c0338054807f039c00380af007d016e02f83d102be01561cf824b0631005e00580130eda039c077931d000e02bc01f83d1002d00fe0b28068807b002c009876d007a081c3f683fd209900f600580130eda00fc312857b001600fc312868700261db4077803d280e008c02a403f80161a1c009876d01de1fcc207803f0af6015401ec5ff007901562bd8007015e155c07380550106138c036814d04c501562bd8007015e039c02a84cb00b601b67bc8f730b2e3d5a02dc1652dca29848f14055800e02bc07384f91d5e38d47bd8f6d1eae3dd475d81551c8900fe00587f307fa1c4430c83f907f6004c3b680ef0aea00fc33183cf0cfe120434385f10bfa1f1424a839f050200c60b280e709ae027c018403f8cfe12041fe87110c321a1c07382370cc617c42fe87d3092a059405d80dd24ca135c2378031805a3d5a013c05b16cd004e01280ef00161bf437c876b0dee1bfc02694070632004c2018625263a1c443e786190cc1) (q (ReplayFast.packedGroup 5 0xc00385fd0c4a198c30c866700161be437b87650c4a0032007c011000a059c001400da63a1fcc3c183fd09910026004802d03da214c42c919f107651cc0958b58800f0014001925b000a000c3128007001a5eb43e98013283e5db43e387d10626058c7a482bb27e602ec0ce8019001e4ac40df4011800a496c001400d801a259c06e8155000a000c7a481650c4a00343f8840f263a1ca44b3800707c21bfc1d48013002a17ec2f8848100221da414b8273002e407c2629022802f12fc25c902a80230004001801101b900560028003001a4c74391872912ce3d2400383e10dfe1f5c10a801509025c240248575057e549a00ac0050006003498e87290e463d2400383e10dfe1f5c10a81650c4a1fc4207896701ba0ea400980150aea085a00ac0010006500415a8011809e16ea006c00500063d2400383e104fe00140018625000e1f4c3c187890016003402e804d0fe60ff4008400d800a000c00580070f8e18943e98f4907c21bfc37397b90019003e06e8165001e005400b82b71daa12ec7664017a05a3b4c25f9020802b039c06e8dff012200540808f3d1d823b941be8098802b06ac2cb8ee0801f039c06e8165013e00b40d78f62801b00140018625000e1f4c7a4816527e6496c333819d25da15bc0d380dc800f001c00280030ade1894007800d0ed6005c01d8f4902ca03742ba8013283e0c0405d801523f600c200bc007001e003400280031e92004c2b78575060200aa007c007000a000c3b491d8801b003400280031e92059400280030c860784003856f01ba15d4009862527e6198c00780152a3a54ac1fc87f30fe21c8c0e0401588e606b40d9400f805e095c101400d800a000c003856f01ba15d4009941f1e92189400593f3000206740b2800f01761bfc92f803b0019003e23981b30a2205dc0b983b9190d003618c801902ca067408980e701ba0a3497680fb001e37fc00681a91ed63ed48198239057203cc366400f9fee3ecc2a59000800f001400186670016001c37f876d000a000c00e80850026507c7a485fb0036005400b81650032009c75892ed23ea003c14e4017802a0014001800b000e1bfc3b6871306020c4c00e80131e92000ca0f80e71bfe044c00690f2802b00140208002801b03740a980dd00720ecc27a4007803a037400980050006507c7a480150bf602ec00681630036007c3898021002e001c166808116d5005e0b280dd002e37fc04f80910681008600a8767003f0014001800b04f24c7200ec00b0e5e007c3b6401b800a000c2fd800b003500360028003002a17ec312800b001a1994028801b89024414356931c801b006c0028003010a) (ReplayFast.packedGroup 3 0xa000c31280070bfa002400086f70f961f4498e87f10eca017402386608003001c00483dd001e004400280030c4a17f4a16941f1e924fcc000805900164c743c487c7090200340df81c92f6a11e2006c0e7005a3de409a8f748017186c0014009800a000c00385fd0cce1da400880050006003c00385fd001a1f843c48481250218949f9820d0fbe0e0ca0086670aae50b40f1941f23b21fcc000840f0016002401685db08f1002e00280030c4a1fcc1fe83f9000e17f4006928127e608343ef8383002250b40f18f4900160c0417c96d9246205a4ac3400980020c64037808301ce2804004400d800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40056 : (runProg 6 (evenMask 217) (s40056,get4 s40056 0) p40056).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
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
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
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
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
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
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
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
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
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
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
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
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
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
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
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
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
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
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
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
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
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
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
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
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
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
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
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
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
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
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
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
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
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
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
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
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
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
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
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
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  intro h14 h16 h39 h42 h62 h80 h88 h103 h120 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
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
  have u106 := (R u42 Z2136 42)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u42 (R u14 Z2336 14) 42) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u128 := (R u126 (R u124 (R u120 Z3301 120) 124) 126)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s40056 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3237,(R (R Z7198 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R Z771 u80 80),Z4198,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1489 93),Z4956,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2290 u106 106),Z5986,(R Z2290 u106 106),(R Z2290 u106 106)⟩⟩,⟨⟨Z139,Z3527,(R (R Z7418 u16 16) u80 80),Z139⟩,⟨(R u88 Z1021 88),Z4366,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R Z1759 u106 106),Z5229,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2508 113),Z6414,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z328,Z3719,Z7532,Z328⟩,⟨(R u120 (R u88 Z1234 88) 120),Z4555,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5384,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u120 Z2673 120),Z6793,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z536,Z3995,Z7808,Z536⟩,⟨Z1382,Z4804,Z1382,Z1382⟩,⟨(R u45 (R u42 Z2090 42) 45),Z5558,(R u45 (R u42 Z2090 42) 45),(R u45 (R u42 Z2090 42) 45)⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z6943 u16 16) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3335,Z7250,(R u65 Z28 65)⟩,⟨Z898,Z4230,Z898,Z898⟩,⟨(R u93 Z1531 93),Z4985,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6126,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z167,Z3575,(R (R Z7447 u16 16) u80 80),Z167⟩,⟨(R u29 Z1056 29),Z4402,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1819,Z5258,Z1819,Z1819⟩,⟨(R u49 Z2528 49),Z6575,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z366,Z3764,Z7607,Z366⟩,⟨(R u29 Z1261 29),Z4620,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z1949 u46 46),Z5437,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R Z2760 u56 56) u62 62),Z6839,(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z563,Z4015,Z563,Z563⟩,⟨Z1409,Z4832,Z1409,Z1409⟩,⟨(R (R u42 Z2159 42) u46 46),Z5611,(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R u124 Z3026 124),Z6994,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3410,(R (R Z7303 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z941,Z4272,Z941,Z941⟩,⟨(R u93 Z1582 93),Z5016,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2411 109),Z6222,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3618,(R (R Z7464 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R Z1119 u24 24),Z4446,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1835,Z5316,Z1835,Z1835⟩,⟨(R u49 Z2576 49),Z6724,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3852,(R Z7722 u128 128),(R u1 Z420 1)⟩,⟨Z1328,Z4740,Z1328,Z1328⟩,⟨(R u39 Z1983 39),Z5468,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2805,Z6869,Z2805,Z2805⟩⟩,⟨⟨(R Z591 u16 16),Z4062,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1440,Z4867,Z1440,Z1440⟩,⟨Z2220,Z5667,Z2220,Z2220⟩,⟨Z3051,(R (R Z7074 u16 16) u80 80),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3462,(R (R Z7401 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z991,Z4322,Z991,Z991⟩,⟨(R (R Z1655 u80 80) u128 128),Z5203,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2482 u128 128),(R (R Z6342 u16 16) u80 80),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R Z294 u78 78),Z3672,(R (R (R Z7485 u16 16) u80 80) u128 128),(R Z294 u78 78)⟩,⟨(R Z1169 u24 24),Z4496,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1856,Z5351,Z1856,Z1856⟩,⟨(R u113 Z2615 113),Z6769,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z506 u78 78),Z3887,(R Z7758 u128 128),(R Z506 u78 78)⟩,⟨Z1355,Z4783,Z1355,Z1355⟩,⟨(R u39 Z2037 39),Z5522,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u120 (R u88 Z2873 88) 120),Z6909,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4086,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1460,Z4932,Z1460,Z1460⟩,⟨Z2249,Z5742,Z2249,Z2249⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R Z7173 u16 16) u80 80),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3261 u125 125) u128 128),Z7204,(R u1 Z15 1)⟩,⟨Z776,Z4203,Z776,Z776⟩,⟨(R u93 Z1494 93),Z4965,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2306 45),Z6014,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z148,Z3534,(R (R (R Z7422 u16 16) u80 80) u128 128),Z148⟩,⟨Z1025,Z4371,Z1025,Z1025⟩,⟨(R Z1763 u106 106),Z5236,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2513 113),Z6426,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z340,Z3733,(R Z7551 u128 128),Z340⟩,⟨(R u120 (R u88 Z1240 88) 120),Z4568,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨(R Z1920 u103 103),Z5407,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2708 113),Z6801,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z544,Z4000,Z7823,Z544⟩,⟨Z1389,Z4813,Z1389,Z1389⟩,⟨(R Z2133 u106 106),Z5587,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u126 (R u124 Z2983 124) 126),Z6949,(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3351,Z7259,(R u65 Z32 65)⟩,⟨Z907,Z4235,Z907,Z907⟩,⟨(R u29 Z1554 29),Z4992,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2382,Z6162,Z2382,Z2382⟩⟩,⟨⟨Z182,Z3582,(R (R (R Z7452 u16 16) u80 80) u128 128),Z182⟩,⟨(R u93 Z1077 93),Z4419,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1823,Z5267,Z1823,Z1823⟩,⟨(R u49 Z2532 49),Z6594,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3793,(R Z7622 u128 128),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1292 93),Z4690,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1963,Z5444,Z1963,Z1963⟩,⟨(R u126 (R u120 Z2771 120) 126),(R Z6847 u128 128),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨Z568,Z4027,Z568,Z568⟩,⟨Z1413,Z4839,Z1413,Z1413⟩,⟨Z2191,Z5620,Z2191,Z2191⟩,⟨(R u124 Z3031 124),Z7012,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3428,Z7313,(R u65 Z65 65)⟩,⟨Z967,Z4280,Z967,Z967⟩,⟨(R u93 Z1592 93),Z5028,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2424 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z247,Z3633,(R (R Z7470 u16 16) u80 80),Z247⟩,⟨(R u88 Z1125 88),Z4451,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1840,Z5322,Z1840,Z1840⟩,⟨(R u49 Z2586 49),Z6750,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3857,Z7739,(R u65 Z447 65)⟩,⟨Z1333,Z4746,Z1333,Z1333⟩,⟨(R u39 Z1993 39),Z5480,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u120 Z2815 120),(R Z6882 u128 128),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z599,Z4067,Z599,Z599⟩,⟨Z1445,Z4889,Z1445,Z1445⟩,⟨Z2235,Z5679,Z2235,Z2235⟩,⟨(R u124 Z3086 124),(R (R Z7078 u16 16) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3467,(R (R Z7405 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z998,Z4330,Z998,Z998⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5210,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6350,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨(R Z298 u78 78),Z3680,Z7490,(R Z298 u78 78)⟩,⟨(R Z1173 u24 24),Z4516,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1860,Z5357,Z1860,Z1860⟩,⟨Z2628,(R (R Z6780 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z3975,Z7774,(R (R Z510 u78 78) u106 106)⟩,⟨Z1359,Z4787,Z1359,Z1359⟩,⟨Z2045,Z5531,Z2045,Z2045⟩,⟨(R u120 (R u88 Z2882 88) 120),Z6915,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4099,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R u29 Z1472 29),Z4939,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u42 Z2257 42),Z5760,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨(R u126 Z3202 126),Z7179,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3317,Z7238,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4208,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1501 29),Z4970,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2314 109),Z6059,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z159,Z3540,(R (R Z7437 u16 16) u80 80),Z159⟩,⟨Z1029,Z4379,Z1029,Z1029⟩,⟨Z1799,Z5242,Z1799,Z1799⟩,⟨(R u113 Z2518 113),Z6518,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3739,(R Z7560 u128 128),(R Z349 u103 103)⟩,⟨(R u88 Z1244 88),Z4597,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z1931,Z5420,Z1931,Z1931⟩,⟨(R Z2731 u125 125),Z6812,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z550,Z4006,Z550,Z550⟩,⟨Z1395,Z4817,Z1395,Z1395⟩,⟨(R u42 Z2144 42),Z5593,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z2999,Z6962,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3359,Z7281,(R u1 Z37 1)⟩,⟨Z927,Z4252,Z927,Z927⟩,⟨(R u29 Z1564 29),Z5001,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2386 45),Z6179,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z187,Z3594,(R (R Z7456 u16 16) u80 80),Z187⟩,⟨Z1095,Z4427,Z1095,Z1095⟩,⟨Z1827,Z5276,Z1827,Z1827⟩,⟨(R u113 Z2552 113),Z6642,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3800,Z7689,(R u88 Z385 88)⟩,⟨Z1309,Z4707,Z1309,Z1309⟩,⟨Z1972,Z5453,Z1972,Z1972⟩,⟨(R u126 (R u120 Z2775 120) 126),(R Z6855 u128 128),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨Z575,Z4032,Z575,Z575⟩,⟨Z1418,Z4848,Z1418,Z1418⟩,⟨Z2205,Z5646,Z2205,Z2205⟩,⟨(R u124 Z3035 124),(R Z7030 u128 128),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3434,Z7354,(R u65 Z69 65)⟩,⟨Z981,Z4296,Z981,Z981⟩,⟨Z1606,Z5193,Z1606,Z1606⟩,⟨Z2452,(R (R Z6314 u16 16) u80 80),Z2452,Z2452⟩⟩,⟨⟨(R u14 Z262 14),Z3644,(R (R Z7475 u16 16) u80 80),(R u14 Z262 14)⟩,⟨(R u88 Z1135 88),Z4468,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1848,Z5330,Z1848,Z1848⟩,⟨(R u49 Z2591 49),Z6756,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u42 (R u14 Z466 14) 42),Z3875,Z7743,(R u42 (R u14 Z466 14) 42)⟩,⟨Z1344,Z4770,Z1344,Z1344⟩,⟨(R u39 Z2001 39),Z5509,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u120 Z2822 120),Z6888,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z606,Z4075,Z606,Z606⟩,⟨(R u124 Z1449 124),Z4922,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2239,Z5708,Z2239,Z2239⟩,⟨(R u124 Z3093 124),Z7090,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3495,(R (R Z7409 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1005,Z4335,Z1005,Z1005⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5216,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2494 49),Z6366,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u39 Z307 39),Z3688,(R Z7500 u128 128),(R u39 Z307 39)⟩,⟨(R u88 Z1180 88),Z4531,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1864,Z5364,Z1864,Z1864⟩,⟨(R Z2652 u60 60),(R (R Z6785 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z518,Z3984,(R Z7781 u128 128),Z518⟩,⟨Z1368,Z4793,Z1368,Z1368⟩,⟨Z2071,Z5537,Z2071,Z2071⟩,⟨Z2916,(R (R Z6935 u16 16) u80 80),Z2916,Z2916⟩⟩,⟨⟨Z724,Z4104,Z724,Z724⟩,⟨(R u29 Z1477 29),Z4943,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u124 Z2274 124),Z5802,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R Z7189 u16 16) u80 80),(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3323,Z7242,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4216,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z4979,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2319 109),Z6106,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z163,Z3564,(R (R (R Z7443 u16 16) u80 80) u128 128),Z163⟩,⟨(R u88 Z1033 88),Z4384,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R Z1814 u103 103),Z5249,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2523 49),Z6546,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z353,Z3759,(R Z7587 u128 128),Z353⟩,⟨(R u88 Z1248 88),Z4603,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨Z1943,Z5430,Z1943,Z1943⟩,⟨(R (R Z2755 u56 56) u62 62),Z6830,(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨Z559,Z4010,Z559,Z559⟩,⟨Z1405,Z4826,Z1405,Z1405⟩,⟨(R u42 Z2152 42),Z5602,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R Z3021 u60 60),Z6982,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3393,(R (R Z7297 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z932,Z4260,Z932,Z932⟩,⟨(R u29 Z1568 29),Z5007,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6199,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z191,Z3614,(R (R (R Z7460 u16 16) u80 80) u128 128),Z191⟩,⟨Z1114,Z4432,Z1114,Z1114⟩,⟨Z1831,Z5298,Z1831,Z1831⟩,⟨(R u113 Z2556 113),Z6715,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u88 Z395 88),Z3823,(R Z7711 u128 128),(R u88 Z395 88)⟩,⟨Z1322,Z4736,Z1322,Z1322⟩,⟨Z1976,Z5459,Z1976,Z1976⟩,⟨(R u126 Z2780 126),(R Z6862 u128 128),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z585,Z4054,Z585,Z585⟩,⟨Z1425,Z4854,Z1425,Z1425⟩,⟨Z2212,Z5658,Z2212,Z2212⟩,⟨Z3042,(R (R Z7069 u16 16) u80 80),Z3042,Z3042⟩⟩⟩,⟨⟨⟨Z88,Z3455,Z7371,Z88⟩,⟨Z985,Z4314,Z985,Z985⟩,⟨(R (R Z1630 u16 16) u24 24),Z5197,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R (R Z2459 u16 16) u46 46),(R (R Z6326 u16 16) u80 80),(R (R Z2459 u16 16) u46 46),(R (R Z2459 u16 16) u46 46)⟩⟩,⟨⟨Z270,Z3652,(R (R Z7479 u16 16) u80 80),Z270⟩,⟨Z1146,Z4475,Z1146,Z1146⟩,⟨Z1852,Z5341,Z1852,Z1852⟩,⟨(R u113 Z2605 113),Z6761,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u14 Z476 14),Z3883,Z7749,(R u14 Z476 14)⟩,⟨Z1350,Z4774,Z1350,Z1350⟩,⟨(R u39 Z2031 39),Z5515,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u120 Z2867 120),Z6903,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z614 u80 80),Z4080,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u124 Z1454 124),Z4926,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u42 Z2243 42),Z5719,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R (R u124 Z3100 124) u128 128),Z7130,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3503,(R (R Z7414 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1017,Z4348,Z1017,Z1017⟩,⟨(R u42 Z1729 42),Z5223,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u49 Z2502 49),Z6386,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z314,Z3712,Z7520,Z314⟩,⟨Z1200,Z4550,Z1200,Z1200⟩,⟨Z1868,Z5373,Z1868,Z1868⟩,⟨(R u124 (R u120 Z2665 120) 124),(R (R Z6789 u16 16) u80 80),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z524,Z3990,Z7799,Z524⟩,⟨Z1375,Z4800,Z1375,Z1375⟩,⟨(R u120 Z2076 120),Z5546,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R Z2942 u125 125),(R (R Z6939 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4192,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1484 93),Z4952,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 Z2278 124),Z5958,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3216,(R (R Z7194 u16 16) u80 80),Z3216,Z3216⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3258 u125 125) u128 128),(R (R Z7199 u16 16) u80 80),(R u1 Z7 1)⟩,⟨(R Z772 u80 80),Z4199,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1490 93),Z4957,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2302 45),Z5994,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z141,Z3528,(R (R Z7419 u16 16) u80 80),Z141⟩,⟨(R u88 Z1022 88),Z4367,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z1760 u106 106),Z5230,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2509 113),Z6415,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z329,Z3721,Z7537,Z329⟩,⟨(R u88 Z1235 88),Z4556,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5385,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u124 Z2674 124),Z6795,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z539,Z3996,(R Z7816 u128 128),Z539⟩,⟨Z1383,Z4807,Z1383,Z1383⟩,⟨(R u109 Z2121 109),Z5572,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u126 (R u124 Z2973 124) 126),(R (R Z6944 u16 16) u80 80),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3337,Z7251,(R u65 Z29 65)⟩,⟨Z900,Z4231,Z900,Z900⟩,⟨(R u126 (R u93 Z1533 93) 126),Z4986,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u109 Z2357 109),Z6134,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z177,Z3577,(R (R Z7449 u16 16) u80 80),Z177⟩,⟨(R u29 Z1057 29),Z4403,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1820,Z5259,Z1820,Z1820⟩,⟨(R u49 Z2529 49),Z6578,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3765,Z7612,(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1281 93),Z4673,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z1950 u46 46),Z5438,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u126 (R u120 Z2762 120) 126),Z6840,(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨Z564,Z4016,Z564,Z564⟩,⟨Z1410,Z4833,Z1410,Z1410⟩,⟨(R (R u42 Z2161 42) u46 46),Z5612,(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨(R u124 Z3028 124),Z7009,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3422,(R (R Z7304 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z957,Z4274,Z957,Z957⟩,⟨(R u93 Z1583 93),Z5020,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2412 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3619,(R (R Z7466 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1120,Z4447,Z1120,Z1120⟩,⟨Z1836,Z5317,Z1836,Z1836⟩,⟨(R u49 Z2577 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z429 u13 13),Z3853,Z7733,(R Z429 u13 13)⟩,⟨Z1329,Z4741,Z1329,Z1329⟩,⟨(R u39 Z1984 39),Z5472,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u39 Z2806 39),(R Z6873 u128 128),(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨Z593,Z4063,Z593,Z593⟩,⟨Z1442,Z4870,Z1442,Z1442⟩,⟨Z2223,Z5671,Z2223,Z2223⟩,⟨(R u124 Z3080 124),(R (R Z7075 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3463,(R (R Z7402 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z992,Z4325,Z992,Z992⟩,⟨Z1659,Z5207,Z1659,Z1659⟩,⟨(R (R Z2484 u80 80) u128 128),(R (R Z6343 u16 16) u80 80),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R Z295 u78 78),Z3675,(R (R Z7486 u16 16) u80 80),(R Z295 u78 78)⟩,⟨(R Z1170 u24 24),Z4511,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1857,Z5352,Z1857,Z1857⟩,⟨(R u113 Z2616 113),Z6771,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z3888,Z7769,(R (R Z507 u78 78) u106 106)⟩,⟨Z1356,Z4784,Z1356,Z1356⟩,⟨(R u39 Z2039 39),Z5523,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u120 (R u88 Z2876 88) 120),Z6910,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4087,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1468 29),Z4936,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2251,Z5746,Z2251,Z2251⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7174,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3263 u125 125),Z7211,(R u1 Z16 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4204,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1496 93),Z4966,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2307 45),Z6035,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z152,Z3536,(R (R Z7434 u16 16) u80 80),Z152⟩,⟨(R u88 Z1026 88),Z4374,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1765,Z5237,Z1765,Z1765⟩,⟨(R u113 Z2514 113),Z6434,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z343,Z3735,Z7552,Z343⟩,⟨(R u88 Z1241 88),Z4572,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1924,Z5411,Z1924,Z1924⟩,⟨(R u113 Z2714 113),(R Z6805 u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z545,Z4002,Z545,Z545⟩,⟨Z1391,Z4814,Z1391,Z1391⟩,⟨(R u42 Z2138 42),Z5588,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u126 (R u124 Z2985 124) 126),Z6950,(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3352,Z7266,(R u65 Z34 65)⟩,⟨Z920,Z4236,Z920,Z920⟩,⟨(R u29 Z1555 29),Z4993,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2383 45),(R (R Z6174 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z184,Z3589,(R (R Z7453 u16 16) u80 80),Z184⟩,⟨(R u93 Z1082 93),Z4422,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1824,Z5268,Z1824,Z1824⟩,⟨(R u113 Z2549 113),(R Z6599 u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3794,Z7623,(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1293 93),Z4691,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1967,Z5445,Z1967,Z1967⟩,⟨(R u120 Z2772 120),Z6848,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z569,Z4028,Z569,Z569⟩,⟨Z1414,Z4840,Z1414,Z1414⟩,⟨Z2197,Z5624,Z2197,Z2197⟩,⟨(R u124 Z3032 124),Z7017,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3430,Z7318,(R u65 Z66 65)⟩,⟨Z971,Z4290,Z971,Z971⟩,⟨(R u93 Z1593 93),Z5042,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2435,(R (R Z6298 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R u14 Z255 14),Z3639,(R (R Z7472 u16 16) u80 80),(R u14 Z255 14)⟩,⟨(R u88 Z1132 88),Z4452,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1845,Z5326,Z1845,Z1845⟩,⟨(R u49 Z2588 49),Z6753,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z455,Z3861,(R Z7740 u128 128),Z455⟩,⟨Z1335,Z4750,Z1335,Z1335⟩,⟨(R u39 Z1996 39),Z5494,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 Z2817 120),Z6884,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z600,Z4068,Z600,Z600⟩,⟨(R u124 Z1446 124),Z4893,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2236,Z5693,Z2236,Z2236⟩,⟨(R u124 Z3087 124),(R (R Z7080 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3488,(R (R Z7406 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z999,Z4331,Z999,Z999⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5211,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2490 49),Z6351,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3682,Z7494,(R Z299 u78 78)⟩,⟨(R u88 Z1175 88),Z4517,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1861,Z5358,Z1861,Z1861⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z6782 u16 16) u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z3976,(R Z7775 u128 128),(R (R Z511 u78 78) u106 106)⟩,⟨Z1360,Z4788,Z1360,Z1360⟩,⟨Z2048,Z5532,Z2048,Z2048⟩,⟨(R u120 (R u88 Z2885 88) 120),(R (R Z6917 u16 16) u80 80),(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z4100,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨(R u29 Z1473 29),Z4940,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2260,Z5774,Z2260,Z2260⟩,⟨(R u126 Z3203 126),Z7180,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3318,Z7239,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4211,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1502 29),Z4973,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2315 109),Z6079,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z160,Z3542,(R (R Z7438 u16 16) u80 80),Z160⟩,⟨Z1030,Z4380,Z1030,Z1030⟩,⟨Z1800,Z5246,Z1800,Z1800⟩,⟨(R u113 Z2519 113),Z6535,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z350 u103 103),Z3741,Z7578,(R Z350 u103 103)⟩,⟨(R u120 (R u88 Z1245 88) 120),Z4599,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z1936,Z5422,Z1936,Z1936⟩,⟨Z2734,Z6813,Z2734,Z2734⟩⟩,⟨⟨Z551,Z4007,Z551,Z551⟩,⟨Z1396,Z4820,Z1396,Z1396⟩,⟨(R u42 Z2145 42),Z5597,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3012,Z6963,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3372,(R (R Z7293 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z929,Z4254,Z929,Z929⟩,⟨(R u29 Z1565 29),Z5002,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6182,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z188,Z3595,(R (R Z7457 u16 16) u80 80),Z188⟩,⟨Z1101,Z4428,Z1101,Z1101⟩,⟨Z1828,Z5279,Z1828,Z1828⟩,⟨(R u113 Z2553 113),(R Z6651 u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z386,Z3811,Z7695,Z386⟩,⟨Z1310,Z4708,Z1310,Z1310⟩,⟨Z1973,Z5454,Z1973,Z1973⟩,⟨(R u120 Z2776 120),Z6856,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z579,Z4046,Z579,Z579⟩,⟨Z1419,Z4849,Z1419,Z1419⟩,⟨Z2209,Z5653,Z2209,Z2209⟩,⟨Z3037,(R (R Z7038 u16 16) u80 80),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3451,Z7356,(R u65 Z70 65)⟩,⟨Z982,Z4310,Z982,Z982⟩,⟨(R (R Z1627 u16 16) u24 24),Z5194,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R Z2456 u46 46),(R (R Z6318 u16 16) u80 80),(R Z2456 u46 46),(R Z2456 u46 46)⟩⟩,⟨⟨Z263,Z3647,(R (R Z7476 u16 16) u80 80),Z263⟩,⟨(R u88 Z1137 88),Z4470,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1849,Z5331,Z1849,Z1849⟩,⟨(R u113 Z2602 113),Z6757,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u14 Z471 14),Z3880,Z7746,(R u14 Z471 14)⟩,⟨Z1347,Z4771,Z1347,Z1347⟩,⟨(R u39 Z2002 39),Z5510,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2828,Z6893,Z2828,Z2828⟩⟩,⟨⟨Z611,Z4076,Z611,Z611⟩,⟨Z1451,Z4923,Z1451,Z1451⟩,⟨Z2240,Z5711,Z2240,Z2240⟩,⟨(R u124 Z3094 124),Z7102,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3496,(R (R (R Z7410 u16 16) u80 80) u128 128),(R u65 Z118 65)⟩,⟨Z1009,Z4336,Z1009,Z1009⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5217,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2496 49),Z6367,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z308,Z3707,Z7516,Z308⟩,⟨(R u88 Z1181 88),Z4532,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1865,Z5367,Z1865,Z1865⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R Z6786 u16 16) u80 80),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z519,Z3986,Z7785,Z519⟩,⟨Z1369,Z4794,Z1369,Z1369⟩,⟨(R u120 Z2072 120),Z5541,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u113 Z2921 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4119,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1479 29),Z4946,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2275,Z5806,Z2275,Z2275⟩,⟨(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R Z7191 u16 16) u80 80),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3325,Z7246,(R u65 Z25 65)⟩,⟨Z883,Z4218,Z883,Z883⟩,⟨(R u29 (R u14 Z1508 14) 29),Z4980,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2321 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z164,Z3566,(R (R Z7444 u16 16) u80 80),Z164⟩,⟨(R u88 Z1034 88),Z4386,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1815,Z5252,Z1815,Z1815⟩,⟨(R u49 Z2524 49),Z6558,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z354,Z3761,Z7590,Z354⟩,⟨Z1254,Z4604,Z1254,Z1254⟩,⟨(R Z1945 u46 46),Z5431,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R Z2756 u56 56) u62 62),Z6831,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z560,Z4011,Z560,Z560⟩,⟨Z1406,Z4827,Z1406,Z1406⟩,⟨(R u42 Z2156 42),Z5603,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R Z3022 u60 60),(R Z6991 u128 128),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3395,(R (R Z7298 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z933,Z4262,Z933,Z933⟩,⟨(R u29 Z1569 29),Z5011,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6206,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z192,Z3615,(R (R Z7461 u16 16) u80 80),Z192⟩,⟨(R Z1116 u24 24),Z4434,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1832,Z5302,Z1832,Z1832⟩,⟨(R u113 Z2557 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u88 Z398 88),Z3830,Z7716,(R u88 Z398 88)⟩,⟨Z1323,Z4737,Z1323,Z1323⟩,⟨(R u39 Z1978 39),Z5463,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2787,Z6863,Z2787,Z2787⟩⟩,⟨⟨(R Z587 u16 16),Z4055,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1427,Z4858,Z1427,Z1427⟩,⟨Z2214,Z5662,Z2214,Z2214⟩,⟨Z3043,(R (R Z7071 u16 16) u80 80),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3456,(R Z7382 u128 128),(R u1 Z89 1)⟩,⟨Z986,Z4316,Z986,Z986⟩,⟨(R (R Z1631 u16 16) u24 24),Z5198,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R (R Z2461 u16 16) u46 46),(R (R Z6330 u16 16) u80 80),(R (R Z2461 u16 16) u46 46),(R (R Z2461 u16 16) u46 46)⟩⟩,⟨⟨Z277,Z3653,(R (R Z7481 u16 16) u80 80),Z277⟩,⟨Z1148,Z4480,Z1148,Z1148⟩,⟨Z1853,Z5342,Z1853,Z1853⟩,⟨(R u113 Z2612 113),Z6762,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u42 (R u14 Z478 14) 42),Z3884,Z7750,(R u42 (R u14 Z478 14) 42)⟩,⟨Z1352,Z4775,Z1352,Z1352⟩,⟨(R u39 Z2032 39),Z5516,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 Z2869 120),Z6906,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z615,Z4082,Z615,Z615⟩,⟨(R u124 Z1455 124),Z4927,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u42 Z2244 42),Z5720,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R (R u124 Z3101 124) u128 128),Z7145,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3505,(R (R Z7415 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1018,Z4350,Z1018,Z1018⟩,⟨(R u42 Z1730 42),Z5224,(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R u49 Z2505 49),(R Z6399 u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u39 Z316 39),Z3715,(R Z7521 u128 128),(R u39 Z316 39)⟩,⟨(R u88 Z1228 88),Z4551,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1869,Z5376,Z1869,Z1869⟩,⟨(R u120 Z2666 120),(R (R Z6790 u16 16) u80 80),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z529,Z3991,(R Z7802 u128 128),Z529⟩,⟨Z1376,Z4801,Z1376,Z1376⟩,⟨(R Z2078 u103 103),Z5550,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2946,(R (R Z6940 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z750 u13 13),Z4194,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u93 Z1485 93),Z4953,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u124 Z2285 124),(R (R Z5970 u16 16) u80 80),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3232,(R (R Z7195 u16 16) u80 80),Z3232,Z3232⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3259 u125 125) u128 128),(R (R Z7200 u16 16) u80 80),(R u1 Z10 1)⟩,⟨(R Z773 u80 80),Z4200,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1491 93),Z4960,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2303 45),Z5998,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z146,Z3531,(R (R Z7420 u16 16) u80 80),Z146⟩,⟨Z1023,Z4368,Z1023,Z1023⟩,⟨Z1761,Z5234,Z1761,Z1761⟩,⟨(R u113 Z2510 113),Z6418,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z331,Z3722,Z7546,Z331⟩,⟨(R u120 (R u88 Z1236 88) 120),Z4566,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨(R u109 Z1905 109),Z5389,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2681,Z6799,Z2681,Z2681⟩⟩,⟨⟨Z542,Z3998,Z7819,Z542⟩,⟨Z1386,Z4808,Z1386,Z1386⟩,⟨(R u109 Z2122 109),Z5576,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2976 124),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3339,Z7257,(R u65 Z30 65)⟩,⟨Z901,Z4232,Z901,Z901⟩,⟨(R u126 (R u93 Z1535 93) 126),Z4990,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6142,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z178,Z3578,(R (R Z7450 u16 16) u80 80),Z178⟩,⟨(R u93 Z1070 93),Z4404,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1821,Z5262,Z1821,Z1821⟩,⟨(R u49 Z2530 49),Z6579,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3767,(R Z7617 u128 128),(R Z375 u16 16)⟩,⟨(R u93 Z1286 93),Z4675,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1961,Z5442,Z1961,Z1961⟩,⟨(R u120 Z2763 120),Z6841,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z565,Z4025,Z565,Z565⟩,⟨Z1411,Z4837,Z1411,Z1411⟩,⟨(R (R u42 Z2162 42) u46 46),Z5616,(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,⟨(R u124 Z3029 124),Z7010,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3424,(R (R Z7305 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z959,Z4275,Z959,Z959⟩,⟨(R u93 Z1590 93),Z5023,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2420 109),Z6258,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3620,(R (R (R Z7467 u16 16) u80 80) u128 128),(R u65 Z232 65)⟩,⟨(R Z1121 u24 24),Z4448,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1837,Z5318,Z1837,Z1837⟩,⟨(R u49 Z2578 49),Z6743,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3854,Z7734,(R u65 Z434 65)⟩,⟨Z1330,Z4742,Z1330,Z1330⟩,⟨(R u39 Z1987 39),Z5475,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u39 Z2807 39),Z6874,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z594,Z4064,Z594,Z594⟩,⟨(R u124 Z1443 124),Z4871,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2224,Z5674,Z2224,Z2224⟩,⟨(R u124 Z3081 124),(R (R Z7076 u16 16) u80 80),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3464,(R (R Z7403 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z993,Z4326,Z993,Z993⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5208,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R (R Z6346 u16 16) u80 80) u128 128),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z296,Z3677,(R (R (R Z7487 u16 16) u80 80) u128 128),Z296⟩,⟨(R Z1171 u24 24),Z4512,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1858,Z5353,Z1858,Z1858⟩,⟨(R u113 Z2617 113),Z6772,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z3889,Z7770,(R (R Z508 u78 78) u106 106)⟩,⟨Z1357,Z4785,Z1357,Z1357⟩,⟨Z2041,Z5526,Z2041,Z2041⟩,⟨(R u120 Z2878 120),Z6911,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4088,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1469 29),Z4937,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u42 Z2253 42),Z5755,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7177,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3274,Z7213,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4206,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R u93 Z1499 93) u125 125),Z4967,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R Z6042 u16 16) u80 80),(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩⟩,⟨⟨Z155,Z3538,(R (R Z7435 u16 16) u80 80),Z155⟩,⟨(R u88 Z1027 88),Z4375,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u39 Z1770 39),Z5238,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2516 113),Z6502,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z347,Z3737,(R Z7556 u128 128),Z347⟩,⟨(R u120 (R u88 Z1242 88) 120),Z4587,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1925,Z5418,Z1925,Z1925⟩,⟨(R u113 Z2719 113),Z6807,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z546,Z4003,Z546,Z546⟩,⟨Z1392,Z4815,Z1392,Z1392⟩,⟨(R u42 Z2139 42),Z5589,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u124 Z2987 124),Z6955,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨Z35,Z3355,Z7272,Z35⟩,⟨Z923,Z4250,Z923,Z923⟩,⟨(R u29 Z1556 29),Z4996,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6175 u16 16) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z185,Z3591,(R (R Z7454 u16 16) u80 80),Z185⟩,⟨(R u93 Z1083 93),Z4423,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1825,Z5271,Z1825,Z1825⟩,⟨(R u113 Z2550 113),Z6606,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z380,Z3795,(R Z7626 u128 128),Z380⟩,⟨(R u93 Z1299 93),Z4692,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1969,Z5448,Z1969,Z1969⟩,⟨(R u120 Z2773 120),Z6849,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z573,Z4029,Z573,Z573⟩,⟨Z1415,Z4843,Z1415,Z1415⟩,⟨Z2198,Z5638,Z2198,Z2198⟩,⟨(R u124 Z3033 124),(R Z7021 u128 128),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3432,Z7345,(R u65 Z67 65)⟩,⟨Z979,Z4292,Z979,Z979⟩,⟨(R u93 Z1594 93),Z5046,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2441,(R (R Z6306 u16 16) u80 80),Z2441,Z2441⟩⟩,⟨⟨(R u14 Z256 14),Z3641,(R (R (R Z7473 u16 16) u80 80) u128 128),(R u14 Z256 14)⟩,⟨(R u88 Z1133 88),Z4466,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1846,Z5327,Z1846,Z1846⟩,⟨(R u49 Z2589 49),Z6754,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z459,Z3866,Z7741,Z459⟩,⟨Z1336,Z4768,Z1336,Z1336⟩,⟨(R u39 Z1998 39),Z5498,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u120 Z2818 120),(R (R Z6886 u16 16) u80 80),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z601,Z4070,Z601,Z601⟩,⟨Z1447,Z4897,Z1447,Z1447⟩,⟨Z2237,Z5697,Z2237,Z2237⟩,⟨(R u124 Z3088 124),(R (R (R Z7081 u16 16) u80 80) u128 128),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3489,(R (R Z7407 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1003,Z4332,Z1003,Z1003⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5212,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2491 49),Z6358,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z300,Z3683,Z7495,Z300⟩,⟨(R u88 Z1177 88),Z4518,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1862,Z5362,Z1862,Z1862⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z6783 u16 16) u80 80),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z512,Z3982,Z7776,Z512⟩,⟨Z1362,Z4789,Z1362,Z1362⟩,⟨(R u120 Z2068 120),Z5533,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R u120 Z2887 120) u128 128),(R (R Z6932 u16 16) u80 80),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z4102,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u29 Z1474 29),Z4941,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2267 u60 60),Z5778,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),Z7182,(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3319,Z7240,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4212,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z4974,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2317 109),(R Z6099 u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z161,Z3543,(R (R Z7441 u16 16) u80 80),Z161⟩,⟨Z1031,Z4382,Z1031,Z1031⟩,⟨(R Z1812 u103 103),Z5247,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2521 113),Z6542,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z351 u103 103),Z3756,Z7582,(R Z351 u103 103)⟩,⟨(R u120 (R u88 Z1246 88) 120),Z4600,(R u120 (R u88 Z1246 88) 120),(R u120 (R u88 Z1246 88) 120)⟩,⟨Z1937,Z5425,Z1937,Z1937⟩,⟨Z2744,(R Z6817 u128 128),Z2744,Z2744⟩⟩,⟨⟨Z555,Z4008,Z555,Z555⟩,⟨Z1400,Z4821,Z1400,Z1400⟩,⟨(R u42 Z2150 42),Z5598,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z3017,Z6967,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3373,(R (R Z7294 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z930,Z4256,Z930,Z930⟩,⟨(R u29 Z1566 29),Z5003,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2394 45),Z6194,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z189,Z3596,(R (R Z7458 u16 16) u80 80),Z189⟩,⟨Z1102,Z4430,Z1102,Z1102⟩,⟨Z1829,Z5280,Z1829,Z1829⟩,⟨(R u113 Z2554 113),Z6658,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u88 Z389 88),Z3813,Z7697,(R u88 Z389 88)⟩,⟨Z1318,Z4734,Z1318,Z1318⟩,⟨Z1974,Z5455,Z1974,Z1974⟩,⟨(R u126 Z2777 126),Z6857,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z580,Z4047,Z580,Z580⟩,⟨Z1421,Z4850,Z1421,Z1421⟩,⟨Z2210,Z5654,Z2210,Z2210⟩,⟨Z3038,(R (R Z7053 u16 16) u80 80),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3452,Z7362,(R u65 Z71 65)⟩,⟨Z983,Z4311,Z983,Z983⟩,⟨(R Z1628 u24 24),Z5195,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R Z6322 u16 16) u80 80),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩⟩,⟨⟨(R u14 Z264 14),Z3649,(R (R Z7477 u16 16) u80 80),(R u14 Z264 14)⟩,⟨Z1138,Z4471,Z1138,Z1138⟩,⟨Z1850,Z5335,Z1850,Z1850⟩,⟨(R u113 Z2603 113),Z6758,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u42 (R u14 Z472 14) 42),Z3881,(R Z7747 u128 128),(R u42 (R u14 Z472 14) 42)⟩,⟨Z1348,Z4772,Z1348,Z1348⟩,⟨(R u39 Z2003 39),Z5511,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2831,Z6901,Z2831,Z2831⟩⟩,⟨⟨(R Z612 u80 80),Z4077,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u124 Z1452 124),Z4924,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2241,Z5712,Z2241,Z2241⟩,⟨(R u124 Z3098 124),Z7124,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3498,(R (R Z7412 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R Z1010 u24 24),Z4346,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1712,Z5221,Z1712,Z1712⟩,⟨(R u49 Z2497 49),Z6374,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u39 Z309 39),Z3708,Z7517,(R u39 Z309 39)⟩,⟨(R u88 Z1184 88),Z4535,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1866,Z5368,Z1866,Z1866⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z6787 u16 16) u80 80),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z521,Z3987,Z7797,Z521⟩,⟨Z1370,Z4798,Z1370,Z1370⟩,⟨(R u120 Z2073 120),Z5542,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u113 Z2927 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4120,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1481 29),Z4947,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u124 Z2276 124),Z5810,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u126 (R Z3209 u125 125) 126),(R (R Z7192 u16 16) u80 80),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3328,Z7248,(R u65 Z26 65)⟩,⟨Z894,Z4219,Z894,Z894⟩,⟨(R u93 Z1527 93),Z4981,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2324 109),Z6114,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z165,Z3572,(R (R Z7445 u16 16) u80 80),Z165⟩,⟨Z1039,Z4388,Z1039,Z1039⟩,⟨(R Z1817 u103 103),Z5253,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2525 49),(R Z6567 u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z357,Z3762,Z7597,Z357⟩,⟨(R u29 Z1255 29),Z4618,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z1946 u46 46),Z5432,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2757 u56 56),Z6833,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z561,Z4012,Z561,Z561⟩,⟨Z1407,Z4828,Z1407,Z1407⟩,⟨(R (R u42 Z2157 42) u46 46),Z5607,(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R Z3023 u60 60),Z6992,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3399,(R (R Z7299 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z934,Z4266,Z934,Z934⟩,⟨(R u93 Z1580 93),Z5012,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2398 45),Z6210,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z193,Z3616,(R (R Z7462 u16 16) u80 80),Z193⟩,⟨(R Z1117 u24 24),Z4435,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1833,Z5306,Z1833,Z1833⟩,⟨(R u113 Z2558 113),Z6717,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3841,(R Z7717 u128 128),(R Z401 u80 80)⟩,⟨Z1325,Z4738,Z1325,Z1325⟩,⟨(R u39 Z1980 39),Z5464,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨Z2802,Z6867,Z2802,Z2802⟩⟩,⟨⟨(R Z588 u16 16),Z4056,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1430,Z4859,Z1430,Z1430⟩,⟨Z2215,Z5663,Z2215,Z2215⟩,⟨Z3044,(R (R Z7072 u16 16) u80 80),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3458,(R (R Z7398 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z988,Z4318,Z988,Z988⟩,⟨(R (R Z1632 u16 16) u24 24),Z5199,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨Z2466,(R (R Z6334 u16 16) u80 80),Z2466,Z2466⟩⟩,⟨⟨Z286,Z3656,(R (R (R Z7482 u16 16) u80 80) u128 128),Z286⟩,⟨Z1165,Z4491,Z1165,Z1165⟩,⟨Z1854,Z5343,Z1854,Z1854⟩,⟨(R u113 Z2613 113),(R Z6763 u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z488,Z3885,(R Z7753 u128 128),Z488⟩,⟨Z1353,Z4778,Z1353,Z1353⟩,⟨(R u39 Z2034 39),Z5520,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u120 (R u88 Z2870 88) 120),Z6907,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R Z616 u80 80),Z4083,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u124 Z1458 124),Z4928,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u42 Z2246 42),Z5724,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u124 Z3102 124),Z7147,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3506,(R (R Z7416 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z1019,Z4351,Z1019,Z1019⟩,⟨Z1735,Z5225,Z1735,Z1735⟩,⟨(R u113 Z2506 113),Z6406,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z317,Z3716,Z7522,Z317⟩,⟨(R u88 Z1230 88),Z4552,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1870,Z5377,Z1870,Z1870⟩,⟨(R u124 (R u120 Z2671 120) 124),(R (R Z6791 u16 16) u80 80),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z531,Z3992,Z7803,Z531⟩,⟨Z1380,Z4802,Z1380,Z1380⟩,⟨Z2083,Z5553,Z2083,Z2083⟩,⟨(R u42 Z2956 42),(R (R Z6941 u16 16) u80 80),(R u42 Z2956 42),(R u42 Z2956 42)⟩⟩,⟨⟨Z767,Z4195,Z767,Z767⟩,⟨(R u93 Z1486 93),Z4954,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 Z2287 124),Z5974,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3234,(R (R Z7196 u16 16) u80 80),Z3234,Z3234⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3260 u125 125) u128 128),(R (R (R Z7201 u16 16) u80 80) u128 128),(R u1 Z11 1)⟩,⟨(R Z774 u80 80),Z4202,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1493 93),Z4961,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2304 45),Z6006,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z147,Z3533,(R (R Z7421 u16 16) u80 80),Z147⟩,⟨Z1024,Z4370,Z1024,Z1024⟩,⟨(R Z1762 u106 106),Z5235,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2511 113),Z6422,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z334,Z3729,Z7550,Z334⟩,⟨(R u120 (R u88 Z1237 88) 120),Z4567,(R u120 (R u88 Z1237 88) 120),(R u120 (R u88 Z1237 88) 120)⟩,⟨(R u109 Z1906 109),Z5403,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2682 49),Z6800,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z543,Z3999,(R Z7822 u128 128),Z543⟩,⟨Z1388,Z4812,Z1388,Z1388⟩,⟨(R u109 Z2128 109),Z5580,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u126 Z2979 126),Z6948,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3341,Z7258,(R u65 Z31 65)⟩,⟨Z906,Z4234,Z906,Z906⟩,⟨Z1553,Z4991,Z1553,Z1553⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6146,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z181,Z3581,(R (R Z7451 u16 16) u80 80),Z181⟩,⟨(R u93 Z1076 93),Z4418,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1822,Z5263,Z1822,Z1822⟩,⟨(R u49 Z2531 49),Z6586,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3773,Z7618,(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1287 93),Z4676,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1962,Z5443,Z1962,Z1962⟩,⟨(R u126 Z2768 126),Z6842,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z567,Z4026,Z567,Z567⟩,⟨Z1412,Z4838,Z1412,Z1412⟩,⟨Z2189,Z5619,Z2189,Z2189⟩,⟨(R u124 Z3030 124),Z7011,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3427,(R (R (R Z7306 u16 16) u80 80) u128 128),(R u65 Z64 65)⟩,⟨Z960,Z4276,Z960,Z960⟩,⟨(R u93 Z1591 93),Z5024,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2421 109),Z6278,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3632,(R (R Z7468 u16 16) u80 80),(R u65 Z233 65)⟩,⟨(R u88 Z1122 88),Z4450,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1838,Z5321,Z1838,Z1838⟩,⟨(R u49 Z2579 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3856,Z7735,(R u65 Z446 65)⟩,⟨Z1332,Z4745,Z1332,Z1332⟩,⟨(R u39 Z1989 39),Z5476,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R Z2809 u56 56),(R Z6877 u128 128),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z595,Z4065,Z595,Z595⟩,⟨Z1444,Z4875,Z1444,Z1444⟩,⟨Z2230,Z5675,Z2230,Z2230⟩,⟨(R u124 Z3082 124),(R (R Z7077 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3465,(R (R Z7404 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z997,Z4328,Z997,Z997⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5209,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2486 u80 80) u128 128),(R (R (R Z6347 u16 16) u80 80) u128 128),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R Z297 u78 78),Z3679,(R (R (R Z7488 u16 16) u80 80) u128 128),(R Z297 u78 78)⟩,⟨(R Z1172 u24 24),Z4515,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1859,Z5354,Z1859,Z1859⟩,⟨Z2626,(R (R Z6779 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R Z509 u106 106),Z3974,Z7771,(R Z509 u106 106)⟩,⟨Z1358,Z4786,Z1358,Z1358⟩,⟨Z2043,Z5527,Z2043,Z2043⟩,⟨(R u120 (R u88 Z2879 88) 120),Z6912,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4098,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1470 29),Z4938,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u42 Z2255 42),Z5756,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7178,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z3286 u56 56) u60 60) u62 62),Z7225,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4207,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1500,Z4968,Z1500,Z1500⟩,⟨(R u109 Z2313 109),(R (R Z6043 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z158,Z3539,(R (R Z7436 u16 16) u80 80),Z158⟩,⟨(R u88 Z1028 88),Z4378,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1789,Z5241,Z1789,Z1789⟩,⟨(R u113 Z2517 113),Z6510,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3738,Z7557,(R Z348 u103 103)⟩,⟨(R u120 (R u88 Z1243 88) 120),Z4588,(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨Z1930,Z5419,Z1930,Z1930⟩,⟨(R u113 Z2720 113),Z6811,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z548,Z4004,Z548,Z548⟩,⟨Z1394,Z4816,Z1394,Z1394⟩,⟨(R u42 Z2140 42),Z5592,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u126 Z2990 126),(R Z6958 u128 128),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3357,(R Z7277 u128 128),(R u1 Z36 1)⟩,⟨Z924,Z4251,Z924,Z924⟩,⟨(R u29 Z1557 29),Z4997,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2385 45),Z6178,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z186,Z3593,(R (R Z7455 u16 16) u80 80),Z186⟩,⟨Z1091,Z4426,Z1091,Z1091⟩,⟨Z1826,Z5272,Z1826,Z1826⟩,⟨(R u113 Z2551 113),Z6630,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3799,Z7688,(R u88 Z382 88)⟩,⟨Z1307,Z4706,Z1307,Z1307⟩,⟨Z1971,Z5449,Z1971,Z1971⟩,⟨(R u126 (R u120 Z2774 120) 126),Z6850,(R u126 (R u120 Z2774 120) 126),(R u126 (R u120 Z2774 120) 126)⟩⟩,⟨⟨Z574,Z4030,Z574,Z574⟩,⟨Z1416,Z4844,Z1416,Z1416⟩,⟨Z2199,Z5642,Z2199,Z2199⟩,⟨(R u124 Z3034 124),(R Z7026 u128 128),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3433,Z7353,(R u65 Z68 65)⟩,⟨Z980,Z4294,Z980,Z980⟩,⟨(R u93 Z1595 93),Z5050,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2443,(R (R Z6310 u16 16) u80 80),Z2443,Z2443⟩⟩,⟨⟨(R u14 Z261 14),Z3642,(R (R Z7474 u16 16) u80 80),(R u14 Z261 14)⟩,⟨(R u88 Z1134 88),Z4467,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1847,Z5329,Z1847,Z1847⟩,⟨(R u49 Z2590 49),Z6755,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u14 Z465 14),Z3868,Z7742,(R u14 Z465 14)⟩,⟨Z1341,Z4769,Z1341,Z1341⟩,⟨(R u39 Z1999 39),Z5502,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u120 Z2820 120),Z6887,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z605,Z4071,Z605,Z605⟩,⟨(R u124 Z1448 124),Z4921,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2238,Z5701,Z2238,Z2238⟩,⟨(R u124 Z3092 124),Z7089,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3491,(R (R Z7408 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1004,Z4334,Z1004,Z1004⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5213,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2493 49),Z6362,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u39 Z304 39),Z3684,Z7496,(R u39 Z304 39)⟩,⟨(R u88 Z1179 88),Z4520,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1863,Z5363,Z1863,Z1863⟩,⟨(R Z2651 u56 56),(R (R Z6784 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z516,Z3983,Z7777,Z516⟩,⟨Z1365,Z4790,Z1365,Z1365⟩,⟨(R u120 Z2070 120),Z5536,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u49 Z2895 49),(R (R Z6933 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),Z4103,(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨(R u29 Z1476 29),Z4942,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2273,Z5782,Z2273,Z2273⟩,⟨(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R Z7188 u16 16) u80 80),(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3320,Z7241,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4215,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1505 29),Z4978,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2318 109),Z6102,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z162,Z3563,(R (R Z7442 u16 16) u80 80),Z162⟩,⟨(R u88 Z1032 88),Z4383,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R Z1813 u103 103),Z5248,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2522,Z6543,Z2522,Z2522⟩⟩,⟨⟨(R Z352 u103 103),Z3758,Z7583,(R Z352 u103 103)⟩,⟨(R u120 (R u88 Z1247 88) 120),Z4602,(R u120 (R u88 Z1247 88) 120),(R u120 (R u88 Z1247 88) 120)⟩,⟨Z1940,Z5426,Z1940,Z1940⟩,⟨Z2753,Z6829,Z2753,Z2753⟩⟩,⟨⟨Z557,Z4009,Z557,Z557⟩,⟨Z1403,Z4825,Z1403,Z1403⟩,⟨(R u42 Z2151 42),Z5599,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3018,(R Z6970 u128 128),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3392,(R (R Z7296 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z931,Z4258,Z931,Z931⟩,⟨(R u29 Z1567 29),Z5006,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2395 45),Z6198,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z190,Z3613,(R (R Z7459 u16 16) u80 80),Z190⟩,⟨Z1113,Z4431,Z1113,Z1113⟩,⟨Z1830,Z5284,Z1830,Z1830⟩,⟨(R u113 Z2555 113),Z6714,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3818,Z7706,(R u88 Z391 88)⟩,⟨Z1321,Z4735,Z1321,Z1321⟩,⟨Z1975,Z5458,Z1975,Z1975⟩,⟨(R u126 Z2778 126),Z6858,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z581,Z4048,Z581,Z581⟩,⟨Z1424,Z4853,Z1424,Z1424⟩,⟨Z2211,Z5657,Z2211,Z2211⟩,⟨Z3041,(R (R Z7068 u16 16) u80 80),Z3041,Z3041⟩⟩⟩,⟨⟨⟨Z87,Z3454,Z7364,Z87⟩,⟨Z984,Z4312,Z984,Z984⟩,⟨(R Z1629 u16 16),Z5196,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R (R Z2458 u16 16) u46 46),(R (R Z6323 u16 16) u80 80),(R (R Z2458 u16 16) u46 46),(R (R Z2458 u16 16) u46 46)⟩⟩,⟨⟨(R u14 Z267 14),Z3651,(R (R (R Z7478 u16 16) u80 80) u128 128),(R u14 Z267 14)⟩,⟨Z1140,Z4472,Z1140,Z1140⟩,⟨Z1851,Z5339,Z1851,Z1851⟩,⟨(R u113 Z2604 113),Z6760,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u42 Z475 42),Z3882,Z7748,(R u42 Z475 42)⟩,⟨Z1349,Z4773,Z1349,Z1349⟩,⟨Z2030,Z5512,Z2030,Z2030⟩,⟨(R Z2839 u103 103),(R (R Z6902 u16 16) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z613 u80 80),Z4079,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1453,Z4925,Z1453,Z1453⟩,⟨Z2242,Z5716,Z2242,Z2242⟩,⟨(R (R u124 Z3099 124) u128 128),Z7129,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3500,(R (R Z7413 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R u88 Z1016 88),Z4347,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u42 Z1723 42),Z5222,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u49 Z2500 49),Z6378,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u39 Z310 39),Z3710,Z7518,(R u39 Z310 39)⟩,⟨Z1190,Z4536,Z1190,Z1190⟩,⟨Z1867,Z5372,Z1867,Z1867⟩,⟨(R u124 (R u120 Z2659 120) 124),(R (R Z6788 u16 16) u80 80),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z522,Z3988,Z7798,Z522⟩,⟨Z1374,Z4799,Z1374,Z1374⟩,⟨(R u120 Z2075 120),Z5545,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u113 Z2934 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4190,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z4951,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2277,Z5856,Z2277,Z2277⟩,⟨Z3211,(R (R Z7193 u16 16) u80 80),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3333,Z7249,(R u65 Z27 65)⟩,⟨Z897,Z4220,Z897,Z897⟩,⟨(R u126 (R u93 Z1530 93) 126),Z4982,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2326 109),Z6118,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z166,Z3574,(R (R Z7446 u16 16) u80 80),Z166⟩,⟨(R u29 Z1044 29),Z4399,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1818,Z5257,Z1818,Z1818⟩,⟨(R u49 Z2526 49),Z6574,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z360,Z3763,Z7600,Z360⟩,⟨(R u29 Z1260 29),Z4619,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z1948 u46 46),Z5434,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R Z2758 u56 56) u62 62),Z6834,(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z562,Z4014,Z562,Z562⟩,⟨Z1408,Z4829,Z1408,Z1408⟩,⟨(R (R u42 Z2158 42) u46 46),Z5608,(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨(R Z3024 u60 60),Z6993,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3408,(R (R Z7300 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z936,Z4270,Z936,Z936⟩,⟨(R u93 Z1581 93),Z5015,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2409 109),Z6211,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z194,Z3617,(R (R Z7463 u16 16) u80 80),Z194⟩,⟨(R Z1118 u24 24),Z4436,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1834,Z5314,Z1834,Z1834⟩,⟨Z2575,Z6720,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z408 1),Z3843,Z7718,(R u1 Z408 1)⟩,⟨Z1327,Z4739,Z1327,Z1327⟩,⟨(R u39 Z1981 39),Z5467,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u39 Z2803 39),(R Z6868 u128 128),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R Z590 u16 16),Z4058,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1437 u60 60),Z4863,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2217,Z5666,Z2217,Z2217⟩,⟨Z3045,(R (R Z7073 u16 16) u80 80),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3460,(R (R Z7400 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z989,Z4319,Z989,Z989⟩,⟨(R u88 Z1637 88),Z5202,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2472,(R (R Z6338 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨Z289,Z3671,(R (R Z7484 u16 16) u80 80),Z289⟩,⟨Z1167,Z4495,Z1167,Z1167⟩,⟨Z1855,Z5347,Z1855,Z1855⟩,⟨(R u113 Z2614 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z499,Z3886,Z7757,Z499⟩,⟨Z1354,Z4779,Z1354,Z1354⟩,⟨(R u39 Z2035 39),Z5521,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 Z2872 120),Z6908,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z617 u80 80),Z4084,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u124 Z1459 124),Z4931,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2247,Z5738,Z2247,Z2247⟩,⟨(R (R u124 Z3103 124) u128 128),Z7152,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3512,(R (R Z7417 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R u88 Z1020 88),Z4352,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1750,Z5226,Z1750,Z1750⟩,⟨(R u113 Z2507 113),Z6410,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u39 Z320 39),Z3718,Z7524,(R u39 Z320 39)⟩,⟨(R u120 (R u88 Z1231 88) 120),Z4554,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1871,Z5381,Z1871,Z1871⟩,⟨(R u124 (R u120 Z2672 120) 124),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨Z533,Z3994,Z7806,Z533⟩,⟨Z1381,Z4803,Z1381,Z1381⟩,⟨(R u45 (R u42 Z2084 42) 45),Z5554,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R u42 Z2966 42),(R (R Z6942 u16 16) u80 80),(R u42 Z2966 42),(R u42 Z2966 42)⟩⟩,⟨⟨Z768,Z4196,Z768,Z768⟩,⟨(R u93 Z1487 93),Z4955,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u124 Z2288 124),Z5978,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨Z3235,(R (R Z7197 u16 16) u80 80),Z3235,Z3235⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40056 ok40056)
