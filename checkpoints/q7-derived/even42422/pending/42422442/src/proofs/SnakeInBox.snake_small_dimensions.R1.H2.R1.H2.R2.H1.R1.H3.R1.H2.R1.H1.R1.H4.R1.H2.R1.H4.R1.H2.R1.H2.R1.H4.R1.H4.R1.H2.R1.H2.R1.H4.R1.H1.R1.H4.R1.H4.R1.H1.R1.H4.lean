import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s37420 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3309933) (lf 140753058463824) (lf 90119)) (node (lf 97318121808009) (lf 1080962877219536926) (lf 97318121808009) (lf 97318121808009)) (node (lf 1062970472097415308) (lf 1144037463540351072) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175194347) (lf 140754334679156) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476770955) (lf 131952670957680) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 131953610522736) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 729175) (lf 698140415009931276) (lf 729175) (lf 729175)) (node (lf 139104664461493) (lf 1153011673955860492) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5570224147) (lf 1008923970718318659) (lf 5570224147) (lf 5570224147)) (node (lf 1564861) (lf 8855355984270085161004) (lf 1564861) (lf 1564861)) (node (lf 12986944728738600517712) (lf 972862741730230294) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445881521099197104318) (lf 1062930883168305172) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10671546511) (lf 918839887569453084) (lf 10671546511) (lf 10671546511)) (node (lf 15369609413) (lf 139650863104126) (lf 15369609413) (lf 15369609413)) (node (lf 16577781927) (lf 972885279906660420) (lf 16577781927) (lf 16577781927)) (node (lf 3326247) (lf 1153049058962374692) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 3375485) (lf 1153051262549065832) (lf 4630585349)) (node (lf 11745452171) (lf 1135012669817847838) (lf 11745452171) (lf 11745452171)) (node (lf 1761491) (lf 9298122895628379537484) (lf 1761491) (lf 1761491)) (node (lf 1974385) (lf 7231799291609604079624) (lf 1974385) (lf 1974385))) (node (node (lf 10537246853) (lf 100067235446819) (lf 10537246853) (lf 10537246853)) (node (lf 106114751766697) (lf 1080976072030158924) (lf 106114751766697) (lf 106114751766697)) (node (lf 1810635) (lf 1071941932861472780) (lf 1810635) (lf 1810635)) (node (lf 1144050111280365750) (lf 9076861010750892507148) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 12147925125) (lf 7526983236581629083676) (lf 12147925125) (lf 12147925125)) (node (lf 1548349) (lf 1008905284255219758) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 972867689868099620) (lf 1892581) (lf 1892581)) (node (lf 1157564758318907584) (lf 7969786155846221561878) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 319523) (lf 9371864809538799108124) (lf 319523) (lf 319523)) (node (lf 44535120437257) (lf 1135030263480287328) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080992019110232232) (lf 140750642700356) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3506491) (lf 9002983976757023670310) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221798021) (lf 783715955829489692) (lf 13221798021) (lf 13221798021)) (node (lf 97318390243469) (lf 8855446048566051340318) (lf 97318390243469) (lf 97318390243469)) (node (lf 16443449493) (lf 9372081019704308629600) (lf 16443449493) (lf 16443449493)) (node (lf 132507192107241) (lf 792708306576998408) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1215997190170861578) (lf 139650057355299) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 16308953267) (lf 8264925065921484406828) (lf 16308953267) (lf 16308953267)) (node (lf 6510321693) (lf 1044920335231418382) (lf 6510321693) (lf 6510321693)) (node (lf 1040507) (lf 1153018271159943182) (lf 1040507) (lf 1040507))) (node (node (lf 963870385950048390) (lf 7527046286976412385308) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8523341871) (lf 1080969475363045422) (lf 8523341871) (lf 8523341871)) (node (lf 7852630117) (lf 972868789379727398) (lf 7852630117) (lf 7852630117)) (node (lf 3211529) (lf 1153049058022850582) (lf 3211529) (lf 3211529))) (node (node (lf 125905424130181) (lf 963862689837924382) (lf 125905424130181) (lf 125905424130181)) (node (lf 15638012041) (lf 963882482657837132) (lf 15638012041) (lf 15638012041)) (node (lf 68726792429613) (lf 1044953869060997208) (lf 68726792429613) (lf 68726792429613)) (node (lf 3244369) (lf 8560262124484747264048) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11208417415) (lf 105563720015902) (lf 11208417415) (lf 11208417415)) (node (lf 61026049810447) (lf 105564794585134) (lf 61026049810447) (lf 61026049810447)) (node (lf 12618104422856315822102) (lf 1130522262853320712) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 7986913395) (lf 1153040260990173192) (lf 7986913395) (lf 7986913395))) (node (node (lf 11745353871) (lf 117660629778467) (lf 11745353871) (lf 11745353871)) (node (lf 135801968418967) (lf 1080963977670688812) (lf 135801968418967) (lf 135801968418967)) (node (lf 8523620447) (lf 972862741596012564) (lf 8523620447) (lf 8523620447)) (node (lf 9445872513900345000124) (lf 1153051256509267982) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1286299) (lf 900818891990171676) (lf 1286299) (lf 1286299)) (node (lf 141300197728433) (lf 9298167915131978907694) (lf 141300197728433) (lf 141300197728433)) (node (lf 9003074085041038983332) (lf 972874286937866288) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3490077) (lf 7969876235535350530084) (lf 3490077) (lf 3490077))) (node (node (lf 127005338443943) (lf 810743601041883166) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535388872717) (lf 963880284305670216) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590573) (lf 1071984265065775208) (lf 139104127590573) (lf 139104127590573)) (node (lf 3375457) (lf 8707836088069808390212) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 140753326932048) (lf 1335429)) (node (lf 792726454291169416) (lf 900819991636017182) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1826959) (lf 8855355999663247949896) (lf 1826959) (lf 1826959)) (node (lf 132507192058031) (lf 7231763262812585050120) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 24740957888523) (lf 98967589584931) (lf 24740957888523) (lf 24740957888523)) (node (lf 1369155862660497452) (lf 117660630450262) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 729161) (lf 1130494775330652172) (lf 729161) (lf 729161)) (node (lf 2023543) (lf 1153018271025725452) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 1080987063388209219) (lf 12013723795) (lf 12013723795)) (node (lf 2056381) (lf 8855401020266358947884) (lf 2056381) (lf 2056381)) (node (lf 1585320401323098192) (lf 1062934734277804054) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141304359002305) (lf 1153040261795479572) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1302685) (lf 1135012669683630108) (lf 1302685) (lf 1302685)) (node (lf 1761481) (lf 1135017069340753992) (lf 1761481) (lf 1761481)) (node (lf 13282160193960349040712) (lf 1130531062973005892) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3457325) (lf 7969786164642314584102) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483200005) (lf 3506557) (lf 9076870070726705397868) (lf 2483200005)) (node (lf 1417261) (lf 8855337962174994251806) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 9371954907919625748556) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913489) (lf 8707538817509052563464) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13758603405) (lf 900815593925050414) (lf 13758603405) (lf 13758603405)) (node (lf 16174686381) (lf 1135024765116842070) (lf 16174686381) (lf 16174686381)) (node (lf 1827019) (lf 698140415144149006) (lf 1827019) (lf 1827019)) (node (lf 9372058511608756486326) (lf 6493992582353198022670) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 2080563207) (lf 9297870667660967264284) (lf 2080563207) (lf 2080563207)) (node (lf 12953559221) (lf 105565331505198) (lf 12953559221) (lf 12953559221)) (node (lf 1925351) (lf 1062939682415673380) (lf 1925351) (lf 1925351)) (node (lf 3195139) (lf 8560172038198548529174) (lf 3195139) (lf 3195139))) (node (node (lf 1368227) (lf 9371909845535072895004) (lf 1368227) (lf 1368227)) (node (lf 57730333810761) (lf 1144052855897833596) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906726091) (lf 138003205521488) (lf 15906726091) (lf 15906726091)) (node (lf 3178821) (lf 1153051258119880742) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1543577607) (lf 105564056289308) (lf 1543577607) (lf 1543577607)) (node (lf 130303739076749) (lf 9372026940224896368670) (lf 130303739076749) (lf 130303739076749)) (node (lf 16443285653) (lf 698139315229851656) (lf 16443285653) (lf 16443285653)) (node (lf 132507192074417) (lf 7969876220142187741192) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1171595) (lf 12886392995) (lf 1171595) (lf 1171595)) (node (lf 134702322573477) (lf 105565197271084) (lf 134702322573477) (lf 134702322573477)) (node (lf 1843421) (lf 1071941932995690510) (lf 1843421) (lf 1843421)) (node (lf 2056427) (lf 1153029266276384782) (lf 2056427) (lf 2056427))) (node (node (lf 188437) (lf 9371720694350722990108) (lf 188437) (lf 188437)) (node (lf 12953575583) (lf 8265042160611307880494) (lf 12953575583) (lf 12953575583)) (node (lf 7852564517) (lf 1062940781927301158) (lf 7852564517) (lf 7852564517)) (node (lf 3178765) (lf 1153055655092715542) (lf 3178765) (lf 3178765))) (node (node (lf 125906229436549) (lf 1144006674933071902) (lf 125906229436549) (lf 125906229436549)) (node (lf 128107668906121) (lf 1144026467752984652) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507057873101) (lf 1071975468972752984) (lf 132507057873101) (lf 132507057873101)) (node (lf 3342675) (lf 8707908134668730171440) (lf 3342675) (lf 3342675)))) (node (node (node (lf 4899020807) (lf 1080950779504255006) (lf 4899020807) (lf 4899020807)) (node (lf 91277957943850287122169870) (lf 1080959579355742254) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14564384919) (lf 1130533257969762312) (lf 14564384919) (lf 14564384919)) (node (lf 16443662547) (lf 1153051256106614792) (lf 16443662547) (lf 16443662547))) (node (node (lf 1171593) (lf 131954281570416) (lf 1171593) (lf 1171593)) (node (lf 855784546461073558) (lf 918839888643194924) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8523603999) (lf 1062934734143586324) (lf 8523603999) (lf 8523603999)) (node (lf 14093884496544902529118) (lf 7969669061156398088212) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1286173) (lf 1080962877085319196) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 9372080992216517935150) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 1062946279485440048) (lf 7047274535) (lf 7047274535)) (node (lf 3440927) (lf 1044925280483409956) (lf 3440927) (lf 3440927))) (node (node (lf 100617059360903) (lf 7527055295275178770462) (lf 100617059360903) (lf 100617059360903)) (node (lf 100344237589254090412032012) (lf 1144024269400817736) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298240007368016167084) (lf 140753058881640) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3490145) (lf 1153049061109858372) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204363) (lf 3457393) (lf 9076843038133824847960) (lf 1204363)) (node (lf 1044931881915957384) (lf 1080963976731164702) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 62127843418185) (lf 9298122893429356281928) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718443) (lf 6493920521460625080328) (lf 17114718443) (lf 17114718443))) (node (node (lf 42334217805837) (lf 105564659540012) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702701) (lf 139650863005822) (lf 11879702701) (lf 11879702701)) (node (lf 15101272265) (lf 1130511268005314572) (lf 15101272265) (lf 15101272265)) (node (lf 140204310421719) (lf 1153029266142167052) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1946329107) (lf 1144052852273938499) (lf 1946329107) (lf 1946329107)) (node (lf 2056383) (lf 9298167914032467279916) (lf 2056383) (lf 2056383)) (node (lf 17248821469) (lf 1130538756467507222) (lf 17248821469) (lf 17248821469)) (node (lf 141304224686305) (lf 1153052356423565332) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1843359) (lf 8265042150715703230492) (lf 1843359) (lf 1843359)) (node (lf 14430052487) (lf 1080976072835465292) (lf 14430052487) (lf 14430052487)) (node (lf 132506789388489) (lf 1130534361507938372) (lf 132506789388489) (lf 132506789388489)) (node (lf 3506479) (lf 8560172046994641551398) (lf 3506479) (lf 3506479)))) (node (node (node (lf 10000343173) (lf 3408255) (lf 1153056760912593012) (lf 10000343173)) (node (lf 59926403915789) (lf 8265060166213724373022) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564352149) (lf 8855446079352376918102) (lf 14564352149) (lf 14564352149)) (node (lf 62129722695729) (lf 738665111048454152) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 112711552835717) (lf 12886376515) (lf 112711552835717) (lf 112711552835717)) (node (lf 16174817457) (lf 1144037461929738336) (lf 16174817457) (lf 16174817457)) (node (lf 2056403) (lf 1130494775464869902) (lf 2056403) (lf 2056403)) (node (lf 974953) (lf 9002749776382260445198) (lf 974953) (lf 974953))) (node (node (lf 118209782145171) (lf 963862689703706652) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685058221) (lf 1008906383766847534) (lf 12685058221) (lf 12685058221)) (node (lf 1925283) (lf 1107975678689460260) (lf 1925283) (lf 1925283)) (node (lf 3326211) (lf 1062931982679932950) (lf 3326211) (lf 3326211))) (node (node (lf 1315075282931302404) (lf 9298239962830412316700) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 12101532535098593321028) (lf 123158188703840) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 9224444023324234301610) (lf 138004547862608) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342661) (lf 8560172052492199690288) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617434119) (lf 963856087935901724) (lf 2617434119) (lf 2617434119)) (node (lf 8707655931444491223180) (lf 100067102228524) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1098997070428668052) (lf 1130494775062216712) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 141303419347121) (lf 972852292208951304) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1302671) (lf 123157516910659) (lf 1302671) (lf 1302671)) (node (lf 846776247694688404) (lf 1008905284121002028) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1810637) (lf 140747891392526) (lf 1810637) (lf 1810637)) (node (lf 14020088513050675216444) (lf 1071934784022380558) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 729111) (lf 7379481341585722294300) (lf 729111) (lf 729111)) (node (lf 17114325175) (lf 8855355985369596788782) (lf 17114325175) (lf 17114325175)) (node (lf 15638241477) (lf 1130537658029604902) (lf 15638241477) (lf 15638241477)) (node (lf 3211535) (lf 8560036937906308562980) (lf 3211535) (lf 3211535))) (node (node (lf 8412526040113556504708) (lf 864785697058684958) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15772262603) (lf 1144031965311123542) (lf 15772262603) (lf 15772262603)) (node (lf 130307900154029) (lf 1130537661385048152) (lf 130307900154029) (lf 130307900154029)) (node (lf 3539287) (lf 9076861030542101807152) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13490004103) (lf 95668787241006) (lf 13490004103) (lf 13490004103)) (node (lf 131403384971431) (lf 12886376616) (lf 131403384971431) (lf 131403384971431)) (node (lf 16577650839) (lf 1130537656016338952) (lf 16577650839) (lf 16577650839)) (node (lf 9224480056519836713138) (lf 8559964867118130970636) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11879424137) (lf 139650862964862) (lf 11879424137) (lf 11879424137)) (node (lf 1107989974220062870) (lf 1135012670757371948) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827031) (lf 738675561106538518) (lf 1827031) (lf 1827031)) (node (lf 141304358953199) (lf 6493992585651732906004) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10478164998020038606860) (lf 900819991501799452) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 11953832472922519257092) (lf 123157517598816) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040927463) (lf 1098975076504469552) (lf 16040927463) (lf 16040927463)) (node (lf 3195173) (lf 8560262117887677497380) (lf 3195173) (lf 3195173))) (node (node (lf 8486322021408760414342) (lf 9297942726354516951070) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130305886871693) (lf 1135019269169315916) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007367613317292) (lf 1099008061853302892) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3260771) (lf 1044953867785797712) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1089541) (lf 3424633) (lf 9076897081329353392216) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 918839887703670814) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1513271052884082760) (lf 9298239987019668127816) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 140203773452463) (lf 8707529810309797806088) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11610988683) (lf 1008900880973791267) (lf 11610988683) (lf 11610988683)) (node (lf 132503030849705) (lf 1080973873006903368) (lf 132503030849705) (lf 132503030849705)) (node (lf 778315) (lf 1044920335097200652) (lf 778315) (lf 778315)) (node (lf 140204310323383) (lf 140746884251660) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12147925139) (lf 810734804814512156) (lf 12147925139) (lf 12147925139)) (node (lf 1400987) (lf 100067639148590) (lf 1400987) (lf 1400987)) (node (lf 876645) (lf 792723704772952100) (lf 876645) (lf 876645)) (node (lf 1157564759124345056) (lf 8560027923010472411158) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 15101075613) (lf 7896125283639350624284) (lf 15101075613) (lf 15101075613)) (node (lf 126458200129670) (lf 1080981570393604182) (lf 126458200129670) (lf 126458200129670)) (node (lf 1080992019110461640) (lf 1107993268728021060) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3277107) (lf 1071947978161913894) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11074117765) (lf 3539327) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 8265105202209998159902) (lf 97318390292645) (lf 97318390292645)) (node (lf 16443482329) (lf 9372026971011221946454) (lf 16443482329) (lf 16443482329)) (node (lf 13577312605488510992432) (lf 747672310303211528) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 25840603750411) (lf 123157382692899) (lf 25840603750411) (lf 25840603750411)) (node (lf 12282405043) (lf 864786797509853228) (lf 12282405043) (lf 12282405043)) (node (lf 9224371956932425629850) (lf 1130511268139532302) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 958553) (lf 1153012773601722382) (lf 958553) (lf 958553))) (node (node (lf 118209782145159) (lf 6420241642551826022428) (lf 118209782145159) (lf 118209782145159)) (node (lf 16980091053) (lf 900825490267897902) (lf 16980091053) (lf 16980091053)) (node (lf 7315726437) (lf 882796796832153638) (lf 7315726437) (lf 7315726437)) (node (lf 3482023) (lf 8781623039076013375510) (lf 3482023) (lf 3482023))) (node (node (lf 95119098552453) (lf 783718704742776862) (lf 95119098552453) (lf 95119098552453)) (node (lf 15638012101) (lf 918844287360794696) (lf 15638012101) (lf 15638012101)) (node (lf 68727060930637) (lf 135250333057104) (lf 68727060930637) (lf 68727060930637)) (node (lf 3457357) (lf 1062946276331094064) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122439) (lf 1144000075715338268) (lf 1122439) (lf 1122439)) (node (lf 1433647) (lf 1008900885806055468) (lf 1433647) (lf 1433647)) (node (lf 65426915254295) (lf 1130511267736879112) (lf 65426915254295) (lf 65426915254295)) (node (lf 1153054011731837104) (lf 140746615816200) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 11745222795) (lf 109964048269379) (lf 11745222795) (lf 11745222795)) (node (lf 9002857884217955877012) (lf 105565331488812) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832738461) (lf 1130500273425743892) (lf 14832738461) (lf 14832738461)) (node (lf 141304224653533) (lf 8781623034677966864398) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 729097) (lf 8855220867485170778140) (lf 729097) (lf 729097)) (node (lf 12953575601) (lf 8855401021365870575662) (lf 12953575601) (lf 12953575601)) (node (lf 15906676901) (lf 882802294390292528) (lf 15906676901) (lf 15906676901)) (node (lf 3424537) (lf 8781442902787499622436) (lf 3424537) (lf 3424537))) (node (node (lf 10847144907794593103878) (lf 8264916051025648255006) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15772246155) (lf 1135039059707527280) (lf 15772246155) (lf 15772246155)) (node (lf 139104396091597) (lf 140751984877656) (lf 139104396091597) (lf 139104396091597)) (node (lf 3473755) (lf 1044942872669454404) (lf 3473755) (lf 3473755)))) (node (node (node (lf 900812293645844612) (lf 109962438402120) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8781505959783715651750) (lf 12886393000) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510288983) (lf 140754333794312) (lf 6510288983) (lf 6510288983)) (node (lf 16980549875) (lf 6493992581253686394892) (lf 16980549875) (lf 16980549875))) (node (node (lf 1204243) (lf 1080973872671359048) (lf 1204243) (lf 1204243)) (node (lf 516147) (lf 8855337969871575646252) (lf 516147) (lf 516147)) (node (lf 1826975) (lf 882790749182656534) (lf 1826975) (lf 1826975)) (node (lf 141304358887615) (lf 882786896194338836) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10551816850382935736334) (lf 1080963976596946972) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 13758963909) (lf 117660630548566) (lf 13758963909) (lf 13758963909)) (node (lf 16577847527) (lf 140749300785200) (lf 16577847527) (lf 16577847527)) (node (lf 3162407) (lf 9076770951952484466724) (lf 3162407) (lf 3162407))) (node (node (lf 128104447402149) (lf 900818892124389406) (lf 128104447402149) (lf 128104447402149)) (node (lf 1062970472097464516) (lf 1135024766727454806) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 69826438291503) (lf 1108016360619688046) (lf 69826438291503) (lf 69826438291503)) (node (lf 3228009) (lf 140751984590928) (lf 3228009) (lf 3228009)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162479) (lf 1071986461069115472) (lf 77978150488493595035746308)) (node (lf 128104984289445) (lf 1135006072748081182) (lf 128104984289445) (lf 128104984289445)) (node (lf 1958091) (lf 1135039060378615920) (lf 1958091) (lf 1958091)) (node (lf 132507192090799) (lf 140754334695542) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11476787339) (lf 138549740724348) (lf 11476787339) (lf 11476787339)) (node (lf 1450033) (lf 139650191917182) (lf 1450033) (lf 1450033)) (node (lf 6510288969) (lf 738675560435449868) (lf 6510288969) (lf 6510288969)) (node (lf 16980549813) (lf 1153012773467504652) (lf 16980549813) (lf 16980549813))) (node (node (lf 10134659219) (lf 1135024762163740739) (lf 10134659219) (lf 10134659219)) (node (lf 1548467) (lf 9298077842039919706156) (lf 1548467) (lf 1548467)) (node (lf 1585320401457348696) (lf 1130522263792844822) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9408965512754617893054) (lf 140747421122580) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12819095703) (lf 963875883843239964) (lf 12819095703) (lf 12819095703)) (node (lf 13758931077) (lf 963880283500363848) (lf 13758931077) (lf 13758931077)) (node (lf 1892519) (lf 1130522266879852612) (lf 1892519) (lf 1892519)) (node (lf 3244331) (lf 9076861023945032040484) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409392645) (lf 3391869) (lf 1153052362060709992) (lf 1409392645)) (node (lf 15772016811) (lf 1144019869072605214) (lf 15772016811) (lf 15772016811)) (node (lf 1990867) (lf 9371909871923351961676) (lf 1990867) (lf 1990867)) (node (lf 62129856946281) (lf 675614716265152520) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11610988677) (lf 105564793585699) (lf 11610988677) (lf 11610988677)) (node (lf 11879686313) (lf 1135019267558703180) (lf 11879686313) (lf 11879686313)) (node (lf 2056413) (lf 1130534357749841932) (lf 2056413) (lf 2056413)) (node (lf 1144050111280234678) (lf 1153051256375050252) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 810733704834072708) (lf 7895918118056491204636) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4094009373) (lf 1080962878293278766) (lf 4094009373) (lf 4094009373)) (node (lf 1925349) (lf 1130522264732368932) (lf 1925349) (lf 1925349)) (node (lf 1157563658807279808) (lf 1153018271696814102) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 352291) (lf 8265105201110486532124) (lf 352291) (lf 352291)) (node (lf 57730333745221) (lf 1144037462735044704) (lf 57730333745221) (lf 57730333745221)) (node (lf 1080992018976014504) (lf 140754334285892) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3522875) (lf 1153040263003439142) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7231862348606289805445) (lf 98966986522652) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130304007577765) (lf 9298167906335885885470) (lf 130304007577765) (lf 130304007577765)) (node (lf 16443482309) (lf 698134917183275016) (lf 16443482309) (lf 16443482309)) (node (lf 141303419363565) (lf 7969786148149640167432) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1215997190170861574) (lf 139650057658494) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 16308920467) (lf 9297942734051098345516) (lf 16308920467) (lf 16308920467)) (node (lf 8389369933) (lf 1130531059349127182) (lf 8389369933) (lf 8389369933)) (node (lf 2072827) (lf 882783597659455502) (lf 2072827) (lf 2072827))) (node (node (lf 963870386419851398) (lf 7895981168451274506268) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8523341855) (lf 1135012670891589678) (lf 8523341855) (lf 8523341855)) (node (lf 7315693637) (lf 1130522264866586662) (lf 7315693637) (lf 7315693637)) (node (lf 3227913) (lf 9076861016248450646038) (lf 3227913) (lf 3227913))) (node (node (lf 99517413499013) (lf 1008898686111711262) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107668906181) (lf 1008918478931624012) (lf 128107668906181) (lf 128107668906181)) (node (lf 68726792233005) (lf 1130531064315183192) (lf 68726792233005) (lf 68726792233005)) (node (lf 3293521) (lf 8707836077074692112432) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1237127) (lf 918821190502998046) (lf 1237127) (lf 1237127)) (node (lf 61026049777679) (lf 900815594260594734) (lf 61026049777679) (lf 61026049777679)) (node (lf 14564384979) (lf 1044920334828765192) (lf 14564384979) (lf 14564384979)) (node (lf 7852679251) (lf 8707908112678497615880) (lf 7852679251) (lf 7852679251))) (node (node (lf 9597722761) (lf 117660629778499) (lf 9597722761) (lf 9597722761)) (node (lf 105015642742935) (lf 1135007173199233068) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510338079) (lf 1130522263658627092) (lf 6510338079) (lf 6510338079)) (node (lf 9445872513899808129212) (lf 1153052356020912142) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1302683) (lf 918833290499686428) (lf 1302683) (lf 1302683)) (node (lf 17248559293) (lf 9371954891426951331886) (lf 17248559293) (lf 17248559293)) (node (lf 1892455) (lf 1130522265537675312) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 8560172045895129923620) (lf 3522845) (lf 3522845))) (node (node (lf 100616656707719) (lf 819750800296624158) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928820162573) (lf 1008916280579457096) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307497500845) (lf 1130534363923857512) (lf 130307497500845) (lf 130307497500845)) (node (lf 3408225) (lf 8781623064364780814404) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138823) (lf 3342703) (lf 140753461166160) (lf 1138823)) (node (lf 1044931881915957412) (lf 918834390145531934) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1958031) (lf 9298077857433082495048) (lf 1958031) (lf 1958031)) (node (lf 17114734831) (lf 7969633025762309292040) (lf 17114734831) (lf 17114734831))) (node (node (lf 42333143932939) (lf 98967590559788) (lf 42333143932939) (lf 42333143932939)) (node (lf 167133284016174) (lf 123158188589152) (lf 167133284016174) (lf 167133284016174)) (node (lf 15101272279) (lf 792718755963994124) (lf 15101272279) (lf 15101272279)) (node (lf 8523800691) (lf 882782498147827724) (lf 8523800691) (lf 8523800691))) (node (node (lf 14161207443) (lf 1135030259721961539) (lf 14161207443) (lf 14161207443)) (node (lf 1564851) (lf 9298122878036193493036) (lf 1564851) (lf 1564851)) (node (lf 15101321433) (lf 1130533258909286422) (lf 15101321433) (lf 15101321433)) (node (lf 141304358904033) (lf 8707908119275567382548) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 12953313437) (lf 1144019868938387484) (lf 12953313437) (lf 12953313437)) (node (lf 1892553) (lf 1144024268595511368) (lf 1892553) (lf 1892553)) (node (lf 132506789404873) (lf 1062957274601717828) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359023) (lf 1153018272770555942) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630683653) (lf 3539325) (lf 1153052362329145452) (lf 4630683653)) (node (lf 26941055082509) (lf 9298059819944828796958) (lf 26941055082509) (lf 26941055082509)) (node (lf 16309182611) (lf 9298239989218691383372) (lf 16309182611) (lf 16309182611)) (node (lf 62129856913457) (lf 8781325793804024987656) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13758734477) (lf 918829992434565166) (lf 13758734477) (lf 13758734477)) (node (lf 12953460905) (lf 1144031964371599446) (lf 12953460905) (lf 12953460905)) (node (lf 2056415) (lf 1130485979371716622) (lf 2056415) (lf 2056415)) (node (lf 7986913385) (lf 7231862345302922264590) (lf 7986913385) (lf 7986913385))) (node (node (lf 5838725143) (lf 9371657643955939688476) (lf 5838725143) (lf 5838725143)) (node (lf 12953559213) (lf 900819992709759022) (lf 12953559213) (lf 12953559213)) (node (lf 1990887) (lf 1130533259848810532) (lf 1990887) (lf 1990887)) (node (lf 3219847) (lf 1153029266813255702) (lf 3219847) (lf 3219847))) (node (node (lf 1400995) (lf 8855446047466539712540) (lf 1400995) (lf 1400995)) (node (lf 48933703852041) (lf 109964049170504) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726059) (lf 127553751547984) (lf 15906726059) (lf 15906726059)) (node (lf 3195205) (lf 1153052357631524902) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617319431) (lf 105563585798172) (lf 2617319431) (lf 2617319431)) (node (lf 130304812884109) (lf 9372080983420424912926) (lf 130304812884109) (lf 130304812884109)) (node (lf 1098999269854691524) (lf 738675560167014408) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 141303419363505) (lf 8560172030501967134728) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 11745222791) (lf 12886392899) (lf 11745222791) (lf 11745222791)) (node (lf 134702322573461) (lf 900818893063913516) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101305037) (lf 1130534357884059662) (lf 15101305037) (lf 15101305037)) (node (lf 2072701) (lf 972855590743834638) (lf 2072701) (lf 2072701))) (node (node (lf 5972877333) (lf 810743600907665436) (lf 5972877333) (lf 5972877333)) (node (lf 17114341567) (lf 9298059828740921819182) (lf 17114341567) (lf 17114341567)) (node (lf 6778560549) (lf 1130533259983028262) (lf 6778560549) (lf 6778560549)) (node (lf 3195149) (lf 1153056754604359702) (lf 3195149) (lf 3195149))) (node (node (lf 8412526040113757855906) (lf 6420241643651337650206) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1044953874296242312) (lf 1008923976489762902) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132507057873069) (lf 1071975466825269336) (lf 132507057873069) (lf 132507057873069)) (node (lf 3359063) (lf 8781695110963702595632) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4899020805) (lf 1134993975838007326) (lf 4899020805) (lf 4899020805)) (node (lf 97318524477583) (lf 1135002774884286510) (lf 97318524477583) (lf 97318524477583)) (node (lf 135804250415255) (lf 1071941932593037320) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577880275) (lf 1153052355618258952) (lf 16577880275) (lf 16577880275))) (node (node (lf 11879440521) (lf 131954281152579) (lf 11879440521) (lf 11879440521)) (node (lf 1107989974220161190) (lf 963875884916981804) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101321431) (lf 1071941933398343700) (lf 15101321431) (lf 15101321431)) (node (lf 14093884496544902529086) (lf 8707538824106122330132) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10478020865789331144716) (lf 1135006072613863452) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 614467) (lf 12886393012) (lf 614467) (lf 614467)) (node (lf 7986864231) (lf 1130533260654116912) (lf 7986864231) (lf 7986864231)) (node (lf 3490079) (lf 1098968476817162276) (lf 3490079) (lf 3490079))) (node (node (lf 127005875364007) (lf 7895990176750040891422) (lf 127005875364007) (lf 127005875364007)) (node (lf 100344827939109294114947084) (lf 963882483328925772) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8855504637150434525356) (lf 140754334580840) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3514795) (lf 9003074065242245660740) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335435) (lf 3482023) (lf 1153049062452035672) (lf 1335435)) (node (lf 1044931881915941000) (lf 1135007172259708958) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 62128917192781) (lf 9371909869724328706120) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773485231) (lf 666607517010395144) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9887797112474035109892) (lf 900814494413422636) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 132503030849709) (lf 918844286421270600) (lf 132503030849709) (lf 132503030849709)) (node (lf 123159866687688) (lf 85221547048972) (lf 123159866687688) (lf 123159866687688)) (node (lf 140204310421687) (lf 972854491232206860) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1946329093) (lf 756691609286066204) (lf 1946329093) (lf 1946329093)) (node (lf 1466539) (lf 9371954890327439704108) (lf 1466539) (lf 1466539)) (node (lf 17248821465) (lf 140747891458070) (lf 17248821465) (lf 17248821465)) (node (lf 141304224686273) (lf 6125057705276382412822) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 15101075615) (lf 8855337961075482624028) (lf 15101075615) (lf 15101075615)) (node (lf 1892567) (lf 1135019268364009548) (lf 1892567) (lf 1892567)) (node (lf 132506789388457) (lf 1098986069473263684) (lf 132506789388457) (lf 132506789388457)) (node (lf 3178801) (lf 972868784883367974) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074084997) (lf 3441023) (lf 11074084997) (lf 11074084997)) (node (lf 90673421238059478307651620) (lf 8855355976573503766558) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16443400389) (lf 9298167937122211463254) (lf 16443400389) (lf 16443400389)) (node (lf 62129722499121) (lf 7969732104954111623176) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 112711552966797) (lf 109963243708488) (lf 112711552966797) (lf 112711552966797)) (node (lf 8855301943827497320616) (lf 1144052855092527228) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1728667) (lf 792718756098211854) (lf 1728667) (lf 1728667)) (node (lf 974937) (lf 9076536752677232869390) (lf 974937) (lf 974937))) (node (node (lf 100615985488007) (lf 1008898685977493532) (lf 100615985488007) (lf 100615985488007)) (node (lf 12685058205) (lf 1080963977804906542) (lf 12685058205) (lf 12685058205)) (node (lf 1990819) (lf 140748495478820) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 1098960780235767830) (lf 3350935) (lf 3350935))) (node (node (lf 10773348923200854310916) (lf 9372026939125384740892) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12101532535098593320968) (lf 131954281726064) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1941613) (lf 130852286480464) (lf 1941613) (lf 1941613)) (node (lf 3424585) (lf 1153029268558086192) (lf 3424585) (lf 3424585)))) (node (node (node (lf 9597689991) (lf 963856087936163868) (lf 9597689991) (lf 9597689991)) (node (lf 8707709976289488486540) (lf 105564660367404) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1098999269451923604) (lf 792718755695558664) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 141303419314353) (lf 1044909887320621064) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1433743) (lf 138550680248444) (lf 1433743) (lf 1433743)) (node (lf 1098981675319574692) (lf 1080962878159061036) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2072797) (lf 738675560972320788) (lf 2072797) (lf 2072797)) (node (lf 14020088513050138345532) (lf 140747018469390) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 172041) (lf 7527055294175667142684) (lf 172041) (lf 172041)) (node (lf 12819226783) (lf 9298077843139431333934) (lf 12819226783) (lf 12819226783)) (node (lf 15638241445) (lf 1130538757541249062) (lf 15638241445) (lf 15638241445)) (node (lf 3244303) (lf 7231916400593078714404) (lf 3244303) (lf 3244303))) (node (node (lf 1368103) (lf 7379472335485979164702) (lf 1368103) (lf 1368103)) (node (lf 13758980235) (lf 1080987068085960800) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091621) (lf 1108004263844298840) (lf 139104396091621) (lf 139104396091621)) (node (lf 3359067) (lf 1153051258790969392) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11342520453) (lf 12080971939) (lf 11342520453) (lf 11342520453)) (node (lf 131403384971407) (lf 109963243749448) (lf 131403384971407) (lf 131403384971407)) (node (lf 9076798002144061571222) (lf 1107970729612066824) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007157) (lf 9076473701182937939980) (lf 2007157) (lf 2007157))) (node (node (lf 1450125) (lf 139650862661699) (lf 1450125) (lf 1450125)) (node (lf 9076653868811560468630) (lf 1144019870012129324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17114587351) (lf 747682760361295894) (lf 17114587351) (lf 17114587351)) (node (lf 141304358953183) (lf 738671708118220820) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 10537312397) (lf 918834390011314204) (lf 10537312397) (lf 10537312397)) (node (lf 97926681079912863791333380) (lf 139650192015486) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577798375) (lf 1130537658700693552) (lf 16577798375) (lf 16577798375)) (node (lf 3227941) (lf 8707836070477622345764) (lf 3227941) (lf 3227941))) (node (node (lf 8486322024707295297670) (lf 9371729702649489375262) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130306960629957) (lf 1144026468424073292) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 1130537662727225452) (lf 1957999) (lf 1957999)) (node (lf 3309923) (lf 1062968266563715152) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 872488965) (lf 3449251) (lf 8781713156148537688168) (lf 872488965)) (node (lf 11745468587) (lf 963875883977457694) (lf 11745468587) (lf 11745468587)) (node (lf 1513271053890756684) (lf 9372026963314640552008) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 16040911023) (lf 8781316786604770230280) (lf 16040911023) (lf 16040911023))) (node (node (lf 13758472331) (lf 1080958479508570156) (lf 13758472331) (lf 13758472331)) (node (lf 12953460911) (lf 1135017068535447624) (lf 12953460911) (lf 12953460911)) (node (lf 104576584825608356753915930) (lf 1130531059214909452) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310192311) (lf 8560262104693537964044) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 99516339626117) (lf 819742004069253148) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056363) (lf 105565197287470) (lf 2056363) (lf 2056363)) (node (lf 827427) (lf 1130500274499485732) (lf 827427) (lf 827427)) (node (lf 1157564759124345024) (lf 8781388851895389683734) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 1843393) (lf 8265060165114212745244) (lf 1843393) (lf 1843393)) (node (lf 1646665) (lf 1135024765922148438) (lf 1646665) (lf 1646665)) (node (lf 1080992019110461608) (lf 1130538759554515012) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3326259) (lf 140748629082150) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13221601413) (lf 711654507528044572) (lf 13221601413) (lf 13221601413)) (node (lf 130303739125925) (lf 8855401012569777553438) (lf 130303739125925) (lf 130303739125925)) (node (lf 14832836757) (lf 9372081014206750490710) (lf 14832836757) (lf 14832836757)) (node (lf 13577312605488510795824) (lf 7969741112153366380552) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 25840603750407) (lf 123157383241824) (lf 25840603750407) (lf 25840603750407)) (node (lf 12148170899) (lf 7379481350381815316524) (lf 12148170899) (lf 12148170899)) (node (lf 1810525) (lf 85221681266702) (lf 1810525) (lf 1810525)) (node (lf 860249) (lf 7231916388498450808846) (lf 860249) (lf 860249))) (node (node (lf 819742003734659206) (lf 810742501396021276) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16980091037) (lf 918839888777412654) (lf 16980091037) (lf 16980091037)) (node (lf 7852597349) (lf 1130511269750145062) (lf 7852597349) (lf 7852597349)) (node (lf 3514795) (lf 9076770944255903072278) (lf 3514795) (lf 3514795))) (node (node (lf 125905692598437) (lf 100066833711134) (lf 125905692598437) (lf 125905692598437)) (node (lf 13490495625) (lf 1008916279908368456) (lf 13490495625) (lf 13490495625)) (node (lf 68727060930605) (lf 138005219033168) (lf 68727060930605) (lf 68727060930605)) (node (lf 3490125) (lf 1071953475720052784) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10134610055) (lf 92369916772382) (lf 10134610055) (lf 10134610055)) (node (lf 26941189316623) (lf 1080958479844114476) (lf 26941189316623) (lf 26941189316623)) (node (lf 12618104422856315822162) (lf 85221278613512) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1153054011731804336) (lf 8560262102494514708488) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 96217938911367) (lf 112163071557667) (lf 96217938911367) (lf 96217938911367)) (node (lf 1098981675319459988) (lf 918834391085056044) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16980353181) (lf 882790749048438804) (lf 16980353181) (lf 16980353181)) (node (lf 141304224653501) (lf 1153040261392826382) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1261056275651919880) (lf 9297942725255005323292) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 141300197744817) (lf 9298122879135705120814) (lf 141300197744817) (lf 141300197744817)) (node (lf 16443547845) (lf 1130511270421233712) (lf 16443547845) (lf 16443547845)) (node (lf 3375389) (lf 9002803831672416895012) (lf 3375389) (lf 3375389))) (node (node (lf 1324114368157466630) (lf 8855211861385427648542) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1679437) (lf 1144046258962284656) (lf 1679437) (lf 1679437)) (node (lf 139104396091565) (lf 140754334449752) (lf 139104396091565) (lf 139104396091565)) (node (lf 3490139) (lf 1062957271447371844) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1138699) (lf 112161461657676) (lf 1138699) (lf 1138699)) (node (lf 8781442908838841073806) (lf 109963377967176) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6510288983) (lf 698136016963354636) (lf 6510288983) (lf 6510288983)) (node (lf 139104664576181) (lf 7231862344203410636812) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1543675923) (lf 1008918473160097859) (lf 1543675923) (lf 1543675923)) (node (lf 1007679) (lf 9371846803936382615596) (lf 1007679) (lf 1007679)) (node (lf 17114587295) (lf 1130511268676403222) (lf 17114587295) (lf 17114587295)) (node (lf 9445881521099734106334) (lf 8560172037099036901396) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10551960965571011592206) (lf 1135007172125491228) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 112713432342661) (lf 123158188687456) (lf 112713432342661) (lf 112713432342661)) (node (lf 1958119) (lf 107762542051396) (lf 1958119) (lf 1958119)) (node (lf 3211559) (lf 1153040262869221412) (lf 3211559) (lf 3211559))) (node (node (lf 97318121824393) (lf 918833290633904158) (lf 97318121824393) (lf 97318121824393)) (node (lf 990904631520952460) (lf 1144031965982212182) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13503521126143666995246) (lf 1130538762373087342) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3309929) (lf 1062977062656868432) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 1106053) (lf 3211631) (lf 1099008059235991632) (lf 1106053)) (node (lf 128104447385737) (lf 1144013272002838558) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663119) (lf 1144046259633373296) (lf 1663119) (lf 1663119)) (node (lf 140203907735783) (lf 7969624018563054534664) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7453250302387237781643) (lf 139649252352126) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695688749) (lf 109964049055816) (lf 62125695688749) (lf 62125695688749)) (node (lf 6510288969) (lf 1130493675819008012) (lf 6510288969) (lf 6510288969)) (node (lf 16443547829) (lf 792710505600253964) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013707411) (lf 1144031961552699427) (lf 12013707411) (lf 12013707411)) (node (lf 1548459) (lf 9371864818334892130348) (lf 1548459) (lf 1548459)) (node (lf 1585320401457348688) (lf 1044920335768289302) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304359002353) (lf 8560262109091584475156) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 14966579351) (lf 1008911880117026844) (lf 14966579351) (lf 14966579351)) (node (lf 15369543813) (lf 1008916279774150728) (lf 15369543813) (lf 15369543813)) (node (lf 1908841) (lf 1044942876092203076) (lf 1908841) (lf 1908841)) (node (lf 3375405) (lf 1153051257985663012) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2483134469) (lf 3416479) (lf 1153055660595642472) (lf 2483134469)) (node (lf 15771984011) (lf 7527172388865490616350) (lf 15771984011) (lf 15771984011)) (node (lf 1728659) (lf 8855446073854818779212) (lf 1728659) (lf 1728659)) (node (lf 62129856946257) (lf 7969669054559328321544) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13758472325) (lf 105564794544174) (lf 13758472325) (lf 13758472325)) (node (lf 132503030833321) (lf 1144026466813460556) (lf 132503030833321) (lf 132503030833321)) (node (lf 1810587) (lf 1107970729880502284) (lf 1810587) (lf 1810587)) (node (lf 1112522164304265398) (lf 6051207674188580175886) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1237015) (lf 8264852999531353325596) (lf 1237015) (lf 1237015)) (node (lf 8389107757) (lf 1135006073821823022) (lf 8389107757) (lf 8389107757)) (node (lf 1990885) (lf 1044925283906158628) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 882787995705966614) (lf 3162371) (lf 3162371))) (node (node (lf 417827) (lf 8855401011470265925660) (lf 417827) (lf 417827)) (node (lf 48933166948361) (lf 1135039059573309552) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449976939) (lf 118757658394704) (lf 7449976939) (lf 7449976939)) (node (lf 3350935) (lf 8707908129171172032550) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 100066498150428) (lf 1105927) (lf 1105927)) (node (lf 130304812916909) (lf 9371954882630858309662) (lf 130304812916909) (lf 130304812916909)) (node (lf 14832672917) (lf 1130480481410842632) (lf 14832672917) (lf 14832672917)) (node (lf 132507192107185) (lf 1153018270757289992) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10671480971) (lf 139650057355331) (lf 10671480971) (lf 10671480971)) (node (lf 8929043885775664726162) (lf 9371729710346070769708) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6241755165) (lf 1062934733740933134) (lf 6241755165) (lf 6241755165)) (node (lf 2089211) (lf 7969876223440722624526) (lf 2089211) (lf 2089211))) (node (node (lf 7896026205551422750854) (lf 8264916049926136627228) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575607) (lf 1144019870146347054) (lf 12953575607) (lf 12953575607)) (node (lf 7315693605) (lf 1044926383417786406) (lf 7315693605) (lf 7315693605)) (node (lf 3293449) (lf 1153051257046138902) (lf 3293449) (lf 3293449))) (node (node (lf 125906229502117) (lf 1080956280149770270) (lf 125906229502117) (lf 125906229502117)) (node (lf 119310502109321) (lf 1080976072969683020) (lf 119310502109321) (lf 119310502109321)) (node (lf 110016382146554406048989228) (lf 1062968269717995608) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3162451) (lf 8781623053369664536624) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1368199) (lf 963857187447791646) (lf 1368199) (lf 1368199)) (node (lf 91276186993368266130636814) (lf 918829992770109486) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14967054551) (lf 1130531058946473992) (lf 14967054551) (lf 14967054551)) (node (lf 7986896979) (lf 1153049057083326472) (lf 7986896979) (lf 7986896979))) (node (node (lf 1171597) (lf 123158188548192) (lf 1171597) (lf 1171597)) (node (lf 135802505322663) (lf 1144014372453990444) (lf 135802505322663) (lf 135802505322663)) (node (lf 8523604055) (lf 1044920335634071572) (lf 8523604055) (lf 8523604055)) (node (lf 9335178535360133824700) (lf 6493929535256949604372) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1269907) (lf 963869286773473308) (lf 1269907) (lf 1269907)) (node (lf 17248559281) (lf 9298239972726016966702) (lf 17248559281) (lf 17248559281)) (node (lf 7449944167) (lf 1044931880975925296) (lf 7449944167) (lf 7449944167)) (node (lf 3359007) (lf 1153029267752779812) (lf 3359007) (lf 3359007))) (node (node (lf 127005875314855) (lf 864786796570329118) (lf 127005875314855) (lf 127005875314855)) (node (lf 59928551661581) (lf 1080973874617516104) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127393965) (lf 1130537662458789992) (lf 139104127393965) (lf 139104127393965)) (node (lf 3440993) (lf 1153040265016705092) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 8707908156658962727000) (lf 1204359)) (node (lf 8560081976655523119240) (lf 963870386419318814) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 130856783528078) (lf 9371864833728054919240) (lf 130856783528078) (lf 130856783528078)) (node (lf 140203907735727) (lf 1152999579059339272) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 24740957888517) (lf 98967589773356) (lf 24740957888517) (lf 24740957888517)) (node (lf 167133284016172) (lf 131954281611376) (lf 167133284016172) (lf 167133284016172)) (node (lf 14564384969) (lf 1130500272888872972) (lf 14564384969) (lf 14564384969)) (node (lf 8523800679) (lf 7969876222341210996748) (lf 8523800679) (lf 8523800679))) (node (node (lf 7748434236364146507923) (lf 1144037459110920259) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564843) (lf 9371909854331165917228) (lf 1564843) (lf 1564843)) (node (lf 17248821471) (lf 1071941933532561430) (lf 17248821471) (lf 17248821471)) (node (lf 141304358904001) (lf 1153049057888632852) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 15100797085) (lf 7527172387765978988572) (lf 15100797085) (lf 15100797085)) (node (lf 1646727) (lf 963882482523619404) (lf 1646727) (lf 1646727)) (node (lf 132506789404841) (lf 1130533261996294212) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408175) (lf 882796791798988838) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4630814725) (lf 3359103) (lf 9076897092324469669996) (lf 4630814725)) (node (lf 59926672416805) (lf 9371846796239801221150) (lf 59926672416805) (lf 59926672416805)) (node (lf 14564352197) (lf 9372026965513663807564) (lf 14564352197) (lf 14564352197)) (node (lf 62129856716849) (lf 1153003977105915912) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 95118293049477) (lf 12215287971) (lf 95118293049477) (lf 95118293049477)) (node (lf 132504104607913) (lf 1080987067146436704) (lf 132504104607913) (lf 132504104607913)) (node (lf 1826971) (lf 738675560569667598) (lf 1826971) (lf 1826971)) (node (lf 974965) (lf 8560027918612425900046) (lf 974965) (lf 974965))) (node (node (lf 100615985488019) (lf 783718704608559132) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953559197) (lf 918834391219273774) (lf 12953559197) (lf 12953559197)) (node (lf 1892515) (lf 1071946881670430756) (lf 1892515) (lf 1892515)) (node (lf 3227907) (lf 972859988790345750) (lf 3227907) (lf 3227907))) (node (node (lf 1466531) (lf 9298167905236374257692) (lf 1466531) (lf 1466531)) (node (lf 57729796874249) (lf 112163072426060) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943819) (lf 138004279394384) (lf 16040943819) (lf 16040943819)) (node (lf 3227973) (lf 882802289357127728) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1543626759) (lf 900805692213452828) (lf 1543626759) (lf 1543626759)) (node (lf 6936768500368374268044) (lf 783720904437121068) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 990910679371776148) (lf 1130493675550572552) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 141303419347177) (lf 8707745983091911983112) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1171591) (lf 112162400469027) (lf 1171591) (lf 1171591)) (node (lf 103915996881045) (lf 918833291573428268) (lf 103915996881045) (lf 103915996881045)) (node (lf 16980386013) (lf 1107970730014720014) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050675347548) (lf 1044913185855504398) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 188425) (lf 819750800162406428) (lf 188425) (lf 188425)) (node (lf 12819292335) (lf 7896125293534955274286) (lf 12819292335) (lf 12819292335)) (node (lf 15906709733) (lf 1071947981182058534) (lf 15906709733) (lf 15906709733)) (node (lf 3244301) (lf 6494001601647080685604) (lf 3244301) (lf 3244301))) (node (node (lf 8412490009117514285188) (lf 810742501530239006) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663051) (lf 1080981570527821910) (lf 1663051) (lf 1663051)) (node (lf 139104127639757) (lf 1130534362850115672) (lf 139104127639757) (lf 139104127639757)) (node (lf 3408215) (lf 1153049059767681072) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1188989884648439812) (lf 1144001175226966046) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 131403519221927) (lf 1144009974139043886) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430134423) (lf 1130534357481406472) (lf 14430134423) (lf 14430134423)) (node (lf 16577880243) (lf 6051171644292049518604) (lf 16577880243) (lf 16577880243))) (node (node (lf 1450127) (lf 138551351337084) (lf 1450127) (lf 1450127)) (node (lf 1107989974220161174) (lf 1008911881190768684) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1843423) (lf 1130537656821645332) (lf 1843423) (lf 1843423)) (node (lf 14093884496544902398014) (lf 8781325800401094754324) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10478164980977407000588) (lf 1144013271868620828) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 680003) (lf 112162401321036) (lf 680003) (lf 680003)) (node (lf 7449927719) (lf 1071953478740197424) (lf 7449927719) (lf 7449927719)) (node (lf 3522847) (lf 1107975676206120996) (lf 3522847) (lf 3522847))) (node (node (lf 6715398561535624495238) (lf 8264925058224903012382) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 130305886871749) (lf 1008918479602712652) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368015970476) (lf 1071986464089030764) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3162467) (lf 9076861041537218084932) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1335443) (lf 3252619) (lf 9076861052532334362712) (lf 1335443)) (node (lf 1400875) (lf 1144014371514466334) (lf 1400875) (lf 1400875)) (node (lf 62128917192777) (lf 9298167929425630068808) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040943791) (lf 7969660047360073564168) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887797121270128132100) (lf 918828892922937388) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 106114751783081) (lf 963880282695057480) (lf 106114751783081) (lf 106114751783081)) (node (lf 778333) (lf 137998105182220) (lf 778333) (lf 778333)) (node (lf 135805995245751) (lf 1044912086343876620) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 99516339626131) (lf 6346391615862070296604) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466523) (lf 9372026947921477763116) (lf 1466523) (lf 1466523)) (node (lf 1153045214564942040) (lf 140754333909014) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304224555201) (lf 6493992586751244533782) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1581213) (lf 9298059818845317169180) (lf 1581213) (lf 1581213)) (node (lf 1761415) (lf 1144026467618766924) (lf 1761415) (lf 1761415)) (node (lf 128108474212521) (lf 1130537660042870852) (lf 128108474212521) (lf 128108474212521)) (node (lf 3211569) (lf 1044926379995037734) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221568645) (lf 3473791) (lf 13221568645) (lf 13221568645)) (node (lf 90673421238059478307651596) (lf 9298077834343338311710) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14161584277) (lf 9371954913417183887446) (lf 14161584277) (lf 14161584277)) (node (lf 62129454063665) (lf 1153011673687425032) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7527046286980775231620) (lf 112162266251299) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1466419) (lf 810743601981407276) (lf 1466419) (lf 1466419)) (node (lf 2056395) (lf 1130500273023090702) (lf 2056395) (lf 2056395)) (node (lf 7852597337) (lf 747675608838094862) (lf 7852597337) (lf 7852597337))) (node (node (lf 118208171532423) (lf 1134999475544096796) (lf 118208171532423) (lf 118208171532423)) (node (lf 16980091061) (lf 1135007173333450798) (lf 16980091061) (lf 16980091061)) (node (lf 1089999768121016482) (lf 792724804284579878) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3416479) (lf 140747555340310) (lf 3416479) (lf 3416479))) (node (node (lf 1315106069256880132) (lf 9372080982320913285148) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 99135754527527676485861384) (lf 138551351492732) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 68726792478797) (lf 134150821412944) (lf 68726792478797) (lf 68726792478797)) (node (lf 3457353) (lf 972874282441506864) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10134560903) (lf 1008892084880957468) (lf 10134560903) (lf 10134560903)) (node (lf 8707709974640019669132) (lf 900814494748966956) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1098999269854576788) (lf 1130500272620437512) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 1153054011731837160) (lf 1062924286098538504) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 96217938911371) (lf 139650191573059) (lf 96217938911371) (lf 96217938911371)) (node (lf 1098981675319574676) (lf 1135006073687605292) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1810589) (lf 747682760227078164) (lf 1810589) (lf 1810589)) (node (lf 141304224719085) (lf 8560262105793049591822) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5972860937) (lf 7895990175650529263644) (lf 5972860937) (lf 5972860937)) (node (lf 17114325167) (lf 9371864819434403758126) (lf 17114325167) (lf 17114325167)) (node (lf 16443613413) (lf 140748629696550) (lf 16443613413) (lf 16443613413)) (node (lf 3293455) (lf 7969786163542802956324) (lf 3293455) (lf 3293455))) (node (node (lf 1324083581831888902) (lf 7527046288075924013086) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 1925323) (lf 1135030263614505056) (lf 1925323) (lf 1925323)) (node (lf 132507057823949) (lf 1130538760896692312) (lf 132507057823949) (lf 132507057823949)) (node (lf 3391835) (lf 1153052358302613552) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13490004101) (lf 12886278307) (lf 13490004101) (lf 13490004101)) (node (lf 131403384938639) (lf 123157383282784) (lf 131403384938639) (lf 131403384938639)) (node (lf 1777753) (lf 1130538755527983112) (lf 1777753) (lf 1777753)) (node (lf 8389566579) (lf 1153003977374351372) (lf 8389566579) (lf 8389566579))) (node (node (lf 1450121) (lf 1008916274136809507) (lf 1450121) (lf 1450121)) (node (lf 516157) (lf 7896107278036934131756) (lf 516157) (lf 516157)) (node (lf 14967038111) (lf 1130494776001740822) (lf 14967038111) (lf 14967038111)) (node (lf 141304358953151) (lf 7969786154746709934100) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 8117414155484147122316) (lf 963870386285101084) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11953940559313576148996) (lf 109964049154120) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1908967) (lf 1107982275759226928) (lf 1908967) (lf 1908967)) (node (lf 3309861) (lf 8781623046772594769956) (lf 3309861) (lf 3309861))) (node (node (lf 97318121824421) (lf 100067639017502) (lf 97318121824421) (lf 97318121824421)) (node (lf 121509793800333) (lf 1008923977160851542) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826572574767) (lf 1108015261108060268) (lf 69826572574767) (lf 69826572574767)) (node (lf 3178857) (lf 1071975465952673872) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1409359877) (lf 3187075) (lf 9003074085033454960744) (lf 1409359877)) (node (lf 11611234443) (lf 1008911880251244574) (lf 11611234443) (lf 11611234443)) (node (lf 1728595) (lf 9372081006510169096264) (lf 1728595) (lf 1728595)) (node (lf 17114718383) (lf 1153002877594271752) (lf 17114718383) (lf 17114718383))) (node (node (lf 95118293049483) (lf 1135001675037114412) (lf 95118293049483) (lf 95118293049483)) (node (lf 132504104607919) (lf 1144024267790205000) (lf 132504104607919) (lf 132504104607919)) (node (lf 1827037) (lf 1062934733606715404) (lf 1827037) (lf 1827037)) (node (lf 135805189939383) (lf 8707836057283482812428) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10537312389) (lf 864778000342958108) (lf 10537312389) (lf 10537312389)) (node (lf 2056347) (lf 918833291707645998) (lf 2056347) (lf 2056347)) (node (lf 843843) (lf 882795697320525860) (lf 843843) (lf 843843)) (node (lf 1157564759124213952) (lf 9076536757075279380502) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 123158188507292) (lf 8855355975473992138780) (lf 123158188507292) (lf 123158188507292)) (node (lf 48933703852101) (lf 1144031965176905814) (lf 48933703852101) (lf 48933703852101)) (node (lf 8855486620552901755048) (lf 140750642249755) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3359035) (lf 8560262118987189125158) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074183301) (lf 92369916755996) (lf 11074183301) (lf 11074183301)) (node (lf 130303739125901) (lf 9298122870339612098590) (lf 130303739125901) (lf 130303739125901)) (node (lf 16443449541) (lf 9298240000213807661152) (lf 16443449541) (lf 16443449541)) (node (lf 13577312605488242360368) (lf 1153012773199069192) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1215988393071165446) (lf 123157382692931) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 16308936883) (lf 7527055302971760164908) (lf 16308936883) (lf 16308936883)) (node (lf 6510321741) (lf 137998239399950) (lf 6510321741) (lf 6510321741)) (node (lf 1693418338862825560) (lf 792711605111881742) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 963857191810515078) (lf 819749700650762268) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564735) (lf 963875885051199534) (lf 1564735) (lf 1564735)) (node (lf 7047258181) (lf 91269867634726) (lf 7047258181) (lf 7047258181)) (node (lf 3383707) (lf 1153040261929697302) (lf 3383707) (lf 3383707))) (node (node (lf 99517145063557) (lf 105564391850014) (lf 99517145063557) (lf 99517145063557)) (node (lf 15638143177) (lf 1080973873946427464) (lf 15638143177) (lf 15638143177)) (node (lf 62129722466349) (lf 17181139024) (lf 62129722466349) (lf 62129722466349)) (node (lf 3178833) (lf 1098975073886928944) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11208351879) (lf 98966986539038) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060967) (lf 1144008874627416108) (lf 61026184060967) (lf 61026184060967)) (node (lf 12617996333166656897046) (lf 137997836746760) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 1153054011597586608) (lf 8707836055084459556872) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 10671480967) (lf 112163072270412) (lf 10671480967) (lf 10671480967)) (node (lf 100617327796375) (lf 963870387358842924) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 1130511268542185492) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131228) (lf 8707908115977032499214) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 237595) (lf 9371729701549977747484) (lf 237595) (lf 237595)) (node (lf 17248559295) (lf 9371909855430677545006) (lf 17248559295) (lf 17248559295)) (node (lf 16443547813) (lf 96767425773616) (lf 16443547813) (lf 16443547813)) (node (lf 3391773) (lf 9076590807967389319204) (lf 3391773) (lf 3391773))) (node (node (lf 100617059377319) (lf 9297933719155262193694) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928551710733) (lf 1144052856032051324) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057627309) (lf 1062977065811017832) (lf 132507057627309) (lf 132507057627309)) (node (lf 3539291) (lf 140750642348100) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1006739467) (lf 123156577386531) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959783715651726) (lf 112162401222732) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5973401673) (lf 698139315498287116) (lf 5973401673) (lf 5973401673)) (node (lf 16443662517) (lf 7969732107153134878732) (lf 16443662517) (lf 16443662517))) (node (node (lf 5570207763) (lf 1080976071694614604) (lf 5570207763) (lf 5570207763)) (node (lf 417835) (lf 7896125292435443646508) (lf 417835) (lf 417835)) (node (lf 1843297) (lf 85222218137622) (lf 1843297) (lf 1843297)) (node (lf 9445881521099734106302) (lf 972858889278717972) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10551960982613777399830) (lf 1144014371380248604) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15369576645) (lf 131954281709680) (lf 15369576645) (lf 15369576645)) (node (lf 16040911015) (lf 138001863278660) (lf 16040911015) (lf 16040911015)) (node (lf 3227943) (lf 8707908128071660404772) (lf 3227943) (lf 3227943))) (node (node (lf 128104984289447) (lf 963869286907691038) (lf 128104984289447) (lf 128104984289447)) (node (lf 1062970472097464460) (lf 1080987068757049440) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13503584177088541540398) (lf 1130538762775740532) (lf 13503584177088541540398) (lf 13503584177088541540398)) (node (lf 3342697) (lf 1071984262045827152) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 1204357) (lf 3244399) (lf 1108015258624950352) (lf 1204357)) (node (lf 128104984289417) (lf 105565331374110) (lf 128104984289417) (lf 128104984289417)) (node (lf 16040681615) (lf 1144052856703139964) (lf 16040681615) (lf 16040681615)) (node (lf 16175194343) (lf 1152998479547695112) (lf 16175194343) (lf 16175194343))) (node (node (lf 1155085) (lf 783720904101576748) (lf 1155085) (lf 1155085)) (node (lf 1369155862660497452) (lf 112163072311372) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 794713) (lf 747682759690207244) (lf 794713) (lf 794713)) (node (lf 1135041812513980596) (lf 7969786150348663422988) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14161191059) (lf 1144031961552699459) (lf 14161191059) (lf 14161191059)) (node (lf 1548443) (lf 8265105209906579554348) (lf 1548443) (lf 1548443)) (node (lf 1585320401457315920) (lf 1130531059885998102) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304359002337) (lf 8781623037976501747732) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8191210140077751713934) (lf 1080969474155085852) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1026932878649892996) (lf 1080973873812209736) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7584161865) (lf 1044942873944719428) (lf 7584161865) (lf 7584161865)) (node (lf 3391789) (lf 792724799251415078) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630618117) (lf 3473789) (lf 1153056760107286632) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 8265042151815214858270) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16309215443) (lf 9298167931624653324364) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946225) (lf 8559964864919107715080) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11611119757) (lf 105564793757742) (lf 11611119757) (lf 11611119757)) (node (lf 12953460909) (lf 1080981569588297814) (lf 12953460909) (lf 12953460909)) (node (lf 1827027) (lf 1130538755796418572) (lf 1827027) (lf 1827027)) (node (lf 1144050110474928310) (lf 6125057700878335901710) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 2080563219) (lf 8855148809891132719132) (lf 2080563219) (lf 2080563219)) (node (lf 8389107741) (lf 1144013273076580398) (lf 8389107741) (lf 8389107741)) (node (lf 1876131) (lf 1130531060825522212) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 7969876227838769135638) (lf 3187075) (lf 3187075))) (node (node (lf 1351843) (lf 9298122869240100470812) (lf 1351843) (lf 1351843)) (node (lf 57729259970569) (lf 1144046258828066928) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 118755510911056) (lf 16040960235) (lf 16040960235)) (node (lf 3547567) (lf 9076861025044543668262) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 100066027659292) (lf 1006706695) (lf 1006706695)) (node (lf 130304812884133) (lf 9298239963929923944478) (lf 130304812884133) (lf 130304812884133)) (node (lf 16443482261) (lf 698136016694919176) (lf 16443482261) (lf 16443482261)) (node (lf 141303419363561) (lf 882780299124572168) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 11745222795) (lf 12886392867) (lf 11745222795) (lf 11745222795)) (node (lf 99517816152213) (lf 100067639132204) (lf 99517816152213) (lf 99517816152213)) (node (lf 8389369885) (lf 1130533258372415502) (lf 8389369885) (lf 8389369885)) (node (lf 2056435) (lf 8560172033800502018062) (lf 2056435) (lf 2056435))) (node (node (lf 1543675913) (lf 8855211860285916020764) (lf 1543675913) (lf 1543675913)) (node (lf 12953575599) (lf 7527172397661583638574) (lf 12953575599) (lf 12953575599)) (node (lf 7852564549) (lf 1130531060959739942) (lf 7852564549) (lf 7852564549)) (node (lf 3326217) (lf 1153052356557783062) (lf 3326217) (lf 3326217))) (node (node (lf 125905692565637) (lf 1134999475678314526) (lf 125905692565637) (lf 125905692565637)) (node (lf 128106595131529) (lf 1135019268498227276) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104396091627) (lf 1130533263338471512) (lf 139104396091627) (lf 139104396091627)) (node (lf 3227987) (lf 1153040263674527792) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1122313) (lf 1008893184392585246) (lf 1122313) (lf 1122313)) (node (lf 91277957943850287122169894) (lf 1008901985317683246) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16577667287) (lf 1062934733338279944) (lf 16577667287) (lf 16577667287)) (node (lf 16577896691) (lf 9076861008551869251592) (lf 16577896691) (lf 16577896691))) (node (node (lf 11879440525) (lf 123158187999299) (lf 11879440525) (lf 11879440525)) (node (lf 135801968320663) (lf 900825490133680172) (lf 135801968320663) (lf 135801968320663)) (node (lf 6376054815) (lf 1130531059751780372) (lf 6376054815) (lf 6376054815)) (node (lf 2089087) (lf 675621313334919188) (lf 2089087) (lf 2089087))) (node (node (lf 1269899) (lf 1008905283047260188) (lf 1269899) (lf 1269899)) (node (lf 1153027620231151792) (lf 9372026949020989390894) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7986815079) (lf 1130531061630828592) (lf 7986815079) (lf 7986815079)) (node (lf 3408159) (lf 972867685371740196) (lf 3408159) (lf 3408159))) (node (node (lf 127004935774343) (lf 7379481342685233922078) (lf 127004935774343) (lf 127004935774343)) (node (lf 100344827939109294114947140) (lf 1135017070146060360) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298240007368016167116) (lf 1130538761970434152) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3473761) (lf 8781695121958818873412) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1335431) (lf 3408241) (lf 8781695132953935151192) (lf 1335431)) (node (lf 1044928033423917192) (lf 1008906382693105694) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 53331750395977) (lf 8265105225299742343240) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194287) (lf 5534689829625983565832) (lf 16175194287) (lf 16175194287))) (node (node (lf 42333143932933) (lf 105564660326444) (lf 42333143932933) (lf 42333143932933)) (node (lf 106114751783085) (lf 138551351378044) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709622509769) (lf 882790748511567884) (lf 123709622509769) (lf 123709622509769)) (node (lf 8523800663) (lf 8560172032700990390284) (lf 8523800663) (lf 8523800663))) (node (node (lf 1220629) (lf 1135039058432458864) (lf 1220629) (lf 1220629)) (node (lf 1564827) (lf 8855446056262632734764) (lf 1564827) (lf 1564827)) (node (lf 15101305049) (lf 1130534358420930582) (lf 15101305049) (lf 15101305049)) (node (lf 141304358772929) (lf 9076861015148939018260) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1581215) (lf 7896107269240841109532) (lf 1581215) (lf 1581215)) (node (lf 15503909065) (lf 1008918478797406284) (lf 15503909065) (lf 15503909065)) (node (lf 128108608430249) (lf 1071964473856475204) (lf 128108608430249) (lf 128108608430249)) (node (lf 3457327) (lf 7969876236634862157862) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9463472261) (lf 3383707) (lf 1153056760375722092) (lf 9463472261)) (node (lf 59926672416781) (lf 7896125284738862252062) (lf 59926672416781) (lf 59926672416781)) (node (lf 16443449555) (lf 9372081008709192351820) (lf 16443449555) (lf 16443449555)) (node (lf 62129722695761) (lf 6493992579054663139336) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 112710479093893) (lf 12886376611) (lf 112710479093893) (lf 112710479093893)) (node (lf 16174686377) (lf 1135030262674980960) (lf 16174686377) (lf 16174686377)) (node (lf 1728715) (lf 747682759824424974) (lf 1728715) (lf 1728715)) (node (lf 7986815065) (lf 8781388847497343172622) (lf 7986815065) (lf 7986815065))) (node (node (lf 118208171532435) (lf 105564391833628) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980123837) (lf 963870387493060654) (lf 16980123837) (lf 16980123837)) (node (lf 1990891) (lf 1098968479434702884) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 1044917583902015510) (lf 3293443) (lf 3293443))) (node (node (lf 1351717) (lf 9371954881531346681884) (lf 1351717) (lf 1351717)) (node (lf 57730333745161) (lf 117660630564950) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943787) (lf 129752774836304) (lf 16040943787) (lf 16040943787)) (node (lf 3293509) (lf 7969876242132420296752) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617368583) (lf 918820090991370268) (lf 2617368583) (lf 2617368583)) (node (lf 8707709976289488486564) (lf 98967590600748) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1098999269854691476) (lf 747682759421771784) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 132507057856689) (lf 1153029265873731592) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11745353871) (lf 123157516910627) (lf 11745353871) (lf 11745353871)) (node (lf 134702322458773) (lf 963869287847215148) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101304989) (lf 1130538755930636302) (lf 15101304989) (lf 15101304989)) (node (lf 14020088513050675347516) (lf 1062927584633421838) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5972877321) (lf 864786796436111388) (lf 5972877321) (lf 5972877321)) (node (lf 12819292319) (lf 8265060175009817395246) (lf 12819292319) (lf 12819292319)) (node (lf 16443580645) (lf 1130534359494672422) (lf 16443580645) (lf 16443580645)) (node (lf 3162383) (lf 7231871364596804927524) (lf 3162383) (lf 3162383))) (node (node (lf 8412526037914533249156) (lf 819749700784979998) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679563) (lf 1135024766056366166) (lf 1679563) (lf 1679563)) (node (lf 139104127639725) (lf 1098997064589541464) (lf 139104127639725) (lf 139104127639725)) (node (lf 3424599) (lf 8781713125362212110384) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11342520455) (lf 94569275613228) (lf 11342520455) (lf 11342520455)) (node (lf 131404458762415) (lf 12215287976) (lf 131404458762415) (lf 131404458762415)) (node (lf 14967038103) (lf 1098963530357309448) (lf 14967038103) (lf 14967038103)) (node (lf 16309182643) (lf 7969633027961332547596) (lf 16309182643) (lf 16309182643))) (node (node (lf 1155209) (lf 138551351017539) (lf 1155209) (lf 1155209)) (node (lf 1107986125593821334) (lf 1080969475228827692) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 17114603743) (lf 1130538756333289492) (lf 17114603743) (lf 17114603743)) (node (lf 14093884496544365527102) (lf 1153003977911222292) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10478164998020038606868) (lf 105565331357724) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1613893) (lf 117659959459926) (lf 1613893) (lf 1613893)) (node (lf 7986798631) (lf 1130534360165761072) (lf 7986798631) (lf 7986798631)) (node (lf 3178789) (lf 140748494864420) (lf 3178789) (lf 3178789))) (node (node (lf 8486285992611741450374) (lf 8855220868584682405918) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 112713566560397) (lf 1080976073640771660) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298226494919463764140) (lf 1130534364192292972) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3195235) (lf 1153051260133146692) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 729663413244969092) (lf 3375481) (lf 1153051261475323992) (lf 729663413244969092)) (node (lf 3154485291) (lf 900825489194156062) (lf 3154485291) (lf 3154485291)) (node (lf 1513262256791060552) (lf 9371954905720602493000) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 17114718439) (lf 8559955857719852957704) (lf 17114718439) (lf 17114718439))) (node (node (lf 10537246859) (lf 963864884028997667) (lf 10537246859) (lf 10537246859)) (node (lf 11879702697) (lf 1008916278968844360) (lf 11879702697) (lf 11879702697)) (node (lf 761939) (lf 972862741059141644) (lf 761939) (lf 761939)) (node (lf 140204310323415) (lf 1062926485121794060) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10537312403) (lf 6420178592157042720796) (lf 10537312403) (lf 10537312403)) (node (lf 2056371) (lf 9372080991117006307372) (lf 2056371) (lf 2056371)) (node (lf 843877) (lf 747687708499165220) (lf 843877) (lf 843877)) (node (lf 141303419248833) (lf 738672807629848598) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1843357) (lf 9371846795140289593372) (lf 1843357) (lf 1843357)) (node (lf 1892487) (lf 1008923976355545174) (lf 1892487) (lf 1892487)) (node (lf 132506789159081) (lf 1107993270875504708) (lf 132506789159081) (lf 132506789159081)) (node (lf 3244337) (lf 1062940778772955174) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000375941) (lf 3506559) (lf 10000375941) (lf 10000375941)) (node (lf 90673421238057828838834188) (lf 9371864810638310735902) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14832836805) (lf 9298239994716249522262) (lf 14832836805) (lf 14832836805)) (node (lf 13577312605488510992464) (lf 7231871349203642138632) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1171471) (lf 117659824472099) (lf 1171471) (lf 1171471)) (node (lf 1378164161560985618) (lf 819750801236148268) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 1663131) (lf 882790748645785614) (lf 1663131) (lf 1663131)) (node (lf 958569) (lf 7969741115451901263886) (lf 958569) (lf 958569))) (node (node (lf 118209782210711) (lf 1144006674798854172) (lf 118209782210711) (lf 118209782210711)) (node (lf 12684992669) (lf 1144014372588208174) (lf 12684992669) (lf 12684992669)) (node (lf 1876069) (lf 1130500274633703462) (lf 1876069) (lf 1876069)) (node (lf 3449251) (lf 8560262110191096102934) (lf 3449251) (lf 3449251))) (node (node (lf 99517413531813) (lf 774711505488019486) (lf 99517413531813) (lf 99517413531813)) (node (lf 14564270277) (lf 139650863120510) (lf 14564270277) (lf 14564270277)) (node (lf 68726792478765) (lf 138005084799056) (lf 68726792478765) (lf 68726792478765)) (node (lf 3391821) (lf 1044931877553176624) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11208302727) (lf 1134992876326379548) (lf 11208302727) (lf 11208302727)) (node (lf 8707709976289488437388) (lf 918828893258481708) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1761367) (lf 882790748243132424) (lf 1761367) (lf 1761367)) (node (lf 1085498367919587504) (lf 1098953083654373384) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10671480971) (lf 109964049014856) (lf 10671480971) (lf 10671480971)) (node (lf 1098977826827436180) (lf 1144013272942362668) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16980353229) (lf 792718756500865044) (lf 16980353229) (lf 16980353229)) (node (lf 141304224719037) (lf 8707836058382994440206) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 729109) (lf 8264925057125391384604) (lf 729109) (lf 729109)) (node (lf 17114325151) (lf 8265105211006091182126) (lf 17114325151) (lf 17114325151)) (node (lf 15906676933) (lf 140754334040102) (lf 15906676933) (lf 15906676933)) (node (lf 3326223) (lf 8560081973902582349860) (lf 3326223) (lf 3326223))) (node (node (lf 1324114368627269666) (lf 7895981169550786134046) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 1663115) (lf 1144037462869262432) (lf 1663115) (lf 1663115)) (node (lf 132507057823917) (lf 140751985139800) (lf 132507057823917) (lf 132507057823917)) (node (lf 3440987) (lf 972885277557784644) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13490266249) (lf 12886278211) (lf 13490266249) (lf 13490266249)) (node (lf 7010555477762724118670) (lf 139650057699454) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53332287348809) (lf 140747891343368) (lf 53332287348809) (lf 53332287348809)) (node (lf 8389566565) (lf 6125057699778824273932) (lf 8389566565) (lf 8389566565))) (node (node (lf 96766553849992) (lf 1008916274136809539) (lf 96766553849992) (lf 96766553849992)) (node (lf 1007677) (lf 8265042159511796252716) (lf 1007677) (lf 1007677)) (node (lf 2089183) (lf 792718756635082774) (lf 2089183) (lf 2089183)) (node (lf 141304358887647) (lf 1153018271562596372) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1302559) (lf 1008906382558887964) (lf 1302559) (lf 1302559)) (node (lf 11953940561512599404548) (lf 112163072409676) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638257831) (lf 1130538758212337712) (lf 15638257831) (lf 15638257831)) (node (lf 3326245) (lf 9002983975657512042532) (lf 3326245) (lf 3326245))) (node (node (lf 92919941079177) (lf 105565197156382) (lf 92919941079177) (lf 92919941079177)) (node (lf 130305886822541) (lf 1080981571198910550) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438324271) (lf 1130538762238869612) (lf 69826438324271) (lf 69826438324271)) (node (lf 3211625) (lf 1108004263508508752) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 2483101701) (lf 3219847) (lf 9076861061328427384936) (lf 2483101701)) (node (lf 15772000427) (lf 1080969474289303582) (lf 15772000427) (lf 15772000427)) (node (lf 12470512451469747699730) (lf 8855401037858544992332) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 9372026984762366017710) (lf 6493929528659879837704) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 112710479093899) (lf 98967723819043) (lf 112710479093899) (lf 112710479093899)) (node (lf 16174686383) (lf 1008918477992099916) (lf 16174686383) (lf 16174686383)) (node (lf 1810643) (lf 1130533258238197772) (lf 1810643) (lf 1810643)) (node (lf 1144050111280365782) (lf 1153040261258608652) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 12147990677) (lf 7379409283991684235292) (lf 12147990677) (lf 12147990677)) (node (lf 9224227824150015983770) (lf 963869287981432878) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 106994141370981130044981282) (lf 1130511269615927332) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9482770506746634698944) (lf 1153011674626949142) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 303139) (lf 9298077833243826683932) (lf 303139) (lf 303139)) (node (lf 57729796874309) (lf 1080987067951743072) (lf 57729796874309) (lf 57729796874309)) (node (lf 1049465172316979368) (lf 140750642962500) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3391803) (lf 8781623047872106397734) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221666949) (lf 774708756574732316) (lf 13221666949) (lf 13221666949)) (node (lf 103915728511141) (lf 9371909846634584522782) (lf 103915728511141) (lf 103915728511141)) (node (lf 14564237461) (lf 9372026976508780085344) (lf 14564237461) (lf 14564237461)) (node (lf 13577312604388730732592) (lf 7231916385199915925512) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1215997189164187654) (lf 138550546030716) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 12282388627) (lf 7895990184446622285868) (lf 12282388627) (lf 12282388627)) (node (lf 8389402717) (lf 972862741193359374) (lf 8389402717) (lf 8389402717)) (node (lf 1024123) (lf 7969786151448175050766) (lf 1024123) (lf 1024123))) (node (node (lf 963870386419851410) (lf 864785696924467228) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4228243487) (lf 1008911881324986414) (lf 4228243487) (lf 4228243487)) (node (lf 7047258149) (lf 137999850012710) (lf 7047258149) (lf 7047258149)) (node (lf 3178761) (lf 8707908120375079010326) (lf 3178761) (lf 3178761))) (node (node (lf 125906229469349) (lf 900812295054622750) (lf 125906229469349) (lf 125906229469349)) (node (lf 14564270217) (lf 1135017069474971720) (lf 14564270217) (lf 14564270217)) (node (lf 68726792429645) (lf 1044953871208480856) (lf 68726792429645) (lf 68726792429645)) (node (lf 3211601) (lf 140749300170800) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1171591) (lf 105564056305694) (lf 1171591) (lf 1171591)) (node (lf 61026184060943) (lf 100067236446254) (lf 61026184060943) (lf 61026184060943)) (node (lf 103367511432038939215151126) (lf 972862740790706184) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1990771) (lf 8781623031379431981064) (lf 1990771) (lf 1990771))) (node (node (lf 11745222791) (lf 112163071557699) (lf 11745222791) (lf 11745222791)) (node (lf 135801968418983) (lf 1008906383632629804) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510338135) (lf 85222083919892) (lf 6510338135) (lf 6510338135)) (node (lf 9445872513900345131196) (lf 9076861011850404134926) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 253979) (lf 105565197139996) (lf 253979) (lf 253979)) (node (lf 12953559217) (lf 8855446057362144362542) (lf 12953559217) (lf 12953559217)) (node (lf 15369543845) (lf 138000521101360) (lf 15369543845) (lf 15369543845)) (node (lf 3473693) (lf 1153018272636338212) (lf 3473693) (lf 3473693))) (node (node (lf 96218610196615) (lf 9371720695450234617886) (lf 96218610196615) (lf 96218610196615)) (node (lf 59928820162629) (lf 918844288031883336) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590605) (lf 1130533264412213352) (lf 139104127590605) (lf 139104127590605)) (node (lf 3318163) (lf 8560262135479863541828) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597722763) (lf 123156577935456) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715618958) (lf 123157517500512) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5973401673) (lf 1130484879725854732) (lf 5973401673) (lf 5973401673)) (node (lf 16980549861) (lf 8560027917512914272268) (lf 16980549861) (lf 16980549861))) (node (node (lf 3422740499) (lf 1135019267223158860) (lf 3422740499) (lf 3422740499)) (node (lf 94905178124558540946620442) (lf 8265060173910305767468) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 12986944728738600517712) (lf 137998776270870) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445881521099733975230) (lf 1044916484390387732) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10551960982613777399822) (lf 900825489059938332) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13490495621) (lf 138551351476348) (lf 13490495621) (lf 13490495621)) (node (lf 2023655) (lf 972885282054144068) (lf 2023655) (lf 2023655)) (node (lf 3309863) (lf 8781695104366632828964) (lf 3309863) (lf 3309863))) (node (node (lf 128104447402121) (lf 1008905283181477918) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707854107422429315212) (lf 1135030264285593696) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203907735787) (lf 140753863925876) (lf 140203907735787) (lf 140203907735787)) (node (lf 3244397) (lf 1108013059601662032) (lf 3244397) (lf 3244397)))))))
set_option maxRecDepth 524288 in
private def p37420 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ff63a387fd0b1145f63fe8746a1831874860517b8c621622892c063224910c621884b8a2f3102425c480580c611c41cc47ef8bf6147c402881f0fdd45de268844ea18b13848625175879e12e28b9c1ff00f145c601a80788e9f20743a74807902a201a8b0c22f0a860f948b0516f8ef20a1a876c1a121d9202e01880788f0317ec3c087a5101506060c0813c9de7054c779479d905e1e7417f440189a210028a2c39b00f13da67b48059228a38c28a6c575229945b60798254a29306848a4516989da145289dc6670d3d3dae2a685a70c8217aa7b4d13b1c623dac7b45079835241e27b6d127017d3dae2ba83c107323dac2388f6d224a1acc7b34f6b9e2e45a485d8f6aa2d705247794f6b9e2e3db40a486ad1de611562208f6a88a3114424f8454a2d305447b3516786560932876c1d905161de68768778a2cb0c1413b514f8aee07fc1e3914e8a37146c28b81daa2b700ec8ad5163879e10328b0c5a50b8944962ba83bd224942de13590b6a2bf14b400b515d8a9a00ec1dc915b87ee0e1a1fac3f507de12e28a6c5512299456627884b8a2af142c249515586d20dd285dc573077a42ea16fc2df05ca0c7a8a9c3b90b3907c60d481f0a2a315d41dc914f8aa2167a89dd13b1ed145361dc8598a2870da40108374a277450c89d50f384460c7a3d5d0f30f55452e0d0856f03b5450e2ba83bd073211a48a1514984b607628a3c51309253dbe7b78492a28b018c8a1c14d1e2d3dbe2898f6ea1ff15e437890ff228314bc30f513f84ba076289ec3690a8e0dd289dc1591ecd44e62108472a26f199c2ad8534a26b1f7c3a2513380aa01e2898c57f05e301641cc42ef85de0c2c178512f8a9e167a86ec19f21b944b602c857b08ca0e6288fc1a1223d44ae019805900f144a6068813ea24f1df43a9c8150ea544962348398a247001c002813aa243001409e511f8ad201440ed42db837a048416bc2db06060b5a83cc06520f1447627b860b0df542261aa9088a2372dfc1928ac88287128c24e83510dfd04fe0a1800d027d17c608181228bdb17c429185eca23308d488bc8270f13204c3c4511585ce082a889c43509714446333868683e70d3c1a981f2a21f0d34174510d8a66005a885c1030279410629085230c3d09a613486c120811ff63d287fca2130b2c09151078aae41920d9c19f004a08c40d95105823e0b52353c6c50d861c72351c6a30a561a9a881cfb91f76188c7db5101835243362c081f290730d1c86647a390720bfc3d387a2a1ff15e437886a0a1fb108c33850fb8356087400b46f9801e14d2137c26f0df2187a80cc6b70d76406287cc2b9063d43de0d4857d0a6943d63f6873e8ee301b43b890f3903e1d023cbc8150f2d43c62c481d921df1fb43fa47c38fbe1f0a876c81d0f2543ae10d82768cd714d4363866b097143a61e18598904715c42cd473590461cd440cc7e30a051cde39b8818a1cf12fc366437386d20dca872c4a5096e0fea871c19f03651b3e35f86ce8d9b1afc36646698d8e19a2870c3690a7a0e7c1b950df8e9a1dca334c6690971437629f80290369436e34186e0a1b313ec1ab8700a1af13441bc83faa1ab1b14279869b0dfd434e33f86790a694346360868f0dd1433e19285c30da5433610d828f04f9432e1a58700a193117c863d06f0ed11b8e26b86e28e571b0c37086e30cce155429a472980061cac39450c58a0a1bbc861d0350fc11d6640d8758a1830d5438150bf8a7e06ca85ec3510df942ee2338398a17310cc22184b8a16f06a42bb81fd03dd42d6160831ea16713441fe50b185720baa7fbcff71fe21acc7ff4ff78d761ac47fb507182c241c2857c10302811c0e3628702a15b069c0208016a157134425c4ccb8fea200e40e88029993332c66484b8a153157c02083868f5f1f7c3d750a7903e1dc23bbc105063d1cce3998776810b059c042507189720c240ba4765a0e21d92852c4cb21470f3c1fd50a18372005a849d0930ec9427e2f9827c8e7b1d9439e87e10a0942762ac85eaa1371b140f9857d0b021c0a84cc1a903e50426084813aa12f040c09d509581c209f2849c82f0fc1424608e8117002d423e10d827ca11b1344226508ba0e61412844c6c509ee187438050878352160c0f9508589960fea841c5b3046542063d6874d902a1d323ffc8150ffd41fe38485e515d941f636186e2a0f7207c3d550798b0607c283bc7ff102a1eb23e5c82f0f9541d63ae87e28f0f20943c35073a0761f8a838c82f104141be39b87cea0db0a541b3506b8f5e1f7c3ba50698656416237ec6c50df9419e3d5881f0fed41962d385e89023204431d5063843609e22d1c5730b3116862d085210b4541862848828905b021c2d99058902320b4417880c8e731ce4408504d8646413282fd0351041417617983130501416e0d581ad063d416610d8252a0af0f4c25c50558d860ce42f286e4a08b1afc822475d904a1d72829c1b706620932828c10f0ce6113a827c5bb0469413626385bb0da5412e15c904984360cc418f504782ba131c0b75045898e1b42821c76f0fdb20743bc47278e4e1fb428f50418dde20d43c7c8130f1d1e2e417878aa07f040c00b503d8842113a81dc825104540e64178764a06f20dc3b5c7eb0ed540d6417882c8ec3021c129473b8662093a284c73b0ec1141e28484950a0d40ce2d883190971) (ReplayFast.packedGroup 6 0x3d5403e856923a939ee0278f1d23ba15a431a918723aa1fb403e87f5234e39ea8eec25b009e3d8c73f807d004e0f8405f875120f60dcc28b91d49e3b3d5c7a98e79152a0f843d687c10d5e1ad478e8418a3b713f40ce51d98ae21534320859aa36b0f7c87051b3a38a10628d1c3bf07763d828c4c4d122f70f3c1fc513186a20c7a877c4cd0db9434603b8806a1371324226504da30e18d48774f1d8c5218d47ac8f5d1eb626fc7af4f1b82e6021278cc4d121453ac61e790d6900f46cc4034eaf82320432752cf53087a1adc7ad4a95804e45ea4dfc6672315201e8de8eb12136095c4038ea51d4e3ab407a8ea90c6a01642b48051234a3abc88f825d103a1df428c904c900f3ac484d825700b246941cc85632332201c53d8f13152a04ac4df4f1389f23ace1a78186900f3c647898f1b009e098c31481d90efa1fb440387f5231217ea758cf1d04ae43448de8ead234644c421e8eb30d563ac278ed1b31e39000e00180bea34300d48cec551070d43f687e80c29e3b095c84d80590732158c41791311e3a013407a820b00f200d401791a1236a46748ebc07d23ab096c7b64f1d9e321ac478e51b380ae40ca868c257236600d402c882f21a201e28e9c6470b3147462b9913aa39f06a400b51cd8a2e0dca001c7530005472e22691c9895e0fea8e3c1fb00ae41fa8e2c7c10f5946ce02c882f23663d841cf8f70a3870e1c2ad844ea383155c8c951bf8ca616828dec059105d46ee27d8186a3730f4c042505d869a41728b8c72f0efd449e1f08372a1370154417909aa1d318d43148ea920fe3aba84dc25722e2001c01a802f21d246e402a8399206646942b1813d02ee13e407a840d079e426c7368eab07c22a4a84dd09b1526449c8db51b980aa468c8da807d073240cc2b191a1009e04f40bb80f5017a46743a9825b0efa07628dbce7707c23d3a833d067234d43be87791a6a36b39fc1cf8e7aa3670ea41ce8f62a363469c29e802b235f1fdc8d6d07b22a9426e7548f4d1eb239e4027909aa3570f5c2065187809e461a8d4c56903b1469e29e8588a34b15ec1cc51a39d5a0e7c75551a19ea20e7c7a7519d9eae0e7c7a95127809e096c0ec91270185465631a862d1efd45ee1f090e0a2e301548748078a2c3008c1f08370a23b155c1c35109817e43f63a9877d03a943c61eb8016a1a303d486850e980aa03d441790d0a1b719042cc50d1a066082a867c097002d42fe81d87a6a13701f41318f6ca0ff09b4827c57d03dd3db67b681d8a09b201c2fd50338b060e62417c575073120961dd919c903f1c1c83f481d8ad243c240dc53922f520561e19170902706a484d48098d9240ca3f9c325209d1fc603091948fd7011c8c347e98c4e45823efc04b2291146e028851a820b0414884426f8c9609ba3eec19f217d1f6e35f90ce8fb31b0c86d47d589ca43423e9c55121d105be0ae816e82f3057c0bc417f82be05fa0d8c19f036106d60cf81b482e305740b8416b82ba05aa0b6c15d02d90dc61b4837086ef0da41bb417d82be05f20bdc15f02f507560d081d483b306840ec41d78342075a375c6c10dd51bb636086ec8dd31b0437447a78d7e4132368c6bf0da11b4e35f86d28ddf1b04377476d8f4e1db23b1c7a70ec51e863f587a08f771fac3f447a58fd61eea15bc7a5056d1cc63d287308eaf1e943ab47478f4a1d1a397c7df0e5d1d563ef87548f73204c3dc47b590261ed23d9c81b0f651e7e412879e8f0720943c147b7904a1eda3e2c82f0f891cb6404872c8433205410c47c1902a1f023a5c81f0e951e6640e87988e4b2074392451f8fe6147a3e4c7f10a3d126e3ee849a8f8f1f6424d47c58fa6126a3d0c7db09351e7e3ea849a883f1f2420f479b8f8e107a3ccc7c5083d0bfe3d082fe8f071e7c17f42b78f360ada396c799056d08663c1821880071cb400147258e4a000a397c72f00051cc6398800283e706a40f950d98d8e43f20d9c54503654356362911c8dc71b0c37150cb8d8a432a086c165021919c63638670844f06ac11346fb8d8a1bea37fc6c50dfd1c06362870083df06a40f7417582c205d20e8c1a703a1073e0d381ce8397069c0e541cd834e07320f6c1a903d916c636485b08dc31b0c37046df8d861b7a36ec6c30db90b160d682c4830f058c0c346e58d861b92822c3272089430627b90c0900b15fc40250b780ba42da843c35121a9415636290d89edf01948434f6789ae415222ac313061a0baa12bc7d708aa095c7b383bf1edd111e22382d29edf11a47b740c5818a005a7b4c5190bf5095e35d8f6884a309441828256a33f1284206519d806a156c1c38443086645d28cdc60f0cad466607a820a8497092c18f519780fa02fa896c3bf00b215ec896839908c6100c21c84b8a2d70efc23391309e2f169c2f344559e2e45ac7b486bb08a9456e2ab915aa0970d34825519582060b9c0a05193879e0ff28c5c579231543c60d0825d0c5643c28c8d0ef0b11463e09380bc86eb0da429e8374a2271114889518d8342098c0ec41db8342076a8c5c6f10d3d433603081a905ce43328c4c5190b1144fe0b981229c63036400b47d79c6205643eb4ef3834244fa3ebce3108aa3bca3e7c45b09361f3c40d87d6a30f15a48a444559ece3da435b8454a30b14f42b2862b0b11460e2d484b8a3030de405a517f8ff61d163ef874500d9)) (q (ReplayFast.packedGroup 6 0x3b7c8148443203e159439f91352352200c3fd8fd10c5614642c451a99e3a399c02380390886407c814873f0fda48047d38f0f84c646a2204c4050812444a3fcd0070886407c78e8e67003e3e0c0108fed003a3c3c224902d0a7640a42b286290b121fe43e0841907b642a41db91f6a403110c80f824103ea07342ae86b7205947ee0aa8f0ea1d33e0c3a1c54b22a9110e78e8e67088601248fd8f428887110c900444584560a1a221d207200e017c78e8e671bee37d43a18443003e008400d8f831fda3a841dc90a9105e11141f791588e873c7473383ab074243a480a444388863f4481490070c5a3c74733806d0e821d0c83d87c1243e486c750521fa43e00f401f8f83242a3fb290fc41907b60f847f6921d8aa247a28bcc40522f13bce2b68ef2a4370394903cedf1e3a399c9038021003a3fb4787843f23ed485e2a78598a40f110c7e8902904be3c74733804723c61d0c3cb828b0c5a401a8f1cf1d1cce478c036444388863c7473391e3a00e0e841d58fed202a10fc89291e28887110c80350b787b640be2a583728a9315b400d9206888740a481781fd1f4e080c7c18f1d1cce03cc750801b216e37dc6fa9217241201b40a68edf0e823d0c02f907b214e20bc90a846f08da10147f684b9036a1524221902ca41f15240da502fa41e40ba90ccf1d02b2399a907d20f1f06401c90bc39b1e3a399c0798ea1003642dc036874120f648541dc8feca42b152c893520f8aea483c2a982a90b35484e1e885b0a4230ae4176520f8aa6073401e920d9e1e3c740a98e66a16f3c74733804b008e3e9c85b8edea417054c7875201a4023c3a904c56d0096481e13191bf80da43d40ec502fa37e40ba902c3a1200d0dc683d8370a4070ef42cf52019e3a399c0a381551e86449480a51fb9e3a399c89291f782b240528efc06123bd47d678e814d1ccd47a61dc8386a29f160c0f747498e4a1d2404a512d8f82106278ed12d1e3a453c1e48059224a202c8f1d1e91e8544b68a781ff1f4e47d489680f51fa2013c8f191d4a3d30524787514fa03e453c80351d7809e475a8a7c0f51fa23c7435b902d087a3fb4896839f0c6a39b48f4512d9e3a37dc6fa914f203e1adc2b2902d225a40a28a7d0071e3a03d47e89201229e3e9c2b69029224a102c7a18edf00a2096c0ea514f9e3a0f242b185171bee37d402b914f03fe47dc7f6880b225e3e0c0168f0f05ae47ec53987750f5e0ddc819840f091629d2900cf1d0792145c6fb8df50ef61df4853875324023e9c02b914f03fe47dc7f6880b1f0647ec78752019e3a03d47e8856d205244942058f431dbe014412d80bf23c703bc8f151ff804a08ac87151fb805606d28f8c53b1fda10f4816514588823c3a868c55d039d413e21f82d69e3b37dc6fa90151e3a3e0c019805923e247ec80f904f1f4e41e48a2858303de412c86881cca28b47ec80f91f11e3a3e0c0199015039e43462ae86b52059413e8ff83bb23f6407c8a290d1209d47fe02c91f11e3a3e0c0198078a3fb0cc482c51fba3e2016478e8f8300660f0403c5145a3e2016478e8f83006645128f8cf1d1f0608148f851f980ae01e28fbc2050066015c8ef51f581d23b7a8f8d1f1203d47be85387f70b113c768f78f1ca3e71aec80f51ef877647c48f7901ea3e31aec80a51efa34247b626883cf01de0ff28acc42122b147ae26891929e3b3fb4016854b202a03d47e880e901de3b7c8038ea1073a08ac1f0807d1e3947a60778ea0a3cf152c8aa87338f621ccc0da51e1845647828f2c04f04b615a487651e380fa3a82868c39b07760f047f6901f21a2401a8e9c57123a547862a590e320d645528efc5770aa607c40f781cf209607328eec55f039d47161868252a36f157c0e651a3848207328cac4f122c543a621f8feca1a315a40718ea11cda18d40758fd0a09f401c7f68edf209a413a833c02d22a941362b4904ca09f03d47e84f7f8b06034c0f74f7b8bba195a13ac2751d5b15f484c4eab820603148854e7784ea413a736d067152910c621d8430900f1f842814417882e39dc403839b04ae0f041dd8ead1d56434402b80ef1cda0f8454a87ad0f8243a420c4417882e0f044034f79847a332e2d58cca9eef0d141b34f638a061e7c3f145198a323dda753c6350c523d6273fc2b905a11c7e2c081ee882f201c1df84168bfb112416945fb8582436220bc0f51cee201c1cd82570b06105c8d18ea71eaa14f431a85fc882f39dc868907900ae160c0f7834d04b2201c1dd80f503520e6c12b807501de1aec6938d251ec63d5c73f802707c242047be85fb080609c430a861d0c1e021400b82bf063e3e041b186db0e3e13f485284170bce1efc29b907b06e517ee7bf919508321efc3de907b10060dcc28c85170bf507ce11185348187129c257840c818307cc7a84001818600040604f7784be17ea7bac5290bcd3d4627c81869e9f16bc665c081044d17f635886b71ef23ddc7bd8667137e1a7c7ba86e70aca097c2fe8ccb0b113a9e1df83c11ee139ee54a83e1236539de73b8ea704ae201c07a8ea907360f041dd8ead1d5615a431a91a70fee41ec54a80ef1cd939de07a88070736095c73d8f4d07820eec7a880ef1e9e18d48db8e770832471454a50818a8601f4013822f1e3b025484083729cf7095c40380f5009e0e6c1df83c1077603bc73d8e7d1ee2) (q (ReplayFast.packedGroup 6 0x1de40ec52af88ce0bb2953c3e50a861fa440092a38f5e0dda94ec6270b4a00cc621929b190e07e464c856525254a6e12e856d00961e040ec51cfa55a4a6c183831904a605941878167253a4a8c95391cf04f14a9e94a816502ce4a5c95792a71bda09748e78d48a54f4a5c953816502ce0f8c6d9825d239e34f2957d29702ca059c650825d239e321a94ad2af252a3272957c22b045e34a2950d2a104be096c6a652a1896e12b425284b3195e332612e8cc8a53b0c1c18c8253096e12946b4929d19154a6e183831904a612dc252929b1ad2322c956929d87fa346411892a707c6357294dd2ad061e0c1c18c8253253a102c13b929b02ca059c95792a1002d4ac669c825b196d4abe6438c7b1906096c1169296a5434a6c11783070632094c94d929d10de149c25b84a507fa4a9c95092a4a55b05940b392a8a55743d403652a9834e005a953c16502ce225400b52a5a54a0f8c1ef8c8ea54b324c1f28d7aa5370c1c18c8253253a05940b38c9d002e069c2938d29045621bc94d92a11b154a8e25b84a507f94a8625b84a5253e0ff41c3529f87760ee4106529b860e0c6412981a71a52327411584b7094a0dbc1ff929b11294a760b28167239d4a6e1f08daea533056464b529782ca059c4438016a52b08b4641529382ce05948568c8f006600f46218c7d074e46c2948c12b02f51f6626983350fb14a3e0488170a51b17242ea8534a517155c2aa844aa51306ac0d48276a50f04bc09a8016a50b1084246844ca507088413e52818ba6171c29a527f8cf61a0429a527d89be13845fd5075a0ea1412057c0af02e949ee25784a908e549e60bf9277a126140a938c29924e149d627084e314450d261a483570e4149ce1d0839f1cc93fa67ee8e4f075a3fa2938c1dd04f549be2f78656a4db0cec370524d89b6493213fc61d04f709fc186827aa4d7034c307829f04f9481602f83988fb712f490287daa4d3077417752658c1a4992933c45504f107462a981d0a4cb0d543805263835e08ca930c4290219497e197907c846b024411a525d900a40cc175525b8bea49661a184e90ddd495e1eb8084a4ab15640e65219821e48628a0c52b2281494e26186d290230a14408509f816e427a928c1dd04f1493e10b82850469493619d907ca497130c3ed52498c1e034c206524787ae0324042524583d2443a921c6930d3249062eb85cb0a6948962729224a4170ce49055237814648da91fc21b0522034c30e835504f948f60db82d0a47715dc2cc52398bea1bba91bc099002d48d615181b7041148ce15c82d4a46312a41fe522f8d120494177522d83c60ba23d2c7a507cd482e266920aa45740d43775229857e1094086522783d2032c13b520b8e22482a912c68f0dd9488e19384c70b661b4a910c1b7243e1b54127521f836e0b4a90dc3930a69486633982d4a41b017400b48118bea2042905c5db20f9481641487bb09fd204640886eea40316ec3d39117046547fe1a0834313cd47ee1a186ed23c740dc0bf51bd85b2454e189824ea1d30c34127449989320faa81fc2d32152112a217c42f09711e963d28828a05b0934814c21f0bcd401e227844b1fdb00fc88e4feb824a1a241764fa793b602444934f8383ba09da7a1c54b23fd3c761e091bc9dbf15448a94ea18a9e15447f5444380b640fa21bc443081610da73bc51703b1399e8d4831e84eb017413a474b803e1dc48fa45478ad214fc31a85888a37017473b4437886e47ec78e8e671dbe011c8f18fed004201b43a0874b241a05a40b98ea100fa024c1f09006886f47ec78e8e671dbe011c8f18fed004201b43a0907b241a10dc01e90e8886f47ec78e8e671dbe011c8f18fed004201b43a0907b241a10dc8148f8322aa0b3c2a3902c886f47ec78e8e671dbe011c8f18fed004201b439f87ed0e8241ec90684371f4e17c47a1851b22a947ee8f18fed1e3a481473351e3a40248328a2c53f003e419e3a0901fa14e06d280ac01d074a45526fbc039039910de78e8e671bee3e0c00f8437203e3b7c02391e30e82429c907902d02b2054c8a29014a053152c8334df79e3a399c21b901f1bee37d40fc902923be00f490551f783de412c0f851f3807a157416781ce886f47dc78e8e671dbe011c21b91f31fd910de22180651bee37d421b8f1d23f6399a900c43f243110de80a83b72066100c21b9158a3f71ad4816844923f547d629f91fea3e7008429e91f180da46b68d68740a3df1e5c14351a98b5e089a814d1f51e851fe600f806c8a7714fc2b2862b23de47fa28cc01b008e01b2221d0290886407c8d4853b202a146489a87fb23e114ee22191f28a3314ec7a192010a323a848148443203e159478e8e670ff201140258fa7200e18a47368fed0ffa486690c90148ffb11a41db90328ff348043fc453ba4023c7473385191d42006c024806d1e3a399c02492010a323a848148443203e1d0483d90070ffa2a5429d8fed205a1aec21e9014a3e348048148443203e15942c491a723e1481e00d806c8ffb006c2b286290ffa01b2900c443203e47de78e91f71ccd118e232846309711466221901f1e3a399c28c91f7875a401a7e8c3db06e51466221901f0a323e0c29f90290aca3f443fc91350ff616248d4c629200d3f4678e8e67008e039476f47f98ff23c740368e668a331fe478e8e6701ca3b7c023806d01ca) (ReplayFast.packedGroup 6 0x45fc6998621239f05940b381a7215a005c01e8db519b636e60da814719f136d66da87f720f64b2c54a8147036a33f26dad1851cf636ca699c6212582006c0b281670b4e190c2bd91cf0e8244d483d87fb1a66069c2ac90ad0a6a367c54a91a7227a159c6da86671b714b2e0b28167034e42b400b803d19be2a5466d51cf803614640368049036a473a960c74b0a76011c02481b51a1a473e2058ca8a2ff188464b8ca5a39e320c29f801f22fe1d0489a907b0ff64b042c48c8f0aca159c1db8ca1194a119c8d252c19906007c29f9154a2ff01b4024917ea39f05940b381a7002e00f463e814722ff06d46404df9a2fe469a698d2b918d615940a2862b1a62315c6218e6d18b534c662181450cbe0c640b2830702ce42b41268c4b045614ec63585a71a6235c63218c769a63155c0b281670bd6316c31a8af911360dec00b4ca5994a34c43a5853b008e37e42058ccc8787169c87b41458786359435d83c31aca35c40a291cf18a60eb46ae51cf806a35641cf8d5c836b05940b18469027905161e18d651ae2443400c8c8b028a00d40198d591a3235743998a94828b0f0c6b28d71221a00646b08c53028a06d4036510d8a7a14fc6ac80411a3106d63a090a720f600648aa8d59008206d468c4d75838609320a2c16502c6012c0248d3519ee11a40a282e70d6235d26b8cd711ac135e60b28167221935c61e18d651916197c18c8165060e059c6ae8017034e06a42938531049a346469a80250a7e15a46bc91cf1ae2162480f87f69ae30eb4629843d22d635c43558d74a39f197c1e18d6502ce059400b85270a620c1c18c81a7049a06a469a85691af2161c6b281a71a3206a469a8c8b004a473c629804b228a01b28e7c1a703520f1410588789af3357464584b7094a35641fd839f1cda18842f543c382ca059c1e18017034e0c1c18c824d0a6206a41e18cd70cbe15346bc91cf0b2e17ac94f90e4a39f1534967515f81d210326bccc8b034e0c1c18c824d0786335c32f816110de20f48e7809110f60ee48724cd782ca059c8af43c98a5217ba1e1c3c90786314c0ac8d6087870f241e184a509664b021e4c5750786356400c8c8b079200c401e8c531a3235741d092150f6244943a38cf7009201b21b8c06d06e21d021e4ccd7079200cc9668c5287930f0c32f854d00860f242cc8d790cbd0f0e32f854d25960f0c2ba92cf9af21662951c54d21b5473e2a6859d1af319346bc465fa39e197c9518d592596010401f8c8b1ad2346411883070632094c25b84a5062a0ff46ae83e3087a0b6456652cda24a051c67b52cb807e335c01a92cd18a54a8e32f8c8b1ad2473c951823125963462966c1551ac14a8e32f91cf25464b2e019803d18a64b260a98cd6a547197c6458d6907ca150c95191cea58f0e846ae52a39a32006494ad0e325461dd232fc65f239e4b1c6338033060e0c6412992c91b16327494a8daf094a12dc1ff83e1257d4b1e32f91cf2592362c00c8c9d259634a401e92c6a5973d0c3ba87af259648546d752cb874236ba964c035007e319c963c15319d14b1601a92c18062113295dc07d0129197e183831904a6473c32f92bb25824ae2961c43d05b14b0696084b7094a00d41ff8035045e4a9495fc03100660c1c18a92bea58312dc18384a5062a310c01a803300620ffc94a92a5257f0b4456652bda3660dca95dd2bb0cbd33860a98ce09baf05646eb52bb80ce4ae620580f6a56f05546d252a786e64a6e3d5806ca1030f94840465f86320c3c32f8a5781a609f2446c88d008200d4625488d98ae00cc68e47e9807e1de60a98cd28cbf473c3f492952536189c52b865f189622343bc8d16911b1fa452b865f18960c1c18c8253239e4a6c3139295111a4a9c109428d8f2e0a3295ac4e324f14a9e0ac814d1a424494678488da56a296a32fc5450cbe295c8e787e92536189c2d2929503661dcc3ff85c507c6316c32f91cf0fd24a6c2d292950c4e15140d987730ffe17141f192a5239e00fc393c15319bd197e52b83070632094c8e787e92536189c94a84a5095a12dc25988090032320c621854521c61dbc3f692a70cbe321c0258ef28cbf16943138c830a8a006487190a70fee1dbc0cf8009060e0c5495b8c990aee42644468c8f06d24ae4393865f0a6a153c2c982d315a54ae62b58ca521764a62446cc83033e00241838315007e154416885350cbe223455a87270ad617e4652869315ad4ade2b28589074e0ebc6478c97007e1ff4959cc7d028e3202953c3070632094c9538a5b256a321a52bd1cf0fd24a6c94a8a571906151401a86270b4a006495990e294af129425b91cf006a0ffc183831904a61fa494d86270b4a4a5452b854503664ace3b987ff254a171252bc0351a3a0f940398a56a53734b42a28ca103661dd43d7929b006a00fc635929d82a633aa94dcca10032363c1f283768fd3473c183831904a612dc0b284a502ce42b41ff87e91b1e32841f2822f14ae06f456652938aee07ba3f4c4a5096e059c0b290ad07fe473c0198019060e0c6412985a50c4e4a743f48c432536321c0f785630aee4a4c64c47e98c4e08bc95983e50a861fa455e8b01100209743d78373256a313c1d08d3ca56b07bc2bb8656a56708bc953914f1a714a9e12e8a4ca53b00f4019816702ca42b400c929d254e315c0a98cda8ef309742b6804b050e)))) (q (q (ReplayFast.packedGroup 6 0x5a650cf6b0819321e03a807314c531ee18c83071902093457c8445028a197c25b8165095a12940b38c8718f610346528017006a0fec6478ca11ed6413464c4ca58cbe12b425b844515f20c3c18c8277190205146438c7b04b61034183824d10e201dc4548ca1194a326465fc6412299329631a91e4994312dc25283fb191e3dac1cf8c98992f08ac68e4c81888a05940b38c80990703a42224af9888a05940b38af91903069c63ec033002d2be669e8c93088a051418c8307061e093412b822b01d209dc65d825b149a01cc94b4abb881609e24e9c16502ce21bc00b47e98c8636f23a5c0d301ed14ee2a686410fd1111629d84450e96318c4e9816702ca06a400b803f19ca051c68287fd02aa36fa4e9c1450a761d2c63184451b0a059c0b281a9002e006464c8dab13a6349401e8d0c93a70e846a6474b888a197c18c83070a9a1d2c2d3864123b207e412685eb111b45348724779a29e3dfc13e474b8cbe153422285830e960e6c3bc864d0b311de63bc874b18ee367c1d08dbc8f2b1e546bf83a11b491e561d283ab1af51d2e32f8795077a1d2c446864d1bad22363a58795077a4a643a58795077a22340ac8da4911b1d2c3ca83bd096e12943bc83fb088a274c0a28319060e0f840ac8dc90c5a2a840fc824d1a4208ac580474b8f2a0ef425b84a50ef20fec32f854d088a160c18c830718be1d2c63b86b90b3631bc0fc86d5049a17b23cac4b7094a1de41fd81450cbe1e546218c5b18d6315c31683e10e9630223cac4ad096e1034222879503f23dfa3cac145088a40cc3bc8319060e09343ca91252532223465f89d382b235fa446c1591a411e5625684b7081a1e54446814d190122361158cf08f2b02dc0b1830f062a274c0698f6f05da1a6c3448afb09d247ea3bcc65f02ce059422281a9002e051418c8307062a42b41dc803f049a1e5444682d115762b2c11587789577054c63e48038b06200c0699098911b051432f8445060e0c640b38165215a09343ca84ad096e10340b381650352005c01f888d19be4adc892814719f922360b381650352005c01f83ab01a63dbc6708803861e0c5485d912505d91e560b381650352005c01f90ad06de310c62d8c6b111a18b41158307062a0b44569874b8c9a31da222c1450632059418781671a6211146218c5b189e1d2c95c827918d609742b6862d157642b4625802504560a1c3ca8793214e200c7b490e29577316c62184b7061e129418a83fb18ae0e741f08c5f217644941798b2c8e974ae42228c4f18b6310c698814506320594183830f02ce09e4635825d0c5a1d2c85683b9049a312c1158aba8e97316c62184b7094a0fec62b83e114ca2d1c2cb8b508e4f05546a04445828a34c432f854d096e0c640b28307094a059c2228c8700961c9c3a583fb194a01b439f87ed1de641ac650474b8e4e1114643804b028a05940b390ad2572320c650806d21ea3bca393c445192634c41d083ab191e325c21f912525651116698857515f211143938d3d0756350421f912519aa051c679472795f234c42ba844525721c9c6d983ab1b9210fc892874a8e4f012c00d814504ba15b4779877b214e1c9c31690ec8e4f059c0b290ad04ae08ac0d844458736051432f84b7094a0fec699916122fe012c12e8ef30ef61df485387970e4e11141d08f4304ad11166bd8d1d0c5a1112393c16502ce069c00b803d239e193439383a11b3d473e1cd854d0b3145fe69e83a11a7145866d983a11b1d34ce32f854d0632059418381670b4e19042f5859d049a06e49544af9828a34c432f854d096e0c640b28307094a059c57c83fb1a6641ae2d386410bd609340d3801703724762699c01b02ca059c69981a7002e00f4835804b00da1d0439f907b0fda3bcc6d98d8f22c233aa835cd3302ce05940d38017007a36d666a814702aa33cc8928d409a67006c6998d3d1a72345c6a6cf4320d64852699c01b009601b43a0873f214e1fb47798d2d1e86363a57cc1451a62197c18c8165060e059c85683b9049a4ae4699804b15f134ce0b38165215a34cc57ccd3d1a9a345c316822b15f219346aa4d33803601b439f87ed02ce05948568ef31a5a08ac1048a549a6314ec0a28c9918c636ac6a28d3125723782698c04b003605940b3862d04ba3bcc3be877f0f2e44d4143806d04560e8469290ad1b0934360a98ce4997f006c8f04ca5803600846474095a1be0252641c01f0036320a3f4c5710b3114ee95c853b02ca059c3f490ad11f323e41d383ad1af523e662d839f18ad1fa629d81450fd2310c6358c4b0c5608ac8fa828d851a1dca3f4c16502ce0ebc1d383ad1af636946498db304ae18ac11591f50ee61e5c143825d1a7a06a43fe801719fa00fc0a38cde8e9733ac0a38d0c8a77051469886bb0a76325c6498635194914ee95c84b7094a059c0b2853b215a0fec0a28d310e961aec2c287e90c6a23e46bf83cb07c2302247cc1450d7634c429d87e90c6a473a3f4c16702ca42b46d28db31af618ac6da453b828a34c435d87e9258214ea3f4c1451a621d2c35d816502ce348412b8635257234b42b28e6d1a3a0edc47c87e9002d1d2e69881450d7645fc0b284a50966059c699853b1a42069c8568017007a113229dc74b0a76011c6e4840b197d34ce0a286bb1a6245fc9608d33036a33c60a68cf09a67197c0a28d310d76) (ReplayFast.packedGroup 6 0x1ad6025881c8a8f019c6d985650c5634f40258a4c86eb14f400e91ad0a7a46bc0368375081636cc8c28d5c86eb011c65d401d993a00742a3803b006e00e435a87270c6a0dd420587470a7a46bc8c2929c8e8f347466d853f1b1e15942c487f7214e43721bac03b00720dd468e8cb70a7e011c833806c86eb18d41ba81630f6241ec3a387f700da469c02380490ace32a466682e722451c9e64e801d0a8e00ec6ac910d01ca310c65946b5993a151c01b8005003a1ad4036804b0092335467981b50e4d1ad664e8547007200ec00e91350ff61ad429f90668d6b347468c8d170a7a18d42b485888a8f007464e801b02ca059c64186b507b60fdc2a387dd00da1d0439f907b0fda33948708d1d1a72069c3f5801700be32b23eec16502ce01140258017034e345a2a3cc9d003a1ad46418cd100360fdc1ed8741226a41ec3fd8ce521c2151c69c46b59906007464e816102ce02d411486b50fba1dd489a8cd180da012c02380e5195d1ad600d816702c202d412482291906346468b8635009615a43bc806d1a5a1cfc89a87ed0ff61fac8d38ce8803b3274033801b02c2059c00c8021003e00746418cd107ee456c05a83b70492348466984490d6a34ba674c40b195933466688d1c8faf02d412487d699cb0f6c1fb8d5d21c2356266fc16102ce337a670c2290169335e1fb8d7a995b05840b38cb719ae32b266fc0190042007c6ac8d1919af0fdc12480b499a308446334cbf998a32fc3954cc5895a0c3c18a84b30ce21b5437f4cbf8b4e1bc4321861e994315b477981d904c632ca64ec067103e01d264cd08b0da5319e01c8c66992f12dc256840c992715dc2cd465f807a197a647c0410cbd321e22086e098cf156412481cc94fb0e741d18daa828b05940b381448fd305940b38531002d1ca607780748cbf090c92a46498736455228cc39b2359006e6d78519003603bc64e45198036327453e803b0a3233143f48d2918ce007c023865f19063524394806d241245146f686491bb9197e3f48d2918ce007c6b48519198a011c32f806d0e7e1fb400d8c9d063229f401d830f1906352413b8209230e096c53183b91bb9320e0b281670352019400b4c7d8772474a53ec7e91a52362c2a5802d094a12dc1fc8519198a006c64e8a7d18ce0e84621c04723e129f618c830702c2059c01780f1049e02d23b8c54b005a1dc487147e9803632740b28167034e00e400b806300b21fa4633472998ce197e1d083ab1906362c6e28d09087e051c674451d80724ab228cc01b01ca327200dc51918ce006c66280870a3a016c3f4451d81da197a28cc01b198a021c621401b810e006c633805901ea197a00dc0870a3a006c0328074803702dc25b84ad081a147400d80870e5229f40fa81fd0a3234a46ee874120f6429c90a920f21ba362c6f8844919d129f683f80610fd114766a4804700fa021c6408ded0e52146487a851c8e5312dc25283fd075a0e846ee8d8b0aa247a4002865f0c9319248a6451d80fa011c6a48c811bda321c68481a1003612dc252808707fa0c3c18a85190e821cfc83d90a718fa096c6b4857b03b6447c28e8ddd0e52192407d8ce905d2323c69482031dbe29f41f08d8a991f12dc252808707fa48549078d8b1d4200fc8f44c879a92006c0238c830a321d0439f907b190e1fb40ed4c878a2e15a42b78ddd1bea20141dc91271b15320e1d683ab1bba44946e24c8184c615b47b64c7d8fda075263dc4e902fd310e02980eb0cbd2be601e92ac94b714e42c44a4d91f237e46bd49d39aba36cc7798d3c9157131c19386d2912701948a7481f819a03da3f4c14d1a11111603a8445019a311a3bcc25d22de3bca222cc5300ea01946278c4300fa011412d9108828b149c00b40bf8ad2475a044c04f23a901d62228089035205940b38c7d00ea05140448779115611140d48ca50cbe169c25b84a507f60c6418384b3049a207c4e980310fd217ac2aa845280eb111404481a902ca059c449814515f218d40448445035232943bc857d03de293418c8165060e059c00b8033049a296c73d8033017e01d452a4a5b8c6a0e7c30780bf14b52be632f8089096e129422281a9194a0fec3bc91d9028a293418c8165060e059c6c283e1002e00cc1268d2504564afa526c7790cbe22ac52691d91931293604488ab088a06a40b2816718fa06a46528c8f073e05940b3801700620c1c18a82d100ea29ca455c445115602223bcc44501121de4455c1a902ca059c449c073002d22368fa8887a3de1dca3bcc08906320c3c3bc48418aca46c240fcc930456095a05fcc97191d02266418307063232041268af9088a051432f830f04ee31ec04492a1017e1d54012822b108247d43b987750e9a1ebc40f8a952561207e2ab803513a601dc1c383db257600d466b8ca50aae0eec449881f0c863342420ccc104b6351240fc5a70bd2187c44d8635082a207c6f447559a2e096c65640bf9ed619044464089828a31ec187831904ee0c1c640824d0cbe12dc0b084ad149a221c420822b0122022468b8cad1156013c872840d017e1d543bf8cbf1a2e461c6924a4d95f2051463d830f063209dc1838c81049a111432f84b702ca12940b38ca507f6321c00b8ca1149a08ac68e839f1a4929360398a4c994312dc2568ca0994b05940b38035002d321e187831904ee11140b28167190e)) (q (ReplayFast.packedGroup 6 0x1412656c4c5251d32a608e817499430d0c3764c9d864e131c3ae903b02de48648224c9783ba443a645c4ef06a21bfa639c35301c2061a637d1c107f51f7e15d87de98d713dc1ab80d10e0620141f94c578e464222629c33102c2029c82584a302e9313e26f84c10a05312e09b8f129893132c28a4c47a19205f2621c40d09421452526c4e7025605f24e9c4e30d82141486287e10be640e441c80b702fd22a62818841a1861bb240ac34d1f05200e27d83570dfd1fae30590548fbf09e413e807f24191f76198915305a51f5e19881b722a6487a3d8c4c702e11e560b8876310561b4a3bfc48b0a291dc602e91008e8b1794371473d8e7a05fa1f9c35723750fb61f683f309711cce02b81ff1029197e78e84f107824684268842122e914ee2a883b923d20194417844589a20f3c8ac437580aa42ba1b8c489090e1204607428788ce1a8a0e5c01b003a090c2ac8307062a197c16a81ca836b018c0da40b1a322076200ec01b096e0c640b284ad061e059c00e83750e6611146298c5f0e8a311c62d828722ba315c1ce8771189e09dc12d80b106e222a429d801686e31d143b88287003605940b380b106e2069c3bf4371803a1ccc143801b0e8a1dc46298c47189e096c058838d061e0c6413b820906e11dfe1c68016816312dc25680b108191dc61ba87d719050a1e1ba801d0e66317c62d8c630752314c31a8745188e111400d816102ce1dc46418c4f04b641348c38c570efa0fdc3cb80b504520a1a3b8c445094a12cc3d84745803a1ccc3a2437586ea1cce02c872886eb00741ba839b076e315c1de8c630ee2320c22280371892314c62d86350e6621046354733803a11141ba8771190602940b28065035248dc00d839b076e315c1de8c630a7a006401c8c4b0e6631bc2aa85a71ae217aa3b8c3b718ae0ef46318c5318b618d41cd8c4f0ad241348d38c470fea1fb42058c4f0ad2314c635875584ba075a1bac01d088a039400e801b0eaa0dd46314755803a111400d915b11f20074222801b0eaa318c07283748eab007400d844518b6456c62b8c530c6a1d546418c4f01ca413462347558a7a00143aa87f7230a16246358567234a119c6394755a0f614f400c91548e671ccc89e474581ca11123a1c0ef04110dc60b2816710e2005a00ec01d003612dc256837100ea017c29dc77f08190dc607283710736006c00e83758aea153486d8c9686e33274072837519060dc40258047195d0dc6187837519060c6413b853b02ce05941b88017034e35e464e801d003645743a18745196e34e468e825b003e22a403683890e7e367c3f6918b229215bc6cb4745834e007400d915d06ea320c29d802100da1d0439f907b0fda1d143b883db205e0dcc3aa8e768ee30dd4641801d003645740d38745004201b439f87ed0a7605840b380b504521dc43aa81d48e8b05840b38d170e8a1e543b84371993a007400d915d06ea320c29d816102ce0114031877f0e86092405a83db0fba00841b847dd829a33e23bfc5750a9a19041c685988e871dfc3a18d7b13a60084955477f82c2059c6968d8f003e1dc403682290e8202d483d90b68e8705840b3862d0e8608a405a83db0e8a3bcc896877c8e8b345c69c801f253640ba3a1c7791a2e1dc469c453b8e8a0e6c3a1805f19660dd46418d350096007400d853b1ada3284131877d0ea61dfc8cb8c8a8eff45749638d588e8b1d0c02f8cb306ea320c69a804b003a006c3ee8d61077a14ec6b685491942322c3bf8cdf0e891f763a180630fb91d0e1ba801d003605940b38075002e337c8ae8d59258e1d0a3eec14f19ed1e561ed8ce08e8735640d391e71a3102c62ba800500ea0c6418780b1081609da1bac00500ea00dc1ba92c88e4f039403a454781a609da1bac00500ea007400d84b7095a15d43938375077a4a8c2a34375809615d401c803700760064002801b0f2a0dd43a18cd300da1dc43a0873f045241ec3f6902f1de60f6c7b58cea8e8700ec3ca804b0072006400d806d0e821cfc83d87ed1de61d0c80a83731a4237241ed877104523daa3a1c0390036145c2a581d91a5a0964058c0090a9a0c1c25285a70c8214d430f8cbf0bce02c42f447278036007439387430faf12cc252800500ea1ec601d803708991d0e2ba8005096e12b41de92a310061032393c01d000a01d401b8db48a8f0394206437599b605546dc8d7e803b019c00d8c9d003a0e6c8ad88f9003a327400d839b22b636141d08daa803b00743938d45009632746b283751b0a008400d816102ce1d0c002805f0a8e33040368d250e821cfc124907b0fda02d48a483db23991d0e00e8c9d02ca059c3a18d250e8f069c01c80168e873274393801d1a8a359402583751b0a0084036874120f61d0a393c01d193a320c01b8d0c8a8f0dd46c2854b004205840b3806d0ee21d04114907b1fa202d21bac01b02c2059c01d83f7016a08a41248d2506ea320c6a24375803e012c03687410e7e429c3f690e31de6145c6f087df0816330200ecc9d00ce006c0b08167003a0dd400c8021003e335c3eb4375803a32741ba85470f62320c01d8d7a8a8f32741ba8547190600ec01b80391ab2363c31587468a8f00741ba872702ca059c2a390ad04ae36cc6ae8d3d0a7e1ad22a3c5471ab11c9e022806500be35743938d3c8f6334f40258d5d08161c9e65d92ab0fd5) (q (ReplayFast.packedGroup 6 0x4c0e2e18c24a6030f3c30e840ca5ff154c2a782d6a5fb17cc05b827aa5f741e413d52f9891a108497bc37921194bd62aa85e8a5e7072416b52f18b021a92971c6f125c5495e1109256a5df07a4922805b04f54b5e71892d6a5db1ce431c52eb87aa4562974c4f30e0537de1998d69023e37da8f1d259068613a48f152e785a24b1c0e652858ab217a2377d2850ddd43ce36490f2a5cb1bc418f92e384e20baa30ac6150c3614d2970c10305a94b7e2a6859b25bb14a42f452db826604b400b52d980c209da96bc27b250607a400b4db58d8e36d296ac03700720b5a8d4c27d04ee15f40f84083810646a2969c47107e502be26c8333015d4b462108453089e12348ad52cf885212e2132d0390f1605e4132812503a60ba2966c6831ed14b2e0d381ad05a5486e20683d5243537de9638df705a14b263398f0e9fd713a41a19039206a3faa963c2d10aba0b52960c0630281494e1e7840d0c02494a8d8c34f2361353615c8d4ca57f40e467852b985a60c7c0d78215046534b608f8f6905ae0af469652b785a6156473b52b38416084c02b9098a563135c2ec86e4a55b489441b876b14994aae3618444a5471c4c3ec52a1810e16cc859529d8b6647aa94dc11905a94a6627a8186a52f161c31f529189f2458a947c57f0d414a162848836a4db0d2c3868366a4ab0cfc1a08a44a4730d2c91c5253881a181c29a928d0ab60fe2921c4b10946113291cc70d224d47562b891d4988f139c62351fb8c2247ea918c04b03b548b618982c9049d487e40190550af21caa90cc68319d543a68748366a42b1c243ec520d8afa187a900c4f70e021bfc3088d5ca3f7185c93f51f589d20d0c15c82eb23c244063448125220147c62f99258a08f0c9c82351ef8aee084a8f4d24123cf37e429a51e58c3a0a0287ec34309d243f492c5037868640da8f0c2b905d1363e02a8d8e9bdb0c9c6f651bb810e46ea3cac327098e1e52826d04d0f61477e0628f50a3b3163429a48239046166c8eac5730e05473e189824ca39b15cc35051c186824892163c2c7063d46ee28487b0a36f45bc02a8140a06f086c13b9063016e17cc81b8c7a8fbb07143ee4ead80ae3ab281bd03724b146c6099922ca35f13946794d3989b234e28d6c2930436454a8d1c353209134362eb8d0ca2a70d4c8a9502f866206dc15c902e9ad313546b4515d89e20d4434d915ca343130c1f186d2a32313648c94deda08e41140878deca2ff45bc0a0426d84da0baa409c4fb06ae204a8b7c2bb02060b428b0c69b0e0545763058702a2a7183c84a514f8d123282884c5f3221134a61988d2905a145262ee8250a28b156416c513d87aa18442d851358b661b541198f0f835e0b4a409c8131e1e35b2896c6d505ad449e305908aa21b13dc8b146e38bb21b8a884c0b722c5441601d844c8fbf0c2c18987dea203328487ed03702f93fae6508feb02f943d627c860f01c2458a876c1ad1be943763069054a1b707ac831509fa4b2427c63d50cd893a48c2864c6c9043e0c7a862c5f3016e465285dc5f30cad42de2dd8217046537c60598df0a15f0c4c16a508b89ee1c0206ec67319d5031606e80c4a0ef16cc367506b898e1b4a833c2b50f3938c606f8e308237059415d904881b7131c193904d02dd035606d80d4815f046c057504da0c24112819c7890ebd35262548d48a05f047c168501986f24a1280ac2550ca209327e8c06103dd3e0e2c881c50ac13dfe83b85c4822b045408d80169edb0c4c13c4d8b89a2362a7b5c37908013da619991049e270cc418982c70499204e866881300ba0fca787c275102601840c34ef386260c1418c81f29dbf0c4c18282d281ab035400b4ea1979604ac5074e7b857a19c273bc2d305aa00f40e64aff8b762bfa736c4c3098e266a6fcc3d50b6137d615d80169a7b13441bc8d3d089537c626c81749bdb19cc16c4d5d8d3235726f0c4d107f1372613c8dc904f937762bf86a49baf0d5436286990d2607ce82d81f3063d372602e81f09b8b182c27b835124861c0a6dcc1b7041936d615e831e8ac30df434285609b6734a416c47ff8ffe1dca6d7c31f20b6087c29a4d9f838a09426cbc0110281363e02983f29b170de41fc4d798106089a6b8c1c304a135b627d83570e0535a608f81749acb186429a4d5d8d2614d26acc423089535361a7831e9a93087c2d84d458072468a6a0c4e702f934f625783f89a730cc408f80b302e934d62dc92529a6706fc1094d3184361cea697ccc1039a00cc1e54d2d837e14d2694c31304a934962d5831e9a43180430385349a3b06dc1094d1789e21032686c3310526071410d824e8c07180c304853490230d044084d09864e4802682c04f21f933f636090c49903013c6404a5b8ad2296a67cc1f923bd33de1cf8e6c8a93013c2a44cf3868248e2637c3cf18dd14ee641853a98fb154463e4cf189ce4a42675c331243d33a60328f7e8303016c0c04ce580963c3a670c0252429337e02791488f370db43cd479986da1e6220fc36d083d0ade0d282b68e5b069439642198346086266dc323195932862748ca099af13b48b14cd589da31223d8c3270f61334e265919299a3015488547fd80c61ff2666c6b1203131ce27c8c72998301048db4cbf89b649b265dc3c7234132de032903299670d0c81c903509d232840be8689024a11ca657c4bd0826) (ReplayFast.packedGroup 6 0x135c1fc46f589c64ad428183430fc24afc5e8409789fa182c38680971bea377437a807727311bd6305870d2732182c27b840d07ae0f5425b84a1095e0abc8b187050b2e1bd432b83cb06fa48fc6e252c3824206f496193bea78b0cfc9cb529f834e06a41074dc58b6600740db8dc51ede4a7a9cfc1a7273d4f0e85482d6a77f04849d1c1bd00854e161c380090a6937d604b870d0c1613f46ee8df50ca60a7c9df938527454f0698d80b4a70b182c27b840d07ae0f5425084af071612341c683b71126182c386819d1ada4e1409093c0a70b182c27b938508a64d5c34288750a694efe30593bf2745120e2418be0a77f476c1c6838b09ee103425084af07aa0f5c6b680f507960dfc9df844f2783046443a8016a77f21d489b4df58c1613dc6ee840d07ae0f5425b84a1095e458c04b870d09fa37d437a860b273331ac0ce517f8aea45442cf912f0a4e114c090811909260e5400b46f58e0a1c341de83bf0cae03dc0ce8d6d22fe0cc411e86f4a2ff4e4c09080b49beb1c3438280971bba13f40ce860b09ee10341eb83d5096e128425791630d8a0d5c6b68c6b07e615fc1c683892732195c6fa928b0bde0cc46e2917ea73316448a88f1d089a03dc08c939902814ef64e88cdb12394eee05280169d5f0aec75753b9897e130449a53998d8a0ae41a887030d2635746d79398879314841e45105816a048488253b78aea45442cf85270d0a114409093a8a4ef138c93b817aa75742a49d553b58d0a0b4a9d9c0150a694ec621782d6a75f12fc26084bd133d4eb633e90d8a7571134167844aa753046400b437d87960de41be85eea74f1544225442f887210ba6e2c3311b894e9633e929a9b5f0cc46d753a398d6476a9d0c0d103394e7e0d48208a73b1d7466d539b867e2cea952d2a5003537d60d385591bea17ba8dec33123794e6600480b49beb0cc411d81c31be93716362835120b637129abc3510d264d5a6eec0d109fa025c386819c8deb44c437a84671bb9424e849817ca72f138c93b817ca2631b1415c9130a72b15942c4539186260c1416c52a980b601748f04097866635a40798096a4df12fc25e8a34812f13dc26a83331ad2047c382860b09fa4e448b180a1014e025c20684af07aa49bc9c98493072a119c23492a90e054e4e1db83bd08a6195c34285eea4df1134227921d0ab649ba954c30b05a204349545391866603946b4538f897e12f45f84ddd8e0636d46ee538da0b637d66fa831ea71711e45544f9f84be096c7cf4fc584c63f129c4c33f16513a1e74382311ea94e1e19f92b4a70b124c1c5840d0d4a12bc1db867d08a53bd672181531de94e0e7908e43028e3bd29c0c7bb0a0d4dfe26f845a9b2f002c6cb509fa06a40e410d8291069a427a9bec3cf015642ca94bc411252d4dee20684b908461852819d033249d32b604885bd19594de619f8a4ca5db4bb441a536d865e0d9a85fd0bf14e94d6626990d30dc1186e0f5861b04f540ce8198784a107420c8c950bfa6da4224155818f032a2e7c4ff8b2112ce0cfc85f8b70a0d70c9c3ae903b0f6241ac0439358a17f421c7bb8b97065e0cac5268ba115a242fc3b347658eca29329b6cb7105563ddc1a28303065e0cb4195818f173e2e8c4b389ff17424db4568454783ba151a9bbd05f0da54db67f5936ca6eb0794108537389b61caa9b8c54d20c9399e2ae86868023004415f8e66a6df05740af8924a6db20843d34df1866e37c2654c4d5066e02b4654410980c20422998c34d26614dae81c8a4c9f17098c7c5536982c2111209bc13718e54d9e21384b8a6cb13548ac466b8afe19aa9b1c5210ab24aca956c343255944061a681dd068613a464b910105d54d2683285a726914c0e57f8c27162216f461e4affa60616e457f5303a6062c3a3a2c3390e894d8619c831ea3b3164c8ec535f8ab2179a9aec35109ee19bc3088702a6b7173c2f08d5ca43f0d5c362816320b641f42e7921ea6b316cc128466f89ee14d46ae86170e050b16337842905894cbe147834706564cba9abc2c105d5467e24e919ea6ab10ac3385353a0c241aa9a8d039206a427a9a7c31521b14d3619585db0e26134c83e534b8be211ca99dc1a70352082a17ec2fd056a4cea9a4c5210c3d0a062f98280a0db0d1c836516186a245829a3c5750a694d1626b85d923254d0e38287eaa06740d46794cada49e40cc656534183ba417299fc1dd102a09ec971c31325c54cf61a681dd052a4cf43b588371942496434485f324cd4cf614a834309d231ec0be80b7024a4cf440a4f6d82f604949348c970de23db299ec313192d4a76307927084e7021c94e408384e6020a99dc2eb2673074c133533783d209da99ac2dd04ed4cce15f831e839f093c01c8553039d4cc681c90351fd60c4c84f532f843620b44188767213d4cb62a78450a657154c12853298c4a1b4a993d2f7095e435a132c33f04c920b619384c70eba40ec416509f8686427a992c03102454c8e2908686905b1ec441686d2a3bb1d740b7404180824772990c29d068e0d9a98fc54f0d0d4c76129824f0072434298dc039006e0b426b2c6131ac94c662cb8212a62f0cd495b86e4a62b0cd493f931385aa00f4169531182e6319c16b530f8e124222986c4e9068605f2985c3350d064c2626986e498f70d0c63d508d870604848465307806a1002982c60f22c5))))) (q (q (q (ReplayFast.packedGroup 6 0xb26858880523c1030627e871c8103020427e80c105924c2c26d83350daa4b2c1be80cd0192039408a817486fb0cd436a92cb0c9a030c07b817328160b542bf82bd25010b260ce84f901a203dc20687f107aa002496a927f0daa15d432b41f1815235a20c0c4f901a2458a060c4fd0102025c38e408183e216cc00e864d0102032406680d3016e063c38983290182025c0ca835d059217246bc8db506fa065410893b9016e0ca424381810b2248b21bec1a927990b262d9801d07924ebc164837d073210a42c8d0b10a7711c48f042c991260b2469993de88534f4c24390f0859739241cf8e5a8303084405b84870302478487842c9879216cc00e81ef213234cc15c8d250bdd07c60f8808101ca47aa0f8c6570aea020405b818f0e260ca404b81f10b2e16441c48ce9280a39dc33991d1065206541ae82eb090e4ebca0d86f50db2140c4e782c90fc507c632b8575010203341cc80c901a602dc0c787130652030404b80e5032a4edc9cf859323ce07c40de801708523abc0928131090e4ebc4ca9277139e246c16487e32842140a164c75d193a34b20f8c2d305a211249df93a883030604081800705764b9a040c32901824ff407b835d059616cc326801d01020f3c04d80a50b9217541fb8d17072e0f2c65b827b1995020616585b3003a19341ae819501ee4ff4061919f031e1c4c19480c1012e0f24a1182c9071244140f88081042107c69d7942307924ff42d9801d20b6021c9f693cf03e204f48f08a510a760c8c0b89353271514ee49b8913255a24c2164d3fd0186467c8ad82c8859703dc19486570aea03048cf80c327fa06541ae82cb0b26501498d85970a760e1c164453b81ee0ca432b857501821c4c8cf80c327fa06541ae82cb0b26501498d8597010e063c04b83cf22c645ec68b84dd0a76121ca06827b05d249742818dc90fc619cc3ae844f021e05b44a68eb79f123adc76c825d1d7d3e267cf8fc51f11497625f84c112f5372628187e30eba1b640b88c9d06462c5c58592ad13b91b6628187e3207624f44bd8439864a1b42165c65722a245ec164c44b089a441416581672839030627e80c11b921b6416480d125350b263268213037a34cc108929f0b66007406480cd01a60ca438985831ede4afc8768017084a04640728eaf05aa11a43fe925d059210e485186c927251b666e485b3003a030404b84fd24f2101438e86a7066a1b5436c917922b24b2c211849307164a0294dc0e51ad2067293ccdc90182034c06880b708ea025c194871311260d7491682b921624adc233857f227548b60ca93b921e350ac91689bb068649e26e4c09709fa4fa432b80c10192033427e83291b9216349cf85970b26124c2109405224a3abc00b931b2585372619486570182032406683bd27ca4fb429392ff0242005a696ccdb1469030604b84fd01864ff407b80c10c9a0ef48a3912527d213c468b8eaf065206541ae9163096e0f5c82d93c1057a37223f8c19d09f2458c20683d70169030632b80f727fa030c04b84fd21e24a7c1088d33042601942c181bd25361c7419a85c70daa4a0469682bd1cf6067416a84670fe2030294dc5b3003a0ca41ae82c901024a6c00b408181024a0c9f3831ea1e313f432b80f7233e025c633942d0e3a0cd436a93ed262e4b2c9f9931125aa0ae40ce90f12582477aa16c4fd0cae16cc00e80f727fa11d404b83290e26063c0ca835d27da416c9e7809b014a111400b838d09254f3e9fe85b3003a416c9f68087275e508c1e481f104f6332ca15831f0a060ae43f1875d207629449e792d7864605c26e4c4f121e2486c34292d483e307bc0f88dc926364b5aa15c4e109c62722a14c9bb0a06430c92c46ef8dde05c2a13d259150547d649b91f512254fc619193f0a84b17749be4397a71a36d41cb86f8a847002c00280b4a843141c270840f146d507e66d8ad89a9335242ed8656a83b020418f541b89c2138c26f8a3ea83317f41685417887a0b52a0ad0612495504e030910aa8231d743d880870662094c1898c9c8ec332743d883130ec10b2633e82c91a4a14d2a07d39f0b3d43c668b839521e13526198864d27ae352438e53fd895612d42064d498c8e467c2ba864d27fa35246ee540d80c60e62a05c3330ca2174c2e386d526224b2c73d82112813160c29a54079fd62082a02c1ad23cd500e6da8d20a803345c1cc51e786260af48f353ff844a16c28f4c535043e47a29fec5db0662194c2ba840d27ae12841ea8ddca7f719f416953c3a786114a9fcc4af0942113a9fbc32302dd4fd619a86e490832104282522ba4561f829f9c30b06020b4a9ebc1a727ad282626d86e4932b265459593871411265625f84c11329372618982b91b914a6e876929aa7e30c9c57853ef9ede08429f6c007057604649734d69866635a29f5c1a7035640529f4d30b0e394f9e15c9098a7cb15d42cf53e3884a3aba9d6c2bd27594f861d38fd6a7bf1b242f7437d87960df41bf86c90b564e326a6c1631a994f762ed930aa7b732743f153d99ca23cb40a38efca7af06ac12753d58ab217ba9e9c2110cae0f2484c53d18b6600729e7c973249625ea9e6c58325194f2e1a192b49d2f08b41158e96a793053479653c78a9e154c1695399a0e61b4295fc345068e3dba916ca6d270e27226fac3312459377619a927f0dc922a627088a89b8b) (ReplayFast.packedGroup 6 0x6860ea81d7034245ac2bf92790ea5068622c81d5073612ac2588059034211cc8d280e927f9068622c81d703aa08040fb805900660c6c25a83170962069c07780e9010a005c07c810d087e06846cd8d3b1ab6324465c856723ad06861b4839f19fe34fc64a8cbd00a2447c0d0802700fa45c23aac6b11c0511660ea839b03ee0c4418b8055100a0bac22c8469225246949fe47538ea6360c1cf8da88ea70e8c1d48d7c88b307541cd880503ae48ac0ea839b100a075c10283a91fed0dd63588dba83af08041028d6703ee351c0eb837501d20c5c18882e9063609dc9fe86c90d8e128c0d3857b24f214d46d68d890ab245ec6ef83df1659075e10281f71a8e075c3be875308b203a4661804f01de465c64d4459840208146b381f71a8e0dd612e845883af08140fb8d4703aa0e6c4028de70ade08046b38cdf03ae330c12e840b1bc5075655d820506ea1fb40fb8d470402359c3aa8cc304b6013c0ea4755840a07dc1008abb1ace0dd43f68d470816378c2b687549657128c258929488b311646f14abb86ea1fb41008cd915762cac8c38569223e32ac0eb825d0816343a595cabb03ee33d418b831105d2080466c831b1aa215ec13c8d4f1aa60efc595825f199d354636486c7034e14d42ae8d509aa705446a14abb957601dc4024ccf81d232c255dc1f704020dd466c87ed157648b48c386b1199d2aee18b831103ee0bac100831b1aa62aec03b8b2a9aa707dc1008cd90d62354c12e840b1bf544a62349128a2ab1ac46bb4cd98d6235dc35d916b1ac50dd610082050f520dd46b386b71ae61aec6b1843d1ab614f48aa8441005633621bac1f70fea48841ba52798d921b1c0d3855f0a690dd610281f704021b2425a831d0956128c25881a724f20dd46f3866b22d64a562ae844a86eb08140fb82010d921b1c1888317034e1a2417583750a6a15743568de488b3096c2058cc286eb351c18d83110af609e46f1825d16560e3c1df8b2f1b8611640ab8d0706ea339a93ccd470d920c6c25a86c7063a12ac18884a3062e069c2af83bb0cd614d4175857b04f2378c12e8b2aa4431b2425a831d0956128c0d391850abe19ac91051858d9212d4363831d0956128c0d392790cd614d42bd91850d62366a8c2d1850d6237ea93cc5590aba49742b48d518d6e354292ec81b24af1adc6f9522d8d62354a910c6bb0d6e4884915c6b11ba9488621e921d8d6237f2909c22d21c547d6027825b016139f61168e7ca3cf156c69651d1882616e413a51c98c4a169411885c4a307472422940b18ad202c28c0c313266945fe2fa8cfca20b0c942dd8274a1ef0cac41650ab879e42aa878c54b252943a602a880aa1870534795503d8e9a1df2784cf091cc2055c70e4f0982b2054c7845015815210027e2c24119813e7e025806c9ef7138c28290c319413b6625784a108953abe25385149d570ca49f983669cef03bc200484189c22102736c32b21d137262578de09a9303cc2004d33890e141a696c4c9091640f2692c4c709fe41cc8224ce9a516179c36491828fbf0af430a87de99971ce43f34c99865e1c4c3714ab38b9a484a541c5df0cfe1b92528c3432449274e38490868f471b0410b87a319e526ee26f84790a05265602e92928fe30d0445447dd81e635a237ac453089e0edc8ad4601897e39b2014c029241d172e06c925685870b0c9aa45c9863200742d9830704a50e5e00f825686fb0d0c4e942c98662488202dc05b1d5509d625f8c9881070dfc9f1801681030204060808127ba025c27e871d01020aa404186471a3a190c30086070c1e17cc04b818f04ea02ac9d7835d0592121ca15837d23ea140c85887e10fc61a2481a94110dd22aca164c6471a3a183c4494275831e347419893d701ee094412980b7019a146c1ae81c3038a121c1898331245a14d41cb90fa8107020404180c1814e35a2041c0810552020c27e80970e26352407282748107020c04b80c084eb4e8407b40838106039404180cd04ea020415483310c9a4f5c1e480c904a2094c0e183130aea005c16491e8872f42c48f0866725c10b2619893a484eb020c04082a91ef64ebc07280810552347406480cd01a602dc19893eb04ea224c04082a906ba195c68e818f0662025c876801705920e2c9d292408593121c16490f084eb020419881c3202a0c4c09082d081070204154833127fa03dc1ae80a30132020c32b93d70aea0f24a0291e904ea19f4675427581020aa49fe80f706ba028c04c80830cae15d419893d701564874061919f09fa09d41cb43c98a9e1f721cbc44b0d0a19f48f44275877a45fa041c3310b66172c2eb823d003a0e5a040c0810c864c2c040864b0c8e025c27e83c9042234cc2e486f50106034427e819d04ea0334325860106520d1407280751b6a43da37ac1950e391726040864b01ee0f243238213037a34cc108929f012e13f42e4871c8db305c44d445c98c1e3d3c194835d1906500a1e4c4fd012e0f2438e456189c248ac281442988d250321e4c08108160f241ae8195031e0ca4040864b0c1e191c32185f3012e03dc7a78893071a0e249dc856108520f2a2b0d41b08ea140c9f687e1027a40d48f09427137510a601d8cc12302004c0b38db50ac234821e4c35d032a063c040860f0be6025c44982c9090e4ee41bed42b28522a0a040c0810ca20ac404b930b0181)) (q (ReplayFast.packedGroup 6 0x15ec29a424180b200cc024824081e300ac06b8c5d00921b2418d86c70622069c6ef8d8918ce156467d8c9b0ace14d46b383e11a8e15ec6f1827901c70974532402b88e200ac07880e31b1203a466180f501de359c8408c9a81c70164019804901c6364412081a70d8e1b242bd8b2b0a691abe83f826b84d64ff2071c0d707be18bc2d98c5d00921b2436384a30962069c07a80e30af614d42ae844b00b2128c25883bf0b8b202c2294241877e01e2078c02b0d921b1c0d38c6518da15ec67f402b81ae11c40158c6518b203c462a8241188a2a543d687c10c4a342a120c5f301ce4ff2078c0d7005631641ef86250be616cc62e80490506038e32b8aa08057035c31285f30b663174238804901e200ac141865701c60f7c55040e3850614e431285f306360c4412080e304fa32e444991f51a75090614185b306360c241298c9107c608bc580402b81ae17cc62e8471005614842ae82410b8a016425a839901d6345a2e2c02b0aba0efc66e42418c4a17cc2d984a30962356c32b83df18120efc225402b81e200cc06b86250be616cc62e847100921b2436381a70a6a073401582411ab6195c1ef838b181100ae0d3802b08b31ac469f402b806601240e682290956069c25186c9096a0c74335853900b2035c1ef85c510021ebc54a91b5194e00ac3578c9518fe0efc40540f18066035c31285a50b6611c40248d890a860f7c6978d6701e207346a2822908b2326a078c5b301ae18946c483df1a5e359c02c803300920c6c18b84b1034e157466e83bf18ea005c07892469a5f17cc62e8471094612c4141865718120efc94a847118ba302414185f300920c440d385671a5e351c831825d16a102c602580b09b9b05646e64db7809646fa06bcd111b5a035c6888dad0d9212d418e84ab0946069c2ae866b06e9366e36486c327a911667bf84589aa71b24361935e9a170f8c20c4cfb8d921b0c2ac82430bdd33be1b2871a88b3009c22c4a818d120c4418b82eb150132563558c951ba1338e64a8cdd8962128c2254c95809247cc9214c5d809212d425183fb18ce0fe228bcc5d215111c61cd84711036145a63ad13310160432638c25d14d1206e024912a88e311c4688839b103636248548c5d059f34440d3855f0ace351c02482cf1981317602484b50946323c7e283fc808301241848041062e450a40dc471075e1fec35884ab034e128c36484b5063a157c335804900820c2418b91431ba91fee36386c51b061ac46fe8d9a8b8b169431185c48a2f069c2388c590abe12ac25186c9096a0c743358c751a22319462e83a918c210f43558c70840331b4628831b062209e41008c5488e311c41cf83a7073601248958c5c88e3012468887c318ca0e6c895420184ba297a0d0d079255e32da024c1a1040207e4024858324f211c428b8c650f870e846d64517874e3252238cc591a163622024c1a70402159c2ae804903f236b406bc6b71b6d01260d38201009215742b34049a2e208040fa81f9034e11c428b85830ace49e429b81c1037e035c024862f0b121fdc83d86a9029a33ea024cd891a0e00841ef8049254d035e03280d719c6447c677863319ba1f0c3fd881b1aa533be8aa8d6699bb10641ef815319b9338e0328ce301af128c2588103002e112c18d84b508d2442c2f880d71e351aa601091b48a2f08040d385170abe159a28bc51708e245c410081f50d5215646c68d6b19de4972354c201034e159e36486c72811145e10081f90d921b1c0d38ddf0b06145a238d171040207d40fc86c90d8e069c2b1927908e2159c28b8dde8acf08040fc81f522e2158c93c81a708e21b2436392570a2f156429a447188e218cc3178d6688e3145c6c485671b36053467d84710d51145e28b802107be4af28b8c20103f2068436486c7034e31942c18cff8a6a157467f5143887e505a894c6350c5235ba88fc46b1fed1aa636386c50b020b9c3544ff78d8e1b142c0869e99df1fdc83d8cee9f3f1b1c362928e9ccf31741d48c609bfb15fc233869e9aaf16248be8f9e99bf189c3bc42cfa4f215ec6f182290096359c3bc862d1b5908066888cdf04021b2436386c5034e0b3c29a855d1bca355c238869e9aaf1ab46f342cf8afe0b3a6a8c1591b850b3e66f8d111aa2379c36386c30d5a379473382cf1aa7054c6734d11834e34426a8ccdf0342069c6328d118aa633b267ac46b0d3d33b636486c7268d337e1008ced03421aec630846919be1b1c3628cf49a170eb46be4cef8a7a0e9c8a14ced99da080436386c30d8a1aec35886b71a22399c16792431a16054c6774d3f8d9212d418e84ab094619ac6cd4d118d8e1b146e88dfd1a1711ac67ac57f0d3d33b667a8ced1a16343e35d86b71ba1342e2248ce382b2054c6714ced99ea10f421f86b702a633b267accf5087a068467fc6b718e133d60d086bb18c1337e3588c7499571ac421b445987ca0dca100c201040611646558abb0d62116266ccd4f0c96355a667c14d1a1532ae10181a10d62319264ac39f18b911661008203062e0c4417481a10d8e1b1422c928f18e9116664a857f08b1325636486c70d8a069c29a855d157632ac3548467192932ae35b8dfc992b1b1c25586c509621a842394abb829a341a22cc14d1a2108060d082110aea069c0d082110aa61b24363853483af1b0c36285130e31075636386c52399) (q (ReplayFast.packedGroup 6 0xc4418b91a18d120bac53d51858842122c22550a1a226428a03fc253049e01fc850517d869a086c15c904b0236059c2e4931b002e4aa499b517186964ba2899c313060a0b42446c22b1119433e04d93ba81430284867512b8ab20f0a894c51d00e9448600391209d3b3a748948e9307be3a32894c3e307ca3f5a74ecff31d3a0f847f050f184364252875c2b91fd543869ee8720a1bf086c148827ca12b0d4c84a50cb89f6409a840c7e10a0d41fe24387f0a0eb0d149084cf389c233ca7c5c34122fd352e1a58d4a9d833b047c58fd4a0d30d1c1479062a0c3029c12642ad855a3dda818c10f02dd409e38490caa04b0d0c5264fc5897e10e27dcc36504251e8e1a087a29eff0d2c37e4f1b81a609ea774c0b7279537f6118822b1f7137ee39a86d29be700ac12b822d1abd364618d8d909bdf121c2b04de388820b426eac3291eed37361168e809b7713843744db7a6ee4962393c0ed0e4d368e6d186b70d5a409a6d1d0310d6240926cdc2a11a39365605590a49b2300ac1274d77868615826b9d2731fd1355e043816c9aa741d466d4cad864632b26a5c32f0e120d9a644c28f1911351626b85e89a7f054c7744d3b86520d9a697c47b02564e5a671c35519c5344604b91269a174e743f14d09860a49b267fc3390bb61b7a67dc709217d33de38985db24bd338e306827c99bf085c1428d0899bb1364054817499b30cec0ba4ccf865248ca663cfdd07ca3a62655c2b9194f0d141744ca3816e05ea64ac3410ac1324626684ef0e0e1452647c28f20d132261a390ea98ff15149094c7581d23b2a638c351267d31b6077825098cf08ac74e4c5da70220a262cc18b0275314627984b8988b0ca49364c09805a43c2595c0ef1d191aa6354904696030ae4198923c9543505466d47f5a0761fd44554a93834606943c147a5898e1e944554a818e7218da532c32914b70ae464e481d854606dc128481b816e33c23fdc75d0fc634ca3fac5b328211eb60ab90468f53121c2814797864e1ad63ae903b0d5f46843d846a9a0c222aa2afc673021e036a2a1c6c5088914e604387948a2f03d407784719d26095c1158fb488b3169c2d5827c86e7148429485ea80db0e6c2a685a2808f011c1d6806c859f0c942dd84bf0da50a2e2aa86d5222109e6115802507c606cc86f92ba840308bc66f4049a3861132020c57f226d00ae02080491b5200ac93c86b30d7636ec2b98dac81cf1aec6f540d78d76371a058c6b10d763752024c04900560eec40d4049805649e42af80490d9212d418e84ab0622128c18b81a70162035c2b3866b0af6038e175820081af00ac93c8583016200ac16780b1005649e40248cc10452157c36484b5063a12ac25181a70cd615ec894922d00961ac46bb87791bf502c6058802b0abe012436484b5063a12ac25181a7191e34443358cab1bbd02c601592790abe01240d385b30162035c68880e318ca18bc62a831b0622159c2bd8c510cae31b413c8c7081c701240158cc10b660c6c18480d704a601240158cc1077602ac85440d79a2200ac28b80b1076e0eec63086bb18c902c62d9802b24f202c406b838b0a2d035e01592791a2215ec32b40b1808200ac93c80d70c4a038c2bd80b081c715c46e640d78056012406b855f034e344436484b5063a12ac25185670cd62a046f340d7805649e4317838b08e2012454c4041808200aa058c62f0c4a378a015c0490162224c03286af034e02c42b3853701c6344401580d708e2039c6c48d6700420f7c1b986332365039e0d380b10ace1574024889304b2038c01580d701ce0a2c35b8d7285171aa43d687970c5e0a2a073c1a70162159c2ae86b71b2902c60718d110056035c23880b101ce18bc29c84591ab634ec8fa804b197220742058d9088b3035c07184710056344405880e70c5e1aa483d87f714b6461469b40b181c6344401580d708e202c4073cd891a8e00842a183df00964a9a058c0e30056035c23880490d921b14317853908b234ec52d80b10fea09643f686b507c632446a280e70a4232e46728d910c3e192c6d146b59a2200ac0338c5d08e2012454983cb08ea1fea22cc4710056038c06b862f0d5241ec3fb8a5b07be31740248aa1234e159466c42418ad218d46ab40e38482069c36386c901c637bc2bd85350aba344492b8dde81c70904024831b062217cc0718d4b1126295c12080e31a96012444985f304d5038e12080d701c636341f08c9f1a22377c29e802b004211c40259209103a331c0738d6a8483038c688802b01ae317423880490d8e069c633855919f6354c6cd92410ace15ec12083e11936328c6468c890a7a1ad2120c1a70ab2344422c8d8881c73174024831b0622069c1208d8d14ca156467d85f30ace356c13c80e31a750906688802b18ba11c436381a7004209046ef855919f6354c6cd92410ace359c2b1857b1a8e378c12e8db6848300ac01080671a22035c12083cb18ba11c429e90e10f5241ec3f687f71656354c580862127292cae0158b2b1a9615a49184b2b8056069c2b3855d1be61aac21b911f199d090662e847100922a4a078c3df152500ae68880d718ba012401580f1048231a462c8c671aa62c0462286210aca33da120c24119c52c0606b8c5d00921b2436381a718ce15646a985350c42158c2bd8cf71945299636486c7034e36346c885591003) (ReplayFast.packedGroup 6 0x41f42d3872a81f3169c40040f18eb62084073c7b11156021c2d98cd281c702dc2f98cd681af138c8498500809713dc1ea86110819007e2b4804b03b614fc00f901f0ef502c614f827a80a700d402c83bb073211141c34041862e1b1418880410162014c40282e9050d014e06b805301f202c407680e90816038c1d6837481c700ac2c2820b062e0c4407140d78082039c06b80530162010407c858501ce00ac18d86c70622082c13b80f10342083c69b8cb104be075c6a7420f8d8e083c65a826303ae35ba107c6c718f2075e233918a834303e43618a6b0d8a29b4344804108ea039c35b81a10a26299a0d0c4bf09c222a428182f5273103c618d831104ee00ac2c2820b062e0bac078843d245a297c8aa825b19720e7c65e4053816203e42c2802b00a6466410740538082039c0d080b106220c5c8d086c501622a74270804108ea1b0c54d84bf0a061f8481a805306360c443f886e90502298a029c0f901621614073802b00a6083c0eb83651509075e36280f9016216140158053041e2a743618a9b008211d4073831b061203941268a5504f20c942d980eb0343144c54b40eb897e13846fd405381f202c42c2802b06120c5c02980eb0416202c32940f18d6e487206bc51306ca1a9a058c04101ce02c418b8cb708ce0c442c1842905da3dbc0d086c30d8a035c2c18cb7062e0c44214846705da3dbc18d8a5681af0a5414c871a81630c5c65b84670622160c21482ed1ede183c0eb404181f21b2406b81a901e202c40208d0e83db1c7c17681ec84d7040c89f40f181e2035c0d480f907f2360c2b385c50f7e02c44028d03029a31841358d631b5218d420c8d0f07be15546e345c58056348c016853f203d0fe635d80f881e303e406b80f10ce6343a078c6bb1ba21d4c0d4855b0acd035e07c85c5190a035c07c85c501e10906822905f194103c601586bb18c2358c6918d430a7e007c1208da881af03e42c2802b0b8a083c07386a10e4a194406b84b50946343c35d84491b52360c1fc80f08e4b039c1b286c50d861c6c07346a181f2161401585c5041e0c2418b865385a229ca2e2c0f5005603e42c2820b06120c5c2e2805521d201e416880350ea629ca2e2c311062e0ba47cf80b083ab07542e28acd0b722b4a2e2c5c30b762e420eacb9315aa16f45d240f981f2075407386530d861b1467741d581f2039c01586c906361b1c18481d50d4217140eb864d049e1d34399872500560c6c184824f14e6293c3aa83a10ee608b48a88d1e8ee745446c6473398aa1ccc6af474da73e4762399ca73074245446ad4725989a293a2e2c6c30d8e1a8498f84a309624e9c2e246a186120c5c9e385c599da14b4a0742798056171468d8c8d046235aa0eac0f901ce1b2436384a30962075413c86a1035215dc0ff853521d2154422646a181ce075435083170622201417546a1896a12ac36186c50d421c64323915e8d431b2436386c30d8a1a8402a80790336064438d813b0b1a164c9d946a18322448a13cc05501de00ac25a830909461b0c36283170962144c0eb8de30e3a193416983fd1976114c0188279020617c467a8c5883ab039c25a81d503ae191c2ba805901d2500213cc05703fe202a0eac4b509560c4418b827903aa0ba40ff88932492168213cc4ab096211cc78e41b18c9a17a207cc0e700560c2418b8cc90f861a8410580f905a203bc673802b1a4e359c18d84b5061212ac25186c30d8a12c464d824d20e208ac56a8ad71276055c0a484c71b86341c289911f15a2379c27085030fc640ec356904481f31f0c01586a10416015c99d8d67006200ac693819f063612d407480ef1986021464d8dad04f201f400b80250456377c07c81030362341c3b78773009a1d3439292bb06d20f6c7f68d888d431a8453987330f851a863e186a10e6701640158309062e202c16846a18d8e0c4436283170e66362454c8abb100a15fc17486a095770c4418b82eb14dd2a661888317196e36b41ce8dc308d206823e1c02b06120c5c632821315320b4c53987c30e67359c0158d270e66293c116822b193d2a66015821318ca359c6d68d2b15322aec8d38de6953321e425a84ab0ace224c2aa92491bbe18cc54c4cc98056349c07a8c65003e33246a3804b19c22aec6f3914b0ef6429c9078de51b5a34ae1d583a11b8610f46c447c38f86362255dc8051575338607a8cc90056083c1888317234e379c40282e914f533266328abb18ca32dc2348d508f5733843d5920684d707ec8e3826a993f326c8ad8dde8ff3012c3fc4c859cce0eb41d78da884d709ac4494c79896a12ac25184b104b63322626c02b189a08b463447559be636c22e2c02b0eaa17146954755845a08ac64f473380560c6c184824d22b63642359c643269117161178c8481cf171407381d51c061ab43598e011bc6376a073c02b0d8e0c2436186c5062e37ac07386b70eaa376c70091110d41171639985830b8a31e40a681591a2a10a46ed473386220c5c175880505d1171602c91b5237e470c25184b11bc633d439981ff0b8933d636383110d8a0c5c17582e90ae633d26f1c02b0d8e0c2436183171bc5470e8df91b500560c2436386c3062e470c6f1cde3263d470e0ea8e030d5a3802888c5211bc644428dfd1b522d61d546f551b59bb646d40a88d14a36b376c40286b31c0546ce290869ea34f)))) (q (q (ReplayFast.packedGroup 6 0x1084245847289630cd42584cef86a6230a1c2d113070a051206fc1df01be09ea673c65b0b4e1972670cfa10daa3e8a171c2e305ba0c7a001c04d00fa000a66cc2bf24c1332e2a985750782167a63fc521070d221e63f822d110d33262228cb69987108c8554cbd8ce6413265cc29320b1282619d8a08996b153c2a686dc996300cc8fc47ff87c615140d987ff2391329e0b292370b91327e0a4816e99374b6c639453f869a086c13b81e90d860ce429f923702ca4cca29fc3390d860d3410d85c9216a14fa646cdfd1d0932162ec901498f30d4497141db8056076a0ebc4d303ad31960b191a286170c2c8c04547869a151a536c28514d931660158cf891930aa4464488b8672222a3bfc4c90efd315626481b089431c142504c4d8c824dc2255c35509552aee1a290b0956713248c2426b806e09aa541c4d715050c6e186831a92f31c7c4bc43098612364217ec02b1a350be617c82fc802305940084a9b89e2486a54ccd2123d1151e14b85468cdf0d443374a978a9a4d8a539c009262929b619290b6879315341e44a638672487a52bc35124010c6e18d8ef294ab11140b38165072a433c00b838321c9293e279890f865e0d2c35048ff858219c2350c7090d42409a47ec4f126091b8e38286e291e3430430e87251ab9234e212844c85031c1c140489d86722272464c0ab229109e614182791dc6096c7d548c38d864d8245fcccb195d22ee1aa831e91670cdc830409598f6097c92c4025804a02548714845908a004a44ec5db27ad222e0d581a71115226e1a3828f1089222e2f2825490e717d487e447788ee313a3aac6730ea9217e169855f05a121760c8813c907f13bc41f485b8b664df2421c4c9091613bc3858514907f1c2c62441ad82c606b2400cc7b25fa49623efc0d118951dfe275877e8f87138c243877b897e140a3aac10f1a591ca6131825f1f0d06b6362835720b5060e9cf8013030601dc46b418380261ca4092939f001e0e6c03381a9002a06b40d38489030604ec42f880505d60c041a888f1261a1da43ac815b021e0b4445741838736060c40281a9035a0bac464472983521ca417788c88e6b136c66c4729a67606a40d688c905d21d5434d834f0d1216140d388f110be12246509035102e1af433993f3115d12c634182d2802712c40098345060206b40d382d305a21a0c087867311a6047c3bd4687864a16ec20a82748963004c1a288ac84f317cc760825f04ba3ae20d8c49122d1004e0d880130d8622fc00981b104f2063c36288bb1186217425f848706864e5c45681250f8509e60d880130082149c29986c30d0e128c25884910fbe113a0d8c73500260c2436185310a4e06b40d38729273e0d9c16982d1036219cc087811f01de09e444e80db107d1cd699d872980260c2436181ad034e220c0ca82d305a2157c41e432d9086227444d85b91129004e0d581ad065a0cbc18f801d0b664c2c19687730012004c00781ab035a0cbc18f8075016a3264252801d0b661b9425b852d0e52485c1bc8dc48e5306ac0d6832d065e0c7c007807501de2002196c7350e520cb4194888a865b1cd419687289087210c48785bd11fd210e2e185bb11f91ca60d5800f035a1ca418f432d86c61cd419680ef034e210c6e68e891087069c118822f1ebd1cd65278367035606b41b1831f001e01d4043816102c64e7c0cd885b107a220c3d8887f09c6131c3ae87e30f510cb600e905b149e21cc1968329108622fc03b818f0336131c459885d1176121427187351155293e0d481a7041221ce1948872908b06ac0d6832b27ae4f4418f4801a53e21ca3efc009002a066409140e78eba40ec07347c3835206b465347ab808242aa3bdc0db10891dce0b086c30676416a3aac52d035214cc0d682e905de0d4434f47018e4241f22d8c69b218112862e384a10e021274254907d060a16c2250c301061a41f425085b08ea7357485e451d8d2e0fe225ac34d043609f40b08337063e0afc1608501013a02b400b44ab8c1a1c0a1e1c1dd216101960b28167002e1c9c9444039868e0ca410d84b500720c542e482d100ca147206cc0d91c46054c77340d982920534709405d84fa0f0c13b403980ba12d41a3832906ce00e406c824922590366985803980ba0d1c25590490652416c10d80d90e76071401c87de81b3017405584b500ba092416b855501b20d1c2f380e508b11cce9568bdc81b301741a3821b065236d4255905b1a1a180c072883880bb12ac82583472092086c1949053049a070c02e90ed01b246a202ec329043609341a384ab23fa15646da905b0c2a20e402e9068896b086c2558329068e12d478985c9063d019602f806504ed12d61a3821b096a1cec19484ab036e4f5c8be80e520f209da25ac21b068e12d407282770a9a12ac2d9801d209641e40778d1c896b0d1c25585b3003a4124194905b006e1f7a255c329068e0d9c0cd84b509561b0c36292490e311cae2648379210a1244257844c8e4b088c559471f832a2eca353c61d10711a860d086fe8ca71a5c34885348b8b11ec6274567a5a64302280c21b0a0114fe10d90df0522140613b9059225609321fcc4f30df50dd6266916886231d7481d904720a21b42143c707066a1b82140c4ef099a1bfc0d08700848f185c3088534841f0e843d541db8476091c18f41d78d064b4498541a18af2) (q (ReplayFast.packedGroup 6 0x120422d8a9a89871b9c26188c51096047c45844c38dce231435f815f06da0dac479834309861e7c3b38a4d1501130e42584cf0922130c46f872b203220849b588e28e57212c39588df06f24bdc0598451095e22443398d8b064a41da52ad2ad14a92a6602c80168e571cac46f48c58d7e057c1b6836b098e0c9c3e2879f0eb620843b390470da219cc462814911ab4c3447948c5821e052498688c5199e2352373ca990dcd32360a4817c9533131c35f8a991537057c1b6836b09ce12043cf87cd11d12a663878a818712238a373c6e7032e23c252bc5b3191d29561c48852949f16e445548f190961c3c42c47a58b721e9222dc8f108b5243e27388e911e31f443b6902491db066442948e986da04ac22e48e5865243e246ec2a50376164c10948d78cfa02f206ac0d5030d22fe2a28f4e915f4f8c293474784360c0c15f824f0e8e32e2456d039206a025224ac36b06da1e7a22dc497092a1a3c22d4275864e09d2452c4d101b6411408788292376472a44ec5cd0179226e19b80a71971225602f882e911f1334372488b9d2e3232442c4d310dd1a861a5832f09ae1a82441c1571c2122061aa829120c521fe067827a90f72a04413487983ee32c229fc5550b5202f2004c0090a7d21d60048ca68d43002435048718012243a437c009149d212600488f0908b002464d483d801229523a9c0090ea503e600480f8848f002412346538012194a0d0c00903410a060048280896b002425a407f801201fa050c00901411fe600490ce888700242214773801233b2041c00901051d160048a988e8700246ee474180124d6208ac00902291cfe00493728db700249bd466b801219aa36bc00926b519be00492da8c2b0024337460380124d722a4c0090c2915160048d648a6b00248fd45338012494a298c009153514b60048d208a4f00248ef44ad8012295a1afc0091c61031600480c481ab002406a435b801235721acc00924810cb60048602851b0024652426f80124a1a134c009250108c6004928c841f002493f41ab801242420d4c009246d016e004805a834f002489b41838012434a05ec0090a69005e0048016812f076c0e6405180a2452a036cf4304560a32009c5b32175003e0a581551c3d00260368013001206a40d38743001d01b64578013035600240c190530352069c3a1401f868209a200ac0970fd5004e00480150d8621d4009884511361b5c44e833d069621c40cd887b1102221443f84bd082645fa00ac875110600240d581a70026003c1958087049e16cc0ca87951079003e00481ab034e459c00940098a62149c6a1801501ea03cc076801f05560a8c004800f04de17aa007c1a7080202f446e8401034e349c69b800f07c60f7c748400f9dc239a47518fef009e083a004c01f05460aac00a8d430a62149c004800f0bd60e1c62a806d065a2394804406d8a4e003c00a8d43003e0a8c29885eb01ea134c36e8449087a3c22007c0f31d62007c00782ab11ad003e00f829701da03cc07a80151a8614c42968527001e14cc1cd804104624e141e784d12802464c30f84f7073211141878dbd18ee1bfc1d6806d1bd108c600f82a301da03cc07a80151a8614c429382311a9209be6a290a2846314c429381a70bd602f41378fef1d923d94748854504620f8c012c07d004909be0d383a11c6a381c69583e1112902f674c82571da63f74804807d0a9608c46638024803f03d400a8d430a5a149c004801f017a0e1c2ce887903673fa46b99001074e396205ec01501e6350c440801f04de21ec07680f5050606a41cd835910fe104c7cd8e991da639643fc804f00fa15243a0873f214e1d3c0d980bd0c76138c45f4359802a3152137c87b034e095c208841310f2315443f401f9a8603cc07a80150a5a149c0d383cf003e095c71a826f07360eb42ce8f8084df435c43c401f81e6350c2988527003e21d41ac835f054e34742f49192803f09bc6a180f301ea00540d486c30e8a135c15990a306b20d7c82d8d5518ee453400f8de884df0a6c43a401586ca03cc00a835b09ae0f3c6a1919310ea0a5c256887506b6005426b90a301ea03b4296853104de0f3c007940107724a7a256c0ed0d861b6c82d84ad02c61dcc298852d081a187c383819c8daf02ac445435b86b6353c00a85270a62350c2f480f323d50d86054919086b700546a182830a62149c14d82ab054e0d841ad8195110221bc44188710bd2347441e85bb064a085c8c988ab010e446200ac365002a350c36b81970e451b5e00a8d4f050621d46a3829711d906b627e8722802b03b44248707111e22946a18d51056603d40ce83f3035a0cd436b929f1a86002400a8123229a449422848a59092058419d8d1f01e635a4456488f81a6348a424cd431092065c39048499a8635446ad88e91092229446e8cad111d356e14b88749aa335440d581a7067245b26a8c5310a4e17ac1538d4f854621d2472c8e911ca104c46e4d37835234da6a3c88f1092024446e48ed914a223c47688dd042e0c942e191192495350e15882af10e934de7d48f9b1d0608c41f188949a57381c1188e689a4f095c74083e31f09348e0d481ab06aa479268fc6c506a2416a078d03901e1347625184a520b5346e26484910a29343e305910c99f340d481c84e919f205f2683c3312261340e81c9035261a33e69178ca099eb) (ReplayFast.packedGroup 6 0x23641b48847076e37621b4c19905ee2364310883b06d2219c6c0914d1b4e370431486ab1b961bc46e948678332126c1b4836d076e0ef46c386ab26fe366423388e290cb219441d819906d2373c6ff8d930e0a0edc47582f711b1219641d83b126860f9c24d84c106da219428187e10f960664475867f0cf20bdc12388d91ada0e24344937f11c5219641d83b10332126c431c4df11c64d0c47582f70712236241dc867033223ca3d2c42525811db61a8869b0d5d0ec61f3819911210bde24d83690b0e10543b683b0833321dc17b8867033220ea0d8c48d0e1d066624d83e709820db41b5886d03621afc0ae8f6309be0bdc362818f10ca48e4434883d10c606643d2486d87ce126c260815d06da0dac43b886d10e2125426e8f6290db219c17b883b831e21b20d8c2f703610bee34d907485ef126c27183e7098221dc41d850305f60bdc3f193970eba327a448c169031a067243bc487093521c626983690e1221c46d0843d1bb1133e23a84ce90cf126c27083e709820db41b586c102ba121c7b1477b865e1d0236ec4d303061b7224dc18d11ce06343bd890d031e219c24d89010902243a24dc3e7031a126c26384c5121623ec3d0c6c31079126e1f3818d031e219c3bd890d068613a4360815d06da0dac3d0849b106e049446888bd229e41d2438c32f0e121b823bdc18d0ef6242c27b849511cd21ae1a886930e0521862138e7a90b30ce434b8653041e17840e28db2894317fc250485787aa173c404485381a20fca424c69b09551f3e1c08383048e1f3c8b1477b831a239c0c686bf07ce131c3bd89011536063c433477b831a0f9c91c89090d8a20f447d87a508220e2447b46af89ee21221f3c3e70d5d149e19b80a702e9061e27a826f030d133e93d8d1683431bc40d0445d86f23b641fd43e986ae149a1f3c48708ba1dec26783e7032a1b0425f83e887cf11741f38853032a238a429c853032a1172429c85311dd21560b09159072a0f5c0d548538ef6133c360845d10aa214c46f48558d864da422e4853897a0fa641d83e8899f133c22e484f888a0f3c36380411b160e3c118484d8e6a136c9688a0883af047c0eb87349097181428e477b88ba1dec425819511dd212e22e81951096117447984db0d86058427988cb22c2108420184b890970f9c22e877b120e240c471845d0fa3136c421477b899e1dec3e848498dfe1c0c305872290770db41b5815f09c63d8a3b6c5070f661f9222ec18d10aa117425f88570d8612f442783e7107a214a22ec18d10aa1db427086c106da0dac424845d10751db61f38853031a21541b6836b10b213cc424883b02be138c425834b109a1db442b87090dfe3d8c2338dd88edb21641f3885309e6212c426818d10aa212441d84e30ed921360c68855097612fc43888568ef7138c3bd4849831e212a3b6c6bf0ed91dee0af836b06da1afc25f879f0fc61dea3b6c36d06d611760af8f6287cf1174095876d024a0f9a3b6c1890ed91f3e3e790aa908f0da41b6836b1b4236747b1476d88ba0654095886088bb1abc3b6845d0fa306240ca88608f9f1094062476d88ba329224ac4d310e111761b684df08ba1f443b6815f02fa4c3417d8495097a12fc3e788591096213c42b86a189ee1a823e7c17d067e1f3c0ca88d48f9f06543e7484389ee21c23e7c8ef1196229c46f833b15062122357c18d10aa133e0c6819511cd116e02c91a487d3062443043e79076211c27c80d11d6506c60c7886a833306344338413247221a20c6c19b031a065c425418d8336133c1f3819b11c6139c0ae818d11e606c446c847f025623a43e8876d149a0bec19f8495114e131c47781938e0e42220c6c3e907ce06c41b6819311b2238c42584e5031a21841a1812b08fe23c4526419387d2064c1a186af07d2116c1f381b1025605f43b4906f11d2066442646af87d20f9c476445b87ce13942748853031621921f4c15d0d5e066c1f484cf0362236423e845a8f8f161c35e47c5821e333a357c3e70336238a1f4c3e703622364471847d0d820db41b584e50d1e1f3a1f3c48b03360f9c47983e903360f9c4798c9111de244446f819710961e940cd83e711e61b14357883d11bd1abe0cd83e711e606c446c841107d3210c47543e78362066c46c836d06d61b0448888df0d5e066c48888df0d820da41b6836b032e0644425886102ba131427487c70f8a1ee43ad83e707d2336c2d98087112222c440e88768d5f104447581970322212c6538861098a13a43e2875b1042336c448920b11de0c9c3574cb187a202f2653c15d02be3296425818f107512561b68494993747542cc4755a0761d7482387552089310e38887d8950313ac67a4a558d063d9a488c1b1008220f2426c85308fe2132478d0c708b923161c38ab2914b1c2c277860b21aa310c2bf92048f4b0da41b587a48e2f13248b4470f86f222943398d3d1db216cc29c90d6892b12543e6845c8363066c0d884cf83222182261c6730da616cc69e41938326066441d41b1898606c42668491192223cc38a916880130a4400441b1898606c438a86c10712133c47146e78bca4df20d8c4c3099a06c224dc15f06da0dac24d876d02f9130e62a84c30dce24443608389099e240a373c4c30e1e23ba261c19b0dce130c274871b0e2e23ca395c11f1a59130e37384c30332231452a88f0899f))) (q (ReplayFast.packedGroup 6 0x182c38284a1224e435428e83010e7e0672186c30d176634cc3f3873915b22eb41c485bd050a4a5c5d5430d84de13f4186819d12222daa186c33909e613f40ce84db014e05d464f8703061a0e5492381aa993f1a5c34888ef193e4932701ced11f76096c7b78f9884df09bc0688c4b1651378e579898b15422fca6a9d38f17e2301c4c48af109c2354a635ced31f36096c7df446b980e3e2c601426f84de4e3c27e80d1189611ac38e8bb7068233f47698f6f04c63e6a235c0d104de13f41ab83f30d5e11ac6358723090e378c76d4c6b8c160e246354dd989b61c849268dd9197d09be0688c4b031209bc700c4870a0e1f8c3ae8859175909be0688c4b04de2daa6f3cde7170137fe5f98f8b17dd09be13793dd1bfb13f46fdc7210fb137ce5d98f8b176d37ae66d8ac884df034462584870a0e2eb40688c4b031209bc3f1875d10b3507c4b7426f81a2312c5b580d11bd60d5c13781211bd60d5c068826f0386012c69482d710b21b544014df183124eba6f5c3570146026407281869bd32bbc7c58af29bcf3e2c5be4de5866a1a0436f4de3900602dc1f9846b1ff118ee2de863a9bbb06a4129463b850a18ea6ecc55502e617aa6e9cc2d059e30ba1ecc3d927fd37469c4873c9b9f045439a40f9a08203e23a3c21b0e8d373612e8f9a8ec340ec3b0467186560ae447290c921f604e433892109b970c9c8e84761a4461d8264ac5f5192905ce36492ea813b02740b992609ae713cc6b94dc789e245849ab82469b8b17fc05e427984f23b026e0c02b088936ee32d86590a9a0e241c9859e9b67053472c4da7a1f6093230fc5930179169e2d385710c82187a6d0c55505b136767818f35028e3962644c32b06cd1d1e0f4874722520c7a25ac28f191207a425a4747858207ac3a34d938d86364a6ccc69b1575364e269915898a31b146284d918d1217cc6dd426f9ea204bc0c383d704dd361e2a6932a9b0313cc8b04d679b020bb41c98d669adf19342c68d6f04a5360e88e84490dc936061c986950e8935ce10891d5198d35be189821f05da1a5405e48ff884e23fa6afcf6f1abd35ae1de83bf27dd359e160874499b3189c7fa42c582623362086c25104a606dc0dd831321f60b140864d65a132331a6afccc70aea084247fc69511fd2a5e54b85a70bce1c2430f4cc78422331c1044d5d842208242a991d2839f073c1294d5b8b4e14c26aac5551a85354637c8d8a9a9f411436689a10b7226ca441cef502b2220a6a4c5211ee9351e8818d451ff618ac8014d458c4e18c47fe477782ca1dda6a1d02d04a134f62d48d169a6f06dc76f9052939311a407780d8937327244dc8f8b138934ae0a68f349a4f094c2ac824c9a4712fc25e8b52858b109c16290c90179348609890fb05c5347e1d783a31c8d3476279926487f3194c1fc4d0b82324bda67ac063227133be37c8d9e99db135c3a1484989e62122663c5530b31330e10d8cee854b0a942c98656997340e481a8c7b22124962653c0352239188e80086232011329619c84d309e24584308861703061b942fd88ee993f0ce4269842109e21a4434b86f111de215c0c186e49823059496748bb8d8a086c45d484d8306213257ec597054a1974378865680ff0c4c03f4a9b84a6094401e90fa8e7b138c39e491189b60cdc29a8617141223bc0d088608a3704e4098801685e7146c15c82f28df3178c2e880bc8ce31a7434a86f8858f00ac163426f826a09bc87d808481ab0d4c06a4255843e0952056c4270ce1027604e80ac921f176c65c490d857e230a485c24d04a215348144909836e414c12886d51dbd241e7f587e092070f941da466987aa060a299c3cf0cd214ca480d3dd16f102b6056801691f70afc00b48f7a51617aa479c4c1097a2662477c5e10b9e02f216fc2df0cda4bc2476c9a5059e250a3e7c6c509f6330c3e748eb8f4e1fce88b87f289bb1374a0d88e98e1a499228fc72f0a3d239e25f850520e6492a3b0c75d0ec108fe11c823f063d238e2dc85bb15f9237e36390b491b31b1c661418d86b6200a001c18d00051cc60c687308a3f063428f47c9831a1f22397c18d0e5d22be457821d0cdd235621690aa91a301048bc48cb8e16449a45ecff11fe6153464d48b18ce61b320a0c11b2096050201cc28f00711fbe1bc849327f11b4626089a68987130c36845b7831a0c943f087e3206a40ec92c8ca108721b4c330856b0a8216dc3f748a7a0b2093428082c103b522460ee8c71016e3db243bc3cf21ae3042438c1250d1241d458f486da6621f82434d07528262aea3a3c3590e8d217e19881b70572217a433c55f05a5004e25f80eb00261582432c75d20761ec495088aa90c70ae49ed4847809a02e41ffc75d20761d22059c4db0bca3d9c1e780b31be211241ff4749831a0c9c263904702e234d407d80230e9120ee3d8827384e622aa24dc2b922010f9e10d834d209640dc6da830903d60d621d8c5d926150db6344907486d7342c65743698ece20c4650930d05ef1a240929074833313443fc83832395063643b83b110760d5c0cc849b031a0bdc357836909be238c34d88ca86d30bdc0cc83e7093613040ae836d06d63d8c35f88ee85ef0ec441d81990936218c41d83b103320f9c24d84c102ba0db41b58f6310ca0bdc9a188ea85ef0f9c24d84c106da0dac0ae8f630a061f843e5819905ee) (q (ReplayFast.packedGroup 6 0x18f41c98395054e0aac0f78cf90ccb25e466d8ae0839712f427085030fc61d741978e831422072c500463d868215842f987f109c2140c3f09039115a31ec05b839309e210341ea81830d5a3ef229fc4bd031e0cbc7c5810107d70cbc74289e313c2072e1a2930b0d060ae467582d30b66072c0ed4101897a3e2c27085030fc240e4360845702be35dc7bd930d18f60e4c02680b70a7e0f341f581011ec514fe2f98d1687d7134c25e85030fc61edc1e683d51ec6060c33286e5083e16cc3ab919707d5071e0d488ef04a6094410f90fb038e02f20e0c019032a37441c48c1b0a0e1f8c3ae8019031e1b0c31e81c11366336c5d38b1517b64c2c3418ccf054e0d1429f463d8d862cdc73d8345054e2c9c9858683199e14fe2d985e10232048400e8670880f25f466d8ae4838337441c48c1b09a6006419781c11b7a41f43708d9302e6155433c853f0bd60a9c7df863d2016101c9068c6a8c7b18ac12e90010aee3e6a0e0c0191ba20e2475183651836141c3f3873909a6063c25e81c10be641048e9863b10ae0cfc95a863d0b0e2bec54e8b8b121203bc6cd4857a082474c60d85070fce1ce42698a2d1d82161c066863d1d9907061ae84d3031e13c419784bd072a3b0419f92b501ae02dc39f8125081a215c25b83d507ae0e4c233822703060bbc17688df0dca224c15f8531002e15340e080731f713b0628387e30eba10842698e9110ea364c50283d70d064f0c08c8eb98242005a759c587252e097c31b463d8be6410431e91d304b636ac7ca81732419215e21084d309e2215c39f839308ce060c17686e5058223ba751cdd10712108400c8ea309a60cbc59b8b270d060ae481f4ea39ba20e2460d842109a61b0c00c8ff906ca3a8a60dc40f0826306a751cda509e212e42018da522f237fa74cd04123a53a5e28387e1206a40e44f78b33261a328417b8b229d23277c66d892a9d133a244f18dd513c13a267c58a111baa2802742c4bd09c214143f1875d1d063e2c4e5836b122d3a0e4ed8cdb124d39ee5b389f3158a2574271836a9ccf083c73d4e35a84603da718cb371baa2c9a6ffcff51f6a097c7654de99f763e6412d8ed09ba3221400c4d83854e352a512ca33082a28926a8c03f1b0535161e78d5088bb134422e40978ab2025a07cd14101f123963198d44859b175c7c142a58bae0a92163c2cd058d1f3e0b187ce85bb0d14472410985ba0422487c339121d0f0e1a683c2999708146654065861e01926e7cb47082a2d424cac6790cfe374246dc07701011cc60728dce8dbf1c14250833508d6083c24f86df0ba609a43298e7a813b021400b40199bd20e244ca809d167628645ef848509c6057c5f886bf067e236c278938f08ae13f495a9397016e02ec05c8125024e2eb43b68bf316ee37bc3f885f30d160e5420683cd07ae3d8c9f1841f002e0064398409d932a02741c48de9081e37fc50b44cf89c620c43b387e3194249649868c7b0a061a242f98125016e133a6ffc40f17ce1f0c3f1903b0f2e492c4bf8ae701822dd26f9c9e520fe288a35ac7c3064e1ad43f14de99c6a26564ca80d11bcf312c5d64995813a103c0688c4b11470e245d5446b866a083c370426f99b62bca0d6c4c1097a254a04ec09d035a09bc5a29275167627941a184bd19fa2104282856b0fc21f8c81c875d207605f409481271cce2d0c473846b157116fe8228661011d11ae5a188a3168a1a2c58d808f0182253a047c7b11156023c04585b50b7e147a04ec09d098212f49c7884d1301027613781ad24ea13f428287e12072265419f873d02fa0494733871d1d0633f44568263013a3e6c7188fbe813b0e5427e927508d637fc6f988e71bd2379c15c819d013a35a2741c1ad09fa399c137927517e62e0460388e715e63a06060819c9ccf09bc71ac4fd109a0672718c2af112521360b084db02e61b0c42a8393109937462968530932b09bc0d692750a0a1f8c81d84fd1432288c50383411f1633f450f85f31ba2288438e89f711ce0ae44e882a91f7e196c32c825f04ba16cc7698f9b21ce03744ca4dd1835a09bc50c92750a0a1f8c3ae8dd113a2336c48e81d713ed380e16280a09ba34f744fb473f816e380a28ec0fb00050c364888d34835b13cc186851d1652421c8b0860b0359147618684fd0eda0c349c7851d067e138c6e88505016e02ec05c87e1207205f464f873f0c160aa4701ce03194b3dbc3944c9f89c64e3c2828bad0fc640ec463cbb524962b6239fc229271e138c28287e3176a231c5d983ff12de03045b5451d861a09bc50c8a210e7e121c28387e32076492c28e89d08e7f09bc1868a2114321cfc4e8924b122320a43dd8d328e7f09bc1868a19143e0ece5108d330fc640ec52783b313ed14761548a2113ee1fd41d9c0c112390c36279826f061a2cec4f284bd09c614143f387391652421c8b087050be62d041d98ab90b7a18dc2c3838916710ece39f8b28861b13cc362826f061a45848ae851d09c624441d98bef15de12f428287e30eba336c4c3816108064d921d9c91104de0c3428e84f322c217cc1d98ae9050a34cc3f387390c7a161c1c48bde8767138c19f85f3195e1f843f390390f6a1ce40be863b090e0e245738587029a0eca488c30d0e7f1a6c652451d89e645842f9915d0d36286450f8d330fce1ce431d8ca513a10c3613784fd061a) (ReplayFast.packedGroup 6 0x31ec02684bd06861584454856b0fc640ec3ae8127114216fc4a64289832a141c3f09039261a31ec02684bd06861584454856b0fc640ec3ae894b113e049c2df8b24839f141c3f1870d056204240ca836316e62f744be875d0ec2101a084c4bd067e1cf41588ca50ac101b62438019032a0a2428387e30eba00640c780330e1a0ac40e0806d0212073c19487930eb30d1425e87f10682158434485f3157648447e8852b0a4202040748530839f141c3f1903b031e1c3425e8a0324962734502818f03da0cac15887f106821a241ca80130c9a073c949845483db0c9c48c410980da0a2400c80330e1a12f49e28125013a29dc283833f0f6e1f8204ec345057247840f68057010101b614485070fc640ec00c818f068a00cc38682b1038212f403686631406492c0868673139a0cac50280410fe20d042b08689058204e40988875035202740848d21015a432403981b90e9a084a04ec45504a6193404e80e904210b0617682ef06260afc16081e503c61d62331c75d031e1c3415883290cc61e4e748892b0ec2292a331c345097a1fc41a085610d1217cc55d921103c604c4278808100e603a48d5801680db00640e08033051212f49e2812500da141c3f183450e1a0ac4331877b1ace23740dd85d718d91dee81d875d0ee226d492589488ee3336c56b466380320d8c0e08033051212f49e2812500da0cfc39e85070fc2057c81a87bb0fc60d1415886c124b23fac67c85f304c20ad415f82c103ca078c17f8663054a0d640d48d6f0cad198e81d875d0cc625ac925893a8cc7336c1938ad480db0d14158862106520ae48f0808110f203bc12b82d105a611042248e931f6a01b47eb42898032063c019870d056207043b881950ef503f6144866301fa1e643c9477b8a0e1f8c0e0801910ae20943bd48578a0e1f8c3328329164d209628387e110170d0c3dbc89319f11dc60ca85070fc61dc43bdc91713c229944f847718a0e1f8c3f083450e1a0ac41b1866506863fac67c8313057e0ae416081e503c6252c0f7875986b237720f7c5070fc61d740f74665a0762da44ae924b158a1d845934033890e00640198665069613cc37f84671ff1199628387e30eba199400c8033031e12f43ac82a7032a18f440587708eb3199400c8033031e070425e81950eb21dec28387e320761d743f0903520721d6459b8c7b1942496498688a1166a2534026856b0d16049c0474665803200cc0c781c1097a421c24385070fc61d7433282a7032a18f43db880ba78a03d46d947b78a0e1f8c81d875d0fc20d1431e875721d639ea332c019097a00cc84384870a0e1f8c81d818f038237540ca87590eae4f146ea85070fc61d743f0834506ce0c0c19086648ef70cfc39e80b71ede31aa3acc5070fc640ec25e8e890e5324ac5258a4f149104ee030813a8ccb3fac0a4816f12d918f67428e908067121c019453f9bd202763948ebd04ba3ad2019c019032a00640c7801906ca14fc04e81c1003218f4537863d14be13f438c86f109e6141c3f1903b008212f431393c5024a0e54201840b22724f8c33280ef00f2202c03a80332761199607b81a9097a4f14092804101b21edc53d843f11f210c231ec4fd0e321bc428387e3207618f43ab88930a0e1f8c81d84bd05de04949e286268c7b0d2c31e463b8afa3f42313c9c71226293c4e2453f80320d9431384fd03821c6400c834b09e61c0c233853e8c571a1409092f28c4f13f40e08719013a360452f409d8032063c04e415b82ce4f0403a410da08a246204ec4fd03821c6400c85070fc640ec0ad87570082189c31586170852102c1ca84030de217cc155834b09e60d8c3ac80ef00e601d4218809d152e043442b84bd067e4ad428387e70e721f8c3ae86650c761dec7598aca813b0bb4162831301391d660208d5f01ee0bb418a84311391189e1558421069613cc25e8da51f6a14fc1b185f30de233d4239812508164f14765885704b63e4c7b78d21014601cc07b415b803213f40e0871909e60104412862700320ca415584210a0e1f943ac84fd03821c641a584f3008236947da853f0de233d4239840b1d96096c7c98f6f0262056c45ec1b7035220746aa8d368c4f006427e81c10e3213cc0208627104b18ac378861706520aac2018395085241d49f18d6501de01cc03a8017086210bc85792468c570d2c27984670e05189e00c83290556108428387e50eb213f40e08719069613cc0208da51f6a189c3788cf508e6102c0ad81b722de04ec0d48d9901ee01cc690415b8816049427985ed0c56019c077815b1d3a043c854882505ad18ae19482ab069635cc07b8d5f1e9e0b8a313c4f31b023fd459986270c5622f242bc5070fce1ce43f1875d1d0618ec4e647b78a0e1f9c39c87e30eba12f419f92b50cca1dec31b825f0c7d1dee2dc85bd15c51dc64a68cdb156d1d5e4a58b25149e2c8a338c34b0d36360431ecd992422185c7e8453f9f6a13cc6c087031fea37fc12e87711f2507be66d8ab4839712f41a0856103de3efc1ca825d21323e6a0e0c01903821c4c19784d320fa171c0e541ef8be6196c1ca8fbf0b1a4a4c6e641cb87261dea0e0c487071212f400c818f0382138428187e12072072c207841323fe28a4454930d0d122ef40929075170d072e00c8195097a070427085030fc61d743f08019031e14fc74b83410396)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12f4281850709c20d8a25dc013097616d627988e88a7f034c30792711b7512ee009829b068e096422b80d724d60e241898305097608644958915123e138420788e684331f0c3f087e32076492c10c89488977121c25e8aa10116277c4e684e127b6140a045caa10f86022c3f087e315ae222481c90350eba40ec9869259194204a4093856b0b7d0866998893c81170c9c550815d090e1afc25e84e30f861f843f1875d20761ec40b790451156022c1ee810f022219cc33a85b51ec61e6c20f8ccf04320adc57283430f3906b610d834726a200e44b640d7868e086c93540ad83a62aea03fc4c109764ebc43789a08033317416740138a7e004c0d6884d1a45004e0098019031e14fc4f484e3015a2d4403f8b55090e140c59687e313a640ec5a982cf157a2c7419582a71b3219c417d81e3036e45bc45e407f802600640c7853f13d202b41a18389168e373c242884101ae1a24092807f165914fe00986b50a7e12ec00c866310861dea331c4c100da006229fc6b50032063c27880130a7e28dc33184951469198e29f8389002600640c780ad144a198c699453f890e006400980ad0d6a14fc27193c50e921ad400c84f100261cfc5e48495178d1cfe00c80130d6a04941c487590d36274c39f4759981a161c03685030fca1cdc3f1875d024a2e5415c90750d121af40a48673154a05bc675832316091d2627185030fc64f149c380bb017240ec167875d002600643ac88cd0e9206544b94759a0760b3c3ae81250d6a004c00c87930d3641d445a8749032a258a29fcc2d090e4f145e281250d3614fa35ac7b7097e1304056801300321e6467988370f761d6428384850d691d6620a8665109a1d623ccc4c10f311ede1a08019031e02b400987b705fe28ca3dbc0ad002600641a082ff0682121c45493c5178a1a24092853e8f3306544ce453fa0ea2e4217fc5f51bdd02b6009801924720bfc5aa84e1015a14fc3898b5285ff00640c7923900260bfc0e0c1c1090e28dc27182b11792140c3f18793051237545ca4793972a0ca40ca82b9193a26823acc38918150bfe17f801900261d641588793032a13049d7832f1eee25ca3c9c7130ef706549d74759831e0ac43ac8a350e26282c6ea89fa8eb3121c1a09387115215849cb80b70d1217cc092919f0e7e0cbc38989950dc11cfe5e3907517250bfe00c801305fd1ad60ca86658712263217fc4bf09c2063c17f84870a06198e50587e313f60f3619481950572327449042ff832a12fc267815f068213843608457090e37bc3e1938711524e5c2f982610f7602dc344868b024a049c68b83cd0f3e107c15b82ff064e25cc83a89628a7f0ac45968dd51639070625d81c1098201b2144c7130e1a30ba0e0c19510de4eba056c4bf0d96121c28187e10fc62cb481c9035015a4c3465081250d1201fe83a8b1c80db06544d040138026104c0e0801900fe01b45b2818f13de1f0c3f18797032a2562036c07f0026070400c82892472063c5b489f30f861f8c3cb806c8513006403f80130382063c20784bd0a7e0a241c48b4a8a7f1384243850313c602b43f14289881e12f42678797032a0e244a8407f80fe004c209840f03820064144818f032a104c207853f071228a229fc3890826103c35a899286c7104c52486b513650a261c48c18813b0e244c9407f8026070400c840f097a0274144818f056248e460e8a4b090e2f749e2812500fe2ea2186c70d210d0a260c7848705120e2451542898fe21a241c493c5177e049483a8b88813b02740c78195090e103c91c828905870e245164289a472103c25e84e30a061f8c3cb8389132d02760ca848709c2103c25e85030fc61e5c0c784bd09c2140c3f182b10512246c48c809d1ba90a263f88689278a04941c4897120ea25820f7c3d7086107b6193830c839f280c0f68d35140104365b4924b158903f659a8b33149e2532056c18f13c20ca40c782b9032a27c464e891680270e24009409d8cc61d62040c4bd0a0a1f8c5b488e7158a0cac0ca866480ff375446d809c80db06544ae403386063faa009c4870026006401981c100da01fc0c7819513c6020419482b1166a1e649368e30810303f4056808081fb06544a5810d03dd02b61448b3680ff01b4009801900660ac40e080ad01fa01fc194818f24da28520e5c5d71b3d01fe05680fd0a0e1f8c81d807f021a063c501924b13990436158832b24d903f615881ca815b12f419f873d016e4f14158873f18d63ab46d9406d8a0e1f8c81d875d0026006401982b10c42070425e84571baa065403680811296057c2718cdb164a07bc45590470f62411483586bf07ba0f94854879f01fa3eca036c195031e0ac46ea9087097a01b45018a0503da0d042b080eb0be616cc32c406da10e0d140ca82b11baa141c3f1806d19121dea036c5070fc222b47df4013890e01b400c80330382073c009818f13c502060c789e0802700640ca8019038200cc0368013039e0ac4040818f0652141c3f1875d0e1a1e4a040c70d00ff063c5024013839e12f41a085610be601fc0ca801280ff0ac404080e91ede14fa009c013031e280a009c4bd068215842f987f10d12141c3f1903b0562492c0c78363021a07b44e6867301d6004c1ca85b314de0a942c6874521320b0c056807f0a7d073e38681cf166e073c59a81950f33141c3f09039261a) (ReplayFast.packedGroup 6 0x1384243850307661f821b1c4e106c61ad22dbc8cd0b6d159e581894114b62b321e6c7e30fc24cc41e68a3486c700e484f89fa81c303841b1440f8b7a300a00cc40f0032004c06785668e8f293c5bf474388d6190c3a1471f837a084a207c40f0032004c1a980cf253204d40978189031e312c38f8e0108262eca38fc21b052206a48d4905316d517be03b80f6881f004c00c8353019e4a6409781350bde1c7c0c4818f1896103c700471f8352243a2f7c0190026033c0c78c4b09fa1c748d6829f22a6183c01982230cb619642c985ee881f103c451453f92220b3a255c1af1f710c2e0ee926905d60494651830a87670d94998435f869a43e2080c29f0a7d00ce14f80d325f5006600c8033140e04040198815003212f400984fd090e0ecc1af8746876712f427e83b3143e1c8c209908724ea13fa1d9c4bd06bf004c42492750a05075e14f834d02c20cdc10d80a720b2349c46f8359065a436a080c0130032205401981010c421f8c81d84fd0e8e104c51083b324962742080ca1f0fc640ec08089d124962134510411d8676136c1a6816105720454879811d0e8609a421386951ccd047615c834d0d3a0baa08bc11d022e0d7a080c29f069a058410d889b1166076c15c89f68067205427184ab00660404657871e820312ac40a80330e3e104c00c8101193e075c5b54101803200cc24384ab102a1c7c2098013066e222491f8101176d227e0698825869a058419b821b014e0a4445390de80672054019801909561dee00984fd0e8f058406985b100123762163c4db249a0dcc23542c5869a058410d8009118632a406380cb11f500ce25584e3102a006400984fd0e46421c3bd87e10fc640ec0198c05180e0b1c209910505222bca019c01320724c34092903524b217cc650868918f602dc82e81e9069a00cc08b81ab0142172a019c4d5058a028401981748d2300ac3a341158d86058419d834d05720c7c11090f303d607a41078115246512ae40a8019002620942798d1d0956212438286910d2e1dec3f1903b118e0d6444d48898fc62dac81d8d69014e231a412c013053e138c40a8019104a1d243f1903b176e0b1c0eb8b80910b0d3414f80b1250607a40d542c7869a05846038b8124962bcc10d8c53058e22ca412c013053e205400c877b0fc21f8c81d8855109a209242bc0a7121d209641288c690ab0d3426a9039206a4d444008305044207a40d58e0302e92096009829f043622cc01580a7066e135442a8174902b00648ed47fb882634ca3f2c34d0522086c8438d810e46186419c8009019621d445d88df057e071a3edca210fb62742137c26f13151ede069929c8033065400c440799b62b521b1c60f25f50b0e3f1875d080d027619793208033006400982c3013a0d8c49389290f364c3c495479b890e104c14d84bd09c213fc48d87e1206a034c48981dd102a09ec6c8845486c70a6c1b1879b0f6e1f942098d330fc61d746a58e908fcb4c3c52447b7948e277420987fb19b51e6e1b1879b1b0600e4502479b86c648fc525436389c20d8c3cc8a1106d6273a3ccc03913e90d8e270829b097a056c24385030fc21f8c81a875d19b61d644db81dd07861a2437485f31e350b8e523836b13b9056e01c87e51405027616180190026056c04e82e312f622144be42e385360d8c4e9893703ba151c189822104461154887869d12da04e409882e286c7138c1a389b51362421c65787e12072224449a409d82b60b0c00c801305360d1c04e877b060a1f843cd83630f3225e23cdc97b267a24d20adc4e305860064009829b097a1e6c3db815b104a121c28187e30eba352c203482589c62b8c1b58bd882b7138c25e815b0d860cbc4e984870a061f8c3ae8cdb0ee20ae441282dd02ce4f0403a81392489209615c89d30442088c52e8c97078604e4098869d05c729cc00b415b89c612f424385030fc61d7466d8b1715aa1b146c082fb1b320ca415c806104e2056c17147b780261edc4128d8300722dca412c0130f6e48fc5ee47b780721edc3f2c0d300111ede2d88ba88f370a6c1a3877b0fc21f8c81c903526a21d749868ca1060a086c66d81250d121e6c83a8ae10f322b8a3cdcad315aa1e66209848702011dee27187488587004c00c829b05861dec494832f0e263ddc48d477b8586004c2da801905361dec4da832f0e263ddc4be477b89c60b0c00c84bd0f52004c14d83470fc24d44182877b12f61e4e38993208ef7004c25dc29b10d90b0e00985b5003212ec3bd8a4b090e4d34748875d0fc6141c20782c28ef70a6c27080d70e921f8c3ae8cdb0eb227743898dd5139d1d6666d89cc8977004c2da80190536138c06b84bb0e921f8c3ae873f080d1d2625e87a88e7f336c3b88b17099f1c4c6ea44bb8026006406b84bd0e7e12ec267875d19b62b1c9518ae28e7f138c25e86b58fc21ea225dc01306c70a6c998409d89c612f49a887e1195e140c242809c8033004c25d83630536121c91f86710d6a249c48a841300311ad636283470f861f8c81d924b128e24f449d85b9210e360415c8329003a4b92338c4871542198c4ed841318ba293a331c3271542138c3e191d10fc62b4c5328ae086c713f436584bb0e32004c14d825908ae121c1b187e10fc61d7481d8663249619c410c89148ce31ec4527808b1f4d198e195882d035a24646ea891a86c7)) (q (ReplayFast.packedGroup 6 0x248c10c8343090e269c4ba8def256a0cbc38985f3016e09ec13e81eb04461d02045c07f097a004c045816306a6033c1be927d090e140c3f1875d076609bc5c0821b099e437a1d9c4bd24fa121c28187e30eba336c3f09035019e0d4c0b183b30a7e21643ea85f324e2294a29fd0df0be61f52267cd0d06620f366da832c87672de45758d0d0662086c86f8baf11be0cb21bec18f011701fc27e819d011617141be83630fc61d7466d80d70ee22c5c53282c286fb17143f1875d19b60a7c25e810d01ae273c3ac82b90652375464e871313b9022e009808b06c70cbc3c9408ba836096425e80d7090e140c3f1875d19b6275c0458b0a858b043448d41379316260c48e810d868634ba05dca23168a04045fd407f897a004c03f810d090e02ec0c7898b026e260a05dc0bb058a121ca0d85030fc240d41b192ad2382245a1b1c0811305043603f84bd002604340c7927d090e140c3f087e3206a1d741b1826f27ba2e021b1ccdb031e0d8c8e08ab927ba2c6a1b1ccdb031e2404575410d897a506c1b184870a061f843f1875d021a2cdc5e8810114464d34748410da06a04345d792a316dd0d8ea0d84bd090e140c3f1875d19b60d8c1be83b3168a040451143b38d960ac49a6873e86fb2fec9a68b0c86c7506c24385030fc240d41be92ad0d1e47046f9836313c10df61be8acf25462baa1bec4fd269a06721b1c2b1099d02061a282b10e264db203fc4bd002601fc04080bb090e0df41d940bba836121c28187e1206a25f44a691c112e90206009807f097a020405d848706fa0d8c4dd87e30eba063c42c4081897a0aa4040848706fa0f344dd87e3031e301c3fa8b80879b063c5fd437d89c2140c3f0903506fa47040c78b2886fb063c5d74081855212f4a0d8081090e140c59b87e317a2040450287f51495020625e84870a061f843f19035010204369568109a382278a040cbaf165e2f3c5068797021101fe25e801300fe04341be8080826f04dc4a7410d897a02ec086836313761f8c3ae818f04dd0d8e61d8aa11619043624384bd09c2140c3f087e3206a1d7466d810d23822b0c55a8a65157104360c78aea817712f4a0d80bb090e140c3f087e320721d7481d8e9119b604349bc8b0c817712f424385030fc21f8c81a875d2076336c05d92ad2382272a05dccdb090e12f44eb8b0b157e225c1a192b5272e328405d81270d1a16fa03fc4bd00260aa403f836306fb0df41d9c18f13150df627084870a061f8481a818f130647044a74363869e058c15484bd06c6063c5fd8c0713761f8c5c0906b05720cc401581c3115e0c7a1b1c2a9097a138424385030fc60d8c1a0818f16861fd458d436389c2121c28187e1206a1f8c1a78163055213f46f792250be6063c38e8bf916f241ac15c81db0cb101fe25e801300fe020604082c593522574080892a81030204491891702eb120409bc68f0fe102061a18d2f1306255424387f1278a1a24092907512c901fe009941b097a01fc0408a4b090e288c281832b140a04763b087e28103004ca0d807f097a020424385030fc61e5c61d8b6902030cfc69740818026506c03f84bd0a0a1f8481c808117f64de45a24081897a506c28287e30656020419f8d2f173a02763b08c3a80ff12f403f87a90fc21f8c81a808f238227c43fa89e0811f28f43fa89fc80ff12f41a18d2f011e121c6f7850311524e5c2b587e30d121a2c092812702521d7481d879700fe41d45fc408f897a0d0c6978505108233f43f087e30d1215ac81c875d20764c34092812702521a2c03f907511c216fc5fc407f973622dc047401984420c1426a8175110a032c0d54013813a062403f801914322eb403f801902022ba40098bef02722fc43bd809c802701fc00c8bad00260a7c03f8019013a21245f988550fc21f0c5f8811d16ed040604e807f003204040c48a188203027403f8019090e004c0808bad00fe006400984fd058a1f94412938f1dd22fca080c1d717590276009801900fe02740678de6813b476c03fc18f032a004c0698137013a006403f8a33146e422438486a7071228d44ea8a250a7d01fe09b801301a60a6c243801900fe138c28187e3207602740098363020225cc5e490890e121a9c5e387a715b504062d8837d020226821b1c48700fe138c28187e306c62f1209cc7c320e60b3a080c0391baa1d7403f81390e120404582413980723754194875d09fa1c642b38d8105f64b5c63c8139010e01d4898437d92c640ec5ca89d317261e9c87b8acc86c730b44ce8b9113a60ca415c8c9d185504de0ca80130536027400c813706c60e245124363813a00641b18bc5082a0e245dc4363813a121c270801900260df420a8363003219921bec48709c226741b1c4c110da140a09bc29b026e24844fd8d3309821f8c50583630eba0f340e0c9d502030c8c080413784b20d0c0e084870a0e25cc46687e309821d741be9397256a2b6c96b8127026d070614d848710da141a09bc08d000504060b780e1821e1a0c667409d832a063c00c809d002616d40e0409d80260a741d9809d026e454c070830520d9027608083b300260a743108019013a16da080c01302020ece0c7871300260a743108019076616de9d78a0b0d6a2b6c5e382590b6e1f0a35ac21b275e13841a393510d690ece38993af09c20a741d983cd0f510ece4fd8713275e) (q (ReplayFast.packedGroup 6 0xbb600987e320760ae425e814905da26944d389310b7222c467542ed8eba0cc43b0816d1552021c0db8ceb1aaa2072161cb5912aa293c5ad40bb81760b0691f807e8177004c05d8195097a0b040c484ce858306545bc40bb80fe0b0c17684bd099e29c415182c1061602ec05180990cde03941f9430b89a6298c2f086d5076502ee269833906a21b9405d82530cfe087c1ad42c1854612f426f847b0a061f9c3da87e320761d744af836316fe1e5c69290470f6241ac45586730d6e054c04383e5037606e42d983b505822dd41818afd06150bb60c784bd09be11ec28187e3207601fc6c1832b097a0a9c93687570202073a161c07f00260bb416144cf93ee040458d44bb8bf6180a1f5c5e10767173c36b85fb0c290d8e4af874716f90c2e6b690d90c0a3712160c2a906a2094c10e821f0cde0d6c16042ed831e2de2163c7fb14750b0e5bc89fd09c6360c91c8b991736372c4b2421986260c1416a41d78e5a1f220d6cd4d0b56427476f415ba0ea2aec890806122164b9a09bc061027902ee1298251062608740dc866f05d901fe09b8189026e01fc0ad8195002649f45118c0517f612f469782f523a2301c19d86c3017611ec5db841309fe1f8481c8cf1016e20940b084fd0e422e04163822306bd056e09b801302b606b40c484bd175e043450341ad82b604dc03f80130312138425e84fd035a104c0eb847b021a13fc3f0903519e6279406988250fb6034c4128721197e49342aa89bd0bd6088c2a341d78826138425e8a1b06863dec6578f8b0e7a33f434487e1167a02dc2f99039261a04949a08a88835b287c0868bf682b7065409bc07f002604dc0ad898b17f630142e287e320762e045278dfd180d056e25e8013031e506c0eb847b0a061f8481c815b136624ac697810119e225f419e82f512ba02dc8e8829b136a0cbc00489371eee0774185854704f6462c11189bf0a4a17ac984415b897a063ca0d81d708f6140c0ad81ad16e600e416141ad831e12f40eb8b37020228520adc4bd2836075c23d85030fc61d7466d903b043209641b18a4f035a0cbc0ad877107663a420adc4bd08f6140c3f090390012206c0ad4363974e00e458a4219897a506c0eb847b0a061f8c3ae821908260d8c73d81010c790d8e25e941b03ae11ec28187e320760864527875d19b60cac1b189f3164e06b41d9cd2f06fb0bd40b7810f0d0648ca1b1c4bd0432104ca0d847b0a061f8c81d8101140a1ca415c921913710866524810116cd075ea0d84bd147e30e44d48caf06d61f8c586903b149e2f445ce8c3b068a00e415c8b5d067e121c9cb812519560bb42c0869f0cf633ac555413780fe12f400984fd09c204dc0ce816303ae11ec28187e30eba40ec10c885912de2ecc2098f8b149e2dac5948bb506a6033c10d82911ea21b0c0a04219897a138423d85030fc240d410c898708263e2c4a787d50be624bc162c29703ba21fa10cc34f097a138423d85030fc640ec3ae87e1206a13f466d8219019e0b142098a4f0a7e354c6fd8dea858b2df45778331052200244168c02843312f4270847b0a061f8c81d84fd0432104c7c58a4f163637ec5a14219897a138428187e1206a47045a041d789c212f45fb8983082632bc7c5836b0fc62cf4575903b019e293c5fc8009175d04de27084bd031e04dc23d810d0a061f8c3ae81d7058a284466d84131f16273c3cc89e283af12f408681d7124e104c7c5879b122d075e1a284bd09c211ec28187e320761d743f09035021a075c52782190536056c1718759244a1f54069832f05ea17cc30d816f04fa043c11181832465086625e84e108f6140c3f1903b021a1f8481a81d7149e104c7c583eb13e1075e3ae8e83140200e48e089ee826f063c27084bd026e26944918413195e3e2c3f08955207240d414d880112ea07744984137831e13840eb8487026d075e0c784e103ae0864657836b0976275c01c89fc8433063c27084bd147612ec3d441d789c212f40eb8413195e3e2c3f089eb20723dec438930c83af12f451d8b59090e4f143f881250d1241d45cc4141a5b205020d6cba916d200e458b4137941a12f428187e1206a0d0c95a9259179a25d405b85f308263e2c1b58b2f10722b7208acbcf179a372c4ba40d7986e26945508b088117293c5094071819a01c407b407f80fe062425e801300fe022c0ca927d090e140c3f1903b0fc240e40b080d7026e06b45118af31a5e33c4925833d176e02dc60384db06762e0415c811521e602c43048742835b12f424385030fc640ec3f0903502c204344e88a070faa492c2f98a210d860cec0d6835f022a088405880cb0e6106b625e810d13ed04de0eb88571111035e25e927d0a061f8414f8bfb14364cc45d7408b80fe062425e8013011649f424385030fc61f8481a807f017604dc50d8b3d270e496405b85f3233e030c06b8aeb002640ec9258bf916f2047c6b4930b0d061bd206bc0a701ad04de08691c113c9035e15484bd24fa140c3f0903509fa286c59e938724b202dc2f980f71e3a196c32b85db0e39022e0ca807f80fe12f4009808b01ae49f4243898b130604dc28180cf0fc225bc81a87d50be649c449740d7831e0a7c25e80d7135224ac0d6821906c626d20d6c9bb0fc20a7c0d640d7a8360a7c25e80d706fa11ec0868503122a1f8c81d924b06c624a21bec347097a) (ReplayFast.packedGroup 6 0x7021b1ca33133a0c2e260810c858301fc00988f305810b0e1858df106160624009807f05120c2c16189bb0fc240d43f1836317e22eb481d816317de33cc167898116ee2cec57482b920960cc401583e486c7063c185c07f09c2004c1858497097e49bc610812b204a11ec478430b80fe0c2c1be810d06c50df603f801317d60654185d3af051201fc18582f7021a26ec5198a350fc640ec4fd87a7141627541988a5a86174ebc03f8013133230845178c1f064e2fac18587ad06d713843ad875d0ec640d43f1882b24b24ca4282430b864e35dc07585f511c64cbc5a6428980fe0dac144818905120c2c009807f06fa06549568a1886fb2f041638b8c861701fc18584bf092e0a241be818914690df6009807f184211ec09583430d1e311a185c07f06160dae5f9819505110c2e144807f00260c2c086818906c7065450c430b832a2faa144c07f051213049d789812546258a144c07f05120c2c1b1836b066a26ec3f087e3206a1d749518bf313022eb41be922486d713f44dd87e10fc640d481d818f17e61c744c08bf123821f544558b3b0be616cc14f865886c7063c5bb430b851201fc00982c3831e2faa144c2c300fe0a2426089a105c74ab4490428985120b0c03f82e306161c4c07e836285130b0c03f93af06160a241b1cbc9021a282a144c07f275e0b8c17b828901f90c2e5f9810d14310a2615c89bb0fc613f438e8329193a0a240868a3485ef2684086892085c726ec3f0903913f640945ca42c3802601fc61188f317d6004c03f82c1945e0d0c24388a9272e2f0417b8b8c852b42245a1427f853634ea050d0550bfe4374401835702c61b14333866d19fe0c7c1138d790141073e66d8af081770ac42508cf70bb633fc0a180bb06b506b66848ce282831d7c3c4823681fb0ac46ea40d786720ae486482c28177153c32e40a19b2e0fca045c67d0c2901fe045807f002602ec06b80a101fa06240a084bd09be11ec28187e30eba21643ec870526161a0c19a86c50359050625e84df08f6140c3f1903b0eba050466d924b1311050626f893f27e200540e740fd86ae12f457581891306336c048875f0eba1ee43f18d110281028606b80bb052a0b8c07e8a0700fe12f4009848709be140c3f09039027e33c405b82c114f20a5c6b493e30142077c13f40fd817603f4163829485c7004c06b80fd01760a545d782c785724b3214ac0d723b503f606b80bb0116004c03f80fd08f612f426f85030fc640ec46380dd052a27440e782f51a5d0a5627e8723097a492c844830a839f2bc48e88aee81fb286c5758bf909c6073c92540d7831e01fc05d808b01ae48540ca80fc83db0d2c14a889120d903f603f81ed097a11ec26f85030fc640ec3f087cb01fa04ac16383b321810b1e25e8d2f05ea040423d84df0a061f8c3ae82c70cc60d8a07ec0fd0ce20b8a1b1ccdb1585035e05d808b00fe485403f8013032a48e406b89230ce228f206bc0d70826138c1b188e706d6269a1b1c9430cc62c2a05dc0bb031201fc05d819506c60ed45b582ed14e10ed625e84ce87671a242304363817606540098b7885db034c14b81dd04fd073e41487bb0e9102ee04584bd002602ec0c78b7909be11ec28187e30eba37ac4af414197ee104c65785bd093102ee27e819d011601fc17680ba822b0aac7bb40bb897a004c03f9239017611ec26f85030fc640ec3ae81cf1a5e0bd408a896923a225aa08ac40703aa22aa05dc2ed13fa035c2718caf0fc61d7481d80bb149e23b207ec915249624a205dc407134d023e17983b481170454060808f022a022c05d82a314f102ee03f91db06ae058c36280130176086c067814107e502ee009807f23b60cc44098a79036e214c8db8208811706540c7807f247e01fc90a80bb097a11ec26f85030fc640ec0f680fd1422022c48d41eda47201fa05dc18f00fe004c91c9215017628ec49181ed14790456047811516d50b065948101140d04561608195011e01fc1538d4b002601fc08a923901fa063c0e7c4bd08f6137c28187e32076073a07ec4bd08f6137c28187e32076040407e4115832a0454176c4f70929045691c80bb031e27f205dc4e30229023e03f86c509fa02ec15c808f0072412c63281610339023e05d80c1011e02ec03f801306c60bb2161c2b906a20b0a1b1c07f06c61a0c1f5930a86c7037425e847b09be140c3f1903b06621b141b18d4d05e6087415c83b305a10f9681d875d1bd90d8e25e830b06c6293c5a08101143d0bce0db82f2876b1b141988d4d043a0d4415c816321920ecc16c867d0d0a36bc1ad86051ad90ece09081190cde0fa2179c6c50662353410e83510572058c86481c503860d6c3378d6d05e60fca1b1c94f02022472185cb4302022882176c2b906620d444c180dd17ee07b45fc91db02c6432454482c399d6083c34c81e5216107b620981ec81bb0d44688408f832a02ec04784bd08f6137c28187e320760ae403f82a71a9631140c782c305da249c49485b90d9a037448942ed897a11ec26f85030fc640ec3ae82b90662189c0db8ceb05a21a140878d571a850b0e25e847b09be140c3f18d2f02020bd416182c792b647444ac42c38eba0ae4198876102de043c16881b714d5023e05d807f00260a9c0ca8d4b188a063c047874909c60b1a047c4bd00261f8c81d82c3090e0bb49e2808f1245)))) (q (q (ReplayFast.packedGroup 6 0x4ab431e8285107a1bd231ec4d7065e1b0c31e83230d064c2c16085b30556007495c463d89d2255c4d183cf042e17d4278863d003d1ca6092883519561e3c99c42658dbe19fc008819505720d1419792ad06d23fac3ae8787101a1ca41918cdb169e1a0c9858285042e0992394c957050a266c4d185bd252e0e244c840118dbe19fc15c8345065e176c3618b63050a085c92a8195135e0c8c6568c2909ae0044392c7850d064c2c132c2d30b66498a008cb632072099452680b7186a4654008863a8cff1b7c2ed867f17464cf453a467f8e4a176c5d187a10cfd1c963808b8f164232b44b3467f8dea17d487e812b172d033606480cd0ff219fc00b4701832a1b7a37ad2ad16ad1b7e5d88b7b058f0b1c0ce463d816e18f22edc5db0dbe485457646df8bb6485425dcbb10bb60cd415c84bb0e12045416044bb8dbe12ec2ed46df97da1b7c4c28cad167e0bb454546df858e176e67d8b7a89770cd498586831506176c25d4427879e465425c84270a911b5e1a9883d0cd919c633886a781a213e435346b581a213e48c986a781f2458a1bdd38d09ae1a0c0908383230504ce0678c4b09f231cc1e7840d026604b43fc91a50b96428c1bd88448d4b0d3c06884f91ea20f3c2068133025a1fe407c91928ccb0d3c0688f51026604b43fc86648cff0e0c1fd4671866a1c02337c3cf0c7919b627c8163079e03447a887a5097119963e790a28cc702dc1e784f10c7b304431dd19501f20e542df463789e6135c36183cf22c6304402583950ff20ff463782470ca6109c6628c5083432a0c27b84d722c6012c30b81a1048e060c9a788d88c4f13dc304c0d3260117fe39280bc8bb717342ef835a8b7f1fe48c945b789e202a40b083cf214116d62ef8cec89ff13fc4bb428f93da0d7c4ff405d86260af402e42698e0a212c36f414389421c1414781430d3209a22d8c0cd002d16be10f913c8acf091c381455f86a242c4908863b0e051516148821b06aa0ce400480e501961c9c82c8d2711be23bc2a281eb110114fe32988608a0b087492344ff95be32b459844db87aa2022267c2d70daa34a20d2c425002d068e0d181a50f3911f6528868f08fa20cc39b87c6897b10442c38636896b17d46db4281866a0a0224cc89508191256264844e87cf0cc41f34311864e0c42235c5ff06b511860db90531a6e157c899441385224162203c6c30cd242e21f5cdf526390fa619c85e10a9e1b921f2cfd91fe20e9472943b5a0a603bc6dc43b384360d34486423ba26208ec899437d9a860c4c6d043638ce61caa179c12515010b0e1708dd68143200c05086a481bb070406e82c28383070417981ec8383037403f8bad032a01fc06e8bad031e004c03f806d01ba2f0409f81c1275e26ec3f1903b0eba2f1c5058973115604043d885b3165a021c14d8c8f15b604e41178bc50e1a3c8a171c0dd16d507b606e807f16d907060958a0a81bb03740c481c081bb07b40e082c701b90a3e38284a108d6148417140dd86c601fc50c80dd06c601b403f801309fa2fac62b828f20721f849c789ba86c706540e040dd83da037403642f78d120be20f6c07f03da2dda147d39b149907b60f681c10fa201b20f6c1c1032a4e3c009807f03820a3c5c68195143201b403f84fd18ae07b2147c07f05122dda0e0c06d00fe004c0e0828f05ee0d8c4c0837d0b8a1f8c3ae84c107660d8c36283351a9a0ae41da8ae9064605bc087930b0d0616ac8a285ea876b0d8c0b1835101ae2a1a1d9c70509424154401860504d31a4c1ad82691bc90df65f583638d8a0cd46a687092196200c2d7869906b6083c6f285591dbd0bde0e0806d051e13ec03f8b77092a01b2147c1c109fa0a3c0ce82f3a42a01b2147c07f051e258a171c6050ea50a3e03f8b7709820704036807f00261c245c689fb0202422458e4289a47201b20e0c07f038226049d7801300fe01b40e08beb13760a2414782f317e21f8c81d82e317de0b3c57442f3851e0a2400a806c85c70ae4179833107c90a3e03f81c116ed0a260e091da83db040459d41c1831e4ebc009807f00da07044dd87e320760a2415c828f03da267c49082cf0202250401c895283db0ae419489bb0fc61f8481c84df00da01fc64e8a3502022d4c0f68aa2851f0ca49d789bb0fc60a3c64e899d12421c34990810112a50a3e6158a350e1a4c840808b5285134ebc009807f00da07044dd87e320761d743f0903913f634bc0808cf105ea2c7405b81ad17220a240b88b93010e0b3c3698a5715990a2603f8962835b0a740d641c1984226640e0818f145d07065c68329057232740c5c7e30f8501b603f81c117e601fc0e0806d1791038619f936a80db070403f80130512062c0368a3702c60cbc361834505c62e52036cc2300da13042e28d2f0fc60bd43ae816f01c22e520c5c01300fe07046118289185e12fc4dd87e30eba40ec6e98b05051e28dc0c589a11a9e411c339810f199e2e52147c32b097e26ec3f1903b0fc240e423d812b149a040493b82f516aa02dc369828f0b6620b418484b513410b0e03f8bac83830704161828900fe13f439087d916ed0b8e15c8d4d26161a0c2d582d303b64272160c4d30d064c5a0e0c18f00fe004c0e08bc100fe4ab450541c1832a0b0c144807f05820d8c0e084c105c5070617b810d13761f843f190350eba33cc4fd89e90072) (q (ReplayFast.packedGroup 6 0x4e449c44a1890e065427e89ef122e12844f8850713960a9c29587191baa278a295c48713de065448b84a113e2141c4e580ab054e1724362852b189e11144f5452b890e27bc0ca8917094227c428389cb054e0ca408e45078b761e9c3ca8829079e021c3dd90d70a0e10544f344a1832a245c260848709ae210c4f984e10a06278c3f1875d14aa1a0c4e58ccf064640c21d9cb35156e04e459942e3802a03740f891da81a348e4593401581a200541d9818f05c50ece0c784d106ae1a9459442e380fe2cea00ac3b324720ecc0688015163503460c780d082d714ac99140d182d603441ab82e282d7063c0688b8107660d04270806d02d62dfc25f81890942257a0b5c0d100da2e041d98b7d19e620dc3dd818912be17140b58b788a670f3c6c544ff86820bfa27cc153029a3bba241ce2d02923872068c0d106ae03721fec4d10eba40ec82387b1208a22ac08780870ce616cc1fe84af090513d60908e7e897706fc9da448389a21fbc229447988f2120a164c68f175d0346164818f00da13f4068806d0312262c1a08989097e12ec17f8986876712ec03642c98592037427e818f01a3135c19a816301a213e41d98670859301b425d82c9031e0d0427084c10943134435381810d6a4df42f9808727e21bba164c1630942058c0c784f9030215ec1648181180a301c27a85bb0f2a021c15e44f5831e2bca25ec445071201020b5c4d70d8613d406883cf18220e540b5863a8977058c250c0d109f24a4424ec607079e236429682310702378223bc70f18250d5e23b83570d8a1344332866c88ef058c2a143d1825a4f8a1daccf312f10ece26b853325610ec61518460869f33bc05e4349897e13044b542d98fc611da165d0671fd50b269be88d90df10af61e784d12166441c85142bb86f2435c1e8840125ea1172147d22326f909de26c85b6847b100485983811961035606b80d483cf1c8c82a411b96f60d945bd82b1217d035e06b8d1f07c9035e1ce83a90756392a06ac2cb1ca10046031813c801300443738008817702ec0ab81591c3502ee78381531cbd002600883390d86002405d816301ae086c1489095019e0d4c6618db50a0209dc08d80a3035215f40ef806111de03541f5849d27e9035e05d818f01ad003e9c1800f1dca053c70841c7814635c206bca8b00121f64008800927ba004400480bb01ae0a8c0b183390e420d2440984fb2616079c11e8db5038e0ed20f3c683054606dc19c905306260b640908119018a43ec6c780f6838f475447740d782c60d3c06b90e0817700243ec80110176071c0048a7f051e0aec0f3428f854e24240db8ceb059219ec340821f017a03bc8f7923483cf4c2c34182a3121233ac0d482bd00de23bc0f39234838f004400482b901760a9c1a283390d064c2c16985b3003a076a05dc19d00120304008400996f6063c5b88b7b01760d1c008821b04b20a9c19c86c30012151406588750766237c0e381eb051e40dc5d140bb96e200445bd934d16f6063c05d8b7b032a2e3c5908b9f1746259c4ff92ad0bea13145cb90fd24b220c441988350eba1ecc39c8389170a12242c38411097a05240a6890302d90b1e0028122817700445bd8709017642fa134c0d30a9209ea050c0bd0e9a4dd2040c0ab0bca464a008c01101020ec4040801125462bb4040801125462ec416387df00220b1c0c4898501022fb40508c0117ea336c3ad90350faa47042f98b3f019e49c454540a18e0a050c19a905504d21814050409590621d9c04a42c7858e2ec2213c29f0c1e3c6a163c2c701010bde19a913484cb176438284a10dc61b7418086050dfa15cc32a416b89a605aa11bc0c72505083e2788c110ff102060408b7082d717642df4081802202045bd401180222f4c107801102d630fc5fe8b0f0d8606540c789ab14820da4956875d1862336c41e8c24841f00445cf416b80222ff438487d9002233ec5fe414181a613c4213401f85724f1c2cd8c930ae62aea008c011003e063c576401f8022063c25d8dfb0022063c5bd40118bb600444ec8ad116262bb419786c315be0ae4107834505723fac40b92ad160e2b042fa90fd024a13c483a8cab0d121a7434a838915ee161c24487c70ce6053466782d314b206fc43c81f9017a396c63183d5086100460088a0f0dbe00440b5801f032a249411b8141138508de191829b146216f466d809101a61d7c3c48a0f0447007419786c306be0ae430d8215044608da0b5c01f0bb6004452289ed0bea495414286df0e024dbc4928a0f0646085c197834505721c9436090350f161e7417b86ea803f27fc008c6df003e13fc008863d04ca0a6c0ca8347065e2f0c4bb85bd0646336c04892ad0eb61d7c5e593510f1208541898223072608da00fc5db0dbe0044361863d02d6135c2748b31255a0a1410b85f51796198c00f416b832a05aa31ec5db00222f5a27fc01116e1099636192ad107a2f2a0b5c4ff1785004636f867f057200440b5820fa67a0b020b5c6df0cfe00440ca85db135e09946148ab102830ae464b832305360cbc36180d30a8e186c10a8223041e33b466782d30b66043c0d7883d19a203dc043814102d509961a2829b032a26bc19182b9065e1b0c2de8cdb012200743af82dd21e6034c3c482150c3608de11b820f1e1d004636f867f0bb600440ca8265068a0ae436183690f0e) (ReplayFast.packedGroup 6 0xac0fa82dd1576089c294913a83ef0ae426883290d861f64985868315064c5c2d985cd199e0b4c0fb8cab2216002c11382dd06ca00720fbc3450652078c0fb81e503ea02f48948db51ef235e407b43b1856a11ec50883b1142612fc64a8a148763115c06e84fd14aa0d3c23d8a15192a130448d434f815e047c6b483290fb24c2c3418a8306ca0fdc16b81cd08a235ac24942b588ae0ad425f89bb069e0ae419487e3193a037490a903b076211dc4348ccf258e19f4301447781ba1a6434986f926f90ec60f88288869f0d3c06e8d3908ae12fc4dd87e309fa0db61fe891a869f273c25f89bb0fc640ec1678a10856b48541a580dd0652115c50982b9056a0a9c05585c921920d3c4348e7f036e271a1a7c6990d260d3a15ad215148e134419489dd042e0a140f88929061a171419187e30eba1e1c96b816f010e043c73f81af210509ce0ba8a4a81ff0cfc22b81010256125c62386892422504c858409d8a0e005404082e3013a03fc91c941b01a209cc06e819501560db42ee89a7135243343e18cb90fc109ce0ca80d1023b0a3c51e892304e6037207fc081002a0b8c283809d023a0ad4068923901fe03741b6c33f09c60a3c2438273272e049461d88a906da2f3a07fc08105c6141c04e801501a2047415a9239051e250c42889a71352121c07f42b581a20a3c49180d101ba28f41588c45283609ce27e848707fa206208ec19505c50276040801505c6141c13982b50762027461b8195134a121c25f82a709c60ca408e8502813b0ad415383b109c60ca406e819501560a3c2508545013a11dc6798f8b106210543b0887688ef11d461d848508ed02762818c95013a1f8a2a2c9a9192a12142b044a1832a0a3c153833f0942121c95a9397016e04942718195051e140c3f1834b054e0ca43b08367079e13dc5e7840d0de241d2250c195079e13dc24392b5272e02dc0928975081a41d43788dd4856b1b9c06e407f87b601fa139c01501020b8c28383b101ba128415a82731612225c58580b908ea12143878af484e7121c26084e30a061f8c3ae903b0a8a4b5c1398c368a8b130419f8c950a8a241405c8c3a8a8b13042718503256a1f8c05b875d25ae021c1e784f705ef0af420642b58942130426b82b51612121c64a884316190ad626b84a109820cfc2718323056a121c28187e1179a0d1415c88431fd6151215ac4d710860a141918217067e138c0af854519e61e8c41882b50f0e1f6417b930a8a8b130427184870a064e5c3f1812517a21d741a282b905d241d40b7858122761f12250c4e30a8a06544d28943134e128434380870ac33ac44c74545867e135c0ca89a51286085c1428843135217d467989750e5243f21d8c0dd147606542a28a3d0ac2275c0558923076227022b0c329032a248c2a28a3d064e085c14287a70b76209c41487890a1208cc82381af021e39fc5064545890e135c0ca8923098232544218a3e8a870dac0b7451f882a204207fc32501fd0a26144892687ff121c1ff450783da004a25ac6c51079128610b82850fe60b3a1ffca47192a292a1d9c75d207620ea18ec0871d6103fe10b86bf067e138c0af8503272e22a42b080eb0fc21a3434585f70b821e743e480ff0e590c3625f84c112510a3e25f86d0851324541678928847716ec19284b4827302ac12840b989820cfc2719397256a140c02680b90fc640ec09c41ed897a0c7441e41398f4e0ffa094c4f10d86135c31b866e81a332641444081810204a400a89e1027207b458f92ad01a107b6040801513c204a40f6813919322c943e187e1207212fc58c830d164e0d0c6f790c518f504e604081ed002a2784591823b163e0a3c59284bf0f8604e469787e3156a0bd481d885b0da50a3e040801513c24ab459381ed0d4204a211dc081164607b4094801513c208ec59287c302721f8c55a82a7015617240ca894b1b8241aa11dc081090e07b4094801513c2135c4378b27068606544a584c1047504a658d8081802a0b8c0408487038232640ca832924720a3c26083b309c6140c3f087e3207240d43ae903b02520d1415c8c9d1fd62da2094cb37166a228463d930d24b232843d89047208a22ac03e8129024e1694345868d004619dc28f43b38982121c19489f113e61384281886313c50a3e48b894d12b625741a282b9120e1f0a040c01501020b8a11dcd77218a4ad2040c1c1032a13f424384a109c608ec0408719051e0d1415c8dd5054e0ecc4ad8b6909823fac403428f89c6121c0ca894d0a0e13042818b35051e1f8a040c1c109ae020436184e3090e0654341930b0b66173428383450572333c160810f0556007416e8d791ef217bc2a184c10a061f843f18feb0eba4fdc562454392b225744a88feb082a4202283c4e3090e25342608503156e228459b87e306460d0c3ae816f02e24e5c95a81110226000a11dc1c10942065419486c5242a08ec3e187e307660a9c05587610a0e20f44aa45078f861f8c81d84bf1a5e0bd436985b3103a24b2147d03b032a0a3c4a643b38f861f8c19483b30572141a11dc1c1242a13443628329166a150c15380ab0b924df41e784f7214208ea2a1c487038212842718195242a256c26085030fc61d7459a82b916ca13441948ac306464b5c0b78087021e333c963867d1d62428c3018b4b0b4610f420a852b8b0e3fc2283cc9d12b2))) (q (ReplayFast.packedGroup 6 0x140c64a80fa830f03e406140fb8fc240e498687e30eba1304191823f25ae023407d818683bf129c25986da830f40e40af80038d820d0c0d18002830b0c1c46c82470702177c8c441758be6458a097c3b305b1047687a801481bf03348b140af82ca109405740b18b6600741f64003a61a000c63d40a1885a0fb202ec43d030d00ce1378bf2800313f404e8001006600e4740403381ba07c40978195090e02842718033097e017404e829d0652140c3f087e3207602c415c8c451baa4cc464e809b129210e43398ccf2626046400b81e9248a4bbc02a8647042224da058c09d00ba0a74194926d013a01741a3829d0066028405884e3097e140c3f183b312f902c627184bf0a061f8481a90390fc6057c1a1810d26a24c3463d880124b2328410a8127016e09c4058919512e902c62b5903b208a198481d86bf064e22ac8228a930f3a15042d281d68143121c01984bf00ba326404e829d0652000405082b9188a026c0f684dd0a0604743f087e3206a40ec64e891512563f143ea86730be6333c98992ef01fd028602e8033097e027400084fd03da1374281836d0fc500ce0ca805d013a0a74194926d0142017464c809d0066121c05884c1136a4ab40f6828e81630ae4271829d068e0ca428187e10fc64cc43ae89b5162e08fc96b810f010e48cc73f92c70cfa00ac19692ef00ea07cc0f58cab0162049405b92768067017400081ed027e4f8c04e829d068e183c06f80328143017464c81950002017404e83470142344452540a1800227744948323061a017404e8487053a0d1c19484e10a06284c3f182b90eba08fc0b8810f010e48cc73f92c70cfa00ac19692ef00ea43cc0f981eb01622aec65580e90d3a448405092e682b712fc1938542825f00048ed405d80ba0372063c4251a150176000809d00ba13f40f8819d068e09fa049d03d012501760f884fd02ea000404e819d00ba031c0ad8487025d056e15c829b068e0ca40ad81dd0786478463884bb0586032e065872682b70ae414d83470652026c9f6815b0de21a4c34c92ef0ff201d400b862b03e504be27e809d000207c40ce805d018e0ae414d834706521c64a0d930b0d062a0c16085b324660b6c0ee83c323c2043c02d8cd1042209ec34485a3024a17bc2f98087025e44040c28497098226a44a4845f188e1f3417a87870445061628193970fc60bd43ae878702de088c4a4412fa83604bc0c284970982117c495906f10661f520c2c5030fc21f8c81a875d0dd205b4495412fa836248c4eb84c1064604ba063c2b905360d1c194809b03be360417d83b10c26061428d409b8442031c1e9809b010901760f88001013a13f40ce8329068e0a6c1a9862700b9037e11b80df0ff2005c1c1812100e64e8a02ec1750e321a8c541805d275a09a416041df82ea1c6498586830b66007402e82c126260b5418f81190442005c065806f03be0d3c13d405da61616cc00e8a830626017406380cb01ca0dea134c2690a9207842ff415b85720ca40ad43b5a2424b9a1a9c09d0c4e0d4a1d8c6190d2e45c21a9c4fd02ea027439087190536135c1a9814102ca0e543fc807486a7148429185b4869f0e246ae42e385720d7c01582d2839304840e49390830f33048274135a3ba1f8a097c5030fc21f8c81a875d0dd21b62084c0cf06a64a6409a812f030e1fe408442b580e61c7a144c4f9090509ce9d680bc847f0c8c260816e83ef163c2ca80bc830b4c4c31588d682eb1b1436187188003063c00040ff8232005a009c32920d9000606e809d21ea03740fb8013013a08fc07f8001014a026c6398181108a018c8d292c10216040c97b400189fa1c8c1ed80cf02ee058c12c84871db63a7c6ed8ff918e60614031818102ea00048d2849f0ea21d3c1cd907b0f7a10641399017080218bc1dc901284e7376c1f68c4d1fca2a5480940ff813a03fc11fc0cf06a6058c148821b066243c40558db50a0103fe0fb801309fa124c1bc84d1013a033c1a98c7300c63ac407987f90232042c229917b08b24bd2009c09d019e0d4c0099299026a04bc3fc8109030e11a407f42278522086c1988d7483ef0374361809d09ae05d609986d6821308848dc40ff88424232066c4d1079e033204fcd3f1c49027604e82e30102005404f40af8d8a13dc8ba409f81ba11ec194845709fa02bc19f812b0202125c25f84c1188e1a240848345057203fc83a8abb258e48cc8908061027a0594341867d0c0605d46ea8719013e4ab44da409f9a72027a0bac2d1005608fc0fa92e6821311ec057833f0256040424b8c470d1212fc06e845709fa04fc0848c990e660ca41a5870d1a263cf47bf86ff092618142548d8b21ae08c47bc8db48213040426084bf01ba115c27e81090fb21c240ba8a55069d05d619f8a4d0ed620dc08084c1076a25f2084c19512f502be06e81f7284a042415c80dd03ee326419484570512027c18689bb04e61f8c64e81751255027e14482b9065205846b4811f015e0fdc7b4809f1cfe00ac16e8f4f1ef2089c294913b20ea2aec62c865685131c3407e410988ae03740fb8c9909fa48e40ca830d137609cc3f087e307fa40d4084892a83ef037427e82b5076207dc52a8719054e37520fbc3b1056a037422b84fd03ee1c646ea83f7061a26ec1ff87e307fa40ec14443f785720ca40b08d69023e3da46fb809f1cfe) (q (ReplayFast.packedGroup 6 0x2e6049801501ba01b4067829f0136042405280f7005e17645bf409b80322de2049c093031e024c06e801509a204cc5b54093804e037400a809b0172138407d8a0101a2280c193809304ea03ac20a84750e1e27e2049c5b30b76024c4e640d181f6026c2838027002a037408e89cd06460cbc14d84c109fa27f42e289f50fc61d7411f8171021e021c54180d301a103ee05c809b004e130406e8015021a03ec997810103da2e62080c02709c20c9c260815d01ba005412c815b06d6043c08981110f62000c04387e11042140c1678475090a4c9c56540fb8a0e009c26080b9021a037400a8b9b17320474567848701f502e604d802701ba02e45d38a050202045c3f185c50309045e013801501721d7481d87b1059e22ac0438a5715ad040628380270172005406e8ba9023a2b5c191832f0536130427e8b9d08f6171409581350fc649dc5b9810f0eba02dc0b88a83010e034626b86c3079e186c8c98eb103be1734249818322ed026e09789f7004e130406e810d03da2de2013c02712be063c013809b0a0e259204dc02701720e0a001d0390005024e0558c8e80ff060c2fd406da3b6009e0ca8001017201b403f81950002009c5bf84bf01722e04270806d0152005428187e10fc640e481a903b01362b2488d82cf01d62df42d9829f03123dac04989f68137065405c806d09b2104c5b54027832a000405c806d004e01fe23d848516f20f4c5ba40278002005405c806d06da065403f84fd0e42009c5b54093808202e40368161002a332440040278152026c0b48259044632fc92687350ac607ac33984490882045c0d580451fca3a7c6708edb00fa009c04981d88167086c1a688df065a0a4c10d834d11be0c2c0f5869106b2093a040c29307cd005600a8080813b083c0944081810202cc04e80dd0202034425f81b1003211ec64a8a0081a3068408080b3013a246450184c113ee034427f8a00836307b44fe41a1832a027405989f6820302cc04e80b9140902ce040809d016604040d084bf021a138c06e81ed07661f8c207850283430404059809d097e043406e81a103da25920d0c4bf021a03740b08195097a2de2080c09d0202006406e80b9030b07b45ce4101816602740c284bf020205a406e80b9173a09bc0d884851715061605984bf013a040406e80b9030a07b44d44185832a04be05c8b808167027405981a1030a006406e812f03da2e6a097c01909c6037405c8c990bb21b9c1078aeb0a6604ba0c2c1c1098202740c28b9b174a0e247c5841517110616260833f013a03740c282ff17310686059809d01720d245d48019013a037410781a08693027405c81c11752027406e8185034302e45ce40b3834202cc06e8349083207b44d34419813a1b0c06e883d12c90d269bc876b106e47020d0c0b3017202744b64185897a04a40b280cc816702cc0b080dd0152065400c884f069102ce0d0816109c603740c284bd01ba1364054819517ee2fe48c98eb1016616cc5f0851f15d50616271818502190d269a28bf8834306540b080dd03420d221e9c0a907a50d2605c8c0725562fea0d0c4e3020206169bc812b08f6125c47840b98002061400c80b916f2061405c915d16d506161a48081002a02e427e80dd013a27dc19f8487030a040495a8b79016e2dac094876c830b037405c84bf16fe13dc05781a1019a06148b143d3a1ae0f4c20c41a1815e03340d04419a5f20e440d544138a4e045c41240b981720d2631380dc8383130408040b981721a8406e40b9838202740ca801501020d2405c8919020212d44b2440f88ea12143878b82817307040ca9239081e104c20c84b513fa22dc24380b88833104c25a8b98882713f422b85c507fa1f8a207c3491406040425a8b9a87ff23641c58d4487ef0cf489343eb8aee0bba1d8c05502790c2e149906285f317cc17c420f89ae1b0c9a283cf072a083a13ec0d311f909963478bb6835b32dc21340df815e037a08ec0ab0bca0ce4209401981ba11ec08e8001061606b425f8265015206544fb812b1a5e040493b8b6b067a020405b829f0c1a006413e4265823a11ec26f81ad097e140c3f1903b08ae0c2c00080dd09fa0994697810105ea0204369829f0c1a16cc32c870d07fa257a132d23913ed06b61858265023a000450181ad12d606545bf41ad8256000423d84c1020249dc5bf8081016e06b2185c11d0616065400083b08617047423d84df061612fc28187e30002037422b84fd07fa0e0a185c11d00020c2c0ca83b193ee4ab45c0430b823a00041d880d1140625ac1858ba88763047400089f717020c2c4af438392324ab44b6411d823a0372132c26501b90dee9568a2086db02a42ec8c851412112439a435583060d4e269844f1aa2112a1a7c2df0b610cee26885be863f0d34933401f8652007a186c31307d50a767fb829c833300140cc402f805e4c1a06bc47501ad0bee292853e815f134405741c98d0a0722113c0a3044d0bde0408b2085bf026428242d986aa224214ec31305bd06660038198851f222c12b427f89ee0f3c26880af019a0bda117c27f1d0e08bc73e427f9ee6319c7e1413589c604d4281426f92da230405c8ba684d3170c2074223867649342e6874084430d0c19f8b44825f130423c85030fc21f8c81a875d07664b5c043934517f229446038be9025e2fea07dc4e30982) (ReplayFast.packedGroup 6 0x16c27d818905e6058c0a1844906a21b146b6886b0d320b0c6d780e1030210e2070c34915420a5202dc2f3055e150c1a883e5057203840d0860d00b503862a1915d0a860bcc1f281430892129c30580e1104216dc1a482a502fd038607084628b6f492c21c8597815e0334687405b992e21249289121060a0c6402d446b9006415423582c3855e164c0df8213222a03a41f9405b855e0ae430681dd192e0f0c42482c304f6016c963451d88c605a420c83e5093643f42fa81a0895b165c157821083470024391417f86a21abc34c8693095a1d14391417da2f203da011c327149e1aa43ca8821004640e40d1817d0a3a05fa2dac8e51a8e18b431a901a8b63060c23d845f149e11e22cdc38b0b350c0e18191ce87a702ac2ee840082372df40cd83d28003000408d4009800200222c7c0011d4115ae00090be8ac700049b7456180022bfa2a2c0012605150e0008bb08a83000492a453f80022f2a295c001119d149e00088988a3f00045604507800227b2282c00116c1140e0008c3c8a03000461344ff800226b227ec001166113e6000897689c700045b844e180022f0a26fc001177513760008bd489af00045eb44c580022c1a260c001181d12fe0008a38896700044d144a780022fd2250c0011861121e0008c32890b000461a44838002289a23dc001124911e60008a3088ef000450744638002287222fc001148111260008bfe887300045f6441b80022f8a20cc00117f9105600088b888270004568440f80022e3a1f3c001172d0f960008b7a87a700045cf438380022e821bdc00117450db60008ade86d700045884353800227621a4c00115d90cb6000887c8643000453a431f8002299a185c00114b10bfe00089c285eb000453f42f380022a2a16cc001155d0b3e0008944852b00044c2427d800226ba13ac001132109be000899a848300044b3423f80022ac2111c0011265083e0008a9e83b3000455641cf8002106a0e0c001169d06c60008956834f00045af41a180022cfa0ccc0011849062e00089aa830b00045e941838002290a0b6c001182905a60008c0082b700045224137800230a209ac001188104ce0008b62825f000458941298002305a08ec00111e9045e0008b84821b00045a44101868613a43aa88310ece32840be868905e503ae35b86b10481035e3418352818f1c2c843404980022ffc02480c709162fe2063c00117fe035c08b80010092139c0958bff0a26031c3b4906f0ece1d740cb898908ea03ac22f849716fe2ed42568a8f01f71a1415c81bf09760b5c190903081d700045ff868919162ed2063d02526f203ea024c00117fe035c000817717fe043427680eb018e065c4c48101023a04a4601813f0092301c98690fd0ece17cc2fa875d1686034c1a6916321be073c5f84049800203ac5ff81010252448426480c7025e442c09e810b015e0122097c10100c604a600080c701d62ffc08684ed0322288408e8c0300822f9c7968d0108222fc41e788d921561094066840d0be6469402c90fd1c4a301c1d0824707023c9a08ec00117f22ffc4528117a55a301a086c00101d62fe45ff819102562882080c0c709122f9a075c00101d62ffc0cb89890322288427580c717ce13242108ab3089a043c3bf8101010e03bc017854f23a607b45f884c502da1d6c6598c071b022ed2080c1ed00022ffc3bf80eb0992108422681971312064451084eb018e2f9c5f881010e16301c2448cb31d3a1d6c328864d19b600bc5788b7f00b200c403c811921f6414a080c00117e22ffc0758ab30842132427580c717ce300c208810119d235246d28d7b242e29f2080c4891d3903ae0638be7091200045ff81971312064451080c701d6021c01d81ed00022ffc3bf842109d62f9c5f88387098a15442ad8d2d021e05b43ad8cb3180e1c2c60184110a5503ae000810d007e031c5ff819713122f9c0f68bf121520e1c7f68551020203d40758af101223a4c70283ad1d35044e00583d70709043600080c717fe1dfc0208421099234b42ad8b7f0cfa07b41c38005258a043407b807522f1043607685310c96091c38d4101845e094457840c7871200045ff849100022ffc06b800117fe2fe408084ef02ee04ac2648481018e043c5da8153151e01dc712810d06a21b14031813d02ca042c25c844f08061c0c34c83d5034d04362268109884a0042063c00117f204045ff84c909de14540cb89890212125c2628bf1176a0d44063833f0c4e2d0a063cbf909022ed40958177188e1a245bf92112162031c09b410989ce1b140848a4d0ece2dfc5da875d05722a3c1a8816d27ee05bc03b808715e20c8491a82a319d612ec0f285c90cfa36ba084c2f5067e05bc5da8b430eb640e4547829705b10406603837b000206445ff40fb852a301a075c25105462a3a06ec54d1e2d035e0c88a2081ab1b1c36480bc81a3331c2d040cf8602471205cc40508c502962b8831e813702ac66940938ce61ab466686b9202101b62de8a18805f035406b802f07ca0e847ef402f875a4f82013c00113fd006627684b8802b16ec2dc8ae880030004017818f002a0374049827d004e01b4049801913fa03741d9818a80db005406e8093005e326400c827d173500be06e8093002a0a7c013806d019e02e4193812f0136042405280f7006200bc2d980eb08ea066204dc09b0125))))) (q (q (q (ReplayFast.packedGroup 6 0x23e1d9818508c609d408e818d090600240b6808f021a069c094833f022e0ca415c8c9d0ece293426084f30d3636042af93ad0976091a231c197032a106a22fc369076511262108ce887a32f7c2dc8be681af0f440cd80d7085f4ab45f040d787b610842458ae716ea0ce406b43d187a200240b68aa104ea10660ca805a87a30f443b38831261a0494274834314a21bb43448a8103362f821e8d03b249610643ae8cdb07a11066004816c87e7127c75743d1832e09d21dac4cd0d86122c210868326161114803427584ea066c4bf43b39756066c26f437da3ce0e1a18dc40306a90b3e91c827c8477175c0e28685237907661948e7e834f131c11d82428317002426e4185830a002402d811b0652063c0ca845f0316069c08a81d8834f0b8c0d382b90652140c38c8c9d0ece4de42508d990d363604449857d275a184416742938526423a173c21324760822171c19b011d09c629291b283d707ac209408f811e0c840c7808f004e0bb4047933d06f508de7e486251f95083e266800883e70d4c87e812e83d70e0c2dd811a8033132c1e7801883d30d3491341cd85b20c2c1118aa1041d032e1c1841304822a84207408f865206540cd8009011e043c0658abb078607340658abb03d608dc83a40cb81960b9c1d980cb03ba023c087819b0012065419481cd84e2073433983d0839b07a415c82d315f20b8a065c08f033600240c7829b1baa0ae41948039069a478406581f30de20c6c4df8cd122420b4c38c86f10c8e1a7c108852503990c6e1a6853a83e70a6c15c818f011e08dc065c5790d3a4bbc885408f831e0ca401c829b069a0fcc04785790b0209ec07485730769023e194829b05720fcc16a8667258e023c1a681f306360df40659336876b0ae434e858123c208441da43f3865239fc047829b157641d40f481eb22520b74138823785720a6c977832906fa0ae414d92ef031e0d3411b910b07cb048428d43d185b2036c11143b385720a6c9778329069a08dc65581eb06fa4f8c75c437d85720d340478e7f05aa4b1c894867d03e50ace07c82b285330a648cd435786ae23121bac56d23190d5e559803f1a590d562649158858b0b1431186250c52408219dce270296385a172c58d0c3d0b3e25d80bc8553177c44e42a798de41948c942a386620a8c12841c7866203e40e381c305470df4126429183da140211cc87b115503e615382e503220a8c4de82a701f20a8c54382a705460a4453082a70472012415485b9059e0c9c1518283067e34d4410882720721ce45268a89252e0e24542431796364de44fb423985ca08e407c819101e60a8c1538255067226f419d85130e0e2a449568a8908420e2418b433b8fb229c2199c4cf0fb10c5e1c98354859f0b940cb82a3054e24ba154c2a705460aa45464239854e0a8c1548a8d01f20a8c1538239150d090e2fa925b21fa478c4238830804713a4360802284730b3c11c824305520a8c1538317009216e400d871b14e2341c53c4317a61629c216dc59b0b410b3e167871705c90b3e17280f9059e0a9c07a82a90546124416d42ef9e8239940a38f0c85b716840d98a84848b0d6c17540f985ca132c07680f305520a8c14882a719ae13b404d8c6f112615ec07c8243048a174412380d51d62236441e8315281a0b6c9fd8b6a85cb0a9c02d42db86b60bba085c10b02790b4619881c309e90b3e24890a88593156c44742c5a056408c317900a84ab0ce42e7825480ff01fc05e41998332066c5f74287899a0a1a161c3dd0f3d0a561a4828503410996164826517f506360c8818c83cf063c02d418d831e106a011c15d0b72008a0c4c00906d505ce985842102e612f447b4181859e066c49f417f8e220dd2046c29b011905de2aa82d2811b0aac18f40038f4e1e543548821011a04440014143879e13b407c840c825b4bb43ea411f8a424b72070c4cb22f503160628eeb02a638a2062c14d0292386204fc09f02b2055c707408f862e00ac168405b80b605a42a183e505720bcc0048049011e1f7c25380c50832062414a80e1104240d48d787d5034217cc16240e1a08a1e9c3398ceb0691031625382af001201241f287b70312068414a91c110620ecc3fa8180811f016c004871d07ca0bcc2a1808f01c20abc2318009009205a498692ad21fa1d9c25385f3207619642d9801d1156031414a902f06910386179808f055e118c02d80090e3a01240b4854307ca0ae40928151029a04ac0a48c97094e0684070875b1042411c14a8161205e03141a440e19fd622b468182e51f8e391477b81ff0882368a062d24b097a10e2047c46300b6002438e804902d20f9417985430832147424d81490342496c2fa88310eba40ec0479047052a40bc1a4934924960d8421c408f9e22047c0ce405b8a860f9417983510012016c391808f2116067415c8161205e0ccc6b48f69226212ec33e88be811f150c17983e500b6002439181e707a2023c06283f30a860f941798189052a016c00480490e460f440f3808f018a200c0bb9087094e120420c82e701c203d403b80ef092611847e38edb1f460d241428d0481c30024024923501c20d5c21c408f89f6058c36280730c56048416d818d1e1216b4217405b87ca150c0a1844906a20ae4179805b23620624235817f0de2190c908812d011e0cec0c0c0e1087105fe2a183e50572) (ReplayFast.packedGroup 6 0x26f211ac6c3069a0a0419a808d101e1e1c40690350b7a0a6c04d828306be085411a891d14a2260c1c4834e846b0c8c11a408d85360a5c1418a910b7a023404d89bd255a0e2454442ab852e24ba046c1050119000600082ab077103d60f684c4811b0dfc31f400180020ac402d4001800202341dc400184b20bd400082b30652079c07c834527da0fb407a88930022478207ac2b30002007c07a802f08ce224c55d43ed857233042fe8e7e87d30c9c192818087a304bc55081368797337c293812f04860d4a1dcc3b90239056e242815b26f204ca1dcc7dd000109ce1ad8272876b32d42d143b3806a0df21cdc33104a5055607c8154811f0e6c2c4406b80d6023a1d2c3a5011d0e9e1d3808e87470e8c04743af8912023a1d0c3a1011d0e7e1cf808e80d301a404743ab8756023a1d6c47f011d0ea61d7808e873b0eb4047438d8752023a1bfc587011d0dd627b83fe869f0ed4004424586a2091219cc6471d310cce03b84ac853b0c5414e405381aa014a0a7c4d3029d013e027837481bb190406e413981f204e217dc52f05f50c4607c88b2850f14d4143430d98860022143c28700110a06140800885cf03e443a42d5841e4fd2165c03f070e10d43d542c982be0b2a163c4c7062109d606a8dae84ab003416342498ade022211bc39d011d08c608d87d715dd07de23d818506a6060c3d380270652209c3c482e30572141c53681af10ce07620dcc13127c5058e2da8d4702c608da0c6c46d08de0fb20b1cd470c5218bc7e7409f82c6027a05cc50f0171061e205865a82df02e41cc407380e601bc00b41558352369a0a7c6791ab104860b781592791041e9ec81070296055471141079dfa3b9c0a78e12805f00bc1e5808e81073c84796862d1e71010e04180a3020e06e412a80f904a201cc00484ed041e0ce40c38043031a1b84090851308960f2c21181f6831b083c00486d5088214520c3c08306fe04860418107037203e4051800900e609442f0920b05cd041e00480830146066c53881c302420cca082c411011d020e082838b001213b41188c91041e145407c8107031a03dc082807705be020c905833904921b942f08187089509262e483390d861b5412880cf061a1574868867b1b5d08c608284910011061e0c380590856005a082c00909da08c41078515020e03e40c680f70106066c16f81970492112c22686d50d06041412880cf10f22dac2f882e88493109454c4231811e00240c8819b041e0ce4289907d0dc2173c339848b0fb21d041248617241608c408d42498012041c07c818d0a2603dc276916b0df60024905819b02360ce410786e10ce60644118cb8116f211f44fb4187830e1524061418d869e03e408385c9041e1b0c0c6416d943e04ac5fb4163829205440a68e14825308649c64107820e00241078339025241f404182df01de144c0b1838d11a6005a083c009041e0ce4094907d111e020c27682df01f21b0c077816307160e3443a8017020e19a425c41638012482c107808f04920fa4118412981de058c00481290bc2020c16f920b04920e3400b810702d9092604781df0461058e094800909da083c19c81628253173c0418009067204a40778c550e8215d40d9c1b3011d04a6361820f0012482c27680830bc21c1c36a81288463144c01741df8aea1662094c0f90b66007422981df095e0d3c09441df884a114a0b6c00909da03e42d9801d0d86083c25c86d50a263b620b1cc870a2904a636d81868107058c36180090dce1784107920b067204a42488c9118aa1b5411880e502da020c0818063035105b622793f903be061a041c33900121b9c094819b05be05b41c6808314e105b619c80090dce04a40b18231049205b407c83b9042508c60b6816301f216cc00e820f0d8603dc1a7818d884a45e20b7ce5102a2388a0b6c33900121b9c1dd812882c7002427683390dce04a444786790ab60e2c05e8407071a1fa2094d11d05920e1a003c005000e217208ec1e70339045e6ea856a821b12f420740e78baa08c406a936681af0db455084e0813706440f3408f811e106c04d8be10efe023c06b8be901362f8425a808f021a2f9c20d80d717d2026c5f0848b0992118c13a8b750e162f942108bdf07a24eac55087950d522b9c043810f01f20a8a04dc08f01ae2fa420d83b306a2026c0868be708c609d44658be5149e2a844108ae7031a40e491f8a1726f22ce204dc08f17be023c20d810d17ce035c5f4846304ea045c41f8be501ce1d8c41588ab0f4e16cc04d8ae681cf023c20d846304ea04345f380d717d2039c3b384c7064e05c404390a50f9e023c50b841b01ae2fa427793790c122ce208bc08f023a045c5ba411d811e035c5f4841b0a26422459c83cf021a2f9c277846304ea1d6c3b1903910564de450b81630fd61f3c82a880311b22f946f085790df21e9c5734117811e106c2318275021a2f9c263832701ae2fa427786c502e205bc043810f214a10f446a8315060e0b52086c08f0836035c5f487070fb22dd2080c42d1b91035e047841b08c609d40c68a1701ae2f9c086810117c10436047818d255a285a06bc08f031a285c217808f031a285c20d81ed01ae2f7a047c19b021a023c08b80fd07650436047846304ea1c4c0b68117021a1d7481d9047208a043c3398ccf0765043604781170e1a04a422f818f0905)) (q (ReplayFast.packedGroup 6 0x470416e408d80da0d7c0c8834f01f20234024891d1446287c4e88aa1143202bc0008191069e03e44e884ef154228643d388270e7216ec141837f0c7217cc06f40af81e60aea046c06d069e03e40008049011a02bc5778c05154206643138aa1033203c45a040af811a01b41a7804901f202bc07182ad1156208481c937915722a8459d40e380da0d3c02480f90002038c55c80f181e24de2071c001069e0acc1dc806d009204ac27382830b761e9c410882720721ce40bd80e30c7102be046806d069e0a5c0578627152102be14b834f009203e45438aa114a502361af834f1316023419f82ab129d0236036834f00920d7c07c898707d202344a7862713021d9469a408d80da0d3c024835f01f206044c385bb00020fa49b587851042493c69a808713020af4057833480db0d3c0c8823d01e6115c07c806d02560e5c096808d255a2fcc13286a3027e2bcc0488e72811b0d3c0c8835f047a0bec36580f9072e01b49568af3025a2fcc6568b45011a2e02096c23d00da4ab4000834f02860a5c548406d872e0d3c0c8823d05f603cc0008283144601b44fb8683261608d42d9837f025a13b4076817480db06441a780f913a20c8c11e8a2305f601b450c809105f10e5e1a7819106be08f44c592ad123908f6079834f0002324438384cd0fb212445b58c8b0d261a6411e8397023508f6154823c872f0dfc1da9001020a2dda17cc4e503220d3c07c82f913a10bee50f92ad18090be681982dd93ca0a5c4de42cf8286000215dc0f90002124415d42b185620002036c9d100da287a164c3a107563f8215ac257072e00b4723419183220002156c34f01f209a6024801515de16ec1348198850f0edc21f837d073109f6076800102860a1c66b426f8a263fca120cff308523cc2112c2251fca3fe41d08e60844b08947ee83ab1c9d089611b83a51cb106c626481b084470d44411421f9d7a3aec11b8ebe811f023c7d78fb50742390a0d8c4d5036206e6171811c836306c4449805b1956201455d41b18572016c194821f0372129425182dd06520ae40d8844703b106c60de81f903622014655421fa832134485441b980020ad425284a300b60b7419482b9037212ec0d8869d0d2a119c05e802f044a01ca0d8c2b9065212ec83a8abb275a146c0f282250179063e15c84bb04e505e66ea819c829305240c24131a07204c20a4c5450bda0a547e941318a0a4de424340ad80b6018627c800900c20b8c0d840618446090410f8181065604540008149036e1c64030821522624f4439d4061843e06041958115031e11ec27f8149057233ac38c8673067e061405680610d121a6c259812b26f212043b38769188e40ec39b84970d7a18c43664061836e2c04195834524222aec434813100c20b440aa40ad843e06041958115068a063c23d81490e322c04000833f05be13dc056826f0f221bc43b59211157621a4092813100c205e403981a9016e03da056c32b031e11ec19f834509ee09bc2f986f1015a099a137c2b919d62c046c0870310d612cc22086990902358425d8274843f063c23d833f09fe05240c286bf0ac60d141928285042e090419482b9043e40e43c58feb0f3a293413e84b30d360be46c0421f8b761e144108a6d25921b3a0a4d23904fa0904111800905721edc27f818f029206c423d8541255a0da40c084b3207633ac0db821f0ce62324092860120ea1b3434e86950b661d1440e80ef11b9087e156870d04fa4ab425984e9261a1dac41b86ed0d120b7c1208b0107ca41d20a4c14904de063c23d82cf255a07b4259414985c606c410b800909fe0c940c7847b067e0d1435f923904fa492c1648820827305240f384f9001213742c780010d5216cc2dc85bb09c20db405583090b921112067c6a90b760db400085b30b72138405580cf0272036c339852b066247f40e2825309fa087c0d384d709e60bec3298566878b14e4230413ba2de04ea1e0c0f90286012e26580f301da334c637804b0bd10ac627680f301da0ac21dcc58506fe12441bc8077005d050e07680f30286334a180c217050a23aa17ec30122c90ab619582ac84c73b341d18ec282b33a2c74a83a31d25023e04783ab046e38fa047ce41074a3eb2028c0431a91011e2d2804f0ada098c3c04021808e38bc01081591ea9011e02380211eaa0f0435d8f56808f095c0108f5505fa346411b838d1ea6197c7ab402187723d4c1f683bf1c5e00840288f570a7a011c1e287f6808f011c0288f5707723d4c29e825707da102c7538f590aca023a023c3b91ea60fb41df8e2f004201447ab853d04ae3aa428c8046878b41ec32443b987da0f141dc8e2e87db01447ab8257073e3a921dcc43f02a63bc200fc01f05e9014612b91251e2a0ef41dc8575077a45ac7ae83ed1a320bf432f8f5322d63d748928f150aea0ef4310825707fe44bc0ff8f4d00a21df407787c11cf20f840e743ff9eb645ac3568f5c87db485c3568f5a877338bc1d081471ea610fc778435f832e00021a7c19b00010cd60668cd686671fd43b3424d85720cc407c85c90436089c8fe834d012e093201fc02f007e027a158d1630c8a334a14dc1dd066508d6248845c811b0a6c14b829f151a0a6c024808d053603e414b8a52811b0d34140829b052e2a4400084ed01a60d34140808d101a40d414d809b052e08d425b840d23e2) (q (ReplayFast.packedGroup 6 0x240ca8027015a13a41c180db208a208481c8c8c81f7016c339837b032a00240f38027015a00041c192ad07ce23fc07d85f30a5a4964418906b03760c8207dc321054a0e4c3a240e7879e13c40734081905e00148ce403d843602040f482e6806f1ddc091803d006e0c0a07cc209042200f40e840f3899a1c4428a40f181da0fac2cc40ed8b4200542d1408d811a03b46d583a918b503b61d5838d18c502360468c5e81d70a841e240e3993600542d040e1832a02b206fc0df046e0e8c7db40df9f5a0e347d840238686008a05cc31b2349008632b8163030900562c9854f0a9a154c01080b901be038c2a880e101d643bc12b9009045a0052075d0ef05063aac73681d52011038e06f82830aa602e42a7859300b63aac2b540df817200847df82070042154405c85951cb208948928d2a817302e428980de802b000402482310b7200543eb8b7681bf16542a78551004202e42908ab31e3a503409040b98b26068c0008195017200842a8854d0a9e037c6c383c9014603bc22885f10241037e06f80092312151206fd0050d723fca05cc5930346037c10380b901d61c242a98593030a15342a7859501c60b5c0f583830656093c2dc849306320432071c2070aa215342c9843b22f615140778d8681bf154c0108551056a153c06f8e57224a053479940df8aa6008412b920f0eea1ebc1b285530042095c05c80eb0e12164c0c284f70b2a01042a8854d0a6e037c2dc80e3018e0f246bd840f1b9242aa06fc0df070502e601084750a9a153c2ca8521200a02e472a814d048102e635680b881d703cc0cd80eb004215342a785930e42401435c826e81d7164c07585130a9e153407840eb81e6164c075854d01e60084076854f0b2a0b544478715060a00045b5854706720ebc66c8fb481e715342a7859301e31c64390832f261103b62c981850a9a153c08d82d501d7066c38d40df8aa6153c2c985230a42016c755832901be1372071c593030a154c2a785230a4216ec209805b1d560ca41b680df831e1c62063c02d06ed02be17e906c811f11948ab406b880610c2010c5510a9a153c2c985950042023c0cc806b030a0f7c0578060817345ac21b40af815e0612035c0210b2606142a8854f00d602be5598f1c80d716542c9854d0aa2154c01080df00d6061405c80af224a144c86140af830a0eac00080af00820b247b08ec51afe221c12f825b018e3e3c2018355196d02e62ca85930a9a1544010808f0332037c1d580b901ca3a7205cc595112a00842c9808f0332061402085510a9a039495280b881bf393c0c28513075e3922057cfb30a263eba047c54d0aa2164c01080e10309018611b83a11cd2144c72e40218aa215348c48595020a018421c8061011e165408285530aa215342a78021015e2ba408283af0002065c06f828513022cec3ca8ab301a6021c115841701ed037e7e985131f8502be01080610002023c2ca81051b0e021c0cb879513010086000808f0b2a04142a985510a9e16ec3198021075e30245598fb3228e3eba030c08f0b2a04142a9854d0a9e164c0cd8001032a018405785610656093c76f840e815f1aa408782d7081d023e2ca8105015e023c0048500811f066c04740af8aa215348c4408f811e0024024408f8b2a04142a985510a9a153c00080e1015e012402190ef075e2ba4289808f045d02be2a6855101c2165408285530a9e18cc0008049008643bc1d78ae90a2608bc16480ef1cb9023e000851301de023a04ec00100ee4c62049c39d1e0a051c79b408d9b4a0e746df406d9ce20f8c79f404b98de0502000c08d069e03e400080af052e024c08d8ac91636012c5bb8cad032e257a025c06d069e2de407c800101da050c04e804a812702bc14b808d0126037c00080f9059e09f402540df80da0d3c5fb8b3d01f22bac0008beb195a065c4c14093815e0a5c0468093069e2ca407c8ad91766000407680f3032e25bc6568bad099609f415391948127024c245800081270234057809306a20c3c000834f01f20e2427581b10a2a05cc38d40c79cbe3fd41ce83a1201e45347f140938b22024c15c8297069e00040fd81f503fa065c06384b10091031e1a786cb0e36031c3658191069e03e400083c10bda0ab41629021143e30140758986818f03e4000934907820ab4734902120120e241ce409385720a5c1a780f900021a6c8438d8105020bac02481d303fa024c0cb83e90302031c26388290a124eb407d8602818f0d3c07c8aef009234d40f68ae881270d3c02485f3032200041418093143e2d0419f821704ce1e3481d924b03da0662049c325050616ec063880f20761b3c2898092818f17cc31c838906fd02be046806d069e0acc53c8a7115120d3415c80af0d3609b46c040af869e29c453c82b9011a0acc1a680f914a606444de806d15122a340008a91015e0124a0383250b761e9c3678363125d02be15c80f9058102360368191069e03e400082af053e29e454489bd14a6031c548808d0e2201241588a872496202c410408d855e0d3c0368a890efe0002036c08d255a00040cb806d055e00041a780af0e162a42057c08d00da0abc1a78a91015e0fdc52640af80da0abc1a780f90ece1d744978a5319b60ac4543408d80da0abc0c8834f137901b604692ad011a01b41af8191069e03e4024891d143e27443d38821206a) (ReplayFast.packedGroup 6 0x85c191801f000201dc10981af0a6616cc119838902621e12015c09d030a028c14280a5015a007c00080090a8a17b40e68fc906fe01dc0158cad0a0100ae000809d001215140c280a3050a17b47e980a5015a00ac00f84ab19bd02960ca802b813a06140008009052a00aa001c325013a06142dd815f0005028e1a481950a3e079c1a9833f0a4e00241b5809d030a02b41f484c7048604bc05185450da620842099039149a13140528d8106d902961a483290696007c04e80010c22185c1858367031e4acc87f81bf275a091a051c1e706a60f3c0518767149a03d2051c00906d62194056402b834604740a480a909b2000400f809d1f9a0614004836121463efc88386291fa9007e00f80a309c5007e02d80a3003e00040ca802b015a062c2308111010e32f2015c0a5032a02b40f380a3013a0614004802b021e11dc06784dc805700ac00f81f903ce028c194813b03fe15dc04e82d7013e123490b40a58056007c0fc81e701460ca409d81ff0002163c05280d9014e3b940a98e1e814f00ac00f81ff013a0614004862d0c6603146268e2b02a63bb2052c195015a028c004810f014a19cc05340a58056007c0fc81e701460ca409d810f032a02b416981e70146163c015829d015e029435686b91e7502be0518009014f036c26e40a5813a00ac2bb83bd0105028e015801f03f2079c000800903ba078c05182b900b6065419481d9015a0b4c087867301b6060c05280fd014e442c22080f9090d029e00480a300b6007c0ca80ad013a00ac0fc81d9021e0ae419482d30ce6036c0ee8505030a02940c48cad0a0215dc00a80d51079029600f802b0146016c0fc82b906520b4c2bb834503c60054173867d04e9028e0f380a3033a007c01581dd014602740c280a5052a00040ff80a71c8a00240a481e30aee005406a81e7029a054c7918ef704ee442a053c0a3013a068a052c01f0056078c0fc809d000200240528337014e0c44485821d03563372052c11d0147007c01581e30aee02740c28009032a02b4041810d014a0cac17381150e32028c35483750b72103a051c0a5013a007c0ca81e70012009c01581dd05ee07e400080ad021a41ac3b382df067e0cac08a871903c60b9c2bb8083021e0dd44858a4d014606a41f3851b24510296086801f0056077400482f7013a15dc0418195015a079c0fb833f014a12340f583e70eca22aa052c09d005615dc04180ad00121c3c065401f803e016a041c5a1002a1662015c0fb000200ac0778d870106027416d40838056081403b801501f602740f3800100121664076857101061c6405780a508aa0c440bc82f701d209e2041c015013a00ac03b85990ae214a407681e7022e124c1b8808301e2035c1224083813a06140f380010b1e04fc04140fb8056027407d801500ee077a057c09d0002002438c805b01d202bc13c84fc822f02741fc9171034503ee015809d0b420f1c07d8e7700120bcc0ca81cc81f304ac2408f2081e3027400a807701e10296015809d0002005403b859901da029206bc2bf076100ae015805a81a302740c281e7004e0dec43982f681774c349be8136806f02740c281e705fe0cb418f81a7047d00ae0ca809d000200ac1a3834b068a0d740c582f5041206bc01b92350ad500de056809d030a079c1e584fc80570654056809d030a079c0008009003e0054104802b01a20b8c06b9357006e06dc19481bd1b322aec8f081790b46462c1ad86f301c60f646fc83d50632103407292a9088645341de84010252220c05d85450ce603f431680db02a63952071c5b30b560074898403781a2000400f80d726ae0054071832b006e180c30a85af05c216cc00e90c8806f0004071832b01a202740ca801f041200ac00a82e901e20c4c01b811681c70344000801f0412035c00a809d03a203e407180f1022f0ef404f40e383ce371c89040d7813a00040048719022d0346000809d0012034438c8367065215aa068c4e30012137400f8001041206dc04e818501a216ec1b640d1832a02b404e801f000208240db80090f2a021c06b85ed023e4a1406885a921ad035e04e8195015a1aa4087801f000208240db81e7018a04fc27980e325f2035a00fc09d003e0c8207ec09d030a00240c482850a0903ee04e800925bd027607d80fd013a135a07ec09d03ce03f423b41118fae16cc07540fd80b6038404e805b09c60ca4274834302be062c00092ad0a7e07b42708aa106da03f4418876724b2328463d930d0be61a2405b8125072a4eb49f185310352072a07ec4c7064e1afc3ae903b208e1ec482288ab0222021c1ee86750b661e7c129841f042a0adc3c1409d83ce002404e80fb00b603f40ca80ad025a060c09a818906d24ab43ae848719b60a42096c05b01fa0654056832905720b8c04e81e7193a20c4096836906a6141c8e08aa1097e07b423c412d80b603f415c8329032a02b407d8c9d0ece0b8c04e81e707a207b40ad410d80120e0a07ec419001203ec04e81e7004e0dec06592ad03da0f9a04ec09d01f748e402d409d83ce03ec060819d01f6030405682b90662079c000800901fa0d14168810d160206dc42f8ceb0976046404e8183026a19f40aa92ad255201bc0f184871aba14c2086c0fb018202b40f38001021a1fd411f836905fd043600482d881f7016c0f382e305ee150407d837b03ce)))) (q (q (ReplayFast.packedGroup 6 0x9474e800701b500b612b8fd70a9600b40cf804d01de145c0ac90e300fa1dbc3ba872f0e9e463a05fc0d9073e0e8409c81451f3a03cc43c8f71017e03bc74d4145800603641d08139028715d409d8f1c817f152c11580be8273000c0178e3b026b160c09d8cb681b3000c7c78cb70b060364097c13b005d03662c18cb700023ebc00188791ec203647ef8635025e3dbc0778f191d1a06644468e9d04be001c09c8fe3210e4102097c0011f5e3f7c31a88791ec209644468b2a81b3000c09d40cb8aee07fc05e859d00624cb205ec05722e5000e05e80d900a204d400180bb019619348bd40eb81ce4622001c3d301d6039465b80ab01824624067842700061aca05ec0bd01b103ce00080f3073e3eba06cc02f00b2036400080ef00ea010407880070172195a078c0ab0152025a06dd0131fca0e7c7fc40d9805e03bc78c40c39fc201847f940bd8aea050406180e301b204bc00386470a9e010421080bb004202a4000839509b602f433e866708e609ac0818075264a05f2061c141004202a42ba8001105e3c7444a80ab01b603c40058005103e191c05a840d01863b6408f854f227609549d68744828315d4041413ba42e036209bce051c66223472d412d82c20c1c18c8145049e508a033c0671b3a0e74177403981c632dc01180010732469441780cf0072058c13d8279168104a602f872722f1043663f812880b7017c0b74007800204b46538059021a001c2d9801d00b601dc0098041084204bc96280ff00420a2c9a5412d821a001c36a813700ee004c020808d005e456c219813b0259043600386d5026e016c03b801300820434046802f22b610cc674813ba2f2194407b410d800e1b5402d8077002616cc0208059194e0e648d28d490ca205ac00e80ff01d2030a07fc4b9258a047c1eb80fe800f04dc00980070a42155c017805901b20e6205fc3e1004900fe0ac8ff11f6a3b2c05f8f92800f04dc03b80130276190c0868141005e4474003803e8283329c07480c3089504ee09b8013027200bc88e810d000a00e41cc413980b203a401c83990272010c2f5852f1ab504e62f38f171a7904de2ba864d010504d6028840107f619342548096826718d4319900c826301440b39056825b02ec096412f8842047a07ac0f50afe014a096c0a9089103ce06f8fc081232a1c048892e800703cc0014129850e000a05cc0b9000501860308002824b0ecc001411fa136000a08ec17f0005045e24a8002800f001c001411587e6000a088c37d000504361ab800281fb0d5400140198032000a07dcd95000503e60c9800281eb2a0400140f1914a000a076cd1b000503ae41f800281c71dfc00140e198aa000a06dd16900050366559800281af324400140d19a5a000a067ccd70005032e62480028183335400140bb89d6000a057c491000502b62478002815713b400140a98992000a053c711000502963858002814713bc001409d8e0e000a04bc515000501de288800280b7143400140518996000a01cc05106e500de285800280570eac806402780820282011c19b000500860cb8002803f28642dc8a1e8027144c00140098916000e02d8195015a004c0f38027002600241c1805b0042007c0098003265e0dea010c02b003e02740c281e70012008428381330a0a1064056802303da0702010c0090042004c1c1402180b60384010801f0026000c114809d030a1054121837a8057008400f8003013a06140158037094e05a4095811d10e6227c0d0403780560b8c0108013006e04ac1f34037803e004c06840218026079c013401f8056004c04e818503ce1064056805b05c60bdc0108027006e0f9c9bc87672076293c1fe801e806f004c0864021883200ac6c085f3015a004c04e8185001207b41c48383081e00841bf8105047100ae00984e2804302740c285b903da007e20780138006030408e801f013a000400480130e323752009c195003e062c01080ad0072004c04e818503ce00243b3876b207620dc52785b10382496c09b4021803e004c0c58195015a000c04e8185027200840758036804300e4001809d030a079c2d985b9017611e200fc02b05ea01dc01580010696079c009801f1baa028c6c0912100420ae401c80030662027400080090b66038c00e85e7012e05da051c6f70de2157a03bc02b00260bd44498caa805700ac0018331003e06dc05140398056000c198801f007206dc03b80a39b3601cc8b793e2807300e403bc1f1023900e617a8001000602ac2e480130662007c04e81850012375415c83450e32432427b855f0de20d6c2f1816280570b7c0014013800600e402d4003803e02740c28001002616cc004854502c617cc00183610372189c0f3813903e616ec03b4013803e02740c28001001200ac38c80130bda3f4c81086352011004e015809d00121c6400180d303ce00040518419033a06e42b58013057a4bea051c087015202b40dc8795031501de0c190fd026900ae001801f013a0004004861d0c4e17b40104003813a06140f3800901460294056802b0a0e141400185bb0f2a2a84099808704fe0702015c09d030a028c14280a5005601dc053809d030a02b418e8300814f02740c2801f0002029a03bc02b013a06140518285003e000400482d900ee029e1bf83af1f8207b42494077813a061400481e70306028c05280ad050a) (q (ReplayFast.packedGroup 6 0x3c640158027005602a48bd80af01ca004c0048001006e00ac01a80290072018c02080ef0b660fc400e84311b3a0bbc033839f1c9d00d62d081ad0b2e458c2d39188805b03340b2804c805700d405780230026002401b8021005600b400088950aea20bc07b859f000a508c2a6855306121964096806b047629c201ac0af001200ac009801b80b2006a016c0010cba16cc00e8ce70cb602a40c38a71080646942bd80f70016001405a85d706b219ac9d6402b804602bc546837f015e00ac00985a1200100ae0578023151a04145434027806e008c01680af00820004216802707ea00ac538402d862a0c1c8a18a70805710fc21e805d04320e6a014c65d0cb616cc00e849c8037000478e91a50cb5006601d919d02020fd2008c0110032004c734801100320e84009900880330dbc03080c3074a3952008c01b00220064016802900a202ac1e79189000e00ac2a8857505964564a0680c4800f001c8c44029802200a4016cddf1b1a15443b94029803200a47ed82c900263fba014c0ab0032004400d802901fa006c04080a91ff612e41d5842d201900a6854801900221014201802d196e02047fd83ab201a10f421f8f7d1dba406c7d2901d1e16013c8218028805700ac7fd401980223934731855100320e1c002882f005b0024001401998d2006c00c842d000500460088003002639a2008c39d002200d40048cb7005a42a421f80a9087a10b47808147073a0ea400d8db11f2e095c802824122f200a42bd8ecf0ede400c3f68ce4805b006c0164035873a0ea47f9402d9b62001a008c39d1fb5003602c80350219001e21680188007003400380e90006116c0674003801a001c0018035070e1484178400f80023f0c0998ff2801b001c001800d03da32ea006c003000e00340f68124801b00340018007006a00042108059013601e4020800f2152082a007c0bb00b20a3401a8381026203d428d9096801b000c003803500ae01e400681dd0136004484b81e1051a21e400080530aae0a648f680ef0b9609440208017017204640b1800f033208bc147838d02a201b2008c003000e015c006828d024a014407780410095003e00081630cae2b4a006c003000e015c146800d024a0104664400d800e000c01a805700f20a3405d80011ede079402980410aae02e408981630cae005c08c811a800f000c003800101ee00ec00680ab008220f40888395070e044c00b83850806456c08c919d02c6195c08d400d8006000400380f70076003c1c38521281a027c000800701ee003c010800300760e1c2908399284600348ce808d196e42a410680ab0082456c8898123080634c40b1865700220eb475b8a6880230834553400f996e000c000800701ee02a405580970082026c067802d002231f40018001000e03dc1f783db015601048ad808d2226041c007805f0266024c0e78e0b1c76396c3de87ed230d017e1c683ab067500fe04d802313ed00b60b2842507e9001e20280ab01ca000402f8075081600b401180a9012e010425c80fd084a22540668007075a058c32b8bf6805b000401f8e4318c2317c72880e50006102c02f8e5f0c5a00b465b88951c76032412e8137215242b4026c425003100b601f8c6118be00b201fc05f013600fc1ce804d00d2225409e8dc301521094094406981ca000402f80750006101403485510ee603f2034c40501ca000402f80751b8603f2026c03f01ca000402f807500060134054842111a1013602f88950732024c29080ab059500fe03480e50002017c03a840b000636a47da8e931fea00fc7c98201009a1024083404d9fe636a4072800100be01d4001804d01c60634003404d8152017c04d810b025100fe6d48cb7005b101407e40258c8e03c2001c02d004a000c000808901de03a4737821f1d8a3b2c1f08f19033218cc76d80071dad00b6016803f009900b60168025000608dc1d5803f1c1215d409d8894807f01f4016c025005e00b401f8237071a03a4763403f805a00bc01280e904c500b6017802518ea00bc01280e91daa0e7c7624025805a01ec06d807b004a00b40798003017a01dc8518007026600fa05ec0ef011100fe74e8198804b01ec012802d000202240e980b701de00fa044c02f00f7000c0a04031989a033a016c02d009a08dc1d58003005e00c40a88e20809b000c0178121006315d409d940c805b01342ba8031005a0136018804d02ae032a018c04d004a0004018807d01be016405e88050206005c03d8089074609247ff408980620164081801700f600947ec8569011102f602680bd02a23c9205ec04d00fa0e8c0a88f2e809b013403ec003028501361c68237004a36246c2805901de3a3c03e8c8101723f9a016c003242e1142012c003004a00b402680bd046e0e340a18f90817b000c0268f8d0746050c7ca404d809a3e341d28e38809b08dc1d58e36805b000c016804d071a08dc00180bd017e15dc0ff932d0b3902fe0ab8efa817b015c01880bd1b1236140a88cb701563ca401080d8809b013402b80bf196e02ac0108157019600c40a88c83006203fc1d18dad01b23cba07fc0311afa3c9406cc46d0be202a407f40cb9df20e8c77f40bf8006032a026c003005b04d40174025800602fc7c98cb70b0604bc2c18cb7000604ec43c8cb71b4a36a40168f2d08da0064077825700023f5c2a5815908e2) (ReplayFast.packedGroup 6 0x14011896f0032008400280230012260c24080011302003400880490b72007405186c500060d4415c80130662412468390c90152003c67485e70ab2001c21281c900e20552007c3510146003400280230042003c8ea8273002a24ba009c005001200840118981001a01242dc8001030217b47e18285125e0bb44a7400d800a008c0108986800b002c0048023000600140cc800d180a004c5778aa119b601243ad820f013a03e481c802b16824de45fb4013804600140068c050016026c0008043247e01245a08019067e05b45fb811b06663502006c0050016008c00c92ad17ed001605580230036010c00f80ab001a006c00080230086012491f8019004a021c2e4800300e21b1400482df0156026c03b8013004e22ac3548821021e40e40028b79038e0a8c00b81c5084a4f8c25c8117027e0f54045400580021724021800b0012008c04d8481062e29349bc81c7054643b419e8b29038a06dc0ed8005001d009e00980770046010c0248025010e002400580010b6616e41288b7716762fac0e19379002e1d9c21282c6804b0c9c263800b0012008c0b887950eb616e481c8b3b26f22faa00dc01b0022006c00580090046000c00080490bda09a445587951042021c81c8025154202bc1c48aeb09024de40078e9d15720f1c3a540258012008c0018ae9004a0e245f5402580160024011802126f22eb459d82ed0121006e05580230036007e38d800c8037002c00480230002006400d92ad175e2fac5758cad19b62cf43ad9039206a20040ee8a888037002c0048023004200045f98bfb15e600cc0958cad0eb62d1481c8b8101a635049858bb7067a11642f5827107862a4200cc3890005004602f8002801b03b4001400b8136000c057803f0012008c0108001123a28640058049003e014c3548aa1010e043c4e889f7054606dc4de400b8046026c00180af007e287c0048a190042010c06b89d1277a1d6c81a800b0712286a005c0230136002450c8021123a32b44f280d31446000450387d50be609ec0ee89bc8013002c0048003015e0de40a7838b0551002e001800b01de3ac2005c00306f202bc018802e801314cc00140079ef2092a002c003009e088a001c003000e000c00980050006004c00481b2800b449400240098006009c00590a900060024000800d041a004c3fe8004801b000c003c013000d002e00680410015003601b80028017000c216800b00a2004c094803900c60012005c009000600040098028801345342a88003004e163406a8009085a00dc000800b0c9a02c404d919d22420012005c003002645340018009000219640128551006e001c013858d01aa10b4016803507ea000c0da8004800f0034001809b000e002c08a83bb023d00361df800500aa11a400d80e90071002e0718cd0800f0384002c00501d200140718059003600e2002c003000a16140038e59073e393c00590a901c6009c65b80010419002e72c839f1c9e31dc00540078b0a001a005c041011e2352003c3a7073a00347ee4005800e39942ba800718ee399400180410106188400c808f01c620bc44a8cb7001600140228e0d1c7a00ec2018e6b0ada011c008864f1c8a475c3bc8e070452008405a403b804e00540548499007612e200cc003000e39940418c7700820064047804a803301442ba8019011e016c8b14007829a001a025c57500a246241e7864101ce126201dc4230a590066047814100a2190400c9192801b10fc03340079e6a0034026804b00763cac6898d150aea197c71683ab1e7a1f4c0308641000d0186026857500763cac2a8804b1a2a344c32f8e2d07563cf4901808f0fa63d1c030864f0406004400c8f1f0ffe39d2030c0a10cb10136025803b1e563d041ce838d1c5a3cf421e916b1e921aac7a5404b815e030201dc04d001a014401d836f1a260e847168575009603ac041404d80760ef4026403b81c200ea026cf3d01c208da006c0f101c20034716839d07423d0479580e301010036070800d1e5600ec0268ccb1e3e01840778e7480c3152c1f081cf0f7e41ec063404d809a0004791404d81561884319862d1e8a3d1c06e8571041e0134041403f823a008c02480691432000c0278a23007e281c1a089e5000227dc010891d05362a844e88331059a0182034c0230092000c010870f123900fe00180230092008448e870f004601a450d806b105214240118a19004224740248003084200fc9de90470f62043c04381170cfa01b41c7835880db008c40e89bc80d7008c50c80691436008448e800300924114455924b13ee19cc2d989d101a204640358391035101ae08c8001066201c454d40698046012435f8003009e288c272922510621d7481d8021123a0574263832711561ec405482c7098610741618a1880c3093410d809903d20b9c059405f815e035a02ec5c70b1601fa012c05d004a02bc323802100be20bc78e82550511017e02e802527c6017c0128027015e00840008cb7081620bc91a8e3480bf15c4013801501aa00dc000806f040a03bc074807300ea07bc89982d7010a19f42d682e480bb44940124057a07240d4526925917f5014e024891d0f2a007e00f8048809f029405180ec809b02bc04b4031a3123c6407d80e50061012e02c91a501d2033a01dcf35073e3d0201ac00101ed00ae05d80ad012d009e01580270056))) (q (ReplayFast.packedGroup 3 0x15c65085f30d12196432d85d300b9003600c80230012002c9568beb175e001c002800115422bac5bc800d007a2cf2006c0230012002c9568019000e2fac5508aeb175e2de442f832711c20d0c3608003000a013c0af800d0eb61d8c81c903500ae20ac9868c7b194217dc2fc8261208a049c345879d0cee075a006c00b05be000c0578001208e1ec404380710b9200344188767012a49649868c7b0be6052c7c48d63071647da006c003015e02a4000906b058e070c0d2400780060014027800b004600844c592ad0032260a002c0050042008c0058003000e262c1c492ad1305001e00280210046257c00180af0042) (q (ReplayFast.packedGroup 2 0x345f98bfb025612045c0830d0092378c166800f0ece00045db400f800602bc054809b0f2e0b1c0848f2c80030cc40018005009e002c0118001149a33c419e8221016e086c0f48227052601941e6400d8032001c0018005009e002c004802300020d0c9568baf17d600340248043014e2bac66d875b206a) (ReplayFast.packedGroup 0 0xe000c002804f0016002401180210032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37420 : (runProg 6 (evenMask 217) (s37420,get4 s37420 0) p37420).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h28 h60 h64 h72 h76 h80 h99 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u60 (R u28 (R u12 Z1423 12) 28) 60)
  have u26 := (R u60 (R u28 (R u12 Z1429 12) 28) 60)
  have u32 := (R u60 (R u28 (R u12 Z1432 12) 28) 60)
  have u20 := (R u60 (R u28 (R u12 Z1433 12) 28) 60)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s37420 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3816,(R (R Z7807 u64 64) u104 104),(R u1 Z8 1)⟩,⟨Z1027,(R Z5243 u26 26),Z1027,Z1027⟩,⟨(R Z1976 u104 104),(R Z5746 u32 32),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u103 Z2816 103),(R Z6708 u64 64),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4298 u20 20),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1200,(R (R Z5359 u20 20) u27 27),Z1200,Z1200⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6038,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z2990,(R Z6958 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u1 Z421 1),Z4675,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1484 93),Z5477,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2457 u16 16),Z6266,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3261,(R Z7267 u104 104),Z3261,Z3261⟩⟩,⟨⟨(R u80 Z755 80),(R Z5139 u32 32),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u106 Z1755 106),(R (R Z5607 u26 26) u32 32),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2616 113),Z6543,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3506,(R Z7556 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,(R Z7836 u64 64),(R u1 Z39 1)⟩,⟨(R u93 Z1082 93),(R Z5266 u32 32),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5805,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2840,Z6769,Z2840,Z2840⟩⟩,⟨⟨(R u72 Z284 72),(R Z4373 u27 27),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1238,(R Z5386 u20 20),Z1238,Z1238⟩,⟨(R u109 Z2315 109),Z6086,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3047 u124 124),Z7029,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u106 Z505 106),Z5064,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1500,(R Z5516 u26 26),Z1500,Z1500⟩,⟨(R u113 Z2506 113),Z6374,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3315 u124 124),Z7336,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5164,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1831,(R Z5645 u26 26),Z1831,Z1831⟩,⟨(R Z2679 u124 124),(R Z6567 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3595,Z7615,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4134,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1133,Z5303,Z1133,Z1133⟩,⟨(R u106 Z2178 106),Z5868,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2867,(R Z6821 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R Z4465 u26 26),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u93 Z1293 93),Z5426,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2333 45),Z6146,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7117 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z562 u76 76),Z5093,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1568 29),(R Z5538 u32 32),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2527 49),Z6422,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3352,(R Z7387 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z925,(R Z5202 u20 20),Z925,Z925⟩,⟨(R u99 Z1854 99),(R Z5674 u27 27),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2752,Z6631,Z2752,Z2752⟩,⟨Z3691,Z7667,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4211 u32 32),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1164,(R (R Z5329 u20 20) u32 32),Z1164,Z1164⟩,⟨(R Z2214 u35 35),Z6004,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R u49 Z2895 49),(R Z6868 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4529 u32 32),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1402,(R Z5450 u27 27),Z1402,Z1402⟩,⟨(R u45 Z2385 45),Z6206,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3207,(R Z7166 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5117 u26 26),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1647,Z5579,Z1647,Z1647⟩,⟨Z2574,Z6466,Z2574,Z2574⟩,⟨Z3456,Z7524,Z3456,Z3456⟩⟩,⟨⟨Z969,(R Z5222 u26 26),Z969,Z969⟩,⟨Z1937,(R Z5711 u32 32),Z1937,Z1937⟩,⟨Z2778,Z6658,Z2778,Z2778⟩,⟨Z3758,Z7749,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R (R Z7811 u64 64) u104 104),(R u65 Z22 65)⟩,⟨(R Z1036 u92 92),(R Z5248 u27 27),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u103 (R u99 Z2021 99) 103),Z5757,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2820,Z6738,Z2820,Z2820⟩⟩,⟨⟨Z255,(R Z4317 u26 26),Z255,Z255⟩,⟨(R (R Z1225 u8 8) u32 32),(R (R Z5367 u20 20) u32 32),(R (R Z1225 u8 8) u32 32),(R (R Z1225 u8 8) u32 32)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6052,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z2999,(R Z6981 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z446 65),Z4695,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1488 93),Z5495,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6274,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3294,(R Z7277 u64 64),Z3294,Z3294⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z5146 u32 32),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u103 (R u99 Z1796 99) 103),(R Z5615 u26 26),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R Z2651 u20 20),Z6548,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3531,Z7571,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,Z7844,(R u1 Z43 1)⟩,⟨Z1095,Z5273,Z1095,Z1095⟩,⟨(R u109 Z2122 109),Z5810,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2846,Z6774,Z2846,Z2846⟩⟩,⟨⟨(R u72 Z288 72),Z4382,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u72 Z1243 72),(R Z5406 u20 20),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u109 Z2319 109),Z6106,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3051,Z7083,Z3051,Z3051⟩⟩,⟨⟨(R u12 Z517 12),Z5071,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u93 Z1527 93),(R (R Z5521 u27 27) u32 32),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2511 113),Z6382,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3319,Z7356,Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5182,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1835,(R Z5652 u26 26),Z1835,Z1835⟩,⟨(R u113 Z2713 113),(R Z6604 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3632,(R Z7626 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4146 u32 32),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1140,Z5309,Z1140,Z1140⟩,⟨(R u106 Z2182 106),Z5962,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2873,Z6841,Z2873,Z2873⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R (R Z4470 u27 27) u32 32),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1342,(R (R Z5432 u26 26) u32 32),Z1342,Z1342⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6154,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7136 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z5101,(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u93 Z1582 93),Z5546,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2531 49),Z6430,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3372,(R Z7396 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z929,(R Z5207 u20 20),Z929,Z929⟩,⟨Z1864,(R Z5679 u27 27),Z1864,Z1864⟩,⟨Z2763,Z6638,Z2763,Z2763⟩,⟨Z3706,Z7673,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4239,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1172,(R Z5336 u20 20),Z1172,Z1172⟩,⟨(R u99 Z2224 99),Z6012,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u113 Z2927 113),(R Z6877 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4538 u32 32),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R Z1407 u92 92),(R Z5455 u32 32),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2398 45),Z6214,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3232 u64 64),Z7181,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z671,(R Z5123 u26 26),Z671,Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5586,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2579 49),Z6474,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3463,(R Z7540 u104 104),Z3463,Z3463⟩⟩,⟨⟨Z979,Z5226,Z979,Z979⟩,⟨Z1946,(R Z5716 u32 32),Z1946,Z1946⟩,⟨Z2782,(R Z6670 u64 64),Z2782,Z2782⟩,⟨Z3762,(R Z7758 u64 64),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3829,Z7821,(R u65 Z28 65)⟩,⟨(R Z1040 u92 92),(R Z5254 u27 27),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2042,Z5777,Z2042,Z2042⟩,⟨(R u103 Z2827 103),Z6752,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z267,(R Z4327 u32 32),Z267,Z267⟩,⟨(R u72 Z1230 72),(R (R Z5372 u20 20) u32 32),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u106 Z2279 106),Z6064,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3037,(R Z7000 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R u12 Z460 12),Z4731,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1492 93),Z5501,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u80 Z2477 80),Z6288,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3304,(R Z7289 u64 64),Z3304,Z3304⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5152,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u99 Z1800 99),(R Z5621 u26 26),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2666,Z6556,Z2666,Z2666⟩,⟨Z3542,Z7591,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R Z7852 u64 64),(R u65 Z63 65)⟩,⟨Z1114,Z5280,Z1114,Z1114⟩,⟨(R u106 Z2166 106),Z5853,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2853,(R Z6798 u104 104),Z2853,Z2853⟩⟩,⟨⟨Z292,(R (R Z4427 u26 26) u32 32),Z292,Z292⟩,⟨(R u72 Z1247 72),(R Z5411 u20 20),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u109 Z2323 109),Z6120,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u60 (R u28 Z3061 28) 60),Z7092,(R u60 (R u28 Z3061 28) 60),(R u60 (R u28 Z3061 28) 60)⟩⟩,⟨⟨Z554,(R Z5082 u20 20),Z554,Z554⟩,⟨(R u93 Z1531 93),(R Z5527 u27 27),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2517 113),Z6394,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3327,(R Z7372 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R (R Z904 u20 20) u26 26),Z5188,(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨(R Z1839 u35 35),(R (R Z5658 u27 27) u32 32),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨Z2731,(R Z6612 u104 104),Z2731,Z2731⟩,⟨Z3641,Z7646,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4165,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1144,(R (R Z5315 u20 20) u27 27),Z1144,Z1144⟩,⟨(R u106 Z2186 106),Z5980,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2881,(R Z6856 u104 104),Z2881,Z2881⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),(R Z4495 u27 27),(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨(R Z1354 u92 92),(R Z5438 u26 26),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6166 u64 64),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R Z3181 u64 64),(R Z7148 u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z5105,(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨(R u93 Z1592 93),Z5555,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2551 113),Z6440,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3384,Z7495,Z3384,Z3384⟩⟩,⟨⟨Z934,(R Z5211 u32 32),Z934,Z934⟩,⟨(R u109 Z1905 109),(R Z5697 u27 27),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2770,Z6644,Z2770,Z2770⟩,⟨Z3724,Z7680,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4258 u20 20),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1187,(R (R (R Z5341 u20 20) u26 26) u32 32),Z1187,Z1187⟩,⟨(R u99 Z2235 99),Z6020,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z2942,Z6926,Z2942,Z2942⟩⟩,⟨⟨(R u72 Z391 72),(R Z4550 u32 32),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R Z1411 u92 92),(R Z5462 u32 32),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6238,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3242,Z7203,Z3242,Z3242⟩⟩,⟨⟨(R Z695 u16 16),(R Z5128 u27 27),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1734 u42 42),(R (R Z5593 u26 26) u27 27),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2602 113),Z6482,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3489,Z7546,Z3489,Z3489⟩⟩,⟨⟨Z986,Z5233,Z986,Z986⟩,⟨Z1960,(R Z5723 u32 32),Z1960,Z1960⟩,⟨Z2786,Z6678,Z2786,Z2786⟩,⟨Z3771,(R Z7797 u104 104),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3860,Z7830,Z35⟩,⟨Z1065,(R Z5259 u32 32),Z1065,Z1065⟩,⟨(R (R Z2053 u8 8) u39 39),Z5784,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2831,Z6759,Z2831,Z2831⟩⟩,⟨⟨(R u72 Z276 72),Z4349,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1234,(R Z5378 u20 20),Z1234,Z1234⟩,⟨(R u45 Z2303 45),Z6078,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3043,(R (R Z7015 u64 64) u104 104),Z3043,Z3043⟩⟩,⟨⟨(R u106 Z495 106),(R Z5060 u26 26),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1496 93),(R (R Z5509 u26 26) u27 27),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2491 49),Z6354,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3311 u124 124),Z7314,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R u80 Z819 80),Z5159,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z5639 u26 26),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R Z2675 u124 124),Z6563,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3559,(R Z7608 u104 104),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1122,Z5298,Z1122,Z1122⟩,⟨(R u106 Z2174 106),Z5859,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R Z2862 u64 64),(R Z6810 u104 104),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z314,(R Z4449 u26 26),Z314,Z314⟩,⟨(R u93 Z1281 93),(R Z5420 u32 32),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2328 109),Z6132,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u60 (R u28 Z3068 28) 60),(R Z7106 u64 64),(R u60 (R u28 Z3068 28) 60),(R u60 (R u28 Z3068 28) 60)⟩⟩,⟨⟨Z558,Z5088,Z558,Z558⟩,⟨(R u93 Z1535 93),(R Z5532 u32 32),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2523 49),Z6410,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3335,Z7379,Z3335,Z3335⟩⟩,⟨⟨Z921,(R Z5194 u20 20),Z921,Z921⟩,⟨(R u99 Z1847 99),(R Z5663 u27 27),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2748,(R Z6622 u104 104),Z2748,Z2748⟩,⟨Z3675,(R Z7662 u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z4187,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1148,(R Z5322 u20 20),Z1148,Z1148⟩,⟨Z2199,Z5992,Z2199,Z2199⟩,⟨(R Z2890 u104 104),(R (R Z6862 u64 64) u104 104),(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4515 u32 32),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1358,(R (R Z5443 u27 27) u32 32),Z1358,Z1358⟩,⟨(R u109 Z2364 109),Z6188,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3198,Z7154,Z3198,Z3198⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z5111,(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨(R u80 Z1640 80),Z5573,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2555 113),Z6454,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3434,Z7508,Z3434,Z3434⟩⟩,⟨⟨(R Z959 u20 20),Z5217,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u109 Z1917 109),(R Z5703 u27 27),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2774,(R Z6651 u64 64),Z2774,Z2774⟩,⟨Z3738,(R Z7742 u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z4274 u20 20),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1196,(R (R (R Z5352 u20 20) u27 27) u32 32),Z1196,Z1196⟩,⟨(R u60 Z2248 60),(R Z6028 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u106 Z2978 106),Z6947,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z406,Z4574,Z406,Z406⟩,⟨(R u29 Z1473 29),Z5469,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6254,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3246,(R Z7249 u104 104),Z3246,Z3246⟩⟩,⟨⟨(R Z745 u16 16),(R Z5134 u27 27),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u106 Z1749 106),(R (R Z5602 u26 26) u32 32),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2612 113),(R Z6490 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3498,Z7550,Z3498,Z3498⟩⟩,⟨⟨Z1019,(R Z5237 u26 26),Z1019,Z1019⟩,⟨(R Z1971 u104 104),(R Z5741 u32 32),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2805,Z6694,Z2805,Z2805⟩,⟨Z3795,(R (R Z7802 u64 64) u104 104),Z3795,Z3795⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3818,(R Z7808 u104 104),(R u1 Z18 1)⟩,⟨Z1028,(R Z5245 u26 26),Z1028,Z1028⟩,⟨(R u103 (R u99 Z2015 99) 103),(R Z5748 u32 32),(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2817,(R Z6712 u64 64),Z2817,Z2817⟩⟩,⟨⟨(R u65 Z232 65),(R Z4306 u20 20),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1201,(R (R Z5362 u20 20) u27 27),Z1201,Z1201⟩,⟨(R u60 Z2259 60),Z6046,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u106 Z2991 106),(R Z6970 u64 64),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u65 Z434 65),Z4687,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1485 93),Z5479,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6268,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3263,(R (R Z7271 u64 64) u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u80 Z756 80),(R Z5142 u32 32),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u106 Z1756 106),(R Z5611 u26 26),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6544,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,⟨Z3521,Z7559,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,(R Z7839 u64 64),(R u1 Z40 1)⟩,⟨(R u93 Z1083 93),(R Z5267 u32 32),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5806,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2841,(R Z6771 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u72 Z285 72),(R Z4377 u32 32),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u72 Z1239 72),(R Z5388 u20 20),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u109 Z2316 109),Z6088,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3048 u124 124),(R Z7030 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z506 u76 76),Z5067,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1508 29),(R Z5517 u26 26),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2507 113),Z6376,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3316 u124 124),(R Z7342 u64 64),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5178,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1832,(R Z5646 u26 26),Z1832,Z1832⟩,⟨(R Z2680 u124 124),(R Z6568 u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3596,(R Z7617 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z87,(R Z4138 u26 26),Z87,Z87⟩,⟨Z1134,Z5305,Z1134,Z1134⟩,⟨(R u106 Z2179 106),Z5954,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2868,Z6822,Z2868,Z2868⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R Z4466 u26 26),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u93 Z1299 93),Z5429,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2337 45),Z6148,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7129 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z563 u76 76),Z5096,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1569 29),(R Z5540 u32 32),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2528 49),Z6424,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3353,Z7390,Z3353,Z3353⟩⟩,⟨⟨Z926,(R Z5203 u20 20),Z926,Z926⟩,⟨Z1858,(R Z5675 u27 27),Z1858,Z1858⟩,⟨Z2754,Z6632,Z2754,Z2754⟩,⟨Z3694,Z7668,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4219,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1167,(R Z5330 u20 20),Z1167,Z1167⟩,⟨(R u99 Z2217 99),Z6006,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u49 Z2901 49),Z6869,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4531 u32 32),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1403,(R Z5452 u27 27),Z1403,Z1403⟩,⟨(R u45 Z2386 45),Z6208,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3208,(R Z7169 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5118 u26 26),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u80 Z1648 80),Z5580,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2575,Z6468,Z2575,Z2575⟩,⟨Z3458,Z7525,Z3458,Z3458⟩⟩,⟨⟨Z970,(R Z5223 u27 27),Z970,Z970⟩,⟨Z1940,(R Z5712 u32 32),Z1940,Z1940⟩,⟨Z2779,Z6660,Z2779,Z2779⟩,⟨Z3759,Z7750,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3825,(R (R Z7814 u64 64) u104 104),(R u65 Z24 65)⟩,⟨(R Z1037 u92 92),(R Z5249 u27 27),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u103 (R u99 Z2022 99) 103),Z5759,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨(R u103 Z2821 103),Z6741,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z256,(R Z4318 u26 26),Z256,Z256⟩,⟨(R (R (R Z1226 u8 8) u20 20) u32 32),(R (R Z5368 u20 20) u32 32),(R (R (R Z1226 u8 8) u20 20) u32 32),(R (R (R Z1226 u8 8) u20 20) u32 32)⟩,⟨(R u106 Z2269 106),Z6054,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u60 Z3000 60),(R Z6993 u104 104),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4703,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1489 93),Z5497,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u80 Z2468 80),Z6276,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3298,Z7278,Z3298,Z3298⟩⟩,⟨⟨(R u80 Z806 80),(R Z5147 u32 32),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u103 (R u99 Z1797 99) 103),(R Z5616 u26 26),(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨Z2660,Z6550,Z2660,Z2660⟩,⟨Z3536,(R Z7577 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R Z7845 u64 64),(R u1 Z44 1)⟩,⟨Z1107,Z5275,Z1107,Z1107⟩,⟨(R u109 Z2128 109),Z5812,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2847,Z6775,Z2847,Z2847⟩⟩,⟨⟨(R u72 Z289 72),Z4386,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u72 Z1244 72),(R Z5407 u20 20),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u109 Z2320 109),Z6108,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u60 Z3054 60),Z7085,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u12 Z519 12),Z5072,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1528 93),(R Z5522 u27 27),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2512 113),Z6384,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3320,(R Z7361 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5183,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1836,(R (R Z5653 u27 27) u32 32),Z1836,Z1836⟩,⟨(R u113 Z2714 113),(R Z6606 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3633,(R Z7629 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4147 u32 32),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1141,Z5312,Z1141,Z1141⟩,⟨(R u106 Z2183 106),Z5974,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2875,Z6842,Z2875,Z2875⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4471 u27 27) u32 32),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1343,(R Z5433 u26 26),Z1343,Z1343⟩,⟨(R u109 Z2357 109),Z6156,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3158,(R Z7145 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u12 Z569 12),(R Z5102 u26 26),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1583 93),Z5549,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2532 49),Z6432,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3373,(R Z7397 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z931,Z5208,Z931,Z931⟩,⟨(R Z1870 u104 104),(R Z5693 u27 27),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2764,Z6639,Z2764,Z2764⟩,⟨Z3716,Z7674,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4247,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1180,(R Z5338 u20 20),Z1180,Z1180⟩,⟨Z2225,Z6014,Z2225,Z2225⟩,⟨(R u113 Z2933 113),(R Z6880 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u72 Z385 72),(R Z4539 u32 32),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R Z1408 u92 92),(R Z5458 u32 32),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2409 109),Z6218,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3233 u64 64),Z7183,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z692 u16 16),(R Z5125 u26 26),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5587 u26 26) u27 27) u32 32),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2586 49),Z6476,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3465,(R Z7543 u104 104),Z3465,Z3465⟩⟩,⟨⟨Z980,Z5229,Z980,Z980⟩,⟨Z1948,(R Z5719 u32 32),Z1948,Z1948⟩,⟨Z2783,(R Z6672 u64 64),Z2783,Z2783⟩,⟨Z3763,Z7760,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3830,(R Z7822 u64 64),(R u65 Z29 65)⟩,⟨(R Z1041 u92 92),(R Z5256 u27 27),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2044,Z5778,Z2044,Z2044⟩,⟨Z2828,(R Z6756 u104 104),Z2828,Z2828⟩⟩,⟨⟨(R Z269 u8 8),Z4330,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1231,(R Z5373 u20 20),Z1231,Z1231⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6070 u104 104),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3038,(R Z7009 u104 104),Z3038,Z3038⟩⟩,⟨⟨(R u12 Z470 12),(R Z5057 u20 20),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u93 Z1493 93),Z5502,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u80 Z2480 80),(R Z6290 u64 64),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3305,Z7307,Z3305,Z3305⟩⟩,⟨⟨(R u80 Z813 80),Z5153,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u103 (R u99 Z1808 99) 103),(R Z5623 u26 26),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨Z2667,Z6559,Z2667,Z2667⟩,⟨Z3545,(R Z7605 u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1117,Z5281,Z1117,Z1117⟩,⟨(R u106 Z2170 106),Z5855,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2856,Z6799,Z2856,Z2856⟩⟩,⟨⟨Z293,(R Z4430 u26 26),Z293,Z293⟩,⟨Z1249,(R Z5417 u20 20),Z1249,Z1249⟩,⟨(R u109 Z2324 109),Z6122,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u60 (R u28 Z3062 28) 60),Z7093,(R u60 (R u28 Z3062 28) 60),(R u60 (R u28 Z3062 28) 60)⟩⟩,⟨⟨Z555,(R Z5083 u20 20),Z555,Z555⟩,⟨(R u93 Z1532 93),(R Z5528 u27 27),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2519 113),(R Z6398 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3328,(R Z7374 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R Z906 u20 20),Z5189,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1843 u35 35),(R (R Z5659 u27 27) u32 32),(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨Z2734,(R Z6614 u104 104),Z2734,Z2734⟩,⟨Z3654,(R Z7651 u64 64),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4167,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1145,(R (R Z5316 u20 20) u32 32),Z1145,Z1145⟩,⟨(R u106 Z2187 106),Z5982,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2884,(R Z6857 u104 104),Z2884,Z2884⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R Z4506 u27 27),(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R Z1355 u92 92),(R Z5439 u26 26),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6178,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R Z3182 u64 64),(R (R Z7151 u64 64) u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z5106,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u93 Z1593 93),Z5557,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2552 113),Z6444,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3385,Z7502,Z3385,Z3385⟩⟩,⟨⟨Z936,Z5212,Z936,Z936⟩,⟨(R u109 Z1906 109),(R Z5698 u27 27),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2771,Z6647,Z2771,Z2771⟩,⟨Z3733,(R Z7681 u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R Z4262 u20 20) u26 26),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1190,(R (R Z5342 u20 20) u26 26),Z1190,Z1190⟩,⟨Z2238,Z6022,Z2238,Z2238⟩,⟨Z2946,Z6930,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),(R Z4551 u32 32),(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨Z1412,(R Z5463 u32 32),Z1412,Z1412⟩,⟨(R u109 Z2420 109),Z6242,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3243,(R Z7207 u104 104),Z3243,Z3243⟩⟩,⟨⟨(R u80 Z708 80),(R Z5129 u27 27),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1735,(R (R Z5597 u26 26) u27 27),Z1735,Z1735⟩,⟨(R u113 Z2603 113),Z6484,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3491,Z7547,Z3491,Z3491⟩⟩,⟨⟨Z988,Z5234,Z988,Z988⟩,⟨Z1967,(R Z5724 u32 32),Z1967,Z1967⟩,⟨Z2787,Z6680,Z2787,Z2787⟩,⟨Z3773,(R Z7798 u104 104),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3861,Z7833,(R u1 Z36 1)⟩,⟨(R u93 Z1070 93),(R Z5262 u32 32),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z2054 u8 8) u39 39),Z5785,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R u103 Z2832 103),Z6760,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u72 Z277 72),Z4354,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u72 Z1235 72),(R Z5380 u20 20),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u45 Z2312 45),Z6080,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3044,Z7016,Z3044,Z3044⟩⟩,⟨⟨Z502,(R Z5061 u27 27),Z502,Z502⟩,⟨(R u93 Z1497 93),(R (R Z5510 u26 26) u32 32),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2494 49),Z6356,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3312 u124 124),Z7316,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5160,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1818,(R Z5641 u26 26),Z1818,Z1818⟩,⟨(R Z2676 u124 124),Z6564,(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3561,(R (R Z7611 u64 64) u104 104),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4123,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1128,Z5299,Z1128,Z1128⟩,⟨(R u106 Z2175 106),Z5862,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z2864 u64 64),Z6811,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z317,(R Z4450 u26 26),Z317,Z317⟩,⟨(R u93 Z1286 93),Z5421,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2329,(R Z6138 u104 104),Z2329,Z2329⟩,⟨(R u60 (R u28 Z3072 28) 60),Z7108,(R u60 (R u28 Z3072 28) 60),(R u60 (R u28 Z3072 28) 60)⟩⟩,⟨⟨(R Z559 u76 76),(R Z5089 u26 26),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1536 93),(R Z5533 u32 32),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2524 49),Z6412,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3337,Z7381,Z3337,Z3337⟩⟩,⟨⟨Z922,(R (R Z5196 u20 20) u27 27),Z922,Z922⟩,⟨(R u99 Z1848 99),(R Z5667 u27 27),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2749,(R Z6624 u104 104),Z2749,Z2749⟩,⟨Z3677,(R Z7663 u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4190 u20 20),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1154,(R Z5323 u20 20),Z1154,Z1154⟩,⟨(R Z2210 u35 35),(R Z5998 u104 104),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R Z2891 u104 104),Z6863,(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨Z343,(R Z4517 u32 32),Z343,Z343⟩,⟨(R Z1359 u92 92),(R Z5445 u27 27),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2365 109),Z6194,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3199,(R Z7157 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5113,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1641,Z5575,Z1641,Z1641⟩,⟨(R u113 Z2556 113),Z6456,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3451,Z7509,Z3451,Z3451⟩⟩,⟨⟨(R (R Z960 u20 20) u27 27),Z5218,(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1924,(R Z5704 u27 27),Z1924,Z1924⟩,⟨Z2775,(R Z6652 u64 64),Z2775,Z2775⟩,⟨Z3739,(R Z7743 u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z194,(R Z4278 u20 20),Z194,Z194⟩,⟨Z1197,(R (R Z5353 u20 20) u27 27),Z1197,Z1197⟩,⟨(R u12 Z2249 12),Z6030,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2979,Z6949,Z2979,Z2979⟩⟩,⟨⟨(R u1 Z408 1),Z4603,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1476 29),Z5472,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2424 109),Z6256,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3258,Z7251,Z3258,Z3258⟩⟩,⟨⟨(R Z746 u16 16),(R Z5136 u27 27),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1751,(R (R Z5603 u26 26) u32 32),Z1751,Z1751⟩,⟨(R u113 (R u99 Z2613 99) 113),(R Z6538 u104 104),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,⟨Z3500,(R Z7551 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z1021,(R Z5238 u26 26),Z1021,Z1021⟩,⟨(R Z1972 u104 104),(R Z5742 u32 32),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2810 u39 39),Z6696,(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3799,(R Z7803 u104 104),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3820,(R Z7809 u104 104),(R u65 Z19 65)⟩,⟨Z1031,(R Z5246 u26 26),Z1031,Z1031⟩,⟨(R u103 (R u99 Z2016 99) 103),(R Z5749 u32 32),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2818,Z6724,Z2818,Z2818⟩⟩,⟨⟨Z244,(R Z4310 u20 20),Z244,Z244⟩,⟨Z1205,(R (R Z5363 u20 20) u32 32),Z1205,Z1205⟩,⟨(R u12 Z2260 12),Z6048,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u106 Z2992 106),(R Z6974 u104 104),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u65 Z440 65),Z4689,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1486 93),Z5480,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6270,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3292,Z7272,Z3292,Z3292⟩⟩,⟨⟨(R u80 Z757 80),(R Z5143 u32 32),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u106 Z1758 106),(R Z5612 u26 26),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2628,Z6546,Z2628,Z2628⟩,⟨Z3527,(R Z7560 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R Z7841 u64 64),(R u1 Z41 1)⟩,⟨(R u93 Z1088 93),Z5268,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5807,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2843,Z6772,Z2843,Z2843⟩⟩,⟨⟨(R u72 Z286 72),(R Z4378 u32 32),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1240,(R Z5389 u20 20),Z1240,Z1240⟩,⟨(R u109 Z2317 109),Z6094,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3049 u124 124),Z7054,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z512,Z5068,Z512,Z512⟩,⟨(R u29 Z1509 29),(R Z5519 u26 26),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2508 113),Z6378,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3317,(R Z7354 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5179,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1833,(R Z5648 u26 26),Z1833,Z1833⟩,⟨(R u49 Z2682 49),(R Z6602 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3613,Z7618,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,(R Z4142 u27 27),Z88,Z88⟩,⟨Z1136,Z5306,Z1136,Z1136⟩,⟨(R u106 Z2180 106),Z5956,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2870,(R Z6828 u64 64),Z2870,Z2870⟩⟩,⟨⟨(R u72 Z328 72),(R Z4467 u26 26),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1304,Z5430,Z1304,Z1304⟩,⟨(R u45 Z2338 45),Z6150,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7130,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z564,Z5097,Z564,Z564⟩,⟨(R u93 Z1580 93),(R Z5541 u32 32),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2529 49),Z6426,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3357,(R Z7391 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z927,(R Z5204 u20 20),Z927,Z927⟩,⟨Z1859,(R Z5676 u27 27),Z1859,Z1859⟩,⟨Z2757,Z6634,Z2757,Z2757⟩,⟨Z3697,Z7669,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z4231,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1169,(R Z5331 u20 20),Z1169,Z1169⟩,⟨(R u99 Z2220 99),Z6008,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u49 Z2907 49),(R Z6873 u64 64),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4534 u32 32),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1404,(R Z5453 u27 27),Z1404,Z1404⟩,⟨(R u45 Z2394 45),Z6210,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3209,Z7176,Z3209,Z3209⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5121 u26 26),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u80 Z1652 80),Z5582,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u49 Z2576 49),Z6470,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3460,(R Z7530 u64 64),Z3460,Z3460⟩⟩,⟨⟨Z971,(R Z5224 u32 32),Z971,Z971⟩,⟨Z1943,(R Z5713 u32 32),Z1943,Z1943⟩,⟨Z2780,Z6664,Z2780,Z2780⟩,⟨Z3760,(R Z7753 u64 64),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,Z7818,(R u65 Z25 65)⟩,⟨Z1038,(R Z5252 u27 27),Z1038,Z1038⟩,⟨(R (R u103 Z2027 103) u104 104),Z5760,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2822,(R Z6747 u64 64),Z2822,Z2822⟩⟩,⟨⟨Z264,(R Z4319 u26 26),Z264,Z264⟩,⟨(R (R (R Z1227 u8 8) u20 20) u32 32),(R (R Z5369 u20 20) u32 32),(R (R (R Z1227 u8 8) u20 20) u32 32),(R (R (R Z1227 u8 8) u20 20) u32 32)⟩,⟨(R u106 Z2270 106),Z6056,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u60 Z3004 60),Z6994,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨Z455,Z4707,Z455,Z455⟩,⟨(R u93 Z1490 93),Z5498,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u80 Z2471 80),Z6278,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3299,(R Z7282 u64 64),Z3299,Z3299⟩⟩,⟨⟨(R u80 Z807 80),Z5148,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u103 (R u99 Z1798 99) 103),(R Z5619 u26 26),(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨Z2661,Z6552,Z2661,Z2661⟩,⟨Z3538,(R Z7589 u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,Z7846,(R u1 Z45 1)⟩,⟨Z1108,Z5276,Z1108,Z1108⟩,⟨(R u106 Z2164 106),Z5813,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2850,(R Z6778 u64 64),Z2850,Z2850⟩⟩,⟨⟨Z290,(R (R Z4422 u26 26) u27 27),Z290,Z290⟩,⟨Z1245,(R Z5408 u20 20),Z1245,Z1245⟩,⟨(R u109 Z2321 109),Z6114,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u60 (R u28 Z3056 28) 60),Z7089,(R u60 (R u28 Z3056 28) 60),(R u60 (R u28 Z3056 28) 60)⟩⟩,⟨⟨Z550,(R Z5074 u20 20),Z550,Z550⟩,⟨(R u93 Z1529 93),(R Z5523 u27 27),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2514 113),Z6386,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3321,(R Z7370 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5185,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1837,(R (R Z5654 u27 27) u32 32),Z1837,Z1837⟩,⟨(R u113 Z2719 113),(R Z6608 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3635,(R Z7644 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4151,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1142,(R Z5313 u20 20),Z1142,Z1142⟩,⟨(R u106 Z2184 106),Z5976,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2877,Z6843,Z2877,Z2877⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R Z4477 u27 27),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1350,(R Z5434 u26 26),Z1350,Z1350⟩,⟨(R u109 Z2358 109),Z6162,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3179 u64 64),(R Z7146 u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R Z5103 u27 27),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u93 Z1590 93),Z5553,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2549 113),Z6434,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3375,Z7489,Z3375,Z3375⟩⟩,⟨⟨Z932,(R Z5209 u26 26),Z932,Z932⟩,⟨Z1871,(R Z5694 u27 27),Z1871,Z1871⟩,⟨Z2768,Z6640,Z2768,Z2768⟩,⟨Z3718,(R Z7677 u64 64),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4251,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1181,(R Z5339 u20 20),Z1181,Z1181⟩,⟨(R u99 Z2230 99),Z6016,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u113 Z2934 113),Z6887,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R Z4546 u32 32),(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R Z1409 u92 92),(R Z5459 u32 32),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6224,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3234 u64 64),Z7184,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z693 u16 16),(R Z5126 u26 26),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5589 u26 26) u27 27),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2588 49),Z6478,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3467,(R Z7544 u104 104),Z3467,Z3467⟩⟩,⟨⟨Z983,Z5230,Z983,Z983⟩,⟨Z1956,(R Z5720 u32 32),Z1956,Z1956⟩,⟨Z2784,Z6674,Z2784,Z2784⟩,⟨Z3765,Z7761,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3854,Z7825,(R u65 Z31 65)⟩,⟨Z1042,(R Z5257 u27 27),Z1042,Z1042⟩,⟨Z2047,Z5781,Z2047,Z2047⟩,⟨(R u103 Z2829 103),Z6757,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z270 u8 8),Z4334,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1232,(R Z5376 u20 20),Z1232,Z1232⟩,⟨(R u45 Z2297 45),(R Z6072 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3041,(R Z7010 u104 104),Z3041,Z3041⟩⟩,⟨⟨Z491,Z5058,Z491,Z491⟩,⟨(R u93 Z1494 93),Z5505,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2482 u104 104),(R Z6292 u64 64),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3306,Z7308,Z3306,Z3306⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5155,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u103 (R u99 Z1809 99) 103),(R Z5624 u26 26),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨Z2670,Z6560,Z2670,Z2670⟩,⟨Z3546,(R Z7606 u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1119,Z5283,Z1119,Z1119⟩,⟨(R u106 Z2171 106),Z5856,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2859,(R Z6805 u64 64),Z2859,Z2859⟩⟩,⟨⟨Z298,(R Z4433 u26 26),Z298,Z298⟩,⟨Z1254,(R Z5418 u26 26),Z1254,Z1254⟩,⟨(R u109 Z2325 109),Z6124,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u60 Z3066 60),(R Z7099 u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z556,(R Z5086 u20 20),Z556,Z556⟩,⟨(R u93 Z1533 93),(R Z5530 u27 27),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6402,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3331,(R (R Z7376 u64 64) u104 104),Z3331,Z3331⟩⟩,⟨⟨(R (R Z907 u20 20) u26 26),Z5192,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1844,(R (R Z5661 u27 27) u32 32),Z1844,Z1844⟩,⟨Z2742,(R Z6618 u104 104),Z2742,Z2742⟩,⟨Z3656,(R Z7660 u104 104),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4171,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1146,(R Z5317 u20 20),Z1146,Z1146⟩,⟨(R u106 Z2188 106),Z5984,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R Z2887 u104 104),(R Z6858 u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z340,(R Z4511 u27 27),Z340,Z340⟩,⟨(R Z1356 u92 92),(R Z5441 u26 26),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6182,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3195,Z7152,Z3195,Z3195⟩⟩,⟨⟨(R u12 Z580 12),Z5109,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1594 93),Z5558,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2553 113),(R Z6446 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3388,Z7505,Z3388,Z3388⟩⟩,⟨⟨(R (R Z957 u20 20) u27 27),Z5213,(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5700 u27 27),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2772,Z6648,Z2772,Z2772⟩,⟨Z3735,(R Z7684 u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R Z4270 u20 20) u32 32),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1193,(R (R Z5347 u20 20) u26 26),Z1193,Z1193⟩,⟨Z2242,Z6024,Z2242,Z2242⟩,⟨(R u60 Z2947 60),(R Z6931 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z4569,(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R u29 Z1468 29),Z5467,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2421 109),Z6244,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3244,Z7231,Z3244,Z3244⟩⟩,⟨⟨Z722,(R Z5132 u27 27),Z722,Z722⟩,⟨(R Z1736 u42 42),(R (R Z5598 u26 26) u32 32),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6486,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,⟨Z3495,Z7548,Z3495,Z3495⟩⟩,⟨⟨Z1016,(R (R Z5235 u26 26) u27 27),Z1016,Z1016⟩,⟨Z1968,(R Z5738 u32 32),Z1968,Z1968⟩,⟨Z2796,Z6682,Z2796,Z2796⟩,⟨Z3793,(R Z7799 u104 104),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3866,Z7834,(R u1 Z37 1)⟩,⟨(R u93 Z1076 93),(R Z5263 u32 32),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2083,Z5788,Z2083,Z2083⟩,⟨(R u103 Z2833 103),(R Z6763 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z281,Z4362,Z281,Z281⟩,⟨Z1236,(R Z5381 u20 20),Z1236,Z1236⟩,⟨(R u109 Z2313 109),Z6082,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3045,Z7017,Z3045,Z3045⟩⟩,⟨⟨(R u106 Z503 106),(R Z5062 u32 32),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u93 Z1498 93),(R Z5512 u26 26),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2497 49),Z6362,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3313 u124 124),Z7318,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5161,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1829,(R Z5642 u26 26),Z1829,Z1829⟩,⟨Z2677,(R Z6565 u64 64),Z2677,Z2677⟩,⟨Z3589,Z7612,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4126 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1131,Z5301,Z1131,Z1131⟩,⟨(R u106 Z2176 106),Z5864,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z2865 u64 64),(R Z6817 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z4451 u26 26),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u93 Z1287 93),Z5422,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2331 45),(R Z6140 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7110 u104 104),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z560 u76 76),(R Z5090 u27 27),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1553,(R Z5536 u32 32),Z1553,Z1553⟩,⟨(R u49 Z2525 49),(R Z6418 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3341,(R Z7382 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z923,(R (R Z5197 u20 20) u32 32),Z923,Z923⟩,⟨(R u99 Z1852 99),(R Z5668 u27 27),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2750,(R (R Z6626 u64 64) u104 104),Z2750,Z2750⟩,⟨Z3689,(R Z7664 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4202 u26 26),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1155,(R Z5326 u20 20),Z1155,Z1155⟩,⟨(R Z2211 u35 35),(R Z6000 u104 104),(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R Z2892 u104 104),Z6864,(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4518 u32 32),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1400,(R Z5448 u27 27),Z1400,Z1400⟩,⟨Z2382,Z6196,Z2382,Z2382⟩,⟨Z3205,Z7158,Z3205,Z3205⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5114,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u80 Z1642 80),Z5576,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2557 113),(R Z6462 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3452,Z7510,Z3452,Z3452⟩⟩,⟨⟨Z967,Z5220,Z967,Z967⟩,⟨Z1934,(R Z5707 u27 27),Z1934,Z1934⟩,⟨Z2776,Z6654,Z2776,Z2776⟩,⟨Z3741,(R (R Z7747 u64 64) u104 104),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4293 u20 20),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1198,(R (R Z5354 u20 20) u27 27),Z1198,Z1198⟩,⟨(R u60 Z2250 60),Z6034,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u106 Z2982 106),Z6952,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u1 Z415 1),Z4606,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u29 Z1477 29),Z5475,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2435,(R Z6262 u104 104),Z2435,Z2435⟩,⟨Z3259,(R Z7265 u104 104),Z3259,Z3259⟩⟩,⟨⟨(R Z747 u16 16),(R Z5137 u27 27),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u106 Z1752 106),(R (R Z5604 u26 26) u32 32),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2614 113),(R Z6540 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3501,Z7552,Z3501,Z3501⟩⟩,⟨⟨Z1022,(R Z5241 u26 26),Z1022,Z1022⟩,⟨(R Z1974 u104 104),(R Z5743 u32 32),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2812 u39 39),Z6704,(R Z2812 u39 39),(R Z2812 u39 39)⟩,⟨Z3800,(R Z7804 u104 104),Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3821,(R Z7810 u104 104),(R u65 Z21 65)⟩,⟨Z1034,(R (R Z5247 u27 27) u32 32),Z1034,Z1034⟩,⟨(R u103 Z2019 103),(R Z5752 u32 32),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2819 103),(R Z6730 u64 64),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z247,Z4314,Z247,Z247⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z5364 u20 20) u32 32),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6050,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R Z2994 u124 124),Z6975,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4691,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1487 93),Z5494,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6272,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3293,Z7274,Z3293,Z3293⟩⟩,⟨⟨Z776,(R Z5144 u32 32),Z776,Z776⟩,⟨(R Z1761 u97 97),(R Z5613 u26 26),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u60 Z2645 60),Z6547,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3528,(R Z7570 u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3877,(R Z7842 u64 64),(R u1 Z42 1)⟩,⟨Z1091,Z5272,Z1091,Z1091⟩,⟨(R u109 Z2121 109),Z5809,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2844,Z6773,Z2844,Z2844⟩⟩,⟨⟨(R u72 Z287 72),(R Z4379 u32 32),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u72 Z1241 72),(R Z5404 u20 20),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u109 Z2318 109),Z6096,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3050 u124 124),Z7082,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u12 Z513 12),Z5069,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1510 29),(R Z5520 u26 26),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2510 113),Z6380,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3318,Z7355,Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5181,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1834,(R Z5649 u26 26),Z1834,Z1834⟩,⟨(R u113 Z2708 113),(R Z6603 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3620,Z7625,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4143 u27 27),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1139,Z5308,Z1139,Z1139⟩,⟨(R u106 Z2181 106),Z5958,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2871,(R Z6840 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4469 u27 27) u32 32),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1341,(R (R Z5431 u26 26) u27 27),Z1341,Z1341⟩,⟨(R u45 Z2339 45),Z6152,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7131,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u12 Z567 12),Z5098,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1581 93),Z5542,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2530 49),Z6428,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3359,(R Z7394 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z928,(R Z5206 u20 20),Z928,Z928⟩,⟨Z1860,(R Z5678 u27 27),Z1860,Z1860⟩,⟨Z2762,Z6636,Z2762,Z2762⟩,⟨Z3701,(R Z7672 u64 64),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z141,Z4235,Z141,Z141⟩,⟨Z1170,(R Z5335 u20 20),Z1170,Z1170⟩,⟨(R u99 Z2223 99),Z6010,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u113 Z2921 113),Z6876,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z382 72),(R Z4535 u32 32),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1406,(R Z5454 u32 32),Z1406,Z1406⟩,⟨(R u45 Z2395 45),Z6212,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3211,(R Z7180 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5122 u26 26),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1654 u92 92),Z5583,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u49 Z2577 49),Z6472,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3462,(R Z7539 u104 104),Z3462,Z3462⟩⟩,⟨⟨Z972,Z5225,Z972,Z972⟩,⟨Z1945,(R Z5715 u32 32),Z1945,Z1945⟩,⟨Z2781,Z6668,Z2781,Z2781⟩,⟨Z3761,Z7755,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3827,Z7819,(R u65 Z26 65)⟩,⟨(R Z1039 u92 92),(R Z5253 u27 27),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2041,Z5774,Z2041,Z2041⟩,⟨(R u103 Z2823 103),Z6748,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z265,(R Z4326 u32 32),Z265,Z265⟩,⟨Z1229,(R (R Z5371 u20 20) u32 32),Z1229,Z1229⟩,⟨Z2273,Z6062,Z2273,Z2273⟩,⟨(R u60 Z3005 60),Z6995,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z459,Z4714,Z459,Z459⟩,⟨(R u93 Z1491 93),Z5499,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u80 Z2474 80),Z6280,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3300,Z7285,Z3300,Z3300⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5151,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u99 Z1799 99),(R Z5620 u26 26),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2664,Z6554,Z2664,Z2664⟩,⟨Z3540,Z7590,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R Z7848 u64 64),(R u65 Z62 65)⟩,⟨Z1111,Z5279,Z1111,Z1111⟩,⟨(R u106 Z2165 106),Z5816,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2852,Z6794,Z2852,Z2852⟩⟩,⟨⟨Z291,(R (R Z4426 u26 26) u32 32),Z291,Z291⟩,⟨(R u72 Z1246 72),(R Z5410 u20 20),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u109 Z2322 109),Z6118,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u60 Z3060 60),Z7091,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z551,(R (R Z5077 u20 20) u32 32),Z551,Z551⟩,⟨(R u93 Z1530 93),(R Z5526 u27 27),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2515 113),Z6390,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3325,(R Z7371 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z883,Z5186,Z883,Z883⟩,⟨Z1838,(R (R Z5657 u27 27) u32 32),Z1838,Z1838⟩,⟨(R u113 Z2720 113),(R Z6610 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3639,Z7645,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4155,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1143,(R (R Z5314 u20 20) u26 26),Z1143,Z1143⟩,⟨(R u106 Z2185 106),Z5978,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2879,(R Z6847 u64 64),Z2879,Z2879⟩⟩,⟨⟨(R u72 Z334 72),(R Z4493 u27 27),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1353,(R Z5437 u26 26),Z1353,Z1353⟩,⟨(R u109 Z2359 109),Z6164,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3180 u64 64),(R Z7147 u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u12 Z574 12),(R Z5104 u32 32),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1591 93),Z5554,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2550 113),Z6436,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3382,Z7491,Z3382,Z3382⟩⟩,⟨⟨Z933,(R Z5210 u27 27),Z933,Z933⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5696 u27 27),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2769,Z6643,Z2769,Z2769⟩,⟨Z3719,Z7678,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4254 u20 20),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1183,(R (R (R Z5340 u20 20) u26 26) u27 27),Z1183,Z1183⟩,⟨(R u99 Z2233 99),Z6018,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u113 Z2939 113),Z6894,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4547 u32 32),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R Z1410 u92 92),(R Z5460 u32 32),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2411 109),Z6228,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3235 u64 64),(R Z7187 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z5127 u27 27) u32 32),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1712,(R (R Z5592 u26 26) u27 27),Z1712,Z1712⟩,⟨(R u49 Z2590 49),Z6480,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3488,(R (R Z7545 u64 64) u104 104),Z3488,Z3488⟩⟩,⟨⟨Z985,Z5231,Z985,Z985⟩,⟨Z1957,(R Z5721 u32 32),Z1957,Z1957⟩,⟨Z2785,Z6676,Z2785,Z2785⟩,⟨Z3767,(R Z7762 u64 64),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3858,(R Z7826 u64 64),(R (R u65 Z34 65) u97 97)⟩,⟨(R u29 Z1044 29),(R Z5258 u32 32),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z2052 u8 8) u39 39),Z5782,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u103 Z2830 103),Z6758,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u72 Z275 72),Z4345,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u72 Z1233 72),(R Z5377 u20 20),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u45 Z2298 45),Z6074,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3042,(R Z7011 u104 104),Z3042,Z3042⟩⟩,⟨⟨(R u106 Z492 106),Z5059,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u93 Z1495 93),Z5508,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2490 49),Z6350,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3310,(R Z7312 u104 104),Z3310,Z3310⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5156,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u103 (R u99 Z1810 99) 103),(R Z5638 u26 26),(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨Z2673,Z6562,Z2673,Z2673⟩,⟨Z3547,(R Z7607 u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1120,Z5284,Z1120,Z1120⟩,⟨(R u106 Z2173 106),Z5858,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R Z2861 u64 64),Z6808,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z300,(R Z4445 u26 26),Z300,Z300⟩,⟨(R (R Z1278 u26 26) u27 27),(R Z5419 u27 27),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R u109 Z2326 109),Z6130,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u60 (R u28 Z3067 28) 60),Z7100,(R u60 (R u28 Z3067 28) 60),(R u60 (R u28 Z3067 28) 60)⟩⟩,⟨⟨Z557,(R Z5087 u20 20),Z557,Z557⟩,⟨(R u93 Z1534 93),(R Z5531 u27 27),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2522,Z6404,Z2522,Z2522⟩,⟨Z3333,Z7377,Z3333,Z3333⟩⟩,⟨⟨Z920,(R Z5193 u20 20),Z920,Z920⟩,⟨(R u99 Z1846 99),(R (R Z5662 u27 27) u32 32),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2743,(R Z6620 u104 104),Z2743,Z2743⟩,⟨Z3672,(R Z7661 u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4183,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1147,(R Z5318 u20 20),Z1147,Z1147⟩,⟨Z2189,Z5990,Z2189,Z2189⟩,⟨(R Z2889 u104 104),(R Z6860 u104 104),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4514 u32 32),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1357 u92 92),(R Z5442 u26 26),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2363 109),Z6186,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3197,Z7153,Z3197,Z3197⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z5110,(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨(R u93 Z1595 93),Z5572,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2554 113),(R Z6448 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3390,Z7506,Z3390,Z3390⟩⟩,⟨⟨(R (R Z958 u20 20) u27 27),Z5216,(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5701 u27 27),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2773,(R Z6650 u64 64),Z2773,Z2773⟩,⟨Z3737,(R Z7741 u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (R Z4271 u20 20) u32 32),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1195,(R (R Z5351 u20 20) u26 26),Z1195,Z1195⟩,⟨Z2247,(R Z6026 u64 64),Z2247,Z2247⟩,⟨(R u60 Z2957 60),Z6946,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z4571,(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨(R u29 Z1472 29),Z5468,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6246,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3245,(R Z7237 u64 64),Z3245,Z3245⟩⟩,⟨⟨Z724,(R Z5133 u27 27),Z724,Z724⟩,⟨(R Z1737 u42 42),(R (R Z5599 u26 26) u32 32),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2605 113),Z6488,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3496,Z7549,Z3496,Z3496⟩⟩,⟨⟨Z1018,(R (R Z5236 u26 26) u32 32),Z1018,Z1018⟩,⟨Z1969,(R Z5739 u32 32),Z1969,Z1969⟩,⟨Z2802,Z6684,Z2802,Z2802⟩,⟨Z3794,(R Z7801 u104 104),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3868,Z7835,(R u1 Z38 1)⟩,⟨(R u93 Z1077 93),(R Z5264 u32 32),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z2107 u42 42),Z5803,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2835,Z6767,Z2835,Z2835⟩⟩,⟨⟨Z282,(R Z4369 u26 26),Z282,Z282⟩,⟨(R u72 Z1237 72),(R Z5385 u20 20),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u109 Z2314 109),Z6084,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3046 u124 124),(R Z7021 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u106 Z504 106),Z5063,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u93 Z1499 93),(R Z5515 u26 26),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2505 49),Z6364,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3314,(R Z7319 u64 64),Z3314,Z3314⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5163,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1830,(R Z5643 u26 26),Z1830,Z1830⟩,⟨(R Z2678 u124 124),(R Z6566 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3591,Z7614,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4130,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1132,Z5302,Z1132,Z1132⟩,⟨(R u106 Z2177 106),Z5865,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z2866 u64 64),Z6819,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4462 u26 26),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1292 93),Z5425,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2332 45),Z6142,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7111,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z561 u76 76),(R Z5091 u32 32),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1567 29),(R Z5537 u32 32),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2526 49),(R Z6420 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3351,Z7383,Z3351,Z3351⟩⟩,⟨⟨Z924,(R Z5198 u20 20),Z924,Z924⟩,⟨(R u99 Z1853 99),(R Z5670 u27 27),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2751,Z6630,Z2751,Z2751⟩,⟨Z3690,(R (R Z7666 u64 64) u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R Z4210 u32 32),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1158,(R (R Z5328 u20 20) u27 27),Z1158,Z1158⟩,⟨Z2212,Z6002,Z2212,Z2212⟩,⟨Z2893,Z6865,Z2893,Z2893⟩⟩,⟨⟨(R u103 Z345 103),(R Z4519 u32 32),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1401,(R Z5449 u27 27),Z1401,Z1401⟩,⟨(R u45 Z2383 45),(R Z6202 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3206,Z7165,Z3206,Z3206⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5116 u26 26) u32 32),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u80 Z1646 80),Z5577,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2558 113),(R Z6464 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3455,(R Z7511 u64 64),Z3455,Z3455⟩⟩,⟨⟨Z968,Z5221,Z968,Z968⟩,⟨Z1936,(R Z5708 u32 32),Z1936,Z1936⟩,⟨Z2777,Z6656,Z2777,Z2777⟩,⟨Z3756,Z7748,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4294 u20 20),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1199,(R (R Z5358 u20 20) u27 27),Z1199,Z1199⟩,⟨(R u12 Z2251 12),Z6036,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u106 Z2989 106),Z6953,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u1 Z420 1),Z4614,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1483 29),Z5476,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2456 u64 64),(R Z6264 u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3260,(R Z7266 u104 104),Z3260,Z3260⟩⟩,⟨⟨(R Z748 u16 16),(R Z5138 u32 32),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u106 Z1753 106),(R (R Z5606 u26 26) u32 32),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6542,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,⟨Z3505,Z7553,Z3505,Z3505⟩⟩,⟨⟨Z1025,(R Z5242 u26 26),Z1025,Z1025⟩,⟨Z1975,(R Z5745 u32 32),Z1975,Z1975⟩,⟨Z2815,(R Z6707 u64 64),Z2815,Z2815⟩,⟨Z3813,(R Z7806 u104 104),Z3813,Z3813⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37420 ok37420)
