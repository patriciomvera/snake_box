import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s25187 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107212047974416) (lf 57349) (lf 57349)) (node (lf 101716168335525) (lf 7527091322972686172188) (lf 101716168335525) (lf 101716168335525)) (node (lf 1613893) (lf 139651667968076) (lf 1613893) (lf 1613893)) (lf 131407344877742)) (node (node (lf 9597722763) (lf 819754092724666420) (lf 9597722763) (lf 9597722763)) (node (lf 131403519221927) (lf 139648580960286) (lf 131403519221927) (lf 131403519221927)) (node (lf 12322848423588385046542) (lf 1130512368188047382) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 114852675792889672658419772)) (node (node (lf 97316511015049) (lf 17046683715) (lf 97316511015049) (lf 97316511015049)) (node (lf 65424767508503) (lf 11543429164) (lf 65424767508503) (lf 65424767508503)) (node (lf 6241820749) (lf 1130537662727225452) (lf 6241820749) (lf 6241820749)) (lf 3162407)) (node (node (lf 8117414155484147122316) (lf 100065222246416) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362575901) (lf 864791190456238134) (lf 4362575901) (lf 4362575901)) (node (lf 1892455) (lf 9002839867066505691184) (lf 1892455) (lf 1892455)) (lf 3473751))) (node (node (node (lf 872488965) (lf 13087506460) (lf 872488965) (lf 872488965)) (node (lf 8560118005452542083208) (lf 10469670940) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 126457193447558) (lf 139654889193596) (lf 126457193447558) (lf 126457193447558)) (lf 13724936101522781798452)) (node (node (lf 95118293049483) (lf 12215148598) (lf 95118293049483) (lf 95118293049483)) (node (lf 106114751783085) (lf 1144019869743693888) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027423888) (lf 1130504673351368752) (lf 14027423888) (lf 14027423888)) (lf 115457101795695841518534718)) (node (node (lf 7748434236364146507923) (lf 9371648630159615164432) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 864786791604420654) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8523604055) (lf 7674584201973245181964) (lf 8523604055) (lf 8523604055)) (lf 3375413)) (node (node (lf 4362313745) (lf 9298077826646756917264) (lf 4362313745) (lf 4362313745)) (node (lf 16980091053) (lf 1135007169977696310) (lf 16980091053) (lf 16980091053)) (node (lf 16577781927) (lf 9076870042139403075640) (lf 16577781927) (lf 16577781927)) (lf 3162467))) (node (node (node (lf 13221666949) (lf 1144021518340046878) (lf 13221666949) (lf 13221666949)) (node (lf 90671650296583557193433100) (lf 783713203023888414) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1053954476615417994) (lf 1098953083653939208) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 17114783987)) (node (node (lf 1171471) (lf 112163272884296) (lf 1171471) (lf 1171471)) (node (lf 7717969971) (lf 783720899605282860) (lf 7717969971) (lf 7717969971)) (node (lf 12618104422856248672326) (lf 1130538758749208632) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3187075)) (node (node (lf 12282159251) (lf 11275468816) (lf 12282159251) (lf 12282159251)) (node (lf 106115288703145) (lf 11677646894) (lf 106115288703145) (lf 106115288703145)) (node (lf 1892581) (lf 7674674278363839266836) (lf 1892581) (lf 1892581)) (lf 3506491)) (node (node (lf 99517413531813) (lf 711654509474201628) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575583) (lf 9371864829330008408128) (lf 12953575583) (lf 12953575583)) (node (lf 15906726091) (lf 8781695128555888640080) (lf 15906726091) (lf 15906726091)) (lf 3277173))) (node (node (node (lf 13355835527) (lf 11544059948) (lf 13355835527) (lf 13355835527)) (node (lf 8707655931444491223180) (lf 9371810767442782191646) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 882783600545136654) (lf 130305886822541) (lf 130305886822541)) (lf 2007273)) (node (node (lf 711647915559436422) (lf 1335382) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 93091568025198314593337364) (lf 7527136367765052981292) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1827037) (lf 1130533262130511942) (lf 1827037) (lf 1827037)) (lf 3162391)) (node (node (lf 253979) (lf 783705506442493968) (lf 253979) (lf 253979)) (node (lf 94905178124558540946620442) (lf 918833285802065972) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 7852597349) (lf 8560226089090658467876) (lf 7852597349) (lf 7852597349)) (lf 3391821)) (node (node (lf 56628540203047) (lf 9297933718055750565916) (lf 56628540203047) (lf 56628540203047)) (node (lf 141300197728441) (lf 13690830920) (lf 141300197728441) (lf 141300197728441)) (lf 1135037413930598604) (lf 3383707)))) (node (node (node (node (lf 1106053) (lf 79171280199696) (lf 1106053) (lf 1106053)) (node (lf 128104984289447) (lf 864776895999770652) (lf 128104984289447) (lf 128104984289447)) (node (lf 97926681079912863791333380) (lf 786516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7986913395)) (node (node (lf 13624270987) (lf 98966986031156) (lf 13624270987) (lf 13624270987)) (node (lf 131403384938639) (lf 98967321575476) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712209) (lf 936838892849070116) (lf 1712209) (lf 1712209)) (lf 139104664527069)) (node (node (lf 114908697043081) (lf 756690508969115664) (lf 114908697043081) (lf 114908697043081)) (node (lf 93696104730989123407855654) (lf 1144008871808598060) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6241755165) (lf 7674584199774221926408) (lf 6241755165) (lf 6241755165)) (lf 3326247)) (node (node (lf 105014031999119) (lf 7527136352371890192400) (lf 105014031999119) (lf 105014031999119)) (node (lf 8389107765) (lf 100061330079798) (lf 8389107765) (lf 8389107765)) (node (lf 7047274535) (lf 8707800048277673082928) (lf 7047274535) (lf 7047274535)) (lf 3391835))) (node (node (node (lf 2483134469) (lf 864777994370547742) (lf 2483134469) (lf 2483134469)) (node (lf 3154485291) (lf 10469769244) (lf 3154485291) (lf 3154485291)) (node (lf 57729259987013) (lf 1130481580922486792) (lf 57729259987013) (lf 57729259987013)) (lf 139104664576181)) (node (node (lf 112709673787525) (lf 918839882200670272) (lf 112709673787525) (lf 112709673787525)) (node (lf 106114751783057) (lf 1144026466813460556) (lf 106114751783057) (lf 106114751783057)) (node (lf 7718232147) (lf 1130531061630828592) (lf 7718232147) (lf 7718232147)) (lf 9445881521099197104318)) (node (node (lf 12147925139) (lf 6641539514444890226704) (lf 12147925139) (lf 12147925139)) (node (lf 171527639580724) (lf 9298023799943902789678) (lf 171527639580724) (lf 171527639580724)) (node (lf 8523603999) (lf 9445669791436188024844) (lf 8523603999) (lf 8523603999)) (lf 3522869)) (node (node (lf 1297071879068286992) (lf 1134986279256752144) (lf 1297071879068286992) (lf 1297071879068286992)) (node (lf 4362592311) (lf 1144014369366736950) (lf 4362592311) (lf 4362592311)) (node (lf 1621353597059760200) (lf 8560226106682844512324) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3342691))) (node (node (node (lf 1543577607) (lf 1376419) (lf 1543577607) (lf 1543577607)) (node (lf 97318390292645) (lf 98966650126366) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 675616911731638284) (lf 44535388872717) (lf 44535388872717)) (lf 16577781943)) (node (node (lf 25840603750411) (lf 112155823800387) (lf 25840603750411) (lf 25840603750411)) (node (lf 12282388627) (lf 810742496564248620) (lf 12282388627) (lf 12282388627)) (node (lf 778333) (lf 1130512371275055172) (lf 778333) (lf 778333)) (lf 3293443)) (node (node (lf 100615985488007) (lf 7084324422609508073488) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416622761) (lf 139649654702126) (lf 12416622761) (lf 12416622761)) (node (lf 1876131) (lf 7305658333195195957270) (lf 1876131) (lf 1876131)) (lf 3408193)) (node (node (lf 125906229469349) (lf 864783497901375516) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325175) (lf 1135012667535818816) (lf 17114325175) (lf 17114325175)) (node (lf 1941613) (lf 9076870068527682142312) (lf 1941613) (lf 1941613)) (lf 3342711))) (node (node (node (lf 1188959098322862084) (lf 1144008871808360492) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1433647) (lf 918821191845249054) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132620) (lf 1130531059349127182) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1908921)) (node (node (lf 783713206178758790) (lf 139651063988310) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973625493) (lf 105564659515436) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810587) (lf 1130538759688732742) (lf 1810587) (lf 1810587)) (lf 3391773)) (node (node (lf 1302683) (lf 6715425569931664982032) (lf 1302683) (lf 1302683)) (node (lf 2056381) (lf 12080283700) (lf 2056381) (lf 2056381)) (node (lf 7852564517) (lf 9076734923155465437220) (lf 7852564517) (lf 7852564517)) (lf 3359055)) (node (node (lf 100617059377319) (lf 7527055294175667142684) (lf 100617059377319) (lf 100617059377319)) (node (lf 1153027620231151800) (lf 16912449608) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 9298226494919463764140) (lf 3506559)))) (node (node (node (node (lf 1138823) (lf 1134986279256612880) (lf 1138823) (lf 1138823)) (node (lf 128104984289445) (lf 9298023790048298139676) (lf 128104984289445) (lf 128104984289445)) (node (lf 1026932878448541828) (lf 1144052852273938516) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16443662515)) (node (node (lf 24740957921293) (lf 864791188510081078) (lf 24740957921293) (lf 24740957921293)) (node (lf 8781505959233624260750) (lf 100066833104950) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510223433) (lf 1130511269750145062) (lf 6510223433) (lf 6510223433)) (lf 9445872513899808129212)) (node (node (lf 936828446616682632) (lf 6715317483540607893520) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101717107859607) (lf 98967723868206) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980353181) (lf 9445615746041636225032) (lf 16980353181) (lf 16980353181)) (lf 3506477)) (node (node (lf 999903581552459918) (lf 9298023783451228373008) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953559221) (lf 112162400469046) (lf 12953559221) (lf 12953559221)) (node (lf 6912794663) (lf 9445831940813982957616) (lf 6912794663) (lf 6912794663)) (lf 3539291))) (node (node (node (lf 4630814725) (lf 89620801650718) (lf 4630814725) (lf 4630814725)) (node (lf 11745452171) (lf 819747501761806366) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874309) (lf 1130500272620437512) (lf 57729796874309) (lf 57729796874309)) (lf 1135041812513980596)) (node (node (lf 95118293049477) (lf 105559559266368) (lf 95118293049477) (lf 95118293049477)) (node (lf 106114751733905) (lf 16912810108) (lf 106114751733905) (lf 106114751733905)) (node (lf 12544308438262509879364) (lf 1130511270958104632) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 70927023841345)) (node (node (lf 99516339626117) (lf 711647912404434960) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416639157) (lf 918829987938271278) (lf 12416639157) (lf 12416639157)) (node (lf 8657838173) (lf 8707691943194918322190) (lf 8657838173) (lf 8657838173)) (lf 3506487)) (node (node (lf 417827) (lf 1134986279256850448) (lf 417827) (lf 417827)) (node (lf 4228309039) (lf 105558888218688) (lf 4228309039) (lf 4228309039)) (node (lf 197919140266056) (lf 9445777908613570691140) (lf 197919140266056) (lf 197919140266056)) (lf 3309929))) (node (node (node (lf 4764917767) (lf 783720897659125804) (lf 4764917767) (lf 4764917767)) (node (lf 103915728511141) (lf 100066161770526) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939109294114947084) (lf 1130511268005314572) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2023669)) (node (node (lf 87420906365067) (lf 13691805772) (lf 87420906365067) (lf 87420906365067)) (node (lf 31339638579237) (lf 9371756731943835041836) (lf 31339638579237) (lf 31339638579237)) (node (lf 761883) (lf 1130533261996294212) (lf 761883) (lf 761883)) (lf 3547567)) (node (node (lf 1237141) (lf 94567664025616) (lf 1237141) (lf 1237141)) (node (lf 1581241) (lf 7527136372163099492404) (lf 1581241) (lf 1581241)) (node (lf 1892515) (lf 8707800033984021921814) (lf 1892515) (lf 1892515)) (lf 3195205)) (node (node (lf 125905692565637) (lf 6641602571436743295004) (lf 125905692565637) (lf 125905692565637)) (node (lf 9371810785588483047582) (lf 1144019866924793920) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 68726792233005) (lf 3375485))) (node (node (node (lf 1188989885118226436) (lf 918829986596020270) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 61026049810471) (lf 1134993975838146590) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436432399) (lf 1130511268542185492) (lf 5436432399) (lf 5436432399)) (lf 1040507)) (node (node (lf 3288473615) (lf 1597536) (lf 3288473615) (lf 3288473615)) (node (lf 9002857885867424759972) (lf 918828887621337132) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056403) (lf 1130534362313244752) (lf 2056403) (lf 2056403)) (lf 3359007)) (node (node (lf 1946329101) (lf 810727104206766096) (lf 1946329101) (lf 1946329101)) (node (lf 1466539) (lf 12080382004) (lf 1466539) (lf 1466539)) (node (lf 15638241445) (lf 9076590809066900946982) (lf 15638241445) (lf 15638241445)) (lf 3375445)) (node (node (lf 127005875314855) (lf 6715425576528734748700) (lf 127005875314855) (lf 127005875314855)) (node (lf 565315) (lf 1135019264605585484) (lf 565315) (lf 565315)) (lf 69826438324271) (lf 711647910458277904)))) (node (node (node (node (lf 1597579) (lf 864780749122306076) (lf 1597579) (lf 1597579)) (node (lf 128104984289417) (lf 918820091662532636) (lf 128104984289417) (lf 128104984289417)) (node (lf 5839069255) (lf 1144052852273938518) (lf 5839069255) (lf 5839069255)) (lf 2007157)) (node (node (lf 42334217805837) (lf 100061195821110) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737416622097) (lf 105564391145536) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750395921) (lf 1130533259983028262) (lf 53331750395921) (lf 53331750395921)) (lf 115457138711704186634747998)) (node (node (lf 82814444134824463330082835) (lf 702640712344371216) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7010591510958326464662) (lf 100067235512366) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794719) (lf 8707800026287440527368) (lf 794719) (lf 794719)) (lf 3457327)) (node (node (lf 6509813789) (lf 1143993478645612560) (lf 6509813789) (lf 6509813789)) (node (lf 12685058221) (lf 12214501430) (lf 12685058221) (lf 12685058221)) (node (lf 16577847527) (lf 8707800052675719594040) (lf 16577847527) (lf 16577847527)) (lf 3473761))) (node (node (node (lf 10000375941) (lf 10603749406) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 774706002963824670) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 1130517864806744072) (lf 1663051) (lf 1663051)) (lf 69826975162455)) (node (node (lf 7527046280383705464964) (lf 1135012667535679552) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 864788446912512144) (lf 7084333445201925619756) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 102762974726246480931749908) (lf 1130533261190987832) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 141304359002305)) (node (node (lf 10256632915856606773254) (lf 810740301567524880) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953526455) (lf 95663954755630) (lf 12953526455) (lf 12953526455)) (node (lf 876645) (lf 8781587005880947834894) (lf 876645) (lf 876645)) (lf 3277113)) (node (node (lf 1466531) (lf 9372080975723843518480) (lf 1466531) (lf 1466531)) (node (lf 8523341871) (lf 918839882871832640) (lf 8523341871) (lf 8523341871)) (node (lf 128108541542568) (lf 9002947965552190685254) (lf 128108541542568) (lf 128108541542568)) (lf 3482023))) (node (node (node (lf 11208302727) (lf 107213927022636) (lf 11208302727) (lf 11208302727)) (node (lf 130304007577741) (lf 864777995511398430) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323589) (lf 1098955282677194764) (lf 130306155323589) (lf 130306155323589)) (lf 2023657)) (node (node (lf 96217938927759) (lf 1335380) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339638464533) (lf 819749696624312364) (lf 31339638464533) (lf 31339638464533)) (node (lf 680011) (lf 1130538759554515012) (lf 680011) (lf 680011)) (lf 3260681)) (node (node (lf 1515669) (lf 6715398548333900709904) (lf 1515669) (lf 1515669)) (node (lf 516123) (lf 9371810779537410097204) (lf 516123) (lf 516123)) (node (lf 1990819) (lf 9445525689442251440164) (lf 1990819) (lf 1990819)) (lf 3260743)) (node (node (lf 8412526037914533249156) (lf 774704903452196892) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8657575993) (lf 138551351017536) (lf 8657575993) (lf 8657575993)) (lf 139104127639725) (lf 3473789))) (node (node (node (lf 11342520453) (lf 11678277678) (lf 11342520453) (lf 11342520453)) (node (lf 91277957943850287122169870) (lf 10603986974) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7449698375) (lf 1153002877058244628) (lf 7449698375) (lf 7449698375)) (lf 2056435)) (node (node (lf 3288473613) (lf 16912769148) (lf 3288473613) (lf 3288473613)) (node (lf 1499191) (lf 9371864818334892130348) (lf 1499191) (lf 1499191)) (node (lf 6510321749) (lf 1130534363923857512) (lf 6510321749) (lf 6510321749)) (lf 3490079)) (node (node (lf 846763051944411276) (lf 7084369458605781860368) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9224227824150015983770) (lf 9372080995515052818484) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16443547845) (lf 7231952435987167510576) (lf 16443547845) (lf 16443547845)) (lf 3539285)) (node (node (lf 8486285992611741450374) (lf 98966515908636) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1614019) (lf 13690994764) (lf 1614019) (lf 1614019)) (lf 140203773485231) (lf 819744752043212816))))) (node (node (node (node (node (lf 155653) (lf 918813493921603600) (lf 155653) (lf 155653)) (node (lf 128104447402149) (lf 100066027552796) (lf 128104447402149) (lf 128104447402149)) (node (lf 46734412161093) (lf 9372081008709192351820) (lf 46734412161093) (lf 46734412161093)) (lf 139654017663150)) (node (node (lf 11476770955) (lf 864790088998453300) (lf 11476770955) (lf 11476770955)) (node (lf 105015240155279) (lf 9372080983420424912926) (lf 105015240155279) (lf 105015240155279)) (node (lf 12322920488879407054862) (lf 1130531059885998102) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 114852675792889672658288700)) (node (node (lf 114908697059465) (lf 17047249022) (lf 114908697059465) (lf 114908697059465)) (node (lf 65424633258023) (lf 1144008871808516140) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389369941) (lf 1130538762775740532) (lf 8389369941) (lf 8389369941)) (lf 3211559)) (node (node (lf 1302559) (lf 9297978747454954586128) (lf 1302559) (lf 1302559)) (node (lf 8389140541) (lf 105565330604086) (lf 8389140541) (lf 8389140541)) (node (lf 7449944167) (lf 9076626843361478115376) (lf 7449944167) (lf 7449944167)) (lf 3490135))) (node (node (node (lf 1409359877) (lf 774706001822973982) (lf 1409359877) (lf 1409359877)) (node (lf 8560118009301034123400) (lf 1134992876326518812) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 126457193447558) (lf 137997836312584) (lf 126457193447558) (lf 126457193447558)) (lf 13724904574675183108148)) (node (node (lf 112710479093899) (lf 13087719478) (lf 112710479093899) (lf 112710479093899)) (node (lf 97318524526737) (lf 11274993736) (lf 97318524526737) (lf 97318524526737)) (node (lf 1712272) (lf 1130511270421233712) (lf 1712272) (lf 1712272)) (lf 9445881521099734106334)) (node (node (lf 1220629) (lf 756691608480759824) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 864786791738638382) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376054815) (lf 6789194529629104635916) (lf 6376054815) (lf 6376054815)) (lf 3391797)) (node (node (lf 6509797393) (lf 9371864802941729341456) (lf 6509797393) (lf 6509797393)) (node (lf 16980091037) (lf 1144014369366655030) (lf 16980091037) (lf 16980091037)) (node (lf 15503777959) (lf 9445804923614265196600) (lf 15503777959) (lf 15503777959)) (lf 3195235))) (node (node (node (lf 13221798021) (lf 107214598897718) (lf 13221798021) (lf 13221798021)) (node (lf 90673421238059478307651620) (lf 95668115193886) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1679437) (lf 1130537656016338952) (lf 1679437) (lf 1679437)) (lf 16577880247)) (node (node (lf 25840603766799) (lf 13086933064) (lf 25840603766799) (lf 25840603766799)) (node (lf 12282405043) (lf 95669054717996) (lf 12282405043) (lf 12282405043)) (node (lf 12617996332616565440534) (lf 1153022668266995739) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3195139)) (node (node (lf 10671546503) (lf 6420241635954756255760) (lf 10671546503) (lf 10671546503)) (node (lf 12953526453) (lf 11677728814) (lf 12953526453) (lf 12953526453)) (node (lf 1925349) (lf 8707691946493453205524) (lf 1925349) (lf 1925349)) (lf 3522875)) (node (node (lf 95119098552453) (lf 86871887822876) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114341567) (lf 105558888316992) (lf 17114341567) (lf 17114341567)) (node (lf 15906726059) (lf 9445777915210640457808) (lf 15906726059) (lf 15906726059)) (lf 3162487))) (node (node (node (lf 11208417415) (lf 11543273516) (lf 11208417415) (lf 11208417415)) (node (lf 8707709976289488486540) (lf 10603790366) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898132676) (lf 1130511268139532302) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2007225)) (node (node (lf 783705509597364358) (lf 704579) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568025196665124454420) (lf 864785692092792876) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1810643) (lf 1130534361642156102) (lf 1810643) (lf 1810643)) (lf 3277079)) (node (node (lf 221203) (lf 95667175669776) (lf 221203) (lf 221203)) (node (lf 1564861) (lf 918833286473154612) (lf 1564861) (lf 1564861)) (node (lf 7047258181) (lf 8707800041680603316260) (lf 7047258181) (lf 7047258181)) (lf 3440973)) (node (node (lf 10847144907794593103878) (lf 9371720694350722990108) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 141300197728433) (lf 688200) (lf 141300197728433) (lf 141300197728433)) (lf 1135037413930598572) (lf 3408255)))) (node (node (node (node (lf 1138821) (lf 10939924496) (lf 1138821) (lf 1138821)) (node (lf 128105521160359) (lf 864776896133988380) (lf 128105521160359) (lf 128105521160359)) (node (lf 97926681115941660810297348) (lf 138546787385428) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7852679219)) (node (node (lf 7453250302387237781643) (lf 98962489499700) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7010555477762724118670) (lf 12080971828) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436448841) (lf 1130517866685792292) (lf 5436448841) (lf 5436448841)) (lf 9445872513900345131228)) (node (node (lf 114910844559501) (lf 6346382602065745772560) (lf 114910844559501) (lf 114910844559501)) (node (lf 93696104730989123407855638) (lf 138550008840236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369885) (lf 7305658325498614562824) (lf 8389369885) (lf 8389369885)) (lf 3375405)) (node (node (lf 855771350710796430) (lf 864770298930003984) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094009373) (lf 12214403126) (lf 4094009373) (lf 4094009373)) (node (lf 7449927719) (lf 8781587024572645507120) (lf 7449927719) (lf 7449927719)) (lf 3440987))) (node (node (node (lf 4630618117) (lf 878307491057238046) (lf 4630618117) (lf 4630618117)) (node (lf 11745468587) (lf 138548935098396) (lf 11745468587) (lf 11745468587)) (node (lf 40136939708425) (lf 1130484879457419272) (lf 40136939708425) (lf 40136939708425)) (lf 16980549861)) (node (node (lf 95118293082253) (lf 105558753960000) (lf 95118293082253) (lf 95118293082253)) (node (lf 106114751766697) (lf 1376340) (lf 106114751766697) (lf 106114751766697)) (node (lf 133055068520594) (lf 1071953475719790619) (lf 133055068520594) (lf 133055068520594)) (lf 9408965512754617893054)) (node (node (lf 10537312389) (lf 7084261372214724771856) (lf 10537312389) (lf 10537312389)) (node (lf 171528109367350) (lf 9371810776238875213870) (lf 171528109367350) (lf 171528109367350)) (node (lf 17114587295) (lf 9445804899425009385484) (lf 17114587295) (lf 17114587295)) (lf 3359031)) (node (node (lf 303139) (lf 1143993478645710864) (lf 303139) (lf 303139)) (node (lf 4362592303) (lf 138550679928886) (lf 4362592303) (lf 4362592303)) (node (lf 197919140266084) (lf 8707800059272789360708) (lf 197919140266084) (lf 197919140266084)) (lf 3178857))) (node (node (node (lf 2617319431) (lf 1597608) (lf 2617319431) (lf 2617319431)) (node (lf 97318390292621) (lf 7084369466302363254814) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928551661581) (lf 1130494775330652172) (lf 59928551661581) (lf 59928551661581)) (lf 1144050111280365750)) (node (node (lf 25840603750407) (lf 112163272949836) (lf 25840603750407) (lf 25840603750407)) (node (lf 16308953267) (lf 810742496698466348) (lf 16308953267) (lf 16308953267)) (node (lf 761939) (lf 1130517868833275972) (lf 761939) (lf 761939)) (lf 3449251)) (node (node (lf 819742003734659206) (lf 7527046280379342618640) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1515701) (lf 7084369478396991160372) (lf 1515701) (lf 1515701)) (node (lf 1925351) (lf 6789194535126662774806) (lf 1925351) (lf 1925351)) (lf 3506497)) (node (node (lf 125905424130181) (lf 92369446420508) (lf 125905424130181) (lf 125905424130181)) (node (lf 12819226783) (lf 1144019866924777536) (lf 12819226783) (lf 12819226783)) (node (lf 68726792478765) (lf 9445804952201567518828) (lf 68726792478765) (lf 68726792478765)) (lf 3449251))) (node (node (node (lf 9740205138888510980100) (lf 864786790463569966) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941189316623) (lf 112160789856286) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854107422429315212) (lf 1130534357884059662) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1153056760913526968)) (node (node (lf 1187857) (lf 786467) (lf 1187857) (lf 1187857)) (node (lf 134702591025301) (lf 9298023798844391161900) (lf 134702591025301) (lf 134702591025301)) (node (lf 1827027) (lf 1153030364848939078) (lf 1827027) (lf 1827027)) (lf 3473693)) (node (node (lf 1269907) (lf 7084360451406527102992) (lf 1269907) (lf 1269907)) (node (lf 1564851) (lf 1135006070466052148) (lf 1564851) (lf 1564851)) (node (lf 6778560549) (lf 9445669804630327558180) (lf 6778560549) (lf 6778560549)) (lf 3408207)) (node (node (lf 96218610196615) (lf 783712102841171996) (lf 96218610196615) (lf 96218610196615)) (node (lf 1153027620231151792) (lf 17046683720) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 1135037413527748780) (lf 3539327)))) (node (node (node (node (lf 1204359) (lf 1143993478645571600) (lf 1204359) (lf 1204359)) (node (lf 101716168319113) (lf 9371810766343270563868) (lf 101716168319113) (lf 101716168319113)) (node (lf 125357547602052) (lf 786518) (lf 125357547602052) (lf 125357547602052)) (lf 16577880275)) (node (node (lf 42333143965709) (lf 878307492667850806) (lf 42333143965709) (lf 42333143965709)) (node (lf 1450033) (lf 100066833203254) (lf 1450033) (lf 1450033)) (node (lf 5436416017) (lf 1130512369261789222) (lf 5436416017) (lf 5436416017)) (lf 9335178535360133824700)) (node (node (lf 936845489248256136) (lf 7084252365015470014480) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 135802102669463) (lf 7084369475098456277038) (lf 135802102669463) (lf 135802102669463)) (node (lf 138553297830044) (lf 7674737322161552801800) (lf 138553297830044) (lf 138553297830044)) (lf 3359023)) (node (node (lf 8191210140077751713934) (lf 9371810759746200797200) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559213) (lf 9298077847537477845046) (lf 12953559213) (lf 12953559213)) (node (lf 16040927463) (lf 9445840948013237714992) (lf 16040927463) (lf 16040927463)) (lf 3318163))) (node (node (node (lf 9463472261) (lf 86867861594142) (lf 9463472261) (lf 9463472261)) (node (lf 15772016811) (lf 11275583518) (lf 15772016811) (lf 15772016811)) (node (lf 44535120437257) (lf 1130504670667014152) (lf 44535120437257) (lf 44535120437257)) (lf 2023543)) (node (node (lf 112710479093893) (lf 12886237248) (lf 112710479093893) (lf 112710479093893)) (node (lf 864788446912544936) (lf 17047027838) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12544200348022960848916) (lf 1130512370469748792) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 70927023611969)) (node (node (lf 810733704834072708) (lf 86871082516496) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12416639157) (lf 112161863598126) (lf 12416639157) (lf 12416639157)) (node (lf 8657838161) (lf 8781478919489890746382) (lf 8657838161) (lf 8657838161)) (lf 3522871)) (node (node (lf 1351843) (lf 1143993478645809168) (lf 1351843) (lf 1351843)) (node (lf 4228309023) (lf 12885491776) (lf 4228309023) (lf 4228309023)) (node (lf 197919140249672) (lf 8560226107782356140102) (lf 197919140249672) (lf 197919140249672)) (lf 3342697))) (node (node (node (lf 4765048839) (lf 810742495423397932) (lf 4765048839) (lf 4765048839)) (node (lf 97318390243469) (lf 9297978755151535980574) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939107644646129676) (lf 1130512367516958732) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 17249001705)) (node (node (lf 96216999387275) (lf 1135019264605519939) (lf 96216999387275) (lf 96216999387275)) (node (lf 31339638579221) (lf 7084369473998944649260) (lf 31339638579221) (lf 31339638579221)) (node (lf 778323) (lf 1130534361507938372) (lf 778323) (lf 778323)) (lf 3383707)) (node (node (lf 1237129) (lf 9297933711458680799248) (lf 1237129) (lf 1237129)) (node (lf 1515689) (lf 864790090273521716) (lf 1515689) (lf 1515689)) (node (lf 1990891) (lf 7674593222366639472676) (lf 1990891) (lf 1990891)) (lf 3293509)) (node (node (lf 6641602578041397330052) (lf 6715389547731715719196) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1581121) (lf 12885688384) (lf 1581121) (lf 1581121)) (lf 13429788191944845393964) (lf 3391869))) (node (node (node (lf 9731907719) (lf 95663149309998) (lf 9731907719) (lf 9731907719)) (node (lf 61026049777679) (lf 10603905054) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449747527) (lf 1130512368053829652) (lf 7449747527) (lf 7449747527)) (lf 1007731)) (node (node (lf 5435957263) (lf 138546787385411) (lf 5435957263) (lf 5435957263)) (node (lf 9002857885867424759956) (lf 918828887755554860) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2056395) (lf 1098992666072973339) (lf 2056395) (lf 2056395)) (lf 3408159)) (node (node (lf 85837127663780156267462668) (lf 98965710602256) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056371) (lf 1144013269855109172) (lf 2056371) (lf 2056371)) (node (lf 16443613413) (lf 9445525690541763067942) (lf 16443613413) (lf 16443613413)) (lf 3391829)) (node (node (lf 127004935774343) (lf 7084360458003596869660) (lf 127004935774343) (lf 127004935774343)) (node (lf 581699) (lf 1144026463994544204) (lf 581699) (lf 581699)) (lf 7449960495) (lf 878288798419763216)))) (node (node (node (node (lf 1597587) (lf 89620667432988) (lf 1597587) (lf 1597587)) (node (lf 6789194545579406164104) (lf 112160655638556) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 98531217821732469624815622) (lf 16912449632) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 64329148440629)) (node (node (lf 86321394720907) (lf 107214598225974) (lf 86321394720907) (lf 86321394720907)) (node (lf 35737416605713) (lf 105564391243840) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750363153) (lf 1130534359494672422) (lf 53331750363153) (lf 53331750363153)) (lf 115457138711704186634747966)) (node (node (lf 10134659219) (lf 702640713149677584) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 9297978763947629002798) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8523620447) (lf 8781587002582412951560) (lf 8523620447) (lf 8523620447)) (lf 3522863)) (node (node (lf 4362330129) (lf 918813494458548240) (lf 4362330129) (lf 4362330129)) (node (lf 12685058205) (lf 1135007169977679926) (lf 12685058205) (lf 12685058205)) (node (lf 16040911047) (lf 8781587028970692018232) (lf 16040911047) (lf 16040911047)) (lf 3490145))) (node (node (node (lf 11074117765) (lf 13087522846) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 94568603549726) (lf 26941055082509) (lf 26941055082509)) (node (lf 630859) (lf 1130531058946473992) (lf 630859) (lf 630859)) (lf 69826975031351)) (node (node (lf 7527046286980976582794) (lf 1144019866924613667) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1466419) (lf 7527055302971760164908) (lf 1466419) (lf 1466419)) (node (lf 12544308438262509764628) (lf 1071957873766367259) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 17249067201)) (node (node (lf 10256777031044682629126) (lf 819747500822282256) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12416639145) (lf 11677630510) (lf 12416639145) (lf 12416639145)) (node (lf 942181) (lf 7674584206371291693076) (lf 942181) (lf 942181)) (lf 3359035)) (node (node (lf 1351717) (lf 6346391615862070296604) (lf 1351717) (lf 1351717)) (node (lf 8523341855) (lf 918839883542921280) (lf 8523341855) (lf 8523341855)) (node (lf 1925227) (lf 9445777909713082318918) (lf 1925227) (lf 1925227)) (lf 3424627))) (node (node (node (lf 13355786375) (lf 918828887084392492) (lf 13355786375) (lf 13355786375)) (node (lf 130303739076749) (lf 864777996316704798) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 1130538755796418572) (lf 114912724033677) (lf 114912724033677)) (lf 2023609)) (node (node (lf 96217938911371) (lf 688195) (lf 96217938911371) (lf 96217938911371)) (node (lf 64325255864357) (lf 100067101294636) (lf 64325255864357) (lf 64325255864357)) (node (lf 679963) (lf 1153059506470518852) (lf 679963) (lf 679963)) (lf 3293449)) (node (node (lf 1515657) (lf 7084333429808762830864) (lf 1515657) (lf 1515657)) (node (lf 417835) (lf 98961818452020) (lf 417835) (lf 417835)) (node (lf 8929278100447367282850) (lf 7674674287159932289060) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293511)) (node (node (lf 8412526040113556504708) (lf 774704903586414620) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8657575985) (lf 139650862661696) (lf 8657575985) (lf 8657575985)) (lf 139104127590605) (lf 3506557))) (node (node (node (lf 11342585993) (lf 11677491246) (lf 11342585993) (lf 11342585993)) (node (lf 91277957943850287122137102) (lf 1134993975838244894) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7449698319) (lf 1130494776001740822) (lf 7449698319) (lf 7449698319)) (lf 2056427)) (node (node (lf 3288473609) (lf 16912449603) (lf 3288473609) (lf 3288473609)) (node (lf 31339772796967) (lf 94563772039212) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510321741) (lf 1130537662458789992) (lf 6510321741) (lf 6510321741)) (lf 3522847)) (node (node (lf 990878240020267148) (lf 7527091316375616405520) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548349) (lf 864791188845625398) (lf 1548349) (lf 1548349)) (node (lf 16443547813) (lf 7674674293757002055728) (lf 16443547813) (lf 16443547813)) (lf 3359063)) (node (node (lf 8486322021408760414342) (lf 9297969746852769595420) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630403) (lf 1135019264605683788) (lf 1630403) (lf 1630403)) (lf 140203773452463) (lf 819734301515366416))))) (node (node (node (node (node (lf 548883) (lf 79170474893328) (lf 548883) (lf 548883)) (node (lf 101716705222823) (lf 9297978754052024352796) (lf 101716705222823) (lf 101716705222823)) (node (lf 55531042086981) (lf 704596) (lf 55531042086981) (lf 55531042086981)) (lf 139654017630382)) (node (node (lf 13624254603) (lf 918833285130903604) (lf 13624254603) (lf 13624254603)) (node (lf 131403519221903) (lf 11678318638) (lf 131403519221903) (lf 131403519221903)) (node (lf 12322920488879407022094) (lf 1130534358420930582) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 114852675792889672121417788)) (node (node (lf 114910844559503) (lf 1144052852273938499) (lf 114910844559503) (lf 114910844559503)) (node (lf 65424633159703) (lf 11543511084) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241820701) (lf 6124994647185017716744) (lf 6241820701) (lf 6241820701)) (lf 3260711)) (node (node (lf 2080563215) (lf 9371765723749927010320) (lf 2080563215) (lf 2080563215)) (node (lf 4094074925) (lf 9298023804341949300790) (lf 4094074925) (lf 4094074925)) (node (lf 7986815079) (lf 9445561724836340236336) (lf 7986815079) (lf 7986815079)) (lf 3539287))) (node (node (node (lf 2483101701) (lf 810734798842003486) (lf 2483101701) (lf 2483101701)) (node (lf 8560118009301034107016) (lf 10469687324) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 126457193447558) (lf 137998775836694) (lf 126457193447558) (lf 126457193447558)) (lf 16980549875)) (node (node (lf 86321394720901) (lf 1135007169977540662) (lf 86321394720901) (lf 86321394720901)) (node (lf 106114751783081) (lf 1376328) (lf 106114751783081) (lf 106114751783081)) (node (lf 14027423888) (lf 1130512369932877872) (lf 14027423888) (lf 14027423888)) (lf 9445881521099734106302)) (node (node (lf 46732801187861) (lf 6346391609265000529936) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 864786792409727022) (lf 1515577) (lf 1515577)) (node (lf 1040479) (lf 8781478918390379118604) (lf 1040479) (lf 1040479)) (lf 3424565)) (node (node (lf 6510092317) (lf 79171280338960) (lf 6510092317) (lf 6510092317)) (node (lf 9298023808193998979228) (lf 12214599734) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9076870068535266164902) (lf 7674737355146901635140) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260771))) (node (node (node (lf 1105927) (lf 13087604820) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307651596) (lf 9297942726354516951070) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388921925) (lf 1130538755527983112) (lf 44535388921925) (lf 44535388921925)) (lf 17114783975)) (node (node (lf 2080514063) (lf 1597512) (lf 2080514063) (lf 2080514063)) (node (lf 12148170899) (lf 9371729710346070769708) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856248672278) (lf 891820483057057819) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3219847)) (node (node (lf 12282224791) (lf 6641602564839673528336) (lf 12282224791) (lf 12282224791)) (node (lf 12953526453) (lf 1144009971320225838) (lf 12953526453) (lf 12953526453)) (node (lf 1990885) (lf 7674584207470803320854) (lf 1990885) (lf 1990885)) (lf 3350935)) (node (node (lf 125905692598437) (lf 9297870667660967264284) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819292335) (lf 105559559405632) (lf 12819292335) (lf 12819292335)) (node (lf 16040943819) (lf 8781713142954398154832) (lf 16040943819) (lf 16040943819)) (lf 3277175))) (node (node (node (lf 13355901063) (lf 13087637548) (lf 13355901063) (lf 13355901063)) (node (lf 8707709974640019669132) (lf 918821191039942686) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8117504253868195217548) (lf 1130512367651176462) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2105577)) (node (node (lf 783713206245908618) (lf 1597526) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 101716973740197) (lf 864785692227010604) (lf 101716973740197) (lf 101716973740197)) (node (lf 1810635) (lf 1098987168514752539) (lf 1810635) (lf 1810635)) (lf 3326231)) (node (node (lf 221195) (lf 9297942718657935556624) (lf 221195) (lf 221195)) (node (lf 1548467) (lf 112162266251316) (lf 1548467) (lf 1548467)) (node (lf 7852630117) (lf 8781587017975575740452) (lf 7852630117) (lf 7852630117)) (lf 3457357)) (node (node (lf 10847144912192639614982) (lf 6715398554930970476572) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 869299194305118384) (lf 786504) (lf 869299194305118384) (lf 869299194305118384)) (lf 1067481769849749676) (lf 3441023)))) (node (node (node (node (lf 1204357) (lf 9664225296) (lf 1204357) (lf 1204357)) (node (lf 128104447402121) (lf 864776896805077020) (lf 128104447402121) (lf 128104447402121)) (node (lf 125358017388738) (lf 16912449620) (lf 125358017388738) (lf 125358017388738)) (lf 111830139851395719213236274)) (node (node (lf 1155085) (lf 12080021539) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651750) (lf 864791195288076342) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510223437) (lf 1130504672680280102) (lf 6510223437) (lf 6510223437)) (lf 9445872513900345131196)) (node (node (lf 114910844559497) (lf 6420169578360718196752) (lf 114910844559497) (lf 114910844559497)) (node (lf 135802102669491) (lf 139649520484396) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980353229) (lf 8707691939896383438856) (lf 16980353229) (lf 16980353229)) (lf 3391789)) (node (node (lf 999886538786652302) (lf 864770299735310352) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8389107757) (lf 918834385179476022) (lf 8389107757) (lf 8389107757)) (node (lf 7986798663) (lf 9445795912016963928112) (lf 7986798663) (lf 7986798663)) (lf 3473755))) (node (node (node (lf 2483200005) (lf 918821190502998046) (lf 2483200005) (lf 2483200005)) (node (lf 11611234443) (lf 139648446742556) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874311) (lf 1130485978969063432) (lf 57729796874311) (lf 57729796874311)) (lf 16980549813)) (node (node (lf 112710479126669) (lf 105558888177728) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390276241) (lf 1376342) (lf 97318390276241) (lf 97318390276241)) (node (lf 46734814781461) (lf 1130534360165761072) (lf 46734814781461) (lf 46734814781461)) (lf 2105473)) (node (node (lf 12147990677) (lf 711647910793822224) (lf 12147990677) (lf 12147990677)) (node (lf 171528109367348) (lf 11677532206) (lf 171528109367348) (lf 171528109367348)) (node (lf 17047478430) (lf 7674584203072756809742) (lf 17047478430) (lf 17047478430)) (lf 3424567)) (node (node (lf 319523) (lf 9664380944) (lf 319523) (lf 319523)) (node (lf 4362592287) (lf 139650191573046) (lf 4362592287) (lf 4362592287)) (node (lf 1621353597059760200) (lf 8781587035567761784900) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3211625))) (node (node (node (lf 4764803079) (lf 138551552704636) (lf 4764803079) (lf 4764803079)) (node (lf 95119232770189) (lf 7527091324072197799966) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344237589254090412032012) (lf 1130500272888872972) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 17249001717)) (node (node (lf 3154239495) (lf 112156629106755) (lf 3154239495) (lf 3154239495)) (node (lf 8929043885775664726162) (lf 810742497369554988) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 761931) (lf 1044942872669356059) (lf 761931) (lf 761931)) (lf 3482023)) (node (node (lf 10134659209) (lf 774698306382430224) (lf 10134659209) (lf 10134659209)) (node (lf 12953526441) (lf 7527091336166825705524) (lf 12953526441) (lf 12953526441)) (node (lf 1990887) (lf 9076590800270807924758) (lf 1990887) (lf 1990887)) (lf 3522881)) (node (node (lf 99517413499013) (lf 11275567132) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325167) (lf 12885606464) (lf 17114325167) (lf 17114325167)) (lf 59930564993069) (lf 3187075))) (node (node (node (lf 1188989884648439812) (lf 878307492130979886) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 61026184060967) (lf 9371864810638310735902) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854109071898083468) (lf 1130494775867523092) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2056315)) (node (node (lf 9346855575561) (lf 1335392) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322458773) (lf 9371810775139363586092) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827019) (lf 1153059506604736582) (lf 1827019) (lf 1827019)) (lf 3490077)) (node (node (lf 1269899) (lf 7527082309176361648144) (lf 1269899) (lf 1269899)) (node (lf 1564843) (lf 12080300084) (lf 1564843) (lf 1564843)) (node (lf 15906709733) (lf 9445804912619148918820) (lf 15906709733) (lf 15906709733)) (lf 3457359)) (node (node (lf 127005338443943) (lf 95667980976156) (lf 127005338443943) (lf 127005338443943)) (node (lf 1153027620231119024) (lf 112155958083660) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1957999) (lf 734172510832263184)))) (node (node (node (node (lf 1597575) (lf 734173611149213724) (lf 1597575) (lf 1597575)) (node (lf 128105521160357) (lf 10469572636) (lf 128105521160357) (lf 128105521160357)) (node (lf 1026932878448541828) (lf 16912449622) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16577880243)) (node (node (lf 42334217707533) (lf 107214598111286) (lf 42334217707533) (lf 42334217707533)) (node (lf 35737416622125) (lf 12215189558) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510223377) (lf 1130517866820010022) (lf 6510223377) (lf 6510223377)) (lf 2089087)) (node (node (lf 936845489248239752) (lf 702640711539064848) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 135801968418967) (lf 7527091332868290822190) (lf 135801968418967) (lf 135801968418967)) (node (lf 1826911) (lf 9445624753240890982408) (lf 1826911) (lf 1826911)) (lf 3408175)) (node (node (lf 2080612369) (lf 79171280240656) (lf 2080612369) (lf 2080612369)) (node (lf 12953559197) (lf 9371864823832450269238) (lf 12953559197) (lf 12953559197)) (node (lf 15638257863) (lf 8707746009480191049784) (lf 15638257863) (lf 15638257863)) (lf 3375457))) (node (node (node (lf 11074084997) (lf 10603487262) (lf 11074084997) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 6420241643651337650206) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 1130511267736879112) (lf 57729259970569) (lf 57729259970569)) (lf 69826975260759)) (node (node (lf 112711552966797) (lf 12885450816) (lf 112711552966797) (lf 112711552966797)) (node (lf 797232803100295312) (lf 1144052855092527228) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12544308438262509879316) (lf 1130517868027969592) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 70926889394241)) (node (node (lf 1237015) (lf 9297870661063897497616) (lf 1237015) (lf 1237015)) (node (lf 106115288719529) (lf 9298077843139431333934) (lf 106115288719529) (lf 106115288719529)) (node (lf 12987084341976450695248) (lf 7674737325460087685134) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3178809)) (node (node (lf 1368227) (lf 138548129792016) (lf 1368227) (lf 1368227)) (node (lf 8523341879) (lf 1144019866924679232) (lf 8523341879) (lf 8523341879)) (node (lf 15638257833) (lf 8707800060372300988486) (lf 15638257833) (lf 15638257833)) (lf 3195245))) (node (node (node (lf 9597689991) (lf 819749694678155308) (lf 9597689991) (lf 9597689991)) (node (lf 130304007577765) (lf 864777994706092062) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114897932) (lf 1130531059214909452) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 2105591)) (node (node (lf 87420906365063) (lf 1144026463994478659) (lf 87420906365063) (lf 87420906365063)) (node (lf 64325255864371) (lf 7527091331768779194412) (lf 64325255864371) (lf 64325255864371)) (node (lf 778315) (lf 1098986069003108379) (lf 778315) (lf 778315)) (lf 3178761)) (node (node (lf 1515671) (lf 9371720687753653223440) (lf 1515671) (lf 1515671)) (node (lf 499739) (lf 864790090944610356) (lf 499739) (lf 499739)) (node (lf 1925315) (lf 6789194542823244169252) (lf 1925315) (lf 1925315)) (lf 3342661)) (node (node (lf 8412526040113757855906) (lf 7084324429206577840156) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362543153) (lf 1135012667535917120) (lf 4362543153) (lf 4362543153)) (lf 13429788191944442740780) (lf 3416479))) (node (node (node (lf 11342520455) (lf 95668451147822) (lf 11342520455) (lf 11342520455)) (node (lf 91276186993368266130636814) (lf 1134993975838162974) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5436399631) (lf 1130531059751780372) (lf 5436399631) (lf 5436399631)) (lf 2072827)) (node (node (lf 1140957193) (lf 139648916504672) (lf 1140957193) (lf 1140957193)) (node (lf 9002839869819446395028) (lf 112161729380396) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224371956932425629850) (lf 1153035862406725659) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3440927)) (node (node (lf 103914386137229) (lf 9297969740255699828752) (lf 103914386137229) (lf 103914386137229)) (node (lf 2056363) (lf 138550545711156) (lf 2056363) (lf 2056363)) (node (lf 15906676933) (lf 7674737338654227218470) (lf 15906676933) (lf 15906676933)) (lf 3424597)) (node (node (lf 100617059360903) (lf 7527082315773431414812) (lf 100617059360903) (lf 100617059360903)) (node (lf 614467) (lf 13690912844) (lf 614467) (lf 614467)) (lf 8523735143) (lf 774698305241579536)))) (node (node (node (node (lf 7158066364012550996100) (lf 10940022812) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8560118009301034123428) (lf 9298077833243826683932) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15436669122) (lf 17046683744) (lf 15436669122) (lf 15436669122)) (lf 68727329169461)) (node (node (lf 95117487743115) (lf 100066497658934) (lf 95117487743115) (lf 95117487743115)) (node (lf 1369129474381430800) (lf 105564391342144) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1712332) (lf 1130537658029604902) (lf 1712332) (lf 1712332)) (lf 115457138711704186634616894)) (node (node (lf 12013707411) (lf 85771570872336) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 9371765740242601426990) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338079) (lf 9445669789237164769288) (lf 6510338079) (lf 6510338079)) (lf 3178801)) (node (node (lf 6509813777) (lf 918813495263854608) (lf 6509813777) (lf 6509813777)) (node (lf 16980091061) (lf 1144014369366638646) (lf 16980091061) (lf 16980091061)) (node (lf 16040911015) (lf 9445669815625443835960) (lf 16040911015) (lf 16040911015)) (lf 3514795))) (node (node (node (lf 13221601413) (lf 1134993975838007326) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416781) (lf 7084333437505344225310) (lf 59926672416781) (lf 59926672416781)) (node (lf 876619) (lf 1130533257969762312) (lf 876619) (lf 876619)) (lf 13798732086116386390070)) (node (node (lf 7527046286980775231620) (lf 1144019866924638272) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3691421747) (lf 783720898799976492) (lf 3691421747) (lf 3691421747)) (node (lf 65426781003799) (lf 1130534360702631992) (lf 65426781003799) (lf 65426781003799)) (lf 17249050817)) (node (node (lf 10256777044238822162438) (lf 864783497096069136) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12416639145) (lf 1135002771931168814) (lf 12416639145) (lf 12416639145)) (node (lf 827427) (lf 8707655917696434176020) (lf 827427) (lf 827427)) (lf 3391803)) (node (node (lf 10773348923200854310916) (lf 6420178592157042720796) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953575607) (lf 112163071557696) (lf 12953575607) (lf 12953575607)) (node (lf 7449976939) (lf 9076870049835984470086) (lf 7449976939) (lf 7449976939)) (lf 3178869))) (node (node (node (lf 10134610055) (lf 94563637682220) (lf 10134610055) (lf 10134610055)) (node (lf 6936768500368374268044) (lf 105563719991326) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323533) (lf 1130494775464869902) (lf 130306155323533) (lf 130306155323533)) (lf 17248985321)) (node (node (lf 96217938911367) (lf 138546787287107) (lf 96217938911367) (lf 96217938911367)) (node (lf 64325255864341) (lf 9297978762848117375020) (lf 64325255864341) (lf 64325255864341)) (node (lf 614427) (lf 1130517868967493702) (lf 614427) (lf 614427)) (lf 3326217)) (node (node (lf 101165137297544) (lf 7527055287578597376016) (lf 101165137297544) (lf 101165137297544)) (node (lf 417819) (lf 12080185396) (lf 417819) (lf 417819)) (node (lf 1876069) (lf 7674728330355460833316) (lf 1876069) (lf 1876069)) (lf 3342663)) (node (node (lf 1368103) (lf 774704904257503260) (lf 1368103) (lf 1368103)) (node (lf 96718788228421268288241712) (lf 9372081002112122585152) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 139104127590573) (lf 3539325))) (node (node (node (lf 756683911430455428) (lf 13087653934) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 91277957943849737030778894) (lf 1144001175227203614) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7449665551) (lf 1130504671606538262) (lf 7449665551) (lf 7449665551)) (lf 2072701)) (node (node (lf 79724190736521) (lf 16913031292) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772698647) (lf 11543412780) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389402717) (lf 1130538761970434152) (lf 8389402717) (lf 8389402717)) (lf 3211553)) (node (node (lf 990895282651873428) (lf 819734302656217104) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362575925) (lf 7527136373262611120182) (lf 4362575925) (lf 4362575925)) (node (lf 15369543845) (lf 8707691961886615994416) (lf 15369543845) (lf 15369543845)) (lf 3408215)) (node (node (lf 8486322024707295297670) (lf 9371756723147742019612) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663171) (lf 1144026463994642508) (lf 1663171) (lf 1663171)) (lf 139654017663206) (lf 864780748316999696))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 89619862126608) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318121824393) (lf 7527136358968959959068) (lf 97318121824393) (lf 97318121824393)) (node (lf 46734412128261) (lf 138546787303508) (lf 46734412128261) (lf 46734412128261)) (lf 1144045712696983726)) (node (node (lf 11476787339) (lf 98961684193332) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971407) (lf 864790095776448564) (lf 131403384971407) (lf 131403384971407)) (node (lf 12322920488879004368910) (lf 1130538756467507222) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 114852565098911132447113276)) (node (node (lf 97316510998665) (lf 5829873768000938803216) (lf 97316510998665) (lf 97316510998665)) (node (lf 93694038668630720082395158) (lf 1135001672419639340) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8389369933) (lf 7305586267904576503816) (lf 8389369933) (lf 8389369933)) (lf 3309863)) (node (node (lf 86441664369572064459407374) (lf 864770298124697616) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4094074909) (lf 9371810780636921724982) (lf 4094074909) (lf 4094074909)) (node (lf 7047274567) (lf 8707746005082144538672) (lf 7047274567) (lf 7047274567)) (lf 3359067))) (node (node (node (lf 4630585349) (lf 864780749256523806) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 1134992876326535196) (lf 1400875) (lf 1400875)) (node (lf 44535120453701) (lf 1130480481410842632) (lf 44535120453701) (lf 44535120453701)) (lf 16443662517)) (node (node (lf 95117487743109) (lf 107215269199936) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318524493969) (lf 112161461010508) (lf 97318524493969) (lf 97318524493969)) (node (lf 5839167571) (lf 1130517867491098672) (lf 5839167571) (lf 5839167571)) (lf 9445881521099733975230)) (node (node (lf 10537312403) (lf 6420178585559972954128) (lf 10537312403) (lf 10537312403)) (node (lf 35737953558581) (lf 105564793733166) (lf 35737953558581) (lf 35737953558581)) (node (lf 778271) (lf 8707800028486463782924) (lf 778271) (lf 778271)) (lf 3473717)) (node (node (lf 6510092305) (lf 9664364560) (lf 6510092305) (lf 6510092305)) (node (lf 1564735) (lf 1135007169977778230) (lf 1564735) (lf 1564735)) (node (lf 1908841) (lf 9445624786226239815748) (lf 1908841) (lf 1908841)) (lf 3309923))) (node (node (node (lf 1006706695) (lf 13087604822) (lf 1006706695) (lf 1006706695)) (node (lf 90673421238057828838834188) (lf 7084360459103108497438) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 42336231399437) (lf 1153059502443986952) (lf 42336231399437) (lf 42336231399437)) (lf 17114783927)) (node (node (lf 3154255887) (lf 139651063988296) (lf 3154255887) (lf 3154255887)) (node (lf 16308936883) (lf 7084360466799689891884) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038389123694614) (lf 891820486613844036) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3285391)) (node (node (lf 12282159239) (lf 6715389541134645952528) (lf 12282159239) (lf 12282159239)) (node (lf 12416622761) (lf 138550143057966) (lf 12416622761) (lf 12416622761)) (node (lf 1876163) (lf 6494001593950499291158) (lf 1876163) (lf 1876163)) (lf 3375425)) (node (node (lf 99517145063557) (lf 9371657643955939688476) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819292319) (lf 12885590080) (lf 12819292319) (lf 12819292319)) (node (lf 16040943787) (lf 9445795929609149972560) (lf 16040943787) (lf 16040943787)) (lf 3309943))) (node (node (node (lf 13356032135) (lf 1135001672419401772) (lf 13356032135) (lf 13356032135)) (node (lf 8707709976289488437388) (lf 918821191174160414) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707800064226900869260) (lf 1130517865209397262) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2105529)) (node (node (lf 783713206245908614) (lf 138546787303491) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 134702322573461) (lf 864785692898099244) (lf 134702322573461) (lf 134702322573461)) (node (lf 2056413) (lf 1130537660177088582) (lf 2056413) (lf 2056413)) (lf 3375389)) (node (node (lf 1286299) (lf 9371729694952907980816) (lf 1286299) (lf 1286299)) (node (lf 1548459) (lf 9371864822732938641460) (lf 1548459) (lf 1548459)) (node (lf 7852564549) (lf 9002947946860493013028) (lf 7852564549) (lf 7852564549)) (lf 3490125)) (node (node (lf 88859811120685952352403462) (lf 7084333436405832597532) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 9445602264933595545776) (lf 138546787385416) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1135037413930401964) (lf 3473791)))) (node (node (node (node (lf 1597573) (lf 13087408144) (lf 1597573) (lf 1597573)) (node (lf 97318121808009) (lf 105563585773596) (lf 97318121808009) (lf 97318121808009)) (node (lf 112163408068740) (lf 17046683732) (lf 112163408068740) (lf 112163408068740)) (lf 16577896691)) (node (node (lf 24740957888523) (lf 12080930868) (lf 24740957888523) (lf 24740957888523)) (node (lf 8781505959783715651726) (lf 918834390816620598) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436448785) (lf 882796790993436699) (lf 5436448785) (lf 5436448785)) (lf 9445872513900345000124)) (node (node (lf 792713258540826760) (lf 6641530507245635469328) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 135802505339063) (lf 9372080991117006307372) (lf 135802505339063) (lf 135802505339063)) (node (lf 14832738461) (lf 7674728314962298044424) (lf 14832738461) (lf 14832738461)) (lf 3457325)) (node (node (lf 999903581552459926) (lf 105562780467216) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8389107741) (lf 918834385984782390) (lf 8389107741) (lf 8389107741)) (node (lf 7986798631) (lf 9445804919216218685488) (lf 7986798631) (lf 7986798631)) (lf 3490139))) (node (node (node (lf 4630683653) (lf 86867056287774) (lf 4630683653) (lf 4630683653)) (node (lf 15772000427) (lf 9372080982320913285148) (lf 15772000427) (lf 15772000427)) (node (lf 57729259986953) (lf 1130494775062216712) (lf 57729259986953) (lf 57729259986953)) (lf 16443547829)) (node (node (lf 112711552868493) (lf 105564055797824) (lf 112711552868493) (lf 112711552868493)) (node (lf 106114751766673) (lf 1376352) (lf 106114751766673) (lf 106114751766673)) (node (lf 64327135043605) (lf 882806686598234139) (lf 64327135043605) (lf 64327135043605)) (lf 70927023841377)) (node (node (lf 12147925125) (lf 7526983229984559317008) (lf 12147925125) (lf 12147925125)) (node (lf 106115288719541) (lf 918829987132964910) (lf 106115288719541) (lf 106115288719541)) (node (lf 8657838175) (lf 8781442890692871716878) (lf 8657838175) (lf 8657838175)) (lf 3473719)) (node (node (lf 352291) (lf 9664462864) (lf 352291) (lf 352291)) (node (lf 8523358271) (lf 9372080996614564446262) (lf 8523358271) (lf 8523358271)) (node (lf 1621353597059760200) (lf 9445669822222513602628) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3260777))) (node (node (node (lf 2617434119) (lf 139651064332414) (lf 2617434119) (lf 2617434119)) (node (lf 130303739125901) (lf 819742000042917918) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827885064449117683724) (lf 1130504670935449612) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16577896681)) (node (node (lf 3154370575) (lf 13691543628) (lf 3154370575) (lf 3154370575)) (node (lf 1482805) (lf 98967589650476) (lf 1482805) (lf 1482805)) (node (lf 1007709) (lf 1130531062973005892) (lf 1007709) (lf 1007709)) (lf 3514795)) (node (node (lf 12416376981) (lf 774698307187736592) (lf 12416376981) (lf 12416376981)) (node (lf 12953526441) (lf 100067638165556) (lf 12953526441) (lf 12953526441)) (node (lf 1892547) (lf 9445525681745670045718) (lf 1892547) (lf 1892547)) (lf 3547567)) (node (node (lf 125906229502117) (lf 1144006674798854172) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325151) (lf 1135012667535835200) (lf 17114325151) (lf 17114325151)) (lf 68726792429613) (lf 3219847))) (node (node (node (lf 1188989885118226438) (lf 107214061240366) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 25841409253391) (lf 10603888670) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436432455) (lf 1130504671472320532) (lf 5436432455) (lf 5436432455)) (lf 1024123)) (node (node (lf 1140973577) (lf 786499) (lf 1140973577) (lf 1140973577)) (node (lf 6936804533563976614036) (lf 11543314476) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056415) (lf 1130531063778312272) (lf 2056415) (lf 2056415)) (lf 3522845)) (node (node (lf 1286173) (lf 810727103401459728) (lf 1286173) (lf 1286173)) (node (lf 2056383) (lf 1135006070466068532) (lf 2056383) (lf 2056383)) (node (lf 15638241477) (lf 6789194543922755797030) (lf 15638241477) (lf 15638241477)) (lf 3539279)) (node (node (lf 100616656707719) (lf 9371729701549977747484) (lf 100616656707719) (lf 100616656707719)) (node (lf 1153027620096901296) (lf 13690896460) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 8523735147) (lf 734173610343907344)))) (node (node (node (node (lf 1204363) (lf 878288799225069596) (lf 1204363) (lf 1204363)) (node (lf 128104447385737) (lf 918820091528314908) (lf 128104447385737) (lf 128104447385737)) (node (lf 1630279) (lf 17046683734) (lf 1630279) (lf 1630279)) (lf 9224480056519836713138)) (node (node (lf 24740957888517) (lf 918834384642531382) (lf 24740957888517) (lf 24740957888517)) (node (lf 26941189365777) (lf 1135007172930797622) (lf 26941189365777) (lf 26941189365777)) (node (lf 53331750395977) (lf 1130531060959739942) (lf 53331750395977) (lf 53331750395977)) (lf 70927023792239)) (node (node (lf 1543675923) (lf 7526974222785304559632) (lf 1543675923) (lf 1543675923)) (node (lf 135801968320663) (lf 819750796135940142) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510338135) (lf 8560226073697495678984) (lf 6510338135) (lf 6510338135)) (lf 3440943)) (node (node (lf 4362330141) (lf 9664266256) (lf 4362330141) (lf 4362330141)) (node (lf 16980123837) (lf 100061330178102) (lf 16980123837) (lf 16980123837)) (node (lf 15638257831) (lf 8781541992974418231352) (lf 15638257831) (lf 15638257831)) (lf 3408225))) (node (node (node (lf 13221568645) (lf 10940039198) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 7084324430306089467934) (lf 1417261) (lf 1417261)) (node (lf 57729796874249) (lf 1130512367248523272) (lf 57729796874249) (lf 57729796874249)) (lf 65428660084791)) (node (node (lf 6346382602072256233604) (lf 13087801408) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 864788446912544912) (lf 6715398563727063498796) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12544308434414017740820) (lf 1130531062167699512) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 17249067261)) (node (node (lf 47832447049751) (lf 9371657637358869921808) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526455) (lf 95663283666990) (lf 12953526455) (lf 12953526455)) (node (lf 843877) (lf 8707800029585975410702) (lf 843877) (lf 843877)) (lf 3211577)) (node (node (lf 1400995) (lf 139647641436176) (lf 1400995) (lf 1400995)) (node (lf 4228243487) (lf 918839882737614912) (lf 4228243487) (lf 4228243487)) (node (lf 15638241449) (lf 8781587036667273412678) (lf 15638241449) (lf 15638241449)) (lf 3285391))) (node (node (node (lf 10134560903) (lf 864785690951942188) (lf 10134560903) (lf 10134560903)) (node (lf 103915728511117) (lf 7527136360068471586846) (lf 103915728511117) (lf 103915728511117)) (node (lf 130305886871693) (lf 1130533258238197772) (lf 130305886871693) (lf 130305886871693)) (lf 17249001657)) (node (node (lf 96216999387271) (lf 6443139139) (lf 96216999387271) (lf 96216999387271)) (node (lf 64324987412501) (lf 819749695819005996) (lf 64324987412501) (lf 64324987412501)) (node (lf 778267) (lf 1130537660042870852) (lf 778267) (lf 778267)) (lf 3211529)) (node (node (lf 1220745) (lf 6641611572038928285712) (lf 1220745) (lf 1220745)) (node (lf 516147) (lf 105565196386356) (lf 516147) (lf 516147)) (node (lf 1925283) (lf 7674638258362913259556) (lf 1925283) (lf 1925283)) (lf 3162439)) (node (node (lf 8412490009117514285188) (lf 7527046286976412385308) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 70922862534705) (lf 1144019866924875840) (lf 70922862534705) (lf 70922862534705)) (lf 139104127639757) (lf 3441021))) (node (node (node (lf 9731907717) (lf 95663954616366) (lf 9731907717) (lf 9731907717)) (node (lf 91277957943850287122169894) (lf 1144001175227121694) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7449747471) (lf 1130538756333289492) (lf 7449747471) (lf 7449747471)) (lf 2089211)) (node (node (lf 26939175837705) (lf 139646433230915) (lf 26939175837705) (lf 26939175837705)) (node (lf 9002857885867424645268) (lf 9298077842039919706156) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810525) (lf 1130533264412213352) (lf 1810525) (lf 1810525)) (lf 3473695)) (node (node (lf 121506572181645) (lf 9371756716550672252944) (lf 121506572181645) (lf 121506572181645)) (node (lf 2056347) (lf 139650057355316) (lf 2056347) (lf 2056347)) (node (lf 15906676901) (lf 8707800042780114944038) (lf 15906676901) (lf 15906676901)) (lf 3473749)) (node (node (lf 127005875364007) (lf 810733700605444124) (lf 127005875364007) (lf 127005875364007)) (node (lf 680003) (lf 1144026463994560588) (lf 680003) (lf 680003)) (lf 8523735087) (lf 810727102260609040)))) (node (node (node (node (lf 1089541) (lf 10469531676) (lf 1089541) (lf 1089541)) (node (lf 8560081976655523119240) (lf 9371864809538799108124) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13356253318) (lf 1144052852273938528) (lf 13356253318) (lf 13356253318)) (lf 64328208916533)) (node (node (lf 112709673787531) (lf 100062001127478) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318524526761) (lf 12886278208) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027423888) (lf 1130538757541249062) (lf 14027423888) (lf 14027423888)) (lf 115457138711704186097745982)) (node (node (lf 12013723795) (lf 9297861653864642740240) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 7527136368864564609070) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778327) (lf 9445777875628221857800) (lf 778327) (lf 778327)) (lf 3309873)) (node (node (lf 6510092319) (lf 112159850332176) (lf 6510092319) (lf 6510092319)) (node (lf 12684992669) (lf 12214517814) (lf 12684992669) (lf 12684992669)) (node (lf 16577781959) (lf 9445795916415010439224) (lf 16577781959) (lf 16577781959)) (lf 3539297))) (node (node (node (lf 11074183301) (lf 1144001175226966046) (lf 11074183301) (lf 11074183301)) (node (lf 59926403915789) (lf 7527055295275178770462) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 1130534357481406472) (lf 13758980235) (lf 13758980235)) (lf 13798700558169410289718)) (node (node (lf 7527046286980976582788) (lf 1144021520621748288) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3691405331) (lf 783720898934194220) (lf 3691405331) (lf 3691405331)) (node (lf 65426780905495) (lf 1130537659237564472) (lf 65426780905495) (lf 65426780905495)) (lf 141304291885248)) (node (node (lf 10671546515) (lf 92368640999440) (lf 10671546515) (lf 10671546515)) (node (lf 1515703) (lf 1144009971320127534) (lf 1515703) (lf 1515703)) (node (lf 106994141370981130044981282) (lf 9445525680646158417940) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473723)) (node (node (lf 10773348927598900822020) (lf 7084261378811794538524) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953575599) (lf 9298077853035035983936) (lf 12953575599) (lf 12953575599)) (node (lf 16040960235) (lf 8707908152260916215888) (lf 16040960235) (lf 16040960235)) (lf 3195253))) (node (node (node (lf 11208351879) (lf 94564442988588) (lf 11208351879) (lf 11208351879)) (node (lf 8707709976289488486564) (lf 9298023791147809767454) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960629957) (lf 1130504671069667342) (lf 130306960629957) (lf 130306960629957)) (lf 2105589)) (node (node (lf 6420178585566483398790) (lf 139646433132611) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 64324987297813) (lf 9371765739143089799212) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608356753915930) (lf 1130531063107223622) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3522835)) (node (node (lf 237595) (lf 783705505637187600) (lf 237595) (lf 237595)) (node (lf 352283) (lf 918833285667848244) (lf 352283) (lf 352283)) (node (lf 7315726437) (lf 7674737337554715590692) (lf 7315726437) (lf 7315726437)) (lf 3375437)) (node (node (lf 30239724199943) (lf 94568469331996) (lf 30239724199943) (lf 30239724199943)) (node (lf 141300197744817) (lf 112155958018120) (lf 141300197744817) (lf 141300197744817)) (lf 139104127393965) (lf 3359103))) (node (node (node (lf 1138699) (lf 1135002771931029550) (lf 1138699) (lf 1138699)) (node (lf 97318524477583) (lf 138549069316126) (lf 97318524477583) (lf 97318524477583)) (node (lf 12322920488879407054918) (lf 1130511268676403222) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 70926889558125)) (node (node (lf 97316511015053) (lf 17046986878) (lf 97316511015053) (lf 97316511015053)) (node (lf 65424767508519) (lf 1144008871808499756) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510321693) (lf 1153059508886437992) (lf 6510321693) (lf 6510321693)) (lf 3195173)) (node (node (lf 990895282651873420) (lf 819734303461523472) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362575917) (lf 864791189650931766) (lf 4362575917) (lf 4362575917)) (node (lf 9003074085041038983332) (lf 8781478938181588418608) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3424599)) (node (node (lf 97318121824421) (lf 7084369465202851627036) (lf 97318121824421) (lf 97318121824421)) (node (lf 1728707) (lf 138552156323916) (lf 1728707) (lf 1728707)) (lf 1144045712696983726) (lf 864770297789153296))))))
set_option maxRecDepth 524288 in
private def p25187 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11f469647bf8082104a310c1ad0b220792105c04d1daa01ac36e87450eba1b5c3e787bf07e63b5c6a985970cb235a475f8d450416356c33286611ad6359c304867f0c420b740a88d3a9db30f5c14e4ed7809a3b5403586591dad3b5600f80271da93b5e6b48591035a0fcc36b86dd0db61f3c3a287930f461d74383841b03ca078c31b82690a7e16ec2de8d650b26180276acd5d07f23ab62b784129ceb06b417e8e7500dd3a5613581e29aeb0a04722425784ae35d474a8d0902b6356c7628d6700b2354c02b8d451d2e055c69d4e9581de10bc69680611abd35d60228ead1a12016c02c80551aa635d46968ed51d293ab60778d2d00be018402e8d531aea3ab476ac7cd0f5616b2756c1ad1a8a1c047568ec105fa35a432d8d5a9d9f0f3c75dc52b031d3a560d68e949d4f3a9c3844e9785fa0b7472c8eb28c0b002400a860484af01146ae8e971a12009c21a80ef1a5a017c0308d751abe3aec767424b84ae092c1bc4ea9835a0bf409c8ea903c93b4e3c987069d2f01146ae805b1abe01646ba8d5300aa3a5c6964ed189da118a74bc1ad1d2e3b3e21485ae9d9b0024008855f1ac6158c12c8d5d08c202e2765c55f0b5d322e2cc864b0aa6181a141c5af031339743d5417581d6008c69d811b004e35741fc8025003e322c64480fb01de355c6968081003a06e40db817506f2062414180de82eb095c0ba830e9d9309b40f14e859d0a34b2733c3fb1ccd3b1e0338e2e8eb33afc3ac813c9d8b15e47344ec387f21812760c3051d653a9e3a287b30b55009601280211a4104ee1f9841b02761d6675387589d7f163425f841a9d7b3a840268ebb8f6201b475cc7930db53ade2cf832180b6108a18fc31f06d60c8275ac03301fa3a3a759c1ad1d593ac60d682ff03ca39c42d84eaf9ce601b2756c589009e0792755c3fb08393aa63828ea78f6e1b8a17bc06108410bd617b836505e938960338e249c8f139c27083c90d4d17ae3238e468bcf17ac2a185e69d4b19bc283809508aa17441228ea38fb21c3e3dc870e9d43161c2d74e9f845209e274ec57d03b50c3e04080b6861b0c3c18683789d3702546934e99878a0c6274bc7ab0f9a3a5638080c703c5378613c86711bc1390e721832c9d27123c5fc4d758b0e16246ba4e918102038a06fc08101bd3a3e04080b89cc30af41b08e610fa106460b484e103213a360da8e8b8b4207f2744c0e3045a02041324e878fd61d0e1b0874f0e851cb63e5872c8323038c0c8417f82ce05fa742c08101c13a0e0db822d00393a0617f81e49cff0efc1f24e7d87e6014c20d4e7b85860de273cc1b50b3a156a73bc1ad060a01a473ac1e51ce7180c36a46ff80d61bfc3e786d69ce3180c3d5471d8f9a1c72737c437085a30da736c4b11cd71f5c3bac7cb0ee939a61fc8e67806e104a732c91d032e24ca309c55b0cf2184c27a4e63945226bc0ca8a789cc31f8439d4e5f87560f72204c3f1081139763e68756837b06ac0de46818cde1a0272dc66f07121a0272cc3290e021f3439a4e57887613ec22640bf8a560f3c35440bb8176002c05f4de5878e3792266c3c30cee190435d86a688ab0e342e88684831f05a40c7444f889e133422a4e5589f214d2729c3c30d511a465e98c1d0d62306a307c50d0d210fbe33a868f0d22183c2b9855a87db0fbc1b183ec9ca3010420746c5800e1b143614e4f80ca38ca726c7df0f29392e1508e0a9c9315c410185b8841706d4188820b03f5391e1e486a49c8b06d42cb820903f11b1e2c185b08d831cd439c86c10d8e1f0c3d7863f0a7616ba39bce3f0e6d1aae33b86aa9c871ebc22fc7b70e7110562ba845f082939062be804308211d4e3c987529c7f1f3c37f4e3d8b2a1092045c16d011538ee1fd841e9bbf120436686f68edb377c3b64e398b7e17f271bc67703fa16742d086aa9c6b06d40fe4e338b3e10961fd84249c630d341c982ab07c938be1fd8e2d8b46109270ec1671c3938ae0da85a303f938a61ca83ea9c370e4c1f4476982ce386a394c7e10ed11b4636887289c4f19d434847518f9e1d42712c5a303f5388e3ca877b8fc21dea710c6e90f2d1b36366876c8e1b1f543864e1f8ef61f843e847838f3a1e0a365c6cb0efd38660b38e189c3b143c70dc39502fd37362878dcc9c33144470c46a58cee1a9270cc3a302fd385e2df85e29c2b0a947044e138e4a1f2c3eb4e1184560a32707c54d0aa617f2367c6cf0fb538363ef87d09c170e4c1f24e09869a0f926e7c3431b9d381e1b882909c0b02cc0bf4e03836e06e41bc4e018456098a6ffc6750742177c3494de78cde379a6f4c3a91bd11ba63ea86e89bfb37c41ee4dfb81ba0642391c7d50e4537e61fe83ff09e937de25384b49beb129c2624df384560e641bc4df18fa61d226f7c39b1bdb04b40be4deb84f20d6c1854de9857a0c2a6f3c50b0d0537960b48145031d18162bc84128c071f3438040e78c06152c30240e581ca00440734de38fd60f743a6c6d10e991c6e368871a8f431b043d0853e9bc3376c34f4ddf8f721f9a6eec2791bb71f9c38cc7b90e311c4e3f087129bb3046c00e4dd782d206426eac1c704411f4e3ea87d28de31f843784dd38fd21be63ce86f88fbf1f843ef46d38fbe1f9c36986cd0fa21db434284cd090537461a08dcf87220f926e6c167016a0e7c0bf46cf8d9e1bb20bec16702f9) (q (ReplayFast.packedGroup 6 0x1ecc6b081f900be34b423e8d651d963b7c6b1401f83f6169c1108d09003e062603181890e8a1b740bac04d02e906260fd85870f79039603181b5062e3a2a00fc1fb0b4e0884684804d07e6351439a800100da007c0018027004a35740728d691d7e062423040e59a1206d4026829d1aae168407287c303fa358613f828185023b5a3e1c0eb053a355c0fd86e19d9a095a072c0eb05f207a423087ab0f9a1b8409c8183018a0394696446187f207ec2c38ea11d9615742308d628e6b34246a281fb009a0fcc36e87450eba1ecc75f8d691d421584311c6511acd0c867588d5282eb00040ba806c853b34240fd862306420fec14e865b0cc60c446b48d670b0a15842d587ab0f9a1c0439a84230b46166c6a98d650f8306b4764429d9ab60c843118d090f8634ec6ad83fb053a008c6ad83fb03f635140248d61086a35743e084230b3e168c6b4831f06022a526b0c3fb03f601b436e86db0e8a1e4c3d987070d8e1cd46b2859b08452d6e022804b124738b46a947c386420fec3118d09052605446a2804901f61f0c491801f004e01846ae84230a82104a3e2c065083d1f0e1fd80fb00d21b6c3c987070e6a108c2c0859f0b4635a473b8d528e6b07ec03380611aa61cd4696429d80ca108c2c085a30b3603ec1ea8d531aca012c136829c8f8307ec03386051aa63a5c6b3431180960c440da8d528eff137c3bf87cb0f150c4602580491aa635141888e248e6b162474a45838ac6160c2d643219a12357c19087351a891efe36e87450f7b1ecc2d8473583f634246af842f0b0e188c149873502a21b7469d8745004603ec3d98ebd127e3b2c2ae8563022a358c38f8d5c864301340fd842f07e60c8475f8d690ca2359c2b08ea10f6b1ec43c986db1db11e962b08ea08e6b07ec2178ed88c4707ec14985a706a60892210c02300d90c860fd842f0eae1f3436a8ed883f707ec3348d6083f707ec6b0859507f60c842108d531ab607ec6b08d090c4601946a282fd0f4a35a402580710e021f3439a832b0cca3b823d2c6591ac118f6025858f16b5188e0fd8e3d1ac110866b081fb0b2a0fec03384208bff0f5c19541fb9ac207ec76e45bb8b2616e2105c2190b7107ee0fd820b1a1201646a980571a8a0bf46af8591008a358432c86611ad2359c25f86090c7e1f143db87050c41082e0fd8009002a357c1058d6108563ab46ae456f85ba396229ec7cf0f6907ee6b086691ab6357c6b086590cca19846b48d670b1a18243df8d0903f6355c0ab8d3b05ba15bc6ae86230f7a1f343e185bb0b2e164c6a98d6505fe14f22ddc6611ace0b746af86591ad216341f98d6b1aa6014c17f81ad0cb235a43308d670c12159c31187c10f7a1edc3e687a50e0a1f0c29f81e70a7a18f42dd82691aca1a542ff4d6b9aea357a0fdcd610cca35ac32c8d691cd2354c2cb81fa9cd30f5c02982ff00e2245638087cd0e6a0caa0fdcd610cb235a43308d670c1206d410681fb02ae0be469d82dd122a188c6ae856f8ade39a2311c567095e188a48acd610cc2359c10586591ad218242c687bd0f9a1f0c20c863e8f7f359c6b58d691ab6082c6b0804d08563b546ae856f0f7e34ec16e89151aae39646a985971de9396617f8e5900e13bd66b082090b7124561eb832d0e721edc36c806901ee2454690429d835a0a723dfc56f0f7d24561fc803d08251cee3f0873b06c1082e6b0820b122a00542ca841c922b3584105866912293a560d68e949db303ec00049159abe3b6402b89151a893b666af8d091db2356c1f980451a8a19643308d691ace163425f83011d7e18243e34ef38ada01ba76cc06300ba354c69680ef1db13bc62a986008eb312fc18087589247351469681851912355c08983d5124624f4777c3c1031539ce0368e730c430bf43104eed82a63512105cd611c7a082a775c1b51c492d6e03886090c7e1f24384420b841634246b0866902a635146af89159ab6196433081571ad2359c17a8d3b097e0b745ad471d87f2104a2a1c5430c0114ee48a8987072a05e214ec1e3053a1c74380420b9ac214ec1054ee785fa079238fc3f90e3d1f1e3ad87c70c7d14f633286590cc235ac6b48d670d2e182431e453b8a763b72038c1ad00e114ee29d8e3d1abd14ee02686591ad214ec6a982ff0c421c043e686d50a793b4e13480e29c8b0fcc1828ebf0c423b4c3ad453b8a76391413f80ef1a591c7e01e846188c2104229eced500d914ee07d8d5684173584105853d0a6e19646b4853b1aa63b7402582ff03ca1c043e686d51daa01aa29dcedd0b2e14ec2128d5e8a7701342cb81b50cb235a47738d630a7614dc76a866500d635ac36e871f0db53ba6320855a9dcf15943308d668f931d143e447a38f9e1e8c29f47c78f261f1a772c1b503f53b8e04080ff01c5082e6b08e3d04153b861ec8d6a9d0306b402580718b1e3a02037c5bf0bc90006037800100e1082e6b08d5f04163b646a94edf8b7e180276cc04d1daa1964334806b1ad2356c36d82ff0f261c1c310420b8416358476c8edd8cd2356a6bacd751c893b662cb81b51abe013476a86650cb219840358d6b1ad2359c36e86db0b1a182438fc7450f261f2438f8edd0c7a0be40fd81fd041209a476c8d569dbb1a5434b8e391ac91efe1fc87be8417358471e820a9db708cc1bc420b9ac635841058d5e9aeb35d413f8ed79aca) (ReplayFast.packedGroup 6 0xde23c8c36702fd007e027801e8f1f0f3c3c6c52b1bad1e2e2b1813a8f13159c0ba47878796062a3b9c39502f91d9e1e0818a8ecb125c53545b3859204822d8c33f063d14de2d985370b611d8602d8e3a8eb714ac0c94759887e022a2d6c5630b591d5e04d801c8e9f157c2d547458cba0fb2369c66f0da51d062c48ea88e7f10bc75e40718b1201c239ec04b1cb11ce61c68ea48e6b06d471b426187f20982105c593041518f617f863c8adf012c2b7473387e63afa310c0530c41115633784548e57123472b46878a1e38120dfc66f0d0d06ae0d581be82e7057c0b94725864e37a20c3c161030d079e0d681e688370fcc20d41e3835a078a38fc3cb1bf51a6e338869a8d4319c4350469d8ce21a7234cc6710d311a0e33786828d0b19bc342469f8ce21a7a08cc74f02311c263a787328df71d3c37d46ef8e9e1bba353c79d0d4d1c063ce879a8ddb1e743b346dd8e8a1b72003c793000d1b963c9875a8dc71ee43b2460d8f961832370c7cb0e491a8e3ea86a28d1f1f5434746df8faa1d82354c7e10d511b6e3f0872a8c1b1eec306453f8f5214fa364c7a70a7d137e3c884de8d871e2c26f46c18f1a137a354c78709bd1a9e3c784de8d471e2426f43618e820d82349c73f06c11a3e39e836082331b7c08c40078d92001a346c5530bc50bde1fd82f68d1706cc74e460f8cea183a31fc3f91ca1188e1df8e4a8c2f19dc729460580ca38ea20ac3f90829165e2cb8e48824305ac09045a98cf2185a11ac1b7046914ee33b86a2895719dc35344618cee1aa20fcc1b503f111061fe844082f3059c0bc417b82ce05ea0c0c1670301076e0d981da83b306cc0ec41d5836607520ebc1b303ad103e1fc840e884719d4347441f8cea1a3220ec6750d150b360dc82cc87ff0ffc25541d38366074a0c6c1690319064e0b48192831705a40c544138cea1a4a208c38f1bcd10361fc841088170fe420640bf8cee02fa190c0671c550a061fc8e4084cf14346ff426188b610420fdc37106da0c6a09ec01d0a9e07e2001c13d0005079609f801c827716240d6813b03c903e6130836704cd000e07c800303f601646a280511c5e357a07cc00303f6016471780f883f735140fd8d52840b137c1b082810f1d07ee001804f01f207ec2c483211ad20c141028ea71d650c861fd8eb6862315d438f429d8dda0d84140c79d0e81095e2ce85fc840b000c0fd85610ac6359c7628d5c83131d1438440f981f2055c001413d82a6000a07cc00302b603e208bc5610b5103e66ad8d3b03f6357c2c3800301f210a46ae8ec51ace0bd416e81531a8a045c09e8d6903123a5c6a94189800607ec6ad80371abe161c0da80590b42062403e81f9040a040414042059ab6355c1ea8155150d062600181fb1d8a359c2b082071aae0f540c4413d8c120c0425f813d0c7e1f2437241899c8616aa07cc00301f23bb2038c071027739c42d740f99ab634ec6af8003022e095c6b4813b1aa6016407c81891abe1684102425787e61d62102c1b508c106266ad81fb1aae0f5410281891ad108162c38301097e1b0419541899ab6355c1ea8a9902ab19541f6413b83f6391474b86231ad103e669d81171ab607ec6af858707e6000c03d80f9040e354c0d6801f1d2e3aa43818d67030606143e78ec51a5a1b0c6ae802f000e01fc07040f9800601ec69d8d5b03f6357c2d38d57043a0f5407c813b026a322469680f1030a261c777892c8277000c03d811702aa04ec1448d65031235a418084bf171106261ea81fb0d8e1ebc3db8739065a0b74311413b836a07ec2c38e8b01be35a40c184bf027505560f48e9081f334ec6448d2102e203e429d40039a1207ec0018435085e35746af83f916b634240fd8003086a35741fc842f1abe055402084130a8210720aacd0903f6000c21a8d5d085e357c0aa83f90f8905566848d3b004635140fd8d09000610bc6af84351aba06246b482050c0a019c6b38d530ac20554760420583f63424001842f1abe10d46ae83f9083d06261fc859f0839055638087cd0daa095c03440e58f2e00963ea87728007000c14e8d571a120394012804b062208146a94025804a35140aa80e482eb0fc4205402581ca07ec1908d530b1200946b48ec10e121d143d985af0ac205d2012c1890006167c01243218312000c2d18024831303940fd86db0f261c1c0c48d531d82196c6b441899d8e000a072c00307f634245ad81fb1ab603946b48585000606242d1832081cb0a746ab8d090846012c02480471aa63514696827f01c9108e001859f03130624012c00307f60a746ab8d0903f6000403680eb004a1b84211418980060fec6848b5b00060fec36d87930e0e06240328e4f1ad201c449141fd835a07920c4c6db0f261c1c00183fb03f6351400f8d5300ce38b200fc1ad0b123b9a001cd5f003e35140aa800282eb198c6b3401f803e35a46af80031a1201341f98ebf0eae1f3436a806d0046056469d401f9abe196c001c1891ab6007c6a980031a8a34240268175000201b43e18024831307ec2c387be8273166476f40039a1201340fd85871ce639d417e86210006009407587050f6e1b8c3e1813903060314742401f9a12007c0c48d44803f007c0fe8d69097e2a8a0fec1b5003e3424026829d1aae16840fe87450dba000403680250f8611866b081f883fb16840da81fb0b0e))) (q (ReplayFast.packedGroup 6 0x36a47324f61903606544184f5f8ada17927aec5990c013bee12a8efa821304247adc03300f93d660ad82f29e4301042064e6582ce05a4732816702d23c827abc50b071e1a12790cf2113193d562a385550bc93d4e35b84229ea318942114f4f8c4a16a27a6c963131e3d2e14a89509e6700fc799489385fe0f5c44946d78dae01a27a4c3d502e227227a3c5bf1cf13d162a585e49e8716142d74f418aea11642064f3f8bc6198433284229d4310a47504b89809a157c2178b889e7b112c21a84089e7709b443e465d8cba104a6d4c1a71b513ce633d85c509e93cde70c80391ced3cd628d867102be13fc3514f3385da3c62798c4fb1d6d3c9e11480c71e4d3cbe28b851b17a13cb61e3814503153cae2408f298d9a1e02793c2971e4b0ee42fb8de09e470f1c0a4818a9e4336a4495c913033224aa6d4c1a3033a26fa40cc81903461ff268bcda91a2e10ac6d94433886610c468f4daf9b5e344421b8db09e3f010438e4f1d854e044a729c3a30845298e2838d491d990b8e1718e5314c53b262888ec89cef144473b4e539ca62eca0f5c353054e07aa78dc655063d3c5e1bf82951e2d3c662bd81da9e1b144478641eb83d6086a77ec39b1df9115627d8e2508a93c5e1148244895b0584293843b0d5212b42294f15894e1aa2789c1e903f60a32788c3cd08c13c3e3f2869c9e1b04b473b4eef815a386273bc3a302f939862fb82789bbb02b40bd4be38dc61bda577c5f71bba1a82171c2e314c62bbc5524b5d811a05e2577caef17c62d7239cc229052e1ce25aec34d17ca2d740ce81990722265c50a82b11ab639dc6e74be98c3a0b825f1cbe5033a2f8c3568d5b132d2f8e5f28f0d033a0d345f1899717d60ac41e183e497c72f94786819d02c219c41dd8e15070a265c7778b2d05621af411485c317d22f8c5c584fd1cc23a52786c199072a2852785c3bf05693c261a88f078d7a0fa270ac3bf1c293b761a88edc9e0b0e543568e409deb14a41dd863b1de93c0e1c88eec9d633ac43eb4f0187861ae41f44eff877e0aa41f24efd825a05e277dc57703ad1c6e13c871b09053b4e1df8ed29df30e2c6af861d0dde1f747664ef78c2a348277ac1370d42374c0c34ef18e761c2c1214eef932e356c5524eed868a0fa20eac57703a93b9e32384aa9dc3114426a85349dbb0e541f44ed78af615dc2094ed5815a3872769c2a91b9d3b362e88507037d3b261d18e269d7f141c22a4eb38e1a1c8c7594ebd8c3a37a275bc43b08a13ace122835b05c101be2b9806e9d631dd425a4ead83ea3a62754c0070d913a9e1d7869c9d4b1fa474ec7011d2f123429a4e958712187434142e385c6298a745c33507c93a1e1c982591c553a1624e81149cef0dac32f8e369ceb0e7c0558179024e04ac6a284e500e601ec00e8e831c9239ce080808a814f10ec354409d814e027400e4e6989da11a2222c6a90eea1114258471d8aea1c7272dc6a70fb5395e0f7831885c70b8c729c19f17c90b8e1718bb29ca302bc08a4de9871237a434146f58e5a1bd2725c35107c93926055817904c609740958e489c27149c7094e498aee0762722c3c30d76390e1c98e4186a20fa212cce190a2209647134e37825a0bca717c1c105e10b8e71b8e2f1c6e0e4c3568e4106a2265c5f48be5055e06641f28a1506da0ef4055826304ba2e2c5f181790b9206ec091812d16ba0af41c4861d05c6396a720c99717ca066450a86e181563862171c7d70dc20b8a71ec0ab02f138de0ce8be49c5f0d441f682af132d38b621d84829c570d441f64e258fb61c0429a4e13819e061a2e1c3bd0b85381675182429acb19c431d82bd1ac91dbe1cb8d62897b033c29386710bee120c3b5876f0d9a1a8c37d87e7030e12f43504dff8a4a10ec6f34dfb8bee1a7a6efc527026e10646ef81869bd3384c1704de78d3e1db42414dd98ba228aa6bac6ed0fd135ae31684229ad31a9c3f44d678eea12c26b2ce870d41358e15483bf07d5358631d869c9abf0e1428080991abb04940b94d5b869a0ac41f6471b8e361dba6abc7830fd1354e37687da9a931f6437184509a8b02ac0bf4d3b8c660c72685ca3b0132270a683c1e9051534161de833707d108ee11d8d0700a601446824d078476342c0278d0684770124025804d1a9106ae2b8803503ad05de0d582db047504ce01c813302ce05dc27a4d2d80ba376237fc02901ee1bfa690c11d05990a2602f82889a1303d40004c89857a0ec4349c2790e321a4a5c4c06b1d721ec47504789895e1e2239fc0270e7d2d6e2c485ae95471cec3858244950f153477849878076075a308c611059924b63be84c0924700f420745c7877a373a11ac5c704691f86013806c8fab15f4021871c8f9f09fc77147c18f623ae400042618afa00f4130458b88a21b8c36045698b161f020d5c2db0ad206aa39bc2c3063908ee39b8328837b09241bc4029805208ec0de47cd896a1f2e3ba86c28f9315ec0ec432d87aa0cb23e2c54108491f0e2b881d68f7f15f40ec47bd87260f941b682628f773a1c34d47b98afa075a3c5c2fd0f1511b6096839b0a1e05f2233c46709ca11b23dbc59100a6180c76981e285130a242ce8e348f5318942ad45c3866e0f92127c24f0b861ea23d9c70f0d251ebe16182ee846708cc2ad47a9810608d23d3c4450d511e761e083ea8f37143c3b947938792) (q (ReplayFast.packedGroup 6 0x3adc5fc4e8b877a3a2a7fac5211fe91b3e3678e94a05f01e4112421d836606d410e502d9f422f4a70dc3c11c35392e1e08e4aa05710ec2478482a0533074813c5f71685409617d82769c130f04704502385920c72810cc1d203f3584609501d867a0c6a2edc50d0bb5403610e900d04450a1605f82850f1d176e2ed862b08391ea6286860f0846175c2ed87a89f9b3f345a145958b2a156a80dc3650639406635b8fbe8f671e3413c42d385b20b4c3d982408dd70e143754fcf9f9e2c5c1da8b44a02f0f2432390158d7612aa809c1dd01820a2a74cc2c91d31404614282b6a01f0c9c5d2500b86f2021e14380868dd71b9c375873b0e1e402a806c0351e31402e1ad82d1048107e6796814503f23db2804c12517d11efe02187bea00f0234233500580aa038a6b5c39d1ad5400e01d803905dd08d61ce823507d13c1e1ce83451e0d3e062fc8f80a0030e747f084129fff004400480b8816f006400780b6840f00cc1034ffb87363fea7fecff9006a0bba7fdc12d130e3bf27c3cc430cfe30f2751c5d117f11d6611880a30eb135567c38bd28d033a8c3404d239afa355411f8d228deb1bd41834ff985de3f940eb4ff78aee178a7fac63b0d4107de161862f0c4e07da76dc67b1db53fce7f7806305150b1e33c82c69fe300e401d82f49fdf0a3c145859d1dc93d4e1ce862d1ea53fb61e78faa85d70024071423585d6085a043c087046937e628881671d9237e42df80be9fd718b435b82169fd3143430785d71bf13f9e0ee8318930f3f944c382ee9dcf0f247734fe585de15ec1794fe38772031c2fb8525091e10ec38d41bf871a091475181be82930f1c0a4470b8c5a085a37cc1231ced0d8637c836083c307843854fe185e215dc7cc4aef8a4a2bba7efce2f06d63c0a7eec2291fa13ee60ee831a9d5316dc110430387721c4c1814e61825e3ee20f0c7131cc1077e0f081df1d513f6e11482409fb3147c394877b1faf120c26c84c49fab1aec7814e618772031c7304fd38782375a7e8c38d1a8a3a8c7bd4fcf87620ee45d44fcd852e2c127e5c3c11b9d07e60fc831c9f93052c0ae42eb85d639da6f3c5251bcd3ab60a38eac9bf319d47b880bf0a5616646fc45fd8a9e15542fe4fc787820fa27e2c4ed0142022a689c4291a253f0e0c7805d1bad3f061cc8131016205e234dc7d10fbe3582174ce91031509be17d826e837b0e640de825305d21a6a0fcc5a100be07e2744c0551d211eee1ff84f484df0ec417f826f0f75376e76f8e8884f70ee42fb852504f6376c3504f3987fe3ce2746c3c307d1395e112821d00b23a320a4c1491cad3efe3238f7084f717dc063827a8e6b14ac1e787349bd714ac05f8f71031e375c2f68633026a03046f549dd87061a0a2eac39d0d5a35aa2e9c38106fe277229cc5d50a72174a7dec36b1f553eee2e48244839318bc0e482f49bf337e41f74fb9838e0bd25f3c41917cd3ede2f686331f0537ee2928dfa9bdb0f3c2958fac8e3f0e641e58efd1bda028405884e109ce1c7c0b5801c9cd313847344fb58cf608bc1bc41cf8732073c31782f086070c0c13b41e5828607926f9c1bb0c320bd23c6c3cf01821e32249c49308321202162c7d30d0905ae0b582c51be53e7606e8f9c9f67073409782f49eff3afc6a98f7e9f631ab475f4faf83760bba7d6cfab1df9037e06f80091d1d3eae6eb808105c93ea66be8d850cfe36027d3c06303f13e962958de49f47375c04382e49eff141c2e88f7e94830eac1d68a40887f10fc17247358e6a017c3c64fa185322d0a2a1c5410a853e7e11786009f3b036c00e4f9b825200727ccc2f105e600fc0eb4f9791e223b42ad4f958caa3e0a7c9c2c500391c4614b8229071a141c2e880951ef61c443768eb69f230a347c8828e8467380c11983788f8700ec3e14f8d87563e327c8c05f1dc93e3e0bf817d00723a3a7c6c3a9162d0b1e16383789f17018c39a4f89818e031452042e5831e375c02e80e2837b0e6417281bc816b2fe405a8a289f0f0a6c5824f859ee23d7405f4f838a560f3c3554f818bf6156a7bfc0951d6f123c75b4f7b8ba23dea7bec70f1e2d07de2ad864903ee0c6a324c6430c92156a7bdc09504893de637687109ee7048c15d82f29ed71c3c1224f63873605f26efc3b31bbd39d67ba8e749e9716247654741809e1d027a1c3c11ee53cc628b8df49e4f15847a14f2185323d2a784c3971e113c062468f309c6f14947934e2f873638da12cc3a104b119ce1cc8e2e8233058c08c460d8ce618326b0c3b51ac13b361ce8f6a8f9f017c3e74e958a063a523c4c3971e0100be01787889a8b0e347664733873e3512028c0510e651a1e0b386868e3f05a438f42e78aee3d8a08ec2e70239394e2bc8f208f73010c3dc42178a22394a0d5c21703551a2e021868a9eef05fc79b80b89d3307a474c4d618a4235827bac0ab1df91a6e273818086071f7c34f869b09ae0c0c39d4f73855e0faa683c3c51a0d3dc629583cf09553dbe21d850109bd3db60a283c706313dae316841e9ed30e5c1e08f089ecf0dc41b281c104bd3d96287817e8bbf177c3074ee98c8a3ba23adc3cf0eb5081e02c820700f93d8e01d825b03b53cae28f84a71e56130a08ec11d0c211f062cd85fc82770bf409d40e980ba03a224fc45d093d160e3e0858288b311641404efb80863bea732c16702d2) (ReplayFast.packedGroup 6 0x242449e81a3139124260d381a512113ade27e84ff09f2288a754c0391f353a8e0da821a9d3315d4205438187020dfc1c189e09b53016c01a807c8f2719dc1618792925725e40d189fe920f36a449581a5033e241a749c95d052a252a746c49708a9396e1cd81671c063e4c1bc4e43815a3d926edcebf1269355627e84fb09f22fc2644c37f0706254a54ec5170981298e2e8838d14c5078619f807b0b6a0782549c523026e061a544c3cf1cb51e7603d8f1c8e5b05a4143819280df085c0378ec88adb15cc2f2431386261e72184c72d0611046e15e9038816b02d408d41f5828e07d418f40b586a202d218ac56d0ae619aa08dc11b062907860f88222816b02d40f0881b872a3a322dbc33d03d207ec68343498d16076c2bb8462862b36745e94287837a0de208fca9315120c9c54e411b955e02d41e7852b031e1e3c0f0814902361e7405f8f7102ce19dc18a902d1aaa17e4143839f1b9a380c1bc81bd023e3f047b38eb70a8e17820e4c34903910c5605a867703c214ac05f811b11e21e3c7498289079e063c0b383151dfa0e6c38b80811c06079218ac35303c2046c05a81491d2614ac05f878f05120f3c0c78f7102ce03ac0de8315073e3a8c2db864f1c2e206c80781e102361e745e9481b816a07840a4811b1f52306a18ac78f079e14ac05f867706f20a1c7d1424b84521a4a0a4c3cf02ce19dc1d18e031bf1046e05a80eb02923e840a480b5079e14ac0f0867701d6379474c818f050a1cd41cf811b11e2092a175c0b1025605e2125c285079e14ac0c7878f017e3dc4175881b0379046e1cf8167023e046c1258178837b0c546444149816a3dc405f8599079e14ac0f0816701d60e547e3878f1f860a141898341029206f46ed43139ee20e547e383cf0a56063c189878f017e059c33b8c8906f2021c125814f02f1206e7b880bf0b3214ac1e78fc30f1e0e640e08dda83c3078438a41a19036068445742eb86a60f3c0b486771c063ed41bc8eb71dd2092403c8ea883c3078405a83c31c85002e00582ea9f9b3ed47ae4fa1850a0ae27c4c5dd0c56107a0f0c1e10e293ade7ce8f5c9d470d4c0a982229d330a1415b4e939f7e02d272dc1690cee380c7f441e183c202d41e18f089913047c30a41e183c21c5238bc347038e01e410d47159d262f4a30ac6150599078605a83c31e062dc40f08c1a899f0a147154279857a0e1c0af8229076209e434987150e2e133c374870d0e5a05cc12082d9061507860f080eb1cc602d407581491c5507860f08b048f0f0c7409a818683c30d341f682a505260e2433780b501d628a47318b4302be02fc295878f045217b46f280c119122e920a4c285056902d660e81491cb606840cd8e991d9217240f085df1c3202840468e77024e3cdc47688f114f202d460481e50a023adc3af87291bd22d0c82187869bd31494063902a83c3052474c8ec90b92085c72d819b1bd2355470c808d1cee049c79b83a302ce19d447688f114f22c140f08b431be20f2c821811d03160de411881e483c308a40f08f169d33396c749c1a1145135761c38d5c9cb737a45e94df19cee049c8218f2c9abb14146ae4de982920e5c33880eb1a0a2e941da8351072e34145d283ed07d20a4c1e083bf1cc629e45a18ec904b2386478681610b922c140468b7104520e1415e8aa29b3b066c53c41499b3a05226f1c0c11e5936761a98aae941b15cc31849c182f218740918de88e3f143c09590448dd7050474c4195832a06840cd89c0832b28340ca8a5a8d0f378c6b0414982921a440758bd311da23c40d0819b075e28a453c8687174a1bac6e68df10e3e3a4c250900f1b3937c6604839f18362f4c34880eb1f422d0c6dc8b71025a3bf46f780a109c237c417781c1155d37c61b582e49b730e0c1938e9519eb37c472f46eb974a306c5e983830d22355458290211efe1fac5fc874d08da403c1ee468782922f4c0cd8a79034228a460d86910ce203ac6f28c1309c214546f78b710d0e37345fc8e9309423024283843b19ea3a542538e5a8d0f3cb460d88f111da1a445828e371efe2d0c5fc86871b722aba343c36505921a1c7ce414982922aba169c03302b905260a482ab069a0fb20a4cc1b0ce22c140a48395069a38546828fc718122d0c7c48fcd174a3f3c53c8503045214a41698b711dfa3f7c236808d0c323a8c0df42d382c208a41c6861d057a3f4439d903917f21c8437987150a1e061c13a817d05fa40da0a4c38d0ce203ac7318a290782057c048850b069a3c0c1f483ed18262dc41b28293054a2d0c1dc82290292057c37582d302e5052611483b90a420e340a48ba50bee35920a4c34d078205140a482e901ce409c6924b639b9a2d8a720c3c11c81412e12c879c9feb0ed47fa4f0b9e160fa2824c08d1c31411e7b6827f1e590b861be82e0a08b02cc0bd50439e6e3e72807d00f16e141061c186848c27167c309503f8ef6130a81ec4a7080612c221fc4ed087d40ee11482971fc540e611483850d1d1e761ca879ca05717dc815503782460b820f9c5b500ea07cc11050358a5a13d27dcc0e70b491bde37986f70d1e1c6415d8fb904e93f9e60d8ea39d462c122efc3a10bbd3d461d08f509b7307a419d8f6c86b710646dc40e386b60aec7f382748027005c00980e289af09e438d871509ae1a3a819c2cb063540c632f82669d6f)))) (q (q (ReplayFast.packedGroup 6 0x65461981c51966164421584210b5a32da210c19518660714659842b191a0dd41b781b3042215c465084210b260a3465e826d165910866508c8d0cf60dd433c836f0ab610841468f3b1979108633b85fc838b181400fc1950c7a084400f8c33191a32dc2c481c5198210842d28cb10b5b16b402587078f623ae419445a5832a30cc1088cb7084219ec279837709de139c0d983f90afa41943098599196632f42d287b11d7211cc6848cb504c2313a2d2c1951866084465b84210b4a194465f45a58b12045a210c435085e32c4659859f20c907160ca801f186632340258c7d0c7a084465b8ec10e0e180c75c87ab038a108421a87d5196110867938cbf1e66108463741c58c7a084400f8cb7191a31f476086030f56162412a874f197103b6010855f1e79007e31e8211032a19ec33c81b3003e18cc2d2873f192e012c74087071d721e2c667802700da418c1fd873d059e1f043f081c501da156a3f0c1db0a823aaa3e0c0091c751e2e1088c971d021c1c75c863320ca03b434582cf0e7903b61088c97009619dc129829f18aa008403480ed18d23ee43bfc0611c751cfe31e801f0b4a0dcc1b783190e0a1dfc64c855f0e7e10d43ea8c908eff1c142c285a500963a0438386031d721eac3a7873d059e1dfc1948cd08eff1c14345825318ae008407a806888b33254648845919311cfe39f804b00e11cfe63d830117151c1633d86750275188633d86770f8116961088195187630bc6168ec10c061eac2c481950b56158c11dc7d5186904ee12a8ff6803f18f4108837306de0c640ca86790cee08ec00f90691889007e33c8677003e41a464f401f809604ec2cf8cfd190e007c3838eb906521f5466c4329886a1f8209dc04b07f619ec33c8677036641942ad855d06521694325813b190d169633c86770b490ca633c8677065216963258cfc865319e433b84350b4908ee31e821106e60dbc18c81950cf219dc19490650476192c463453d885e10d4664423b84761c1429e8c3b185e1e2c61a453d8e0a188429e47058cf219dc3258c868c431c14310801f19bd1c1633c86770e0e3ae403680270b4b192c66c453d992e324c64885398ac61cfa194c195047618f410885810652325c6178c93193e10bc2cc8c9b0a723ae43d881170ca2327229cc42f1a1201b46258027192211cc1308c94865316040ca823b0c7a0844194859919fa31146438ce9085e007c38386031d721eac684806d022e316c0118d0304a63ccc63b4329832a08ec31e821106e60dbc18c866d0b4a0ca417e8c2d184a320c6408c85085e226c3d687ab0ea239746a0851f08f214e43ea8c7e8a7310bc2b1802702ea10242538df50a021dfa194c58103fa180c3d5870508be1c0c29e8211112a15040ca8cdf19c60ca416786c7186e39bc21a8cdd1992010c3458f41081a1954328823719c2110c6768ce70cfe14e244ac211032a225244dcc2d1906321421786c6912b19dc5d6836906de19d45d58b8b0caa225435883e91705225667f842f188d18f60ca82230b6a18f2449ccdb0856311a31ec1b306e60dbc18c8195044615c432c867b0cf20da4832855b07f6198433283e7112a230c463863d196632944498cec8c7b226c2158c7f1962335c25f863c913730cc61682ff097e226a463cc4519d210ac66c48c3985e324c2158c90912b0dcc1b783190cee225446188c70c76330464f82fd190d10c62be8e66842731fc6488cb11946007c17e83d5122906560a98213041e13bc1b7807b031e0dbc1b483e509ce055c0be8907032a24c44c68197123510b6665842d08623322665ccdd0852332a835cca9192e0dd41b7828d19f209b46548cb706d20dbc1f283d5162541a62cf864a976b0be43254bb1976a18ec5d8506797ca12345f050658cf619e40d983f90afa156a680cecb022e3402831ccdf199e10ac61d45618ac6158466b50618d663a9a82fc9b50ba2267a750c5631d4141761ca81789fab0f3c7ea5015878640527d3c03b04a607fc0eb85411f4d1ee612987b88f87094c3e1505b8efe131a73ec3b1049535062c88e7c85bf0b7c6a04d999b320f646e350598d662dda82bcafd0ba22fba829d05320ab265c24b899ea0a7126c24c8be0a0a30e4480783e8a09f0e5c20f504d85560e4c2e15045879614ac3c7818f027e3e72810c62d20413f7e1e686a49d633a5430e8eb09bf30e8c6fc4f8986863f7a730c3a11f112a4e1d98a928dd70cec3754207820e081a1a3c3471cc13d0e1ca8fc69bf70ee46fd4eb387263d0a256c501095935961c28eb2897b0ed46b243bb877612f2724c39f1c91410e1da8b12a06f0ebc1d583a9163940b61c68682a057292c6b08a60858b0e0c16240118022002405e413d836a04f253bc51b0a3a145c53b43d187a20de22d1c5a30ab5409e3a483dca0430e74209500f86d60d8c1784ff1802e003405c425f8366097a7f4c511082539fe1c88e7e84bf06dc12f4fcf89f613e45db4fa99fe23a3a7d1c4fb09f2266a6edcddb124918fe140840b0c7e15e417a4f778a2238640408f769f4313f427c8bc89f3735845bf4f9392aa259c14a89929ecf0ef41df83209ecb13fc27d84f9142d232e27d84f9119504c61cd8131007a05e2231c50f08c53c760d981b504413a8e0d98ea2837f174411481be815302a400e49c989fa13fc27d8a1c927b13f427d89a09213) (q (ReplayFast.packedGroup 6 0x158c1f8836f06e60bdc3e2804500ca019c02d8c2d185e30f46218c290b12188461f85bd04e6011c622865b0632007a023c1ad0c120c1429f818903cd008602180211876016c3e280010086008461d805b006a36a41fd867b06ea13cc33c837709de0dbc273837309e206cc01786130ab6075c67e859b02a6055c0ad8c83063a048465b8301003a0274739906a808706cc2b8804680430fc400080210cc6196c67d8cfd0ace18243028c830092010c7758c97060a163c310877f18d2325c0d6837506de19dc67c829104e6079c58e87030bde1e8a021c65b06de0dcc76383228043181465b836f06e6320c7638c9706320bf400f8cfd0f8219d40008a970e7a0b3c54887c90c3a33ea00fc6790cee41a2000c0011d8e008400f80010406065461b8cdf086a1f54664402180d601740008203003e01a466f80210086160c671406b80d2007c00081ff194a03ec01040699d8e000202ec7d5004200040ff8203199e328c3da8536805f19ec33c83fb0b45008600f8001032a3b1c61b401f804200041018195003e30ec2c387d5186a158c1418001040207fc1b4836f07ca06cc33c867b005e065400081ff0402007c1018c3b00421f5402e8c2d02323114034855b186230cc1ea88a680d330d475087ab0ac6161c6188c3307e60da41b7867703da07c42ce8c3f07ca0f54034806b11762e1c59586370be61e82035c63b0bee2c4a034cbd10bee2c8a02ec02f004200040ca801f03fe30c41008c330cf619e41b4836f0cee06cc0288c450b421954325855b07ce311c0f483d700d622fc43685f7187d00be0008203032a007c61d87d5186a00842c381ff18620804619836906de19d42bb857b188634043d6802f185a0144622865507ce311c1eb8f8717b100be3a8802f02a230aa010c0010406065400f8c3b085208ea00fc4170002080c0ca8021003e009e3ea9062803f00840008203004e19ec33c83f90afa39e467c81ff1952080465b84731db233bc36c801f08be0b3c1964027800207fc101802104020134667802700ba1b5436c8e5d08be32a465b86790cee01a4641805119fa168432a8cff176a17fa034cca9196e0da41b7867707ca0f541958119176233f202ec00103fe080c65480fb00d1010e33d867704ad008621785370002008433d86790afa0fe473c842f009a07fc3d88eb9008632b4239805d194d010e21787b4804314e40388cd7085e161c02680210eba1b9436e87b100da3424765802318a2334463882ed05cd00860388cd70af600040ff8ca3085e161c026807f18fe008462880430f623ae4036802302a231c2021c67b0cea3b2c0218cd0804310bc33c8677004203dc6848b891d7233443d886c719a617f47a341198cf219dc2d083170c9501fe028865119b101c62178587000207fc0388ca30f6a045a038c42f009a1c1c3d2406b8cf619dc303404384b63fda00fc68b00860dd41b4801e80bb017413080f518990176035802104c2313200fc2611e82098a000c353032a0dbc1b9801f02760004038805d0446325c03f831b0faa01fc67e82ff09e6139c667811904aa094c67b846b18aa112c5c8411999fa19e433a815118ea15bc08c8cfb038e072c31841198ade1cf467d82cf1e3101fe03f80ed8faa333a03fc651032a1004076807f0e0a33da076ce4f20c501fe67d856700fe0da41b980ed0232054417941198b9233ec20084f309ce076c01f803b18ea315423582dd095e112c5af40ed804e012c1298c55089610243aa86dd00d901fe02581950cf219dc2a0857d199e393c66f90630b2201fc5da81fc80ff009c757405d8b6a06cc2b8804700e204ec33d867906de0dcc832855b00ba324c32c831b19d20bfc451405d80ba10ac462405d80ba196466c405d80ba3242038c001027606540d98c3b0ae216d433d86790ab601c432c8c4480e330bc02ec36f06e618cc17f831b1145011e33d867907f61652000c13b003e06542d382230faa00046178c35008e181461b4047832a3a842b1842900a601c462283f10b1206b461181350cda19dc3d687ab0f621d443018e5d03c607f420d826905f20bec28f8c8b187e11f423c84730be630a461c87a300ba3b8c08287b70952309c03f802b000e05d420485011ede1b0c08c802f0c1900063ea81950b4e088c09d801f000214e42178587192203b466c8047085e01342c386770f561ec43018eb903c607f413482f91916334c23e8c6300ba3b8c6848c5081db3a0473880ec80031f5400f80010c0a3322076c589008f3b2c3828cd08003007c09d8001008e10d42b183291d721ec45ad80ec8653007c09d8001008e0ca4076cc931c9e327a023c4350ac616142d787ad0f561d443018e81193a00bc0a88c6c800310d42b180270cf619e433a857b084216142d787ad0f561ec43a886031d72102474084430c62071c0e085e9193203b403680011896011c0758e8f18b910862bd84350ac619ec279867906ee13bc27381b30b4a0fec2ad86130b0216bc3d88eb9084116963288ce88843327c194c04b0651071633d84f306ee13bc2738cd919920fec309413b803e04ec3028cb2827707146589065027616d465b413b838a32c48328581032a30cc646801f0b4e088c217867b0cea10847a5813b19711086217804b0cee1eac3d886031d72078c13480e7197a11f462f805d1dc6342462741c5991a) (ReplayFast.packedGroup 6 0xa402980b702ae1e6a02ec6651ab5014e014805d01fa3b540a9805280bb0ff41fc84650476119a029c8f10ece07b2026c49111e100c61ca85c2805323c4017854f0a8e0b742dc834f07f201747aa8dab0356000c018856b07f636d416e800f003200a410682091a323624215804d0dfe349c05e839507ca0f04171402980ba3d541fc8dab0356000c2b582011b8a0fec6da82dd1aee014c10182191b1215a43818e3f0052349c75a847d1a6d080e0d583f900ba3d546d583fb1b6a086c68c82b108560a420d5c20100ba3d546e283fb1b6a0fe46d582dd0a8e003c10881db042a080c0d58d89072235dc68c826d085621bc77f829085bb15542a385e500ba0fec1fc8db51b5636fc21488c48523230442c800f003202e474d880080bb0a442e4805d118a011c0ad839711e21af47648fc703d90a462e4805d0d7a1984827428d866e188a141c84f0d5e213212dcd1104b63452024c0d9009109863678d5c84b710a468f423b8aaa151c11d85e480bb017447e4201840217f212bc4331b5d094e35e8d04816f15542a383fd07f202dc2328467047714342f14213901e1264468420b872a0f92100c06b11e107f606c878e80ff067c41d406780ce02fa035c07f00d607f4070883b033e22da070c3c301c107f603f806b03db20ec0cc8820832702b470c819280d715542a7878f00d6079e7ca80be83c7203c24d88c4808f0fec1fc804680ff01fc0e988e5079e14ac251818f02a6078a023c0471a2e10a42178d0e83c7203c46284950832011a0e9c6650cb23dc2070c6bb1db901fe4728019002a038425181e303a61a5441587f30d760d440d1807e83c7203c1fd80c5092a34d420c88c4808f0fec1fc8da5008e36ca0ecc6e30f31075e35a89dc83a7069c0cf87f2838b18b435e821683630f1c0a287368303390c3708180835f1e3c03580be832b0b3480541938aaa151c1fe83f90a1e02b423587330bc506262e4846a83031794764417d8746060207dc39101f505d62878ddc82e30e74179413b8cb2088208cc3910686356c78183ed06d60abc7fc410d8d5a02d2084c3cf05c9040e1c48dfd1d2903ee161832f05e503de28c848d08a903b61e08eec80ff205c40d884080e318cc036c51b20c101ae06c860080d3393429a40678ca63e0a032c43b091e0eea02ec8d10ba2219202cc3431cfd015e1ec83db1af10156270817c809722dc359890280930f2c6eb4047886a344a021c1af03621a3a017c48d11a1009e3778f6e804315047a2401788f21aa2000c001002e2a9200fc5f717d5005e000801f002e00842b8802705021964463802f0b7619944498047187e012461e80430cc2310a024c67b0cea1782021c6970085011e00b8027050200bc010801f0cca224c00085710b761964463867b0cea10ac6698697008e335c2f0804319a1011e3308020808719d433b867f184100be00b80270502007c01080010ae2196446385bb19c6199467686970cee2aca013c7d5004215c400b801f00020da41b78659118e00bc2dd802719c63294021866507d5010e33b80430cca33b2021c69707b62f6a013c001004215c42dd802f002e007c32c88c706ea0da41b7866507d6224c2cb866911860a3401386770856334c6518cb10d2e0f5c550402f800213cc27387050f8611aa013cc3f00ba30c2010c021002e007c0134021802e007c3ea853d186e10a461a4017802e015400f80430092011c01780210ae2082c025842718ce11f4678404b98c611f4669402f805e0a02010c42d0041012600f801700860dbc1ba805500b20a2c33b80e700923374632847719c501261b78375051619dc073804918ce11cc63540498cee039c23e847519e1011e00b8057003e320402c8c9300aa3194039800109de0dbc1b9804702b632ca023c193064a0bf418c893b018a28c2021c01700e6128a00bc035003e000403e80170a8e075c0ec8f7506de01f41fc8043021a373c081810906d20dcc0a9815702b6012432f8661008e012c2148cb3194a314c7a48c72809713bc1b78dd707f2318c6518cb118fe06141ea882a808f13bc1b78dd719fe31d465b8c8318aa31a465483d7030a05c44df404386d20dcc21680490cc2337c010cccf084e33ba00bc00106d20dcc0258001006a01f4010801706d20dcc0d9815702b6010c04e898703a5010e000803509e60dd403e80210086056c0ab867b06d2139c33a83730116119408080651ffa3f942f0826280870424081808a804300d41b984f10366010a00fc00106ea13cc1b984f103660fec00f8047006a36a402d8021020e0404045804380860072032c00106ea0da40e981d90aee098a021c15302ae0482010c021003e011c021806502a6056c763821280cb007c023800106d20dcc025c04b0f7d01761368a8480973b140244043808610c4667401f8042010c00f80ec805f000427984e71df61ee4234401f804210dc01787d5003e3b1c648401f8b12012c2d587ab0c0607f417c8605003e31fc1828cd8805f00841fd8417000219ec279837706d213bc1b784e706e606cc2ae855f005e184c22c87d50ac2071466886630cbe1c1418d8cb119b60f9c65182ff07ae2a32023c23b0043008421a81b3008e00bc3b08c2f0cf60fec27784e709e60ddc3098c4500020dbc1b98605185a0c8c1828a948093055c7ac4047804210d42bd85770a82))) (q (q (ReplayFast.packedGroup 6 0xc16182819f033a1ff2182c8af0336201a17ac2ad10910b662ab85490dc237342f0421d8d5e35820dac6b511f1054e32d865105e900b61a9821d0cb2056c1a9841b06523a8c0da802d029a0c7c18287f9034e2272016c3530836087475182d902b60ca40a9802c85b3199c332821c83af13f40eb417d8a361a7a0bbc6b311fd013e288817c805b36140da81b31a9e35cc6ac8d3f009e0bf416c802d1cb205dc6c9864f1b210ca6459842d1015056e0dc81b302b60d8c21b834505e221243a28340860b117c18283291a950c16182832b1add117e6c1832b1a99116627e86af2059112e2fb80cf1de910de00c88f91c56056c1e0883710c2223c0ad83c311fe056c1de88a102c2056c35683bf10f20af433783a720721f8c6fd429d853a357a1a0c34104390f86225886082b710dc0ad83e0886f10dc1f2444b91f21744467443787c20e5442485570aa215242ac8f9700f620740d1880a87c338ac1f083e5069e21221f0c3e11d462122219c3c1072e380a218c5570aa215242ac8f9684bf155c2a48dcd073e178412f442d85362182210c4211091109e02e8e5e88430d4c20dc07b1d45105e0b085270876162a0e1c1670cea0e8c701407980f2070c10d44138922265a1fed05f12a10fee246892e87cf0b0c19882f2877719bc28186a286d3113426c84b285172e0c5288081032e280a040c08117062e9414581a713010a2e1458ba50a320eec0408b8311423bf470c8b4f17562e6427e8e950fa21f6c3ef8701033e29441f38b191bf62eb429583cf0f1e063c06881e50e3e0da21f3c08117062e940cf8a5107ce0a2c1dd8efd169e2e6470c8bab1d2a1f6c38087d10ef61f7c27e851907d607f409a8bad173e1a7c17684730a690f9e1d783ab175a07f458c428b87762e940408b830d6a0a2a1ddcba501022e0c45083bb14a2069c4c080a5013602b40f28b91091a3b3c5d683bb14a202045c18ba5034e260404d88a1014a07941f58b19015a2e4427d83e687f317dc6c543e7974a146c1f383ef80d237ea1f5c3cb01b2062a1f3cba501022e0c45086ad0d661ad45d68df917550426295810887772e94040819f17050dce32285fb1fbd0dbe14a8e5e814f129c0534081810226041ca83511dfe2c641b986bd17560eec5d68b9906de0f9c77e8375169d0f9e0408981072a0d4477f8b1906e61af45d583bb175a3b545c8836f01562b6c1ebc1e31d7d0eee35d8372810302045d24377877e0a946e8437386a20dca1bac1e31d290dce54a839507d20f0c5d683bf16320fb41b782b10556260471b8ada86df2e9435680811302356c54a4081810206745284209841212aa032c16100c902060408ba4801f0344007436986e614d2040c36917322e7c04084f90a2e1e5c29a836f13023b541b9c48d17210dbe5cc8b9f09f2145c1b480810f2e125429a436987823c12040c7d3072a2e641e088a106a20fa435e8bab1d2a2d3c6f7846d1dfa13845c88dd7031e3afc0408adb1f820792197c67108de11cc35187e30d310a2e70c8baa80d708ac1458e0100d6097202ec05d0e8d0cb62888ec9042e0be42b6432b86020bf46b843299a9a0bfc6a343198846138427484ab1c06086201cc0810072003a18bcdd706230d8c0bf42fb955e2a7c35a8ab085f30e847a88e611c4e176410142098b32389c2df820885ef119c345800285db129c28b84c280a3014425f87c685cb00f4188840d0af2104a042c5c1010a1102007c00f1a590b7600790448523003c72d428d801e3aa20f2c00f03c90a0e00787a884db003c6f841f7801e07da11dc00f1f0108ce0078f9c844b003c1194219801e3ba210ac00f0c910276007809c8427003c73a420d801e3a0a104c00f07dd080e007855a803b003c00e4201894e07b62818eb083c701743e8419396ea2b3c2e88b6483232d042fb8c16803f007c59640a986e20d9c177409f801e027c054407f801e02943ab406b801e15dc7a3404b89222f82017d0310bbd00561e3814506621cda007c8f1001e01fc00a400f801e01ac02588e500d6240c01781e31ac237ec4518f2d01b221f2017c1e30322064c3f487010a32232c017853483c700540d3880e8323005447881a5104104f606c8f2c816f1dd43b140178a4219c425384f90a6a1e543ef877b0d3a1a642608359002d01763ef8dfa805308ac151828e802b22dc007c05d11e207b40078015005101760148393001e01361578e4a80331af47154015855e15542a380ab1daa1b842f083510f79003e407800f11e2068c410400f91e201ac007805d11e1003e0148201001e078c1c9801500320f047258f69032200a46e688f105560f041098201001e078c00a876905d20514026401b877a02da007c029072608042a7800f077e0a841158e15051a3e42007c0290a9e006c00a800f003238d4826813c83c70efc1508e1083571ae430b40fd8d5e3afa05ec6bd1d9902de1978736809b01344278847108621141418d6109f201a202ec19d1075014e78583ec809b146c28b88e8805301342518028809b212c6ad834d00f60ac42a3800f009a3b4c0ed8665044901364258d5b0cca212c1a6807b0562153c2a38015001e089411181db0b8e38d2023c3c30d4900a6462854f0a8e014c014804700ba16e2023c04d008d00a6029802911e215542a383fd07f202dc0f1850f072a118c79f804680a7) (ReplayFast.packedGroup 6 0x158c2b48005100a1fc423687f70ab21ab435a853906261ffa002c55d0ac6143c002882f1b9a1c7c42e81a711561dcc3b4812701460794767855b11be14f471b8872800b157428b85630ad213f428b850f07e20fdc1f983f508da1c7c0d380051106159c412400589fa145c1f883f707e61564216861d0a6612c43b8877b098600146798ce519aa116c02d8c5901ea3102002c3f107e63b0c66280051d8e323a002c3f1000a198c3308ccd0e8232ba2b4c83d11ba20442b4856b834e22e22b4c71f09f2143c1f883f707e60fd42b3c7730ed2048c05184b303ca12543b887670e52030424045638aba23ec0b0851708da0674402842d0fed1586455842d110515764798809021a11b4445855911ad156e1e581c30315156628184c6885b19bc1f883f707ea140c30e842c8aab15542ac85170ab619c42ae8f691071157e7b4882e8abb39dc091816111b612ee1f883f707ea13e425d455b9cee048c2ac851707e20fdc1f988db09f212cc3b8877b09863da441c819d026e204c3fd83370f11156640485578d7a02d22aac8ef116a069c406455183ca3b3a2a7c0d51e450d6628b83f707e62a7425e86cb06b23c3a2a4c6b50d6624122a3c4f3105d14fe1e0815a8a7b237435788de8a73204435788128a6f1ab427845278ba2114a0d5c52b0355141635f80b4866713b419442e587461444172804f0082394c206857508d1016e02d87c51ccd05c6199817089e70f040ad877281cb13e41f883f71c32417441e81230d5e12cc072853489e303b418944ef817e17b47b8863307ee0fcc1fa851f09821e04366878d090d00e67678e191cee00e43c744d987e20fdc1fa84d889d304d40608f2a89bf0fdc1f983f50a3e11fc79484c0897b0fdc1f984bc89b31404265c44d016e12ca257c3f707e612ba162c2c50fc512de33883f707ea12da263c3f107ee3a5425fc61d1cd912f61a7892c89771f2c25944b79bf614946b444af869e1df426144a99d7e17443ec86e308a511f62e4846888ef0fdc1f9863b098d10be33783f707ea141c35487d11d7e218a216cd670d8510ae1c88e7a884312dc26584ba818b031c0628a42849b093405c43e187c236c42158dba87c310d42178da682e30b0c0b8434f87ea0fdc351432d878a3c4a195ca4b12f206745c0432980fe1e440454305824e01fa14fc29f1a0d0be61d18f7685eb17243568ec883570f0c1cb850d03550b76083823101150b661cf817e851b0af475e428386d6381a136c6e11dde0084764425f8ae617040d7402d805a11da0d5c02d0355003e016800e807300b401c423f805a0be211dc02d065901fe016807e813f00b404f4233805a0b7210cc02d0519079601681e4842b00b41414213805a09b20fbc02d03ed080e016823a838700b411941b7805a08620dac02d04290276016809c836700b410941af805a080a00ec02d003906860bc817b06c6056e270818e805b056c42481a1035e00b20adc15b034105de1dc8de082b7056c459402d82b605dc12f81b5005906be0bb830482b705dc12f815a83430ca442488b3069e0ca40d088b302ee056c1c983e5078210b440387ef03321fb20d0c177084106061cd8e4282ef068423e8177116606844768329033e070c0db81811dde20dc1e5832b09520bd20bbc84902ee06842ab8551055a0a9c430860110f20b641f081af11fe17dc45981b306521afc0568d6d047e34aa16cc1a1054e155c2a886010a920ab42f18177035e21e447f85f70d7e372a0d7c2d903420ab40d742d98a92155c45985510ab220dc0cf8f96835f06842ab8551035e07f430082b31f06194c25441b785b206da254c07b095105de0bb81a1036a11f61588848836b155c2a885490ab206d47cb42579b5e095c6e184351a3906061d18180836f06dc0d980ab08f912a61a98f1c85eb06841ef82f50565124e1c68ebf0ba238120dac1b5116506e627e8e251d29068640581a11166069c47641a1834223e440588ed0346067440e883702ce0e540dc83c111fe238446c8e030d5e129c27387731bde048c0f6888e8373059c1ca81b888fb0e7c13244798d6626e223bc6bd072e0a0a02ac055031d11ce2a985e488df141409284b488d7141c21d84de88d30e8c7f44311831a062c270831088c70ab47284457824a08020fbc33303ed0d5e7ba8e4884bf0c1412f404b891a012a076c39101d909ce0408a02810b115c042426f876237aa0efc27304dd06b60d681de81c70d5c07143038ce20c0a0fbc3c503ed10de29084bc88670e3c80444318a3e124a20dc38d1ef508261dc8aee83571ae410481aa801f3aec007878e837306dc0dc867707860de21a0c3cd06f10ca647681a510390c1621081a082ef1ab40bb843111660e5c1948181106e066440e41778aae15442a485591f2e0f4c3568177034206bc0cf8836835f155c2a881ae830306842ab85490301068640584330342070c20d8305079e0d02182c0eb08660c1220dc4370342070c21980eb060a069c1e583c7079e3c344448875113a23d41be8299064e397c3a387df0835117e19382bd05c1068621981a084cf18b41334437886622ca0d0c1a101d6069c40c442d885a3d82219c3290862067441b442d8346067440a441b9bf621d21a0c6ad016a05de0bb88b286570e8c28885571ebe1974764432982d219d42194305860a209c3f781a71061)) (q (ReplayFast.packedGroup 6 0x53c08684950602067441643018ee613841f983f509e60f042748dd6821b145c82e808d0cde0fc41fb83f307ea1264226875f0ec61b7c3bd86a90eea1e5c1768161096214d409a86190c3a1ab42798f891049039628b808d07e20fdc1f983f5100a232424c844d0ebe1dec35484c302c204d42a3405b8342053c33783f107ee0fd4091812d00b60434072808d0626145c18088c9093211343af86df0d521e5c0b08535105e14dc29e43018626145c1ca814f0cde0fc41fb83f3096612ec3b8802506aa0d743bd8797153a0bb418084c70a6a1264442430187e2053c1fb84b30ef21b4435685331a0a136444b888506022fa2189c8d7119a123c26c405b825a016c46b888b1162156435686b111ee13bc199883280b704b41898123029e145c02d842d100a069c455442d8a2e0fc41fb83f309661dc4012877b0f2e2a743198359098e14d424c87f686b31ab435a86af10523dc445e4313919a22a44648567110903960968123034219bc08680e5119a232444285170ab212ec35686af02c22354189882c821b04b440488050fee1564070853881cb04b407288d7111604342ac40e58ed2138424c8359033a145c41780e508b50d661e08151031d06861f883f707e6204446988f30932145c27d81a10246237425984d90ee2023404a877b10ce130c1cf8135034e06740bf88b90a7e20f20d0c8f3034241742b541a191e613ec28b849907e20fdc1f983f5011a11343af877b098604d40d3819d117213cc41e414f89fa141c466401b8282051c03f400f800a006c0078e191cee3cdc04d81270232053c0d0882f007215842b181e511be1d9c44c8671115618ec3598358834339dc70c8123011a0fc41fb83f309661dc43bb877b0dc62a740d0872b1059068673b81271c32023479b83f10072158c0d0863b0e56225a0d0c3f10e5623520a7ce77024e048c79b83f107ee0fcc46b8833096600e42b1877111ee227c3bd85210c76130208cc4af11ae1404466400f823213dc26484d11aaa37bc00788f282330fc41fb83f30342048c0958127023220f447988dd0ac2158c259878f114a1dc4482877b0c762a7208cc1a1024e04ac09183f107ee0fd4337842d09661dc43bb87790ef61b8c368814f011a02ac08c882d0a4e208a08cc0ab013602342b081e50ece10bc08c84531199053e09681270256048c25488331116158c18885590c3a227c0a786ad08be3d0c45844a9825a049c095812307e60bb409a83110aba1ad4357882908b7038441f43118ac20c42216c8d7105e15842b1878f113214f446f863b06b106861fb83f3085a235c46e882f1192145c22d905d02f20684455839f026a1ad442e84c31c3e3afa22dc0a50136041c217442d885a23cc466883308b6029404d8453020e22c222dc3f107ee3bf40bc888b073e187442f84b11cd63512229c3f107ea0234052809b0156079442f83eb0ba221dc2298f791e2d10b61f8842d08b620f446988b90ad20234052809b03ca0fac767887f120a1524254456987e60fd40bd8179034213841b181351bae03042468f2a88b7145c1fb83f3085e3bf40bc839f08b61df42618135034220a441285678d6a156222dc3f107ee00943e984b10c3a221444188530d6a3afa217c66f0a2e0234052809b015610bc0f283eb1d9e116c45488d510b621c435a8359045217dc14a863b02ee378c44b445b87e2116c42b885110d21ad4254c72b1aea37ea22dc3f107ea174422986e30fb23afc07e86b5117910be1f883f51052208c41686b5095110b61f883f707e60fd43b9905d09c20234052809b0156041c41e8823105a1744229875f0dc61dec3ec8a9d01fa18cc80a883e820f0794279401b800a0fc41fb83f302c2148c00d842f08b6236c21688d30ace4174046810709861df436f872a820f417409a8137114a00c419b810702b9159e09184bb0ce20384482442d885e12bc1f883f71c3239dc1728123060a12cc3b8852302c20fdc1f983f50ef61aa421684c288b70014217845b095f13e427d88c888b70014217801b095e1dc422d83f107ee39dc09184b3033e22aa257c42f0036148c0b083f707e60fd43bd86a90986159c257819f1151159e70c845a895f12bc73b845a895f02340918305085a0b9424684d911b910b61f883f3085910be00d852302c20fc41fb83f307ea23cc46b88cd1c3239dc1728501060a048c25987710ef61aa4261842d998e06140308c608037148c0b083f107ee0fd4337842d1bde04b477e8f7509ee023405286a9097a12bc3af87d10c6604d409b801b0232067c42f8527119904661f883f510ae149c454401b8036046444b8fb110a910b633e866f0a4605841f883f707ea003c6aa805b0d5212bc1ca87710fa204dc2b384b3085a048c440888502f2341405586ad085d159e1ca88870712226468280310d5a0abc2aad0570d09003e46b842d1115001628780051daa02b46f7817f1c3205d438f836506c6049c18b800f106623cc199c51f11ae222c0b0842c801f048c2aa800f10521ad42ae431782fe0d8c2b0818b062e050c19981e48ac303542b045639e5a153c2b0c0d1003915761fb882f03da2092007c51702460fc41fb83f3107a237445c800f09f212cc48285490ee219c41ac877b0c6618ec26188a5026a0cfc18e45558a2e016c22dc19f1171016e0b0819f0ac100162aa855d0a2e) (ReplayFast.packedGroup 6 0x18542b5434d8a3238b216fc2db05bd088e1a682228b5b1384768437186e2048410645999dbe166430045ab95661abc55845a7871227e22d2c5930cd50976131857704b9022e00e852701150b6611682d88b470e241c38a108b3f2efc3578bc08b3b263c35a89b48b1b163435986b5184116365ed86af17b1120628c843b091a1202028c58d00a1166e27f84f9144116661178262868319dc11583408a8f151c49c4597891a2682220c5c501121102230c4ab08c23bdc7e6459589322ef22c8c48d1335163e326865705e50f861d783b92085096e1f0825a8b170c9c13945278142149a2c4c4f909f62fba2c3cbbf176e3a545a8458586da3f0c106458389f213ec532425586863c1c31680bd00320954807457b833224722b8c19d14b915be54086af14fd15b624689a286270edc06783128ad708341bc45698d7a3a1a2b3c519091a06e22afc19f126515764db86af136915661dc831285b3028404584e505b111e62ac86b508f115664c986af1321151e193893a821b043478044df834a24720f9c5450a8e26b426f80b4805b0d4473b81270a221da401681f3016515161fb86bd09a111ce1bc811d823a3484234854508e502160429034842b144410a45499e320b9c234454789a214fe7b483f68a7b07a419d90328a73175c0da45379cc206da297c1b71fbd149e058801c89d313a45e644f18d6e02fc7b885db09e10b3635b8e61017e13c47b84215847e0f341d181670cea3fac35b8215042e3b24312862b0042080c11285eb023a0b347f8804e842b0e8c35b82170bb608543128526847f1adc730823f1ea2149e10186451fbd13c6320820289df17742ec81ae89d31acc60b44df833a29ca26ec3cb04560e7c17580550ab6070c0f28fc51bad015609f812700a90fde1fb8c14898f151434642ab87260aac704444d880611321fbcc13135a068c51284dd135a06742068a7309a20f4c1fb84b7135a12f426344dd89a226b40d180e1144913662ad84eb024e16ca268cc1309a22f32175c39f05d513460d389ac898f2c047bf8bf4897b0d4431143f7979a304c25e83f7135912f64d6819d097a131a264cf431c520d3415a44c794e60d441ca83c11c963f1c15a84c70a1e387438f846d0ee6028c7d5812703ca13b4059876700ea128e02f86650693128c1a48220898f03844d68b41182e2fd481d8b00897b37344d680e1097a2fd2261ce0d1d2912f62068c17084a2d02083c0a1020d01661508058800f001c25444bb894234a225bc50f1c3a1c7c3b980a3024e07942ad425189ba1a4a124c24904a20de2049c4b7012a024c4ed44b795e6024450c44b18c023e0a257c12b016241720d6cdfb182d001600281ac895300143644487800a1e8a23fc0050f41001e002800688ef0014362445b8d62109220dc2970452106a229c5f50d32163423f442f83861d62216c6b5179910966f4876d1bf5004e7da872d00260b32206c6af182d0fde0d18a2487eb0f0c35d8eec87e71abc60a43f18586411a1b3c2c303f10d7635d84f086b31aec71543559aa63c021a7c0c11e490c4e2fb848d1bfd0a3e1de83350415076673b81271c323cdc2ad80a303c903962cc8edf1d9901862cf8060800b001447781a3101a001447781a503b213fc0af831306aa039445e828f096e21aa147c3f707ea23bc0028f350efa146c0d283eb027a04d44568477112103961aa834f06260d541a880e5051d01361c9804c851f076400288ef09fe057c48084b710f503961e0866f000a23bc27f815f07ee0fd4154804907d63bfc06c813d0a2a050c1b386c1051e3fbc36685ed0f3a12240724355800a23bc0cc8838862700144778199107223bc28c8005034a076427f815f07ee0fcc1fa878f01820c4c05f8f710bda191424386cd0d82018467543138d7622d20ecc8ef062624040ec800511de0664189890110721abc1a74313800a23bc0cc88390d5a23bc00281a50a663dc405f86330bda0c4c1aa84df11590d562f686331ed20d52189cecf026a1ab47b8863311de14bc189435589be239a1a7cf6911f50c4e18988e286670aa47154061884a393c030875a85970b2c7a7431780423b7a189c0050a1619bc0af83f707e60fd482d43018c6640520ecc6b3116902ce05180b30039068603f8e18826315e420681310c61053e0ba80ad0a1e1c7c093831682330e7c71e410d83b214d2002c00511c503961f983f50a3211fa02dcebf052a33d2007c6330d6e3dc2002c81f11de0014007805b021a39dc072851700b60fc41fb83f30246046446484b30ee200943bd8797098604d424a85350d5a069c0ce88a9105a412c17c8766821b001400780e500b6126473b81231c32023426c81a7033a157c45540e580b6200c2468e770246201482484d880b706840a7805b01ca23bc28b810d0ffe200c35a848d07e20fd429a84550f2e0c4c3fa410d8a2e053c1f883f5034e22a424c810d02c20c0429a84550f2e215c189c6df073e2d74226430190521ab43578359117a18cc05f85ed09bd043628b866f069e12f43cb86330a6a06741ac40e580b606840a783f107ea417404680e510122334086848f0899043646b83f107ee1d7c3b187df0eea12c430c861d01c2222c47b8f8901f61ab46b0889e81cb016c82e808d0342053c33783f107ea145c072810d1006123422686df01c21e5c29c8534821b))))) (q (q (q (ReplayFast.packedGroup 6 0xd0413cca7904f22aba1a0c1e1174a306c283834083c32abc7d281e114f1113615681670e660e7c7ba80ab09c2098c0bc836d08c1015e02b8c1c853f0fac09e83cb01b204fc0a18649013a08ea06bc2a303d21bac14f833b01ad015e02b8aae882b14dc514405780ae07f453c81cb04bb09742554057855a09e453c844d06a60cb42558353055a1ccc17584151812015c2018be4889b09e42268a7884f30d4c13c444d9836141c0f08ba5068312ac1cf8f75015630242de8b7083c30ab41e481e10c8e12ac226845084bb0e7c7ba825d068202ac2a98d2102f112b61ec8d7e84f30ab43c78ecf1f4a1cd406a80d1027e09e2228c2ad0e660e7c05584e104c63e7c355444d8e66138476f86aa8473307455781eb0bce3f9c2fc82a706a608e4196c3db065908e60f58fe71836141c11c90408437086c6c642398fb21b8c0f585e71fce2c142fc81fd14f21a245d283ad02c2306c283866f095a065c514823916e23bf4604808d089a2f9211cc43b0fb21b8c3e8837f057a1cec11c86c708a112b63ec86e30fa20d4c15381fd14f235f40cb832714522dc477e812d181202342568d3c8d1317e40e58aae8bf307ac60d8b0516860eac14a82290bf229e43c78ecf1f4a1cd460980c101a2079428f807708761a2435680bf0bda1c6c363c48b20cd1a26114829500b6124c19281bb155e074c11045f9968607ac60d81831fce2c141bf8295045214f435685f9051610ec0678be50d8e304a2fcc33f079205841d58c1b0cde16de32385eb1dce17b428a80cf0d261bdc15d87868a7b058411482950756141c337837f00b6410424981970fa21f64514873b0e1e0b4478b85f916e10cb61ec8d7c84370f546cf41f585863fea0e5c33f0c8e07d403d82a70b6e07a4375821b0a7a0cb406981cb003917e60468efc83d707ac3708a29183a039429b402987d60f2c06c813f028600a206bc0d701a609e603c801c847f0f3435b823e81cb1adc1d0816901c907ae60e827903fa0f3453c86b7035e07ac255c197145109e65828b43052a1adc2558a29013216a45d2819714f21e3c7678f71017e030409a86330c8a17b476f82791d9a2dc22d4d0190a6f065c53c44ab8d6e2c145a182950a2200e470c8e771bde12ac764821714f202340918b71174a172430c80cf064e304c6b286f3152508ee03d82a7021d07ae0b385111cee37bc1d1826d042e08ec093853680e701cc0f545378c223b6a23bc4770dad04be094812f003912ae1368ec905973b7c2f5423f847e138478884ab0bf214da0d7cee70c8e17ac19f84eb09c217ec2fc82cb035e18ac18a841c89df138c2ec84ef0d1214dc2d444219ac2374c54940b7816e108236ac43b0d721f42367c5d10d9e3afa368c69b1d7d1b3e7be87d88d73147c78a461385260452226c5010876122c22645298a5208a42fb8612804f057c6af84a7004d08d635c823488d71bec23546c980fe05fa363c48b1bbd099614082648683059c1cf83408baf175c5de46c589fa4102361c6b317791b0635e80ec8d4b1fa43808699a0a614d234bcdfb163d1a46118801c8d1b030438d460189f62f1c166c4a7037b180425a40e5859a0f3c05f8f711d9e03947ae81bd1f6908d61e18235008d1a2e1ca8d62885b10b45e7468587223412206ca2d0d5e28aa1f9c3f3081a306233dc41916f511163e884450fad18063008776841b0e5412940bd841a02f233cc1db1e9911f630c847d1e0119b62f681e6861b115453f4047872a0f0c0b386770d723b2473b8e190ede1e241368edf049e011c1bc830d1ded072e0e5820286330e6433b86b70c5a3b3473085d9063119a611885e082e318b40b846678f2a1e5c3ef87d31ac2251c75f89828cc71e543ef8dfb168d1976158828e8cb73a946b0465789f6194e24683ee8c9f1234325c63b002d192606c8ff307d501ae35e8d6a80530a8c014809d0742383c03546038c062bb435a8b0e8c071acc3578aea8af3180c22f45758aea15e48274643961a1acc57446158c2a1ad4517463d931e1acc4db45e1878a39ea12ec39f01560a8c70085e1073e08ac055825c8c6f034c06b801c8c4329743598a808c2b28443578a1286ab17441aa4613819e05da306c4fb0e021bb477046098d7a181e6ad89cc8c071c9c300c6e31e0117fe5a486af168d046e1dc8671023517f61c982af0b8512a63a984a88beb17dc54045b994fe3afc51d45a7871e169a214c2b11ba108361b58fe083a30274277826301f208bc10681d1035d0b9624a842881170834045413185ca04c2235c66f08d5076e2dc80eb03b50d36246834c8a931254209403b8076152229bc6b70a6d14f61e2853c88570ef421545f38b1a1a422d1c37d0b450b2e32182ca87eb0e441fa429f84560a7a137c3cf04dd0cbe292832e86331adc18c41df8ce2077a2f7c0c102ed17a61d583a91629178e1d583ad148517761d583af12cd175e35a8bfe8b8b12542b6429d8ce20a722e0c48d1779101e27f84fb13d1001e2038405000d16fe5c28ebf15a50a76114829c8b7b0c9c15e89c086df0dfc1b7405b8706016a2ddc51b07dd0a761c5815f057a0a722dccb27052e2ba22bfc1e301f910a62468988843f2bb439c8bc083b73c8414d8ac2809f36dc6e084291b5900fe0ed803f0076013a01bc1cb0afe00dc10f45af876a16ba2d9c5f712b116be1dc89588ad7) (q (ReplayFast.packedGroup 6 0x1acc48f890b0afe245a0d8c6b30a36069c64483ab034a11b4485829504520fdc2fb8dfb02ee1f943f387eb0182033436587190e9a3cb413b83dd12220bf472c81df09b613120c6c9e31ac2274a058c399069605a41e382c30362073c7da81b4814304b477e8f630162028427081e5031a40140ae43a1935635844be43718cbe0cf62368fa91df90cd62868d6a84cb3a2c1b2833507820514132831c862b356c03d82231c6a035417bc1430ecd0a2e18a8e1681a71c7c0ba8e43024e0d9475680d2810f05a433b83cf017e3dc43c780871d9d088e332822284cb19546ad424380f605140ae81270256158a0eac3b71c25038e09a80e28313000c0ea82f682833b7c2a08e16802309940088bd2827704dc37a8a92823f0504811401196e2042c60d8011031204ec15680af04860c9408f8f2d1bca0514082810109c213b40ae8e691e3e1192121c28b02760a8c149824282770624145829302760a9c19e813d023d0cf60fe8c1d075e0cf209dc18905160a4c1218327160a2d0c5d282291f4a04ec60e424396860eac19e4189851600441498aaf055a0a9c1b8841502ea048c28780ad148219bc1be8b0514f22d0c604822902c23a5430e85030fa21f5c3ed8c130e761dd429184a705a21a9c25c8243087210040c4437194820cf60818c0881a70074069875885c30cfc18e83651c850a2e5b8810b0be61ab41498371055a0a9c1458ecf017e3dc47df81350bda18cc7c68b0516862e9411487250e5e1c643d9428b8216306c1b882a7055a0df408585f30d5a0a4c3378b0514f22d0c2f1816104520a2c19e83c90b6d0a2e1b882ad160a0a9c5a1822914f205842f1866f06fa004414583d9032e0af4514873b02ea1c8460481230c3a0b821b8c10b05f5090e3378ef105aa1a04121436786ca0482143c00d0012052a043c087050d0046008826585622aba116ca870a8618c20e6ce9904c903e607c8263039a0db411681e5031e062c27580d5025e0dc2085c10b005e042c0088357855e006210cc1e509c613840c7818d06d603542b0821902410d061618f2d028a153c19880d1025e0cee0ae807b1ff909e61c2822904f10c462388e9e8217042c5e9826f155d0c0e1a280bd872e3c1c31680bc858b046c3f1426f8d7a356a0f8c2b11d1501ae286806a82170b145fc810b067629e406c83eb028604fc04f823b155d042e582837f058a2fe45a181f104520c0c5d2826f1dde28a40af8c1d16860eac28685f70a4a0c445b885d5084e042c6fd4311886e304a137c2c517f22c145a181f106062e941888a790a5605a4286834107560dfc767813f04de1d1c1ee86ad069f3dc405f86411e723d72137cba5168607c438986db0d6e09ba1a0c3271ea62dc2181cb05168608a40f8837f058a2fe419d8a79060630742fb8671078e0eac7778f2d028a28a4060815f067e1a4c10482bb1a750cee1628bf906233bbc2554303858a2fe477785a91451008e011847685eb152c2fd852e858b0f4c2218010807f0e8c2888ed7007d07c614a8b048253153c1618331078e0d9c09481f11ed900ee21d85f700750a7e21d86b884f317dc21b425d88be091611482950e4e1c8c3878749048a0bd41b7424f81a201ec11cc12f02b9081621d86710a12057c09284a70d721a8c37387710ed63574241844909650706151822b03820d5a0e8c33103e900460088bf880f30ab403c410b8fce05dc38c81df04ed015e6f28f2d0a2a17ba008cbd300ae1a5400885f30216074460d8a790a0e04f40f58c13174a3f9c1628d6083d70a8c115829e83a3042c02b869500221afc2f98a79168607445578b430d2a0ab407385f71b1e0d4c0f0c3d51b45074660d85071fce2c148208229052a1f4409d87df203e2e92045c0ab0ac20c440a1808a8217015c34a80110d7e17cc08581d104560a8c13c81c1095507462f38fe7155e0a9c1a9821a83830e7c17580ab02f208ec0938636835f04ac0bd410b80ae1a5400885f318362d0c08584ab1eea30241ba8b708217306c7f3853d160900460088bd280e710ec01d401180222aba01dc671094e35a47fa4029875e1a1a008c0570d2a004401d86e10052105201dc057002201cc514819714f2036424e879c802301ec1d7869500220ab45a180e70bee0d4c01d80c102160f6c256410b8bee10ec6f3848b17c900ee24e811280231a540d7803b0ba629e45a18b0514520a5404c835303822e940e883d901ce17dc6928d7f002203fc0858d331b36304c23a863b1b2e38cc6d041d184520a540af83af0ce217dc6fd83030fc61f9c3a3868f0e3240941b741c1845219c46f2813b09c214546098c090d5a35ac0138b70827737947968515069d00ee1d786950ce2386473b8f0d024e068401d813b06a62d0c5828c0916e22e941bf82290a020af41938c130a4a039c253843b0bee32ec10241af8cea1a540c1819703821ab451481671c3239dc78683a3024e3b2410b81af049e18441e841c1832e05841d78b43160a28a41bf82951e1a2dc40d78ba502360c9c81340739c3239dc786803b00e60c120d7ce191cee3c3401d830502770d4c03d801b03de04ec18f412986760ab41d081c1058619cc17786290252074202bc05717a5035e35b81ae80af07ac11c8057183a07840fe8a7904ba0a8c11580d704f30d5c25541e18b9209e455783410d5a078422684aa8683) (ReplayFast.packedGroup 6 0x1546f28fc31fda16142b5817906f23e0c5438d20829b01cc20380b100e637345bb842516c903d625782d903ca1d9a058c07312e601cc05884070d5a019c0a68b56816303d4033807303262d5c76781351ed20fdc29586bb202a02fc31985ed092a145c75b80b10a69064e07a807300ce03845ab414d8782132207ac22f00e6101c7b483c1072a04042f3819301ea13843b987691f1e12542508fff05d234dc0a680ef1a3103d61e0818f092a12847d58d2720ba03d40a68d1882030d4408082b507823b74287871f1c3a1dcc0518fab03ca082c27687670cca1f3c1a4422f80e6019c5ac8e37158d004e1c9852b202e133435d90150a560f3c33b81691f0a08bc009441f80e6019c5ab4407834627e2188cb770d5e2dd211cc4951239082e0a68e890ecd04061e0820a80bf017c791407380ce01cc0808fd51d9e1e3c06881e500ee090439a834b03a6375454f410180e63f5403980670a560f3c7d6837f141d02c63ca8495018e3f62039c067016201cc08083c108522aca080c3b90a36040409a83c108520d0c1c883e90d5a0c4434e8aad0fca1b2c7988aaa82030f046e783430ece034406a810104710c460d883c11b9e0abc3608eb707720a4c1a1839107d21ab412084070c762e6425385bb04e617dc6fd87e30fce2b6c79a87190621101e1e08429155901ce0398bda87a335845c14073848201cc1c0c491176501ce0d88a0f09fe057c797838107a22f1c2fb83ef0d8601cc5c143d19e5e13a41f743819e5e0fbc07cc0f90b190cbe27f815f094e005c0bbc32f098102c603380b1070205dc1ccc1a3136d05de0bb82ab034625020bbc1a307823c0c3568dcf052615147b484ff02be145c4a889b5134e08a425385f71bf605dc3f187e907761c0423885348703019c058837f8346263a058c0b1069e28b41a783c11e123c0c3568545123a12546fd8e4d0a2e3adc29a434f87823c0c1a18def01420d06270821f86e23f4a058c0b1141e0d2c786846d014211e42cf8603043e1c445ee421f9e1a180c236903b0b3d02c610f8a1312260d0450580b113fe18ec24a801714110d0671b89d4843f0d2c786846d01420d044c9821f17b90d06797846d06963c3405083f7025a3d8c2708de5049e11b47e7826785ca14d2127c7950f2e1f7c3e98d610b7e2df208cce9f13bd03e6286824e80cf03e4588806701f204640d282670f1e2d941a08acf011627e21a0c43b091a146406083ab052a08a4336871a85ff1adc286834e810f0e94043411981f2099c5bb90590a3237ec3f4870116ca13ec74b408b82321ccc175812709ca022a133c067029e03e40d289f883cf1ad45ba40f981f2019c17f81b1080e09040f381a513d627a44f289ef0a2e1acc32d41e7836205a433b852b0f1e3b3c09f826703ce144c54384410f750c5e5a48d6116310bfe03380f9034a06044f6424f8d5a35ac2c64241878e0b0c7968331028a07e42a7824e81f3019c12080f884cf0e741e7862d0d6e0c6420f80bf15120c5a120cecf0f1e03440f280771f4a1cd40d8834b03a6375410cc1a51399073e14a89de82530a5458540f980ce03e40e786e10482073c09486e1043104a60e78129034a1b8413382fc839f3c340e782418d6608620e7cf0d039e08620efc37f052a3f6a0e7c39d06823c340d289df07560dfc14a82291bf617dc3f287e704e6289451086cb0e3218ec0ef802881f30f4c2c681cf00ce06940d88a2d048206c405880f905fb286c1398a250c9e288207cc0b1036202bc07c82ad139903e60d8839901f209cc51285c91ac238343624241836228aa0e7c06707a606940e786b3036218520e7c1cf036208660d28a2c839f06940e781b113bd077e79882fd04ed073e0d281cf03620e04114829509fa146c0d881a5075637ec2fb87e50fce1fa43f5805702ee1b2c38c87010e9a09dc72f8a25144214d423a82ed05fa09ca0e7c1b113c2073c28d8a1d1392194a0e7c229052a0dfc28d83ab029e289c5118eb71bf617dc3f287e70fd21fac02b81770d961c64380874d140a09dc29a8e5f05fa11d417641b19bde3bf4052809b0431002e0058e8e80cf069c0d280670362255c786890c8363019c0d281a70362243c01c897712de146c35984f90bee37ec3f287e70fd21fac36587190e021d340e789451b9a1a620e7c6b30a360eac1e98295045205dc0608f2d04ee0dbc268896905fa0bfc79841bf8c7635846ab8f3083633c340da4109834e2472033c1a5034e019c4b28957121a1ad41a5846d014203364ae80f71285019e0d3806712e606940d3834b01422472033c3ab034a069c1e98c89036225d44a2890f0d6a0a5411480cd12ee3e943c780c1011225b402d8ebf09260c942a387d103761c4c74f85ed1f06019c15b8e5681133b3c09f878f0a5619dc0b4850f0212022427a83ff0a9a154c32084b0819b08a414a851b12ea1ad41d585f71bf605dc3f287e70fd6030406686cb0e321d34796827707ba0fdc4b482fd1cb23cc44b741b1834e0f4c1a581b1036a11b477e8def127a13847d58efd011a11b41b583cf1c5e26e44aa8f93134618640df41b5834e137a0d8c34b034e06c449e83f7036a04b477e8def011a13846f281cf1bde13846f283f70d66199c28d8e9683af03f4706821c839f32244d08e93129625ec114821d0fc61c343e982411be6075a0dac1a7034a))) (q (ReplayFast.packedGroup 6 0x62a10fc92b034a069c488421194c2069c49b420f841e24840d28992841f068c0d38a1283f71e543ef81f19ac2020205ec49105c501ae1c882cf068601ac05e83c100263f1c6e78ed307e20fd41a0814d8cfa0fdc0eb814d1442247413984950c95053628b81a31302269c0a6821c83af0e64516418593b2068c4a640bd80d619f406f82cf017a3b4c1268517030a11b418a83f514760b8c1ce87650a69061616780bd1da6093428b807300d60d0c1c880df07ea075c16185c703e20a4c0fd838d0452270c5408185041e1f8c3f486e90fa61c047ab830f0a6a172430c848907ce3e6417881230afa401c0b9420f859e37ec03941fb81be28ea0ebc0bd07ea0b3c769824d0a2e037c4e18a8114de088c5284185871a19f41bb8a6b0fb217446858f6a817b01ac06f82cf017a11b40c28073085229aa0c2c1f5017b037c1a6406b868601ac6f784e1017a3d0c0d8821e817b01ac06f8f0d14fd01ae167806b00263b4c7b48a2b034626d2035c0df00d60c0c53f406b86860de400c862d017a1af40359051041e084414082e3094a095a0a5c9e10346254a06fc1850296060c06f8255033e075c5de851d0b8211520ebc0df033e2ba20c2c0df089a067c5ec414b833e066450780df87ea037a07dc1ff03f5037e07d818301be0954226819f02960d1418a818515c62edc5e48b7f03ae2f0a0c2c0fb089a037c0a58345062a3bf4046818304aa067c28e8355086e061412784590a6a12345be4185830a2ee221bcad308b22b921aacb8508b22f3a1a2cefd011a060c12a819f033a26444c48949030b0d5407e414b830609540cf8bdd15da03dc5e040fb833e066450780df889a11dc1a2839102c20b3c096846d20ba023406f8ed3062a01cc12683b701f619c40408459181a2bf42208bee81f702345868229184219bc21b8c0081bf113423b846d0bce04b482e819d03060ff47f88fff08f2037c82984a51b8e34dc32f818501f6052c6a8447988ee060c0fa44778332288416784271da601cc126819908e2171c1498a2d0a5211d60cc89de88e30664235c2730332116451644618cd63bcc29d444d9e1a11342284459826e06fa228c19f062d11360cc819d0606071448e439d8f2a1e5c3ef87d3073a3afc5268a671ac229b21ceca531506358453a43778b7229aa0fac37703e9071e0e3902e83ef04b41cd816705860f140fb83e683eb0d2c096905d08da3ffc7f881f51eb63f2218ac331062905b61a5839d0cea05b40b8430f882240b44dd416d85863ab4097816d0cd10b761f58143027e0124276813d01b20f2c03b807b03ca0b7422641218c4e0c3a01ac2c3028a00541988ead1bca3cb427580db025e0574090855b006a054a1a0c3411bdd0c3e317830e88931adc766430f8892080c05f418b8316063c1878e68807b39a401e85ac83ef3b6c0fb44498c5e189c3268448865f18cc197444d8d223fba224c2031f050fce23581d4864304dc040424d864209340098a73033206744d683f31eea28921f9ca7303320edc0b08391068611241f98b01182a2894337846d025a3bf45fa808d08811126539819d060626b21f9c6ad1e060f0c1f94441845210de75f838d0ba2091a214c9330e7228ea213c19d0af5107e14b8e9e882f124472a4379926a068c4e2434d9386068c49943498a3612441f742478fa21f6439d870f05763ebc123433b94ba1ad453f432180262f340cf8a728633123450d43178332283a12ac18104a90bfe27e84f914e109562368906849b2c44039c01305fe01cc7ba8a43033227b2039ca43033227b403983f5049a17fc521851d04aa11b41718ac31d1a2cca17fca43033a258a12acb47049b01cc0e2825506060bfa039c34b00e6093418b819f0332067459589e712b63dd4236831515722c7c59181d716250c5e18b824c80e701cc33784fd0632067c0cc819d13ce256c77e8f7508da2c840468ab9163e2c8c25385d101ee14cc20b431980e60c5e51e81a7034a1ad449389bd1eea11b451a80f7147d01ce039819f03322ca47f589e6860709bc181431585860e6c0968efd0037006c19d41b78c5a1adc7a983191d9a3984270836b0bb213bc0db866b0b2614ea124cdef09ce04b40b3834307220ef4161803104921eba17fc2ff0332067448642ff937a068c493424d80e6067c0cc8b291e1a279a039ca3d148a06940394083a006020c12640739e1a26f2033c49512b5004e033801300e62c440d88241164e3f547b485ff13da2d0428b8b49062e2c640a68b3a85d301a46b0407380ce004c5888b2700e60d3c4f642239ac2053631d87e50d960cba039c1a312c50136767813f0a561e3c33b816906ba1aec2668f690c2e110428987ba802701340098073083e1aec6ad8a8a822f14ac0b482fe81633cc4794834c809b01cc5bb841f002601cc08b80b1009a37ec3f187d31ed22b3c5b28ebf16e902c6039841f022e004c02680b0822f3da418840b180e6004c20f8ed513f2057c20f8f691bf61f8c3e987eb0bee0ee4338801301ce01cc4468acf16ea2db4114838b08b23d5c3a185650c16172c0588e2b151601ec132831504462d3c2c085b50642168431d847f1b7a37243d58419022d02c61588a8a802701cc4b980b100e6019c00986ad16ae0d4470d4013816201cc033814d00262d5a16cc6bb1c8108be29583cf0cee064e0b482eb073e) (q (ReplayFast.packedGroup 6 0x4d408984890a6a1e5c06f81bf1e6a10ec5a640df806a2b445b384551e122de2035c06b17b6146c06f41319e5a03045dc85591645037e01a8b5317722b946af848d0dd21e5c29a406b97b6037c01a806b0ce2145c09885c107dd04c658f80271571037e01a806b0ce2145c1f5813d026a06fc5be802715a501ae28b8013027a088c5a54057807a3d9401a805700d604c418c851901be14d43ca87df00f9073e38083190a69037e50f89e301ee037a098c51905ba0fac06c813d055204d40898489026206e47b48a2682630f040dc80df037e3c2450240df9ed228ba035c06b026201ac06f414d870a27a45038a01052a0c9c72f406b807a04f417e8a2c80af27d400989fd027a27dc32789f0807b166c01a805700d6057c0d181a5007a3e940a6818512de262c4be838b1ed20af44d4866f1f4a25f43c780c10d7638ac05f8293050a17b473e895e829b015c03581a3007a06944d68ecf027e00d40a681c99ed2129c0d5812503da26d20d5c03512e505364d684a712d604940f6899109e2045a01ec06b0346015c4d3805700d606ac01a81a3034a263c0e48489135a129c1e089b5029a051401e85c91eae1f5c3ba89730c3a11ba0e4c1a3135a00d40d1851712e6071e0dc89b48377102431c84a88357015c0358f69034a0dfa035ca2100d6015c76781351f4a14ac0d583f7022208e40cac517032904461fb8517006a04640888239037106ae7678135006a06ac08c84d1043e003c79887850e121c94507406b80d628820d6cf691445064624a890e831712540dc406b80d6015c29f806b0782015c28b818b1e5a0cdc0a282390a6a1e543ef81d7002e18cc18f831d06ca170c6fd827f13d9062e02b818b04720534517864b1409062e7b4806b80ae01aa08cc90f034e27ca088ca11034e247a035c91d034e283a02bc06b0232015c08886bb1ab62aaa088c1110d76356c55641118222004c09284a703da3da435d8d5b1561015e03581191ed2062c0af81110322303c0d68afd045217dc02b829304ca2aaa0d6cc0f038e004a0c8c18b0222004c09281ad1bca13840e483b90a3206ec25381910d3e1f8c3e98e95182906ee0dd8dfa835b04940e4851902be073c5cf8b01058a06b20e7c125094e07b41118baa839330841008c16838f2bf45cc8279180906ee09287e30fd21ba40128f350e02357425984390a6a0234200848908c9065629a87950ef60c04798418b82222cec7b48111002604945a08013094e07b45a3411980d6044400983c10232062c295878f1d9e3da47e180d1027e079404f8077144214645158e950fb61c0429a8489022a0ac44e6418b82223da45108a2d1bf61f8c3e980131d2a28aa08cc9ed02230b741f580d90552050c09f809f021d01ae0358013022204640d28bc7034a04945ec861d1d2a1f5c5e687751bed0466507806b03163cb47d2811883170444035818a831b0c9c1b7418b806a0e9400985a302d2037c33b878f1d9e0f3c09a813f13da0eac0e78273057a0c9c1ee87470db60c2c3198f83150e0652088c06b022206940c5851902be004c0c68f2d028a0f1c0608b2717b619c41dc85f70d3e1f8c3f287e70d961c645748229207209f415d8bcd178e07741978322831b004c5ed8b2702be06343f18ae902362e0a0c6c3d103590446035811103173b3c09f8116822301ac08881319e5a04660608a0f145a0ebc03e87e70e3227b40e785f70231044603580df941e004c81b8a2d00fa1fac3a680df039e27b206fc37d0b160f7203ecdfb13d901ae16e81fd07d6036409e8135028604fc04f81110476122403581a515361464550807d0f2a14d203ec7df0ef604c2035c5190a6a1e543ef818a806b00d427b8def0b3500d603582cf006a01f400981b105ba07f41f580d9027a14640a1813f01be027c11d8111091214d43ca87df04322f6c1e88bcc82632f346b0867b05d9037e01a807d059e004c010834b027a07f40d8806b0262069424e8319026206942f386bf0a3214d46cc80df1bb2286a0c5c273139635844e741318a32170429a8bdb049e2f32010c34b07d6050c02484e1027a03640fe862d2042008471c849d0f3a4004772828281bf1e543ef80df034a06344ed40df95da093c572407d81be01f477e846d1e1a0b8c51d8a6b011a125c53f8ebf0ba218343ed407d81be01ac039c9c3034a297201ac06b01be0b3c73280351e1a11b4098830f037600cc039824d0a2e01f43cb818b0a6901f638687d31bb6069c52f841b146d00ce2368efd1ffe3fc46f784e1025a0e6c1a583cd03ee3f2401980b900fa08c40e482c704063c4432a86aa826311b477e8ff11bde13841a582cf00260f2c0ad8dd71f52070c75a86270262197c302866104b6095c0e3827f1ba906ee06f806b006a11b418782cf05e2093403982110a363bf4046812d1e1a0e6c1a582e907ce1ebc30c81bb05c6095429a87970e1a009481e8302861f295c0d3892e860728e40ef8a5885d3084428d82e885e300d40fb80df00d6084428d846d1e1a1344174c2e304aa14d41ce824f034e249201ac06b059e241c0098035024208cc1a3890882db068c0d38a08806b01ac1678907002600d40b6820f09a205341408495136905b6167806b120e004c0b6820f09a21524140c51705d2087a12bca99034e24fa12ac49b092e24ba0c5c3fb034e0b9201ec18f007a) (ReplayFast.packedGroup 6 0x146c27c86790052044c3f48701082614d2089c06d010218cc19f805f063d042638f8109027e10bc0f241098796156c0c7812700aa13ac1b340bb821202ec024800f03e6145c0898013024a17140dc8c20824b04240a541138a2e00d42e280b9022606e45ee83951c2a2ad2089c03515a22d9c07b8b78821301240f980bb0092003c0848013024a145c2e281b9022504960098e771c320be4091808d1e5a069c09241098a2e00d408480b9879605a433a8e771e6e386410983a3017208c423940bb809202ec007412592aa259c0498984817700d428c80bb024a052c0a64151824607b20a6c51903e6004c253850f184206e40f6849502461dcc4c9414b9ed22f6a092c4b703b2264c5ac818b17b9042608981090372125424889988227069c4dc4109806a069c4bb40df9bca051426c40bb834e26da04ac3c1072a015479b81a10ac20bda02ecb23012a2c4a024c05d15fa003c02e80bb007a004c0a783850092303c0f180df01fa303206fcd550aaa2fc2024c04900ba3da45e340bb807a2cea02ec049001e014401e8519029e02ec58084f90026017406f83c11e12042206fcaed0ca62b8205dc049001e00f400980df0176044c60b83751829044e7b48bcc81bf13e4024800f00a200f40098519029e037c089812507823c2404c4125970e194c5be411389f200f40098519029e044c0928d610fc61fa43e987011d2a14d42468bfe824b300407b8c20822713e428c814f1ed22f6c6b087e90e02170429a40df8092003c028803d0026053c06f8b13162a0f0478485671635037e024800f007a053c04a8395078201545a481bf026a13cc3b3812b0ac10256595864f163d01260078051007a004c0a7837d206e012404a8aff157a2bec5788ad71bf618ec2ac82bd064e00a43f2826b06110256028803d0026053c06f8b97166e2fb4193809500b6301a06fc051007a004c0a78b3b012a037c5ce8b8d07ae2e6a06fc29506fa0c9c0148c1100b62fca024c00f00922c0427c8051007a004c28c814f00ba037c084411189863582084c4f9021237ec1f787e3091a1f4c74a8af682132c3c2b38af881bf053c28c8051021200f40098e771c32048c04680de82132b7c3298ad481bf2bd424685350f2e1c8c36f847d08bd01765628abb0c9e2ada024c00f00a200f400980490176025402e8ba306ea2e8202ec295064e36e41b7805d183102ee01e8b408093014401e80130a32053c02480950176026627c80df091a03dc04c40df972a0dd45c940bb852a13e41be8327005236e41b78c031d3a1d2a04cc3ef175d025601e801300a239dc70c8123011a0204049c229052a0df4193824506de117c3a486190e1a3eec234404980a200f40a7804880a300f46f2854f078e0cfc270824303f20d9416486c8809302045a4864f166500f602483eb01b213842768143027e01fc19481af003900ae35d84ce801f00ac0078185007a02ec02881a3034a266c2c8898b01323da425085e707fa349a028c02b001e061401e8a17123205b47bf81ac801f014476781350f1e0304015803d1eca003c0d181a5135a072402bc51700d62622007c0511d9e04d4295802b007a3d940078f6907ee0c640ca400f8a3213440888ecf026a003c18c8f311c4614d2028c02b00a2061401e8a210346266c04c89ab1eca164421d8057135203f42e88d4880af01440158a21034606947b4898a80a300ac02881a3007a3d9402b89ad0a2e024c7b49053035626dc0dc8671004e052a049c9ad094e00d44b6812503da3da44d04057834a068c01a820f129225ac4c4851b1abe1ba43cb826680a300f401580bb00a226b424a8545012612ea028c5190056015c01e8f65006a037c02880951ed20c640dc8a2a812b00d44e8819108aa3da44fd4051806a037c25380bb041e244c4ea82e50ce2025421d80170a6a0a0431d86350f2a3cb40a287290d520304218848100a2312206fc9f5140e245c24a81b91ed2287202bc109005700f4015805701be06940268bc681bf288402bc02b007a3d9402b81a501be01345e640df83fa3b3c3c781350182145c0358fa51d9e01340098125094e07b40af813516fa2b8458f8bbf057a0ec435b8f710c663cc43be903902a231e202bc02b03fa00f47b28a250a323b3c09a878f01823e9402b806b009a281a02bcecf026a1e3c060805700d7123421d85350f2a1ca43bd84831f6e3cc202bc01307a6275c0a681cf0e9500ae0158c0500ae0694015803d1eca303c5f7806b01be145c24683ef1675037e28b82dd01b204f41548113091214d43ca87df1ac22e62035c517091a0fbc29a8b210f2a04f43ef8f9a80af00ac5104043852a00a61938028805700f47b28057034a01ac28c802b0086037c1088bf5091a14d43cb86e91abe0fbc55f40df96062fdc77c8f691831010e01a8b61159603dc7b48b6e8057146406f82110432088c2468671024a129c1c3815f09222ccc1dc8dfb0fc61f9437480251e6a010c3658d5d08de12cc21e81770c36187c01581ba844719c409284a703da0f040af85350f2a1e5c35486e9004a3574259844707de3c2459a421f87de2c5210cc0df024a129c0f6851904321e5c29a848d180108661e086e90432357c7848b0e84333da4601421185ba03641548113021e122404685351c42357206fc4a70a320f0401a801305ba0fac06c813d0552)))) (q (q (ReplayFast.packedGroup 6 0x3b545ff804b0371043676a8b6480db001c07e8ed500d9040607e8003000e3b54024820d021a04045f7410d9daa2fd2080c007006a011c76a826f1552116454740fd81fa000c080810d023a0664510851d01720b8a08ec199145504360808035020706644fc4101800600d452489c314fe29cc22b8a6e81fb000c003826f009206644e6404984de28ca003c049000e2ba205ec98b033a2962044ca5f033a2642024c007179a001c5e38517000e022402484fb000600d42538a5d02c22d5c5ec80d70cde3afc22a87a70fa1012604480491cee3864091808d000e2f1c05e8bb281ef296405e8a5481bf3c045f181d4811302245de8007833e001c03f40d7897e3afa05ec4fb092e100c05e87970a6a135426984ca817b1b7c0128368800f067c00340718a221adc1d184230c56189433b816701ae0f3417a8225023a39da003c007000629ca003c007017a01c428b8003061a033624b82e2817b01c404480030092386404686b71d92172428b8583091a0432038c08900db000c5354007834e001c001855e808b0ffc81a4007833e000c044800706ee1f6c3808044800f067c04480030092001c022c58300e229aa003ca6f0f2e1b7c3ca87290fbe39dc70c8305008a02342c18a7714d62a0441a8a7308761234395867100da3c0435c84530c6a17340b18165000d02ee37c84b4817312440dc40898172022405d819d131d02ee0018a5d0173022400180a3833e069c499408980923bbc0448003006a2f645ab80bd009202245e38e950fb61c0477785191f4214d204ccbd903722f1a044c04900063bbc0cf82ff1c860dec0ba8123006a02640448a6f0fae1dd4524861d0146134c25a40a3800601245378e4306f63bbc17f80890fb61c0420b82e28133067c53f4089806a1a0c537861d149101fe0018a3a80e3146474b40498006012202dc50d0caa19442ed8539083901260248057833e01ca024ca0f00530664039401f8ba22f62007c37d0051000e0078003009200e400b801f06ba303402b8071034e269a02bc99b034e2eda024c057001e000c01c8fa5003e00f40098ecf027e1e3c2b0812b079e14ac7e1807f20ba012402d8c0c80e303dc571405b978e0204193805b15f9015e0078003002e007c5f74049801e000c01e8039002e007c55e8b2f01ee2cf200fc01f001e000c00b8ecf026a1e3c0608fa500720d7402481f300ae004c044851709f2125403580708113145c00984f9092a01ac0dc8b3480af003c001804903e60d747678fa5003e005c09a878f018200e428b801309f2015c044806b134225ec7498db8811303344b24049801e000c01c8017003e004c0248519182a159c0dc849117bd01260248517001e000c767813f0f1e158403b83cf0a563f0c03f835d003e004c27c8017026a03047d2803900d601c4244811505262ffc2e08db9010101c627c853503721e7c57b8bbf17261d340c640498a2e003c0018ecf027e1e3c2b08077079e14ac7e1807f06ba007c00984f9002e04d40608fa5007201ac28b8b15163e17a459a83270372040c2448612803f003c00181fd03e6005c01c835d20a6007c767813509f2145c29a87970fa61e3c060803500d6069c2c3401fa0a6145c0e380a2802f053c08480888007007c02480170006026405c8071157a2cbc7bf8b3c8173304457f8bf30e722cfa038c4251c6e2bc2024c0b90132003c00b8003009200d408080708173000c6074099800601244d3401f803e005c0018f69181e01c60d38b211c6e2b8a00fc00f002e004c00180491356257c6fd87eb0e9a1f8c38685f7077219c44a68e19011a3da44c580e70cf20adc0ef836f19560b4481c40178006003c084804903e600d40058d55002e026400f838901be01c40d380b9017635843f187d30aa902ee7bf8ad6817304245db83951c2a2a9a04cc0490006003c01a800b181901c60248003001e042401a800b002e07cc4a6899b135203f43e887df01be0e8200fc96f15922d7c7bf8b6a802f26ac6088aff1efe2fca005c1090171000e024800f0176000c092801f03e6005c24a80130a3613e429a81b90f2a1f7c6b080991bca05141e38f2d067e13840058f8f0ed20d940ac80710639026658d809915b9005e009801702960f1c2cb84c30299007e0b6800f0092000c17c81f31e5a39dc091812501763da424a83e1094e146c27c85350f2a1e5c3ef80251ac205f4259821f0806007a0b6c00f0092000c17c81f31e5a049405d851b09f21a940a6c5af1ac216cc0be4125800602ec024800f03e6146c27c80df20a607ec29a40df9bca051419f80df09c204ac169817a802f4154051851b09f214d40dc89a10cce005c6f281451e5a0cfc31984e120363e3a051c035128a25b407b89748007000c00780bb009207cc084871f0a1e00d40a6812502da0e5470e83c106a23b74725877300aa028c059843f056a079410584a30ecd05b60848013092a056628d84f903720fbc5944125894e0424009850f024a1dcc0a889b4829b069c1e98125821204920a5c51b09f206e41f78964824b039c33c82b70d7e363c089c5f712c5000e00780bb009207cc28d84a70226049473b8123006a00fc70c8109002613e47b48679056e125429a8797004a12d430c846908ba000c16d81591af504967b4898e8227069c084801306fa0f4c38f8e190146079473b81270166) (q (ReplayFast.packedGroup 6 0xcec7d280070a563dc405f878f1d9e1cd41e78fc30c6617b406080d1026a04fc00e806117062c9c15e83b106160c9403c82fa808b00f42f986ad008a114419d407795d21ad45854071941e1ad45154021859e008400940618e5e1cc436687831fad01460308f70808b004c1678086807b1ab40228ec9042e15cc01e8ed50dc217942a985110ee61da411a867502ce025409383ff010900f602286e1007a3bbc78686ad04da01c410b8ec90c4a097c73b81271c3219d41ff8133024602342e486190a5a004c02880990d662eb403b8c00813318045de40719cee048c3568ec91c3202342e482170c32052416580710102067c5218a3b14920176193805c80e33f3c52e8bbd00e20c8406f40779cee048c70c808d0af101c61668b2080db02dc227405d86fa386473b808d02460972022c6ad008a16346ad85aa808b011476a814f0676067c0228ed5029e0cec2368bc71f422d5c5ec84a702ea048c72183631daa00f430e8b27096a033c3b886f103aa2a4c09a80810c8e0b82022c0e1008a06c47ba834b0c7e0cec0cf85e70bae2f1c57485c11766007c201849d1b5501162eb803d0a2e011435a8b4707561ad4356848d0876067c19d808b161604a411480bf0f1e17b434640458bae2d5c5e3805d0676058425384fb0a2e10ec02280ab073e05e40918bd90cde18743e6405d8d5a3b3c7b880bf0f1e04d431985ed018202c2022c16109f6017201ec045007a3bbc3568ec9042e15cc1d183cd0cee059c7f58373047e1894112806f1fbe17ac77b8e76809f07047778f0d00e100f6356803d0d16013c0cf833a809f1ab4345804f015a1c7c0ba81270c6e08ec17d404f83821ab4022868b06e617042f385d7093a3aac027405d97b210ec337861d0d722ba43e88d44809f013c20c8bb2809f36d400f8ae8808b1ab4345858d0d5a3b2410b85110cea00f40b3862504da39dc12f8127008900be07c8b56803300bc0cc800300120abc1c9835107ca0db402780af04c617241d3801906b203f4725802f14fe3d5c3e887df008e05f4540404f8012000c15783931c56392c1a883e506da0d6407e80e7005e066402380e905c612740368dad0cca013c6e08761086a346a023c5f5148500260048199005d00260878003008e001c00481010a320e0404c40478202297403b81010006001c2e080470239015e5938bdb0ab22ef2023c00301ca0a8c01784ff008e01740818bda808f000c07285190b820a8c01784ff02be3cb40608535008e1e543ef805717b619c4053813080ef000c03b81eb021d01de086810f0006001c3c78ecf01ca034406a813f03ca027403b81150912040408ec5190131043e0808a5c821b04045938bdb005e13fc081c3491765017602e8b208203069401740e9891a29aa06bc5f7164d02e60f280e8805305bc01440578d2e2f02023cbcb164215645db402f800600bc157804703663b540558e84808f015c5158003005e17f41c982af06a2392c1ac8eff138628b44f6851d008e169c4e6807b01720e4c77f89ed055e02bc23187bd021e12246fd85c9018217dc36940b98626286a023c04708d6288202bc00306ae00be00180570dc202ac7ba839f02f2048c0178b57178e2f641008bcc805f015c00180ab073e05e40918f750dc200bc0cf80b914fe29bc1008a728173067c524406b869606da02bca0f00ae00be0178003011602e43c78ecf018204d428c8a1b144a13ec0358a20817300bc001808b03d6146451689ed0cae286a017c0031b9a283c0018dcd00ae110c0018dcd005e000c6e680071442285428c80b8819b0ecc09d40a19eea028203fc1b1069d01b649181cc80a7140c146404b801a398a024c13d0481011e167824c805f00bc0d28bbd034a00245ec402f943628ac004c02f0005001e0f58012800700240018007033a2542003c0030012011c00380e1072a0d4476a8eff15ea2c341898ac2808f000c23a800980fe000e023819d0012000c53740478012011c4d340098006001c02480e114ee011c00483f7006a0b8c0258053033a26d41008e8d02461e6c4cf4053806a000c02380490012001c0708a7700960b8c499849b037229fa025ca49033a25ca004c0070d7a085c73b8035007e0e541a8800300a6055c33080088093011c001800d884e0d32004c39704a63c2417186bd06a200342ba80090c1e102a006c2211ece096a004c71d001a00240208fc8808f001c02480e100da14740258003008e033422a4047800e011c024806d18423054606845901021974558406d80da0124023804b000e000c070816f09f603ac1e98a77020229fc75f87d1150229cc41a8a6f14861f7c25381a907721a740be80d70dfa18d431c85f1080a121a036c049000e038401a800314920124003806d16d104061ca80fd86a23bfa036c03516da2ddc22c8b4f0cba2a2a024c0350096011c001804900da066451081990a3a058427d8a2b08aa03f42538a2481fb3afc3e8866f0f4e035a036c9c314fe3be4537404982062922023c003000e01b4024804704de2ab2023c007006a011c1cb826f04a6020409b8aab037e2aca036c06d01fa066451240fd800e0e5c1a882530f1211c40cc8a2080db000c01a8a49000e0d443c48007072e012c00183511e12094c77f83a714de270c5408a51053a290a025c0fd020201b401a8007021a3b545f7851d000e) (ReplayFast.packedGroup 6 0x28ac28d8007000637346aa8bd9008a12543318534807b008402a803d008e01560108025141e39dc0918e19011a06740758009000e000c0938dcd0a4e165402a805101ce128402b80f101de035c68d8d8b00ea0ae202bc009000e015a02ac00701ee295a028c00709ba000a010c02114560084028860912390146507802180a200844da4051808e0132027c00703e10136010898e804b0024610804d033a03ac0048025041e3da44e34025808e0092026c021001226e44908993008f001c2b4800280830874139400189ba08ac1cf81670082291c09683310f5e00042f04045800e12f40014041854200c201ac067165200ec590402f828a16c2016c009181d00760038019003900960048bda803b26dc004c0090cee001c0128035003a0f3c009878f02d6070c1a581211f6500760038019003a028c0164025800e0064004801d000e00bc012800300121374009402580120074012402f823206940d1896a804b00944b5819d148d00960cf81a71251007e1b2801e801300740038009004a06d400e800700120dfc017403b8a2e001c0dc402f803a283c012c007003200bc0124037853628ea012c0a3000e0064017801d09a2145c00380031b9a3f3c17280bd094e06e429a80890f2e1adc012402f879e14ac1678677000e000c26e8192805b15c44c7402b810200a61248972803b391400e4021800e006200ec003000f1ab400e803700561634003870b0041001e01b802b000e00a4359820e805700b400e86ad005600bc0a48feb149100be01d8037000e069c2ce402b803a1ab4020802b066a11246b5862d09c201ac1a584610c8200bc00980bf0f1e080c06e80db0aee04bc0a9402b8076069c0154041806e001c020859c807700b401b801d0d5a00a401d81491fd6291a01dc029005a00dc00e80070076297400981210696137419e878e805300dc50781a3005101060d18070805300dc014402d833a010401b802c808306740c18037000e16740158feb120d00fe0b083f2806f00dc01f81c5000e3da4006403f806e1ab401f804101da15ba020c007007e06742ae403f87ea00de01f80371ed20074524403f805600dc00e831114920d742034037833a00ae00e800712e5007601b81a70039009610b80250c3202ea00ec02b003a011432184e90d5a163401f84a70bbe162401b8bbd0346010410b8ec90c32172473b8e19024602340de4045803a00ac0228621046e163416780070d5a00dc02380411d92002c15b86791c32127c0d380e717b62c9c24a83f8808f068c01b4045833a00da01fc02b003a2f1c3598c0e806f00ac00e802d800e18f2015c01d059e001c356802b072e00dc01f85111d9238641738f691e1238ac1df8259056a00b482984a500de3e3c0628d39033a011a01fc037005600f60ce81a31ed2270a01bc02b072e0b3c00386ad06a23da449980370a66066471583e9123a09641df82171d9239dc70c803f056a18642e48123011a00b4171899f080601b201bc007134d00ae00e80070d5a15741a8802b1e8606742b7402b803a001c2ae81a30819007e059817e803b00ac0ce81a7003e007401b803914b900de01581a3034e0074507402b803e001c356802b033e06944998149123900ae00e8029800e263a00fc01d0cee0b3c00386ad0b3a14cc0d3819d03460cec038852b1ee202fc1e78fbf0f1e005c0148641051240442eb85e700ee007c01581db0466080c17d8659006e0d4c806402b894a3622014c169073e3f0c17580550ad500760148f69000e1ab401480bf1f7e1e3c06085330bda0d7416c802b1c560dec1c98293007a068c026804513da277c33782bd0762007201ec03d02be2472026c1a3145501160d18272807b25444da898112c619bc15e8e7c805f001c0064029800e03840254027893229aa00ec0c704520a5c12884d6800f00743568d5b000e2ab200ec01d000e13a4014802716da3fac0174029800e13a400e86ad004e00a4017c1a5144900a60278511042e3b243998b4104da18641658b0100ba2e7a013c00717990076003842d0d6a3052003c6ad000e0ccc00e4021a0b22d5a00ec027007a0074020858d000e00a40d281eb005e00845ab4027807a007402081a5178e001c01e801d008200a40d28bdb0ce20fac09f814303d6190c06c8517004e1b0c04f823b153d010651686b3141d00ee0f38b56803b001c3568333000e07f40148007007a1ab40fe83331386067c5074007800e1ab46ad803d003a27340cc8a32803b001c356801d1ab63da42d5401d8d5a001c299801d033200ec3568d5b146500ee1e18f031ab63acc0098f71017e1e3c0288f691c560d4409c80d101fe0414116804d0aa2119c0c4804105be0d6c552401d8d5a001c01e8606800f00f428b86ad0a66001c35981a5033e01cc51680131ee202fc3c78ecf1f4a18cc2f680c1026a09cc0308724800f00742998007007a145c3568a0f00522c9c0af8fa51e5a051400983c717b617dc060833f0ce20ee45e38bb3040a106436184850bbe016c3b58ae9063a0aec81c401d807a0c5c01e807317062c9c01e8a0f02be14c400385170d5a00742ef80e5177a2f6c01d8bc6803b00f450780130a66001c3568ae902be2c9c13c8bdb1ee202fc3c78ecf0c6617b40608135027e2f1c7ec81170dce357c5de4007808a00f403885f30a2e1ab42998199034a))) (q (q (ReplayFast.packedGroup 6 0x7400b800b000607dc4c6894f12fe00dc4d986b10da211b44ce40378016000c00e81670065005e000802f00160b3c0018017136211b41e58def17f6302c270815b0876123c6eb813501822f9c795402f9e1a002e0008b710006002c00083951c2a2aba007c0010169002e000800f000e002c0128001000600bc0848d9c805f0004001802f09ba00347bf8bf8803f2a4c8098306801f1ab405a8024801b0004582400b8002007c34a800b0a0a26c2005c007003e000c01c801d0016000401280b50d5a003401b800f149d0076000800309ba007201cc0010006084c00ec01d000d007e0008c1b0006085400440038006008200ccdef09ce0d2c096839b02ce092416187af03a20a3c215858f01f5000e00080030032007c01c807f16e100e6070816f004a002400080b50d5a29e413980c30841009e0008c1a803f006400f8027069611b477e80a11bde023427084f71bda00fc022803d007218647de8e2e80730e0c14c80410d6200e434d8682807b0004236803d17ad0116000898d136626744a786b10d9d00fe000846d1e1a26c45fd8b072076307a013c0030051007e001801900520094236801f004e00be0cd802c804f00041958a5b17762f1409b8523094e00fa00fcf0d002d0066001833f00320e5468283bd006200a4096824905861ebc77e802703a2163c7d3901c8033000400180191bca3e9401784e10c6637bc5aa83ab003d0066000800300520e6c09683e702e2186400b8019008a11b4023819b14d2116c53e40478002000c014839b025a0f9c30c8171002e00640228def09ee11b452d8bd700ca2eea022c001131a26cc4d283830d62140c0f1868280330e6c096833f05861ebc0b387931dfa11b40414017800229ec00b8018805300045b8401f800225c45b98521018e17dc35087e70e321b3420f8de916c62b3200cc00117aa3c345aa4017833626c2001c0010032007c0148b25008a2c5c0018b450d6235843f187d31d2a2ce2001c001003e00a459282cf12c20064001822f15822ce4000829b0cde1874281801716623f446a2835f0da901160008003003219f4014801f12c23e9428240298002007c00c800307822ce40708b4500522c5c76e86ad022100a61ca800300523412020c00117fa3f74584402f9bca138419f8f2d028a0f1c017403980022e3c39c8ad8805f00bc18e805f06ca3a440bf401f8002006433e8003003e0f4c01c8505135d00e60008fa5004a02d414c80810d5a36e4604401f8002006433e800302de007c0128505016a1ab40148273001235843f187d3006b3a540094029872a392c0148f2c803f00040708bd2803300045a18001004a000c01a82990072006460f8041160e08a4022850f018e0824319863b174e0f1c0a2833f005e0c7408f805f003d01160008025000600d401c80190532307c0208b0720762fea020c0010a4219c46e68bfb1816129c2808de91fc610ec3b5835f0d45006600080031c32023473b812702460a641e980b50d5a006415b804101660114023800f1c6e2b62023c0011612024c5d4404580be016c017404180020e8c2888f8f2052039c2508d2f01e6362a00cc001016a1ab473b81271c320a646e685270012003c01d8019084a2e3a01dc001155d00e600180010072306a01ac0010076306c0008f69006a2f5a01ecbbb20762b9a01ac001016a1ab401a8e3715cd00d60008dcd006900ee00080e100722f5201ac4251775000e001802d800229e2001c00d000500ae0b083890cde0af41b08a928007000453c8001168600040018025018602d4356800700263a543e886f115262e9400083b70186148c05a86ad094e3a543e886f1030e04d40a8802780620d4482e815d0caa081c18f4025800226ba010c0011685000e0008003003b003453c4019867e051c0f78f1a801b00040cd89ae800700040038003183600041ca85570019004e0008c08801b00044b089310d7a3414225897e8007001c0068003000d00360708c208013000460e400780022f4a001c0e10002155c4d940018002069c0d280250002069c00380190006067c00484dd1265002600081a7000e00640d2800d123a001c00c8001034e00242ee8003135a145c6e68fa320a6044c034817c801b00040d3801c80030034003800300260aac00081a300322502006c001000e00640b7800c80270004003801906fd00060038003000212f40108013004e1254015800700fa001c00c867d07ee145c27e80688057001c00c800903ad009e0098025800e006448e40138002001c00c80210cfa000c1fb82eb1b9a009402882ab01ea004c0608027024608045538007005a156459d40299bca13843b487cf0caa00ba013c10720b9009600380031b9a00040108025033a009c0ce8a6f000e13f400c867d00060fdc28b85350f2a1f7c01d819d0012292412480411501009601480010042001c0018dcd0032267c00380031b9a002400c856d0cfa0fdc28b84fd134e24cc253816108b2009401540298042001c00180350002006433e83f70a2e13f429a87950fbe0074014804e806b001c00c867d07ee00ec4d340258cde3a5430e8444800300845078007003219f400183f70a2e13f40048dcd009a06742ca802509ba02f401d853500021e543ef902a804b001c0018dcd009a006433e83f70ae2004c02b80c7006900860108025007a) (ReplayFast.packedGroup 6 0x74096839b03023bf402e80450bce023407f83d91a862a8c6988d0d057e032c0648022802b01ec0088ecf0f1e04fc0e98dd50ac1004e004804c801f0024005826900021cd433b8005004a000c008805f056601ec0ff804f025a0e6c77e82ef0152057404d80a506d6018c148400980060014012801107ea0002002c001001e1aec004400380060014004c0eb00d500160128005005200040058009079e07f42958ecf0f1e3e2c01d80d10e2e02e2004c003009e001401480470006001c7ba81811dfa004c01e80450bce029401b840f0806361c1ea8d94800b000c0038059070619bc00580390752000415e8327000a007400486ad0032003400d87d10fba1d341b78021079a07f40168161002900260018005003a001c0058039064e00040048d850032003414a8021002e07f401640178006001c0058039064e001400e8009003200346618d85002e000200cc059001600e4055839f02f2014c0094017801600e419382bd00b20e0c33783a9052a006c01087d1079a005639d803f044e007a004c003000e0f6c00580390002000c0038005003a00240168047002a00fc09b81c1001a0c9c16780591a960a1c00b805b0cfe01146c080ad1e32348a00bc003000e002c01c8327059e016402384c70026283430e8d80802b00040018007000a0074004802d004205840058039064e0af416780590752033c00a803f005603341ed82711afd00560108059008e002c01c83a90bda005400680ab073e166411686450b4900561c1866f052a092a004c047011607f40a780bf028201141964005800e0b3c0b7802e80070d64000c03f00020094001800500660144004803f0002000c0028021001600e4012800f0d5a35843f186e9003a39fc3118029001a02446ae8012800b00fc0008003004a003c00280270d7a00ca002c009007e0004001804b001600e4012800f0d5a35843f1801d02be19f400b8005001600e47258fcb07260052002c001004a003c356803f00060074285838f001600e40048d610fc61f4c34186190cfa005c1ef83e3000a0034718803a800b1ba40af83b50ce208a4048811b0d1e05cc7b980288003002401f800b0072000400286ad0032014400880ed006100160008059007e002c01c80091ac21f8c3e9800500423b4c01a8028800b000401f8009001600e4002800d00c20f04018c44b005900160058039001200fc6b087e70e321f8c3e986e90002016429083b50ce208a41c686d1007a3b5400e815f0a163d5c208868f0236173c2e5861905760b0415f802907220bcc09181730026023c11e8097094e00141dd827508f609da000c059008e002401f8521001600e431d83b50ce2001c2f983831d4e1f8c3f387eb0e321d340188021009200340218229052a1b441b78029007a11b400e815f0d1e000481240498062011c2f986bf000e017c073800103c2363a018c0470be6002401f8007006200740cb802d07d6050c09f8055007500c6290800b007218ec75387e30fa601640e0800d00361b4401481810079006e01a80588033011c3568e2b0be50056014811b0019002e19f800b0d5a003c012804700b20054014801107da001c2f9805707b20f6c32385eb1c8e004c399861d0516360402d8069045900560078025067e1a1400d8049009d002e0058031004a003c00a801900c9005601282c3067e012c0198fa51eda00542e3800903ba18cc149827b00a100c619f801b009200b402780670d0a171c2fe86bb00420a4c00685290011002e014800b00b20044337806d0026140c74a87d10062022c6e6802d007a00fc0b0829e806301640098e950fa21c4c3ef86f10062001c1c4866f067e003403783c91f4a00b40b083ad00e2008414a8229019e0754071873a80e3072c01d406f8062001c023833f00121afc6fd802101a601142f3805a80db00a40058059071219bc008833f003a057c28580570bfa0d64033800d001200840738001077237ec3f186e90fa640e47ab841105ae0b540b9823d1afd015e0178006801700a4012800f00da0f4c02b800b003a012c037800d055600ea037c09104c2004a036c02500d7002c019406981a60112033c06706720aa40aa406786720f1477f8365063607a401d406580061342030ce0b00bf0ab401d405d80b219bc023803d1dfa04b47ba808d008a00341148ebf071a091a02dc32d04350166023802680af001c35e802680ab036411d879d013e1272029c12300a5014601d82a50041006e1618efd025a3dd41cd801a809f00b400e804d832e001a000c001205100460008010808f0004085404580023f9a020c00111d500fe0008c12807b00045fc403980022e9201bc00117c900ce0008714803f04dc37886db003d00be000810b1836000420a8001005e28a4609800116e200047d28ba5064e00047d28ba5057a147c767813517ca106460484a7086640fc390402f8002042c60d8001021628a46098b710be6115c604401d800228a200bc0010a09002e0f980038006002c00b83bf1bde01641a18f0309c200741b88dd6803b000c005801700b207d200bc0010016000c1a5802f003a005c6f784e100660f2c6eb833d02421412019c001003a002c00b802f0006059c0198504802f000400e801700160d2c001894f006e11b477e83cb1bde267404684e10876375c19e861914c6122c4ca40378002)) (q (ReplayFast.packedGroup 1 0x401082a70075000600580390012001c1d48005004a0164001805f001a0e343378011008e0a4c000804104d208a4159807b001e005401681610026) (ReplayFast.packedGroup 0 0x8353007500060018005004a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25187 : (runProg 6 (evenMask 217) (s25187,get4 s25187 0) p25187).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [12] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [12] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [12] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 33] [12] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [12] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h56 h76 h80 h103 h108 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u76 Z2278 76) 108) 124)
  have u106 := (R u124 (R u108 (R u76 Z2284 76) 108) 124)
  have u112 := (R u124 (R u108 (R u76 Z2287 76) 108) 124)
  have u100 := (R u124 (R u108 (R u76 Z2288 76) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s25187 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4012 u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1017,Z5129,Z1017,Z1017⟩,⟨Z1712,(R (R Z5813 u56 56) u120 120),Z1712,Z1712⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨(R u65 Z221 65),Z4423,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1181,(R (R Z5309 u56 56) u120 120),Z1181,Z1181⟩,⟨(R u39 Z1999 39),Z6260,(R u39 Z1999 39),(R u39 Z1999 39)⟩,Z3180⟩,⟨⟨Z385,(R (R Z4719 u56 56) u120 120),Z385,Z385⟩,⟨Z1370,(R (R (R Z5495 u56 56) u107 107) u120 120),Z1370,Z1370⟩,⟨(R u45 Z2334 45),Z6680,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3498⟩,⟨⟨Z722,(R (R Z4845 u56 56) u120 120),Z722,Z722⟩,⟨(R u29 Z1503 29),(R Z5658 u112 112),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2575,Z7640,Z2575,Z2575⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4176 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1039,(R (R (R Z5174 u56 56) u106 106) u120 120),Z1039,Z1039⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5871 u56 56) u120 120),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R Z2968 u60 60)⟩,⟨⟨Z281,(R (R Z4498 u56 56) u120 120),Z281,Z281⟩,⟨Z1229,(R Z5372 u20 20),Z1229,Z1229⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),Z6452,(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,Z3237⟩,⟨⟨Z455,Z4767,Z455,Z455⟩,⟨Z1411,(R Z5535 u106 106),Z1411,Z1411⟩,⟨(R u45 Z2394 45),Z6951,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3563⟩,⟨⟨(R u16 Z791 16),Z4874,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u93 Z1535 93),(R Z5696 u107 107),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2616 113),Z7728,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4252,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1116,(R Z5230 u112 112),Z1116,Z1116⟩,⟨(R Z1920 u103 103),Z6017,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u124 Z3026 124)⟩,⟨⟨Z300,(R Z4556 u100 100),Z300,Z300⟩,⟨(R u29 Z1267 29),(R Z5426 u112 112),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2210 u44 44),Z6528,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3318⟩,⟨⟨(R u76 Z541 76),(R (R (R Z4795 u20 20) u56 56) u120 120),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1450,(R (R (R Z5573 u56 56) u107 107) u120 120),Z1450,Z1450⟩,⟨(R u113 Z2506 113),Z7240,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3595⟩,⟨⟨Z920,(R Z5068 u112 112),Z920,Z920⟩,⟨(R u93 Z1582 93),Z5724,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2713 113),Z7804,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4354 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1144,Z5267,Z1144,Z1144⟩,⟨Z1969,Z6131,Z1969,Z1969⟩,(R u124 (R u108 Z3092 108) 124)⟩,⟨⟨(R Z348 u103 103),(R (R (R Z4678 u56 56) u107 107) u120 120),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1330,Z5455,Z1330,Z1330⟩,⟨(R u109 Z2313 109),Z6584,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3422⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4821 u112 112),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1483 29),(R Z5619 u107 107),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2524 49),Z7540,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3672⟩,⟨⟨Z954,Z5100,Z954,Z954⟩,⟨Z1645,(R (R (R Z5757 u56 56) u100 100) u120 120),Z1645,Z1645⟩,(R Z2781 u120 120),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4031 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1022,(R Z5141 u106 106),Z1022,Z1022⟩,⟨Z1735,(R (R (R (R Z5843 u56 56) u106 106) u112 112) u120 120),Z1735,Z1735⟩,(R u49 Z2895 49)⟩,⟨⟨(R u65 Z233 65),(R Z4450 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1193,(R (R Z5347 u20 20) u112 112),Z1193,Z1193⟩,⟨Z2030,Z6370,Z2030,Z2030⟩,Z3201⟩,⟨⟨Z392,(R Z4752 u20 20),Z392,Z392⟩,⟨Z1382,(R Z5502 u112 112),Z1382,Z1382⟩,⟨(R u45 Z2338 45),Z6798,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3506⟩,⟨⟨Z767,Z4850,Z767,Z767⟩,⟨(R u29 Z1507 29),(R (R Z5666 u100 100) u107 107),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2579 49),Z7662,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4211,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1044 29),(R (R (R Z5183 u56 56) u112 112) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1821,Z5960,Z1821,Z1821⟩,Z2979⟩,⟨⟨Z286,Z4519,Z286,Z286⟩,⟨Z1235,(R Z5389 u20 20),Z1235,Z1235⟩,⟨(R u45 Z2095 45),Z6472,(R u45 Z2095 45),(R u45 Z2095 45)⟩,Z3261⟩,⟨⟨(R u76 Z488 76),Z4771,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z5540,(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u45 Z2398 45),Z7015,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3570⟩,⟨⟨(R u16 (R Z798 u12 12) 16),(R Z4887 u106 106),(R u16 (R Z798 u12 12) 16),(R u16 (R Z798 u12 12) 16)⟩,⟨(R u29 Z1554 29),(R Z5701 u112 112),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2649 u56 56) u60 60),Z7742,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4298 u20 20) u56 56) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1122,(R (R Z5243 u56 56) u120 120),Z1122,Z1122⟩,⟨Z1937,Z6037,Z1937,Z1937⟩,(R u124 Z3034 124)⟩,⟨⟨Z314,(R Z4595 u106 106),Z314,Z314⟩,⟨(R u93 Z1292 93),(R Z5436 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2297 45),Z6536,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3325⟩,⟨⟨Z555,Z4802,Z555,Z555⟩,⟨(R u124 Z1454 124),(R (R Z5583 u56 56) u120 120),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u113 Z2510 113),Z7323,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3615⟩,⟨⟨Z924,(R Z5077 u20 20),Z924,Z924⟩,⟨(R u93 Z1592 93),(R Z5736 u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2734,Z7838,Z2734,Z2734⟩,Z3857⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4367,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1148,(R Z5280 u112 112),Z1148,Z1148⟩,⟨Z1974,Z6148,Z1974,Z1974⟩,(R u124 (R u108 Z3098 108) 124)⟩,⟨⟨(R Z352 u103 103),(R Z4692 u107 107),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1347,(R (R Z5460 u56 56) u120 120),Z1347,Z1347⟩,⟨(R u109 Z2317 109),Z6596,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3452⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4826,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1488 93),(R (R (R Z5634 u56 56) u106 106) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2531 49),Z7544,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3680⟩,⟨⟨Z967,Z5106,Z967,Z967⟩,⟨(R Z1655 u80 80),(R (R (R Z5784 u56 56) u100 100) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2785,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4043,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1028,Z5146,Z1028,Z1028⟩,⟨(R Z1761 u100 100),(R Z5852 u106 106),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u113 Z2928 113)⟩,⟨⟨Z261,Z4471,Z261,Z261⟩,⟨Z1200,(R (R Z5356 u20 20) u106 106),Z1200,Z1200⟩,⟨(R u39 Z2035 39),Z6412,(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z3208⟩,⟨⟨(R Z401 u80 80),Z4756,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1394,(R (R Z5517 u56 56) u120 120),Z1394,Z1394⟩,⟨(R u109 Z2365 109),Z6847,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3533⟩,⟨⟨(R Z774 u80 80),Z4857,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z5676 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2591 49),Z7686,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4234 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1082 93),(R Z5196 u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1830,Z5984,Z1830,Z1830⟩,(R Z2997 u106 106)⟩,⟨⟨Z290,(R Z4535 u112 112),Z290,Z290⟩,⟨Z1244,(R (R (R Z5413 u20 20) u56 56) u120 120),Z1244,Z1244⟩,⟨(R Z2157 u44 44),Z6496,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3268⟩,⟨⟨Z502,(R Z4779 u112 112),Z502,Z502⟩,⟨(R u76 Z1442 76),(R Z5554 u112 112),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u16 Z2451 16),Z7123,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3578⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4896 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1564 29),(R (R Z5711 u100 100) u107 107),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z7758,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4315,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1132,(R (R Z5254 u56 56) u120 120),Z1132,Z1132⟩,⟨Z1948,Z6064,Z1948,Z1948⟩,(R u124 (R u108 Z3081 108) 124)⟩,⟨⟨Z328,(R (R Z4608 u56 56) u120 120),Z328,Z328⟩,⟨Z1309,Z5442,Z1309,Z1309⟩,⟨(R u45 Z2301 45),Z6552,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3339⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R (R Z4809 u56 56) u120 120),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R u124 (R u76 Z1458 76) 124),Z5599,(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,⟨(R u113 Z2514 113),Z7372,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3633⟩,⟨⟨Z928,Z5089,Z928,Z928⟩,⟨Z1604,(R Z5742 u107 107),Z1604,Z1604⟩,Z2754,Z3873⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z4387,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1161,(R Z5296 u106 106),Z1161,Z1161⟩,⟨(R u39 Z1981 39),Z6196,(R u39 Z1981 39),(R u39 Z1981 39)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u16 Z361 16),(R (R (R Z4696 u56 56) u112 112) u120 120),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1355,(R Z5474 u106 106),Z1355,Z1355⟩,⟨(R u109 Z2323 109),Z6616,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3460⟩,⟨⟨(R u16 Z682 16),(R Z4833 u112 112),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1493 93),(R (R (R Z5643 u56 56) u112 112) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2552 113),Z7576,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3707⟩,⟨⟨Z971,Z5115,Z971,Z971⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5800 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2802,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4146,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1034,(R Z5159 u107 107),Z1034,Z1034⟩,⟨(R u39 Z1770 39),(R Z5862 u107 107),(R u39 Z1770 39),(R u39 Z1770 39)⟩,Z2946⟩,⟨⟨Z267,(R Z4487 u106 106),Z267,Z267⟩,⟨Z1209,(R (R Z5363 u20 20) u100 100),Z1209,Z1209⟩,⟨Z2045,Z6432,Z2045,Z2045⟩,Z3232⟩,⟨⟨Z429,(R Z4761 u106 106),Z429,Z429⟩,⟨Z1407,(R (R Z5528 u56 56) u120 120),Z1407,Z1407⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6858,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3540⟩,⟨⟨(R u16 Z781 16),(R Z4867 u100 100),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1531 93),(R (R (R Z5689 u56 56) u106 106) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2612 113),Z7707,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4239 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1098,(R Z5215 u106 106),Z1098,Z1098⟩,⟨Z1871,Z6000,Z1871,Z1871⟩,Z3016⟩,⟨⟨Z296,Z4547,Z296,Z296⟩,⟨(R Z1252 u120 120),Z5420,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2161,Z6516,Z2161,Z2161⟩,Z3294⟩,⟨⟨(R Z533 u12 12),(R Z4786 u20 20),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u124 Z1446 124),(R (R Z5567 u106 106) u112 112),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u49 Z2491 49),Z7148,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3585⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4903,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1568 29),(R Z5719 u107 107),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2677 u100 100) u120 120),Z7773,(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4332 u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1137,(R Z5261 u106 106),Z1137,Z1137⟩,⟨Z1962,Z6089,Z1962,Z1962⟩,(R u124 (R u108 Z3086 108) 124)⟩,⟨⟨Z334,(R (R (R Z4658 u56 56) u106 106) u120 120),Z334,Z334⟩,⟨Z1321,(R Z5449 u112 112),Z1321,Z1321⟩,⟨(R u45 Z2306 45),Z6564,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3355⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4814,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u29 Z1475 29),Z5607,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2519 113),Z7511,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3647⟩,⟨⟨Z933,(R Z5095 u106 106),Z933,Z933⟩,⟨(R u16 Z1625 16),(R (R Z5748 u56 56) u120 120),(R u16 Z1625 16),(R u16 Z1625 16)⟩,Z2769,Z3877⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z4406 u56 56) u120 120),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1172,(R (R (R Z5303 u56 56) u112 112) u120 120),Z1172,Z1172⟩,⟨(R u39 Z1989 39),Z6231,(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u16 Z367 16),(R (R Z4714 u56 56) u120 120),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1360,Z5480,Z1360,Z1360⟩,⟨(R u45 Z2330 45),Z6660,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3465⟩,⟨⟨(R Z718 u80 80),Z4838,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1499 93),Z5652,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2556 113),Z7633,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3715⟩,⟨⟨Z985,(R (R Z5123 u56 56) u120 120),Z985,Z985⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5807 u56 56) u112 112) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2828,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4015,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1019,(R (R Z5134 u56 56) u120 120),Z1019,Z1019⟩,⟨Z1723,Z5816,Z1723,Z1723⟩,(R (R Z2837 u103 103) u120 120)⟩,⟨⟨(R u65 Z226 65),Z4427,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1182,Z5312,Z1182,Z1182⟩,⟨(R u39 Z2001 39),Z6272,(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z3181⟩,⟨⟨Z386,(R (R Z4720 u56 56) u120 120),Z386,Z386⟩,⟨Z1375,(R Z5498 u107 107),Z1375,Z1375⟩,⟨(R u45 Z2335 45),Z6704,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3500⟩,⟨⟨Z724,Z4847,Z724,Z724⟩,⟨(R u29 Z1504 29),(R (R Z5659 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2576 49),Z7641,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4195,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1040,(R Z5176 u106 106),Z1040,Z1040⟩,⟨(R (R Z1815 u100 100) u107 107),Z5874,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R Z2970 u60 60)⟩,⟨⟨Z282,(R (R Z4500 u56 56) u120 120),Z282,Z282⟩,⟨Z1230,(R (R (R Z5376 u20 20) u100 100) u107 107),Z1230,Z1230⟩,⟨(R (R (R (R Z2081 u100 100) u103 103) u112 112) u120 120),Z6456,(R (R (R (R Z2081 u100 100) u103 103) u112 112) u120 120),(R (R (R (R Z2081 u100 100) u103 103) u112 112) u120 120)⟩,Z3258⟩,⟨⟨Z459,(R Z4768 u20 20),Z459,Z459⟩,⟨Z1412,(R Z5536 u107 107),Z1412,Z1412⟩,⟨(R u45 Z2395 45),Z6971,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3564⟩,⟨⟨(R u16 Z792 16),Z4875,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1536 93),(R Z5697 u107 107),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2617 113),Z7729,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4268 u20 20),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1117,(R (R Z5231 u56 56) u120 120),Z1117,Z1117⟩,⟨Z1924,Z6020,Z1924,Z1924⟩,(R u124 Z3029 124)⟩,⟨⟨Z308,(R (R Z4568 u100 100) u107 107),Z308,Z308⟩,⟨(R u93 Z1281 93),(R (R Z5427 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2211 u44 44),Z6529,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3319⟩,⟨⟨(R u76 Z543 76),Z4799,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u76 Z1451 76),(R (R (R Z5577 u56 56) u112 112) u120 120),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u113 Z2507 113),Z7243,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3596⟩,⟨⟨Z921,(R (R Z5069 u56 56) u120 120),Z921,Z921⟩,⟨(R u93 Z1583 93),(R (R Z5732 u106 106) u107 107),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2714 113),Z7807,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3850⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4355 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1145,(R (R (R Z5273 u56 56) u100 100) u120 120),Z1145,Z1145⟩,⟨Z1971,Z6132,Z1971,Z1971⟩,(R u124 (R u108 Z3094 108) 124)⟩,⟨⟨(R Z349 u103 103),(R (R (R Z4679 u56 56) u107 107) u120 120),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1332,(R Z5457 u106 106),Z1332,Z1332⟩,⟨(R u109 Z2314 109),Z6588,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3427⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4822 u56 56) u120 120),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1484 93),(R Z5620 u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2525 49),Z7541,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3674⟩,⟨⟨(R Z959 u20 20),Z5101,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1647,(R (R (R (R Z5770 u56 56) u100 100) u106 106) u120 120),Z1647,Z1647⟩,(R Z2782 u120 120),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4034 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1024,(R Z5142 u107 107),Z1024,Z1024⟩,⟨Z1736,(R (R Z5845 u106 106) u112 112),Z1736,Z1736⟩,(R u49 Z2902 49)⟩,⟨⟨Z244,(R Z4451 u112 112),Z244,Z244⟩,⟨Z1195,(R (R (R Z5348 u20 20) u56 56) u120 120),Z1195,Z1195⟩,⟨(R u39 Z2031 39),Z6372,(R u39 Z2031 39),(R u39 Z2031 39)⟩,Z3205⟩,⟨⟨Z395,Z4753,Z395,Z395⟩,⟨Z1383,(R (R Z5504 u56 56) u120 120),Z1383,Z1383⟩,⟨(R u45 Z2339 45),Z6809,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3527⟩,⟨⟨(R Z771 u80 80),(R Z4852 u106 106),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1508 29),(R (R (R Z5668 u56 56) u100 100) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2588 49),Z7663,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4212,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1070 93),(R (R Z5188 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1822,Z5964,Z1822,Z1822⟩,(R u124 Z2983 124)⟩,⟨⟨Z287,(R Z4527 u106 106),Z287,Z287⟩,⟨Z1238,(R (R (R (R Z5399 u20 20) u56 56) u106 106) u120 120),Z1238,Z1238⟩,⟨(R (R Z2133 u106 106) u107 107),Z6477,(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,Z3263⟩,⟨⟨(R u76 Z496 76),Z4773,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),Z5541,(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2424 109),Z7033,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3572⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4888 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1555 29),(R (R Z5703 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z7743,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4300 u20 20) u56 56) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1124,Z5247,Z1124,Z1124⟩,⟨Z1943,Z6052,Z1943,Z1943⟩,(R Z3051 u107 107)⟩,⟨⟨Z317,(R Z4596 u106 106),Z317,Z317⟩,⟨(R u93 Z1293 93),(R Z5437 u107 107),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2298 45),Z6540,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3333⟩,⟨⟨(R Z564 u107 107),Z4804,(R Z564 u107 107),(R Z564 u107 107)⟩,⟨(R u124 (R u76 Z1455 76) 124),Z5587,(R u124 (R u76 Z1455 76) 124),(R u124 (R u76 Z1455 76) 124)⟩,⟨(R u113 Z2511 113),Z7332,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3618⟩,⟨⟨Z925,(R (R Z5082 u20 20) u107 107),Z925,Z925⟩,⟨(R u93 Z1593 93),(R Z5737 u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2743,Z7845,Z2743,Z2743⟩,Z3861⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4379,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1154,(R (R Z5281 u56 56) u120 120),Z1154,Z1154⟩,⟨Z1975,Z6156,Z1975,Z1975⟩,(R u124 Z3100 124)⟩,⟨⟨Z353,(R (R (R Z4693 u56 56) u112 112) u120 120),Z353,Z353⟩,⟨Z1349,Z5462,Z1349,Z1349⟩,⟨(R u109 Z2318 109),Z6599,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3455⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4827,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1489 93),(R Z5636 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2532 49),Z7545,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3682⟩,⟨⟨Z968,(R Z5109 u107 107),Z968,Z968⟩,⟨(R Z1656 u80 80),(R (R (R Z5785 u56 56) u100 100) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R Z2786 u120 120),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4047,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1029,Z5147,Z1029,Z1029⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R (R (R Z5853 u56 56) u107 107) u112 112) u120 120),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u113 Z2933 113)⟩,⟨⟨Z262,Z4472,Z262,Z262⟩,⟨Z1201,(R (R Z5358 u20 20) u112 112),Z1201,Z1201⟩,⟨(R u39 Z2037 39),Z6416,(R u39 Z2037 39),(R u39 Z2037 39)⟩,Z3209⟩,⟨⟨(R Z404 u80 80),Z4757,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1396,Z5521,Z1396,Z1396⟩,⟨(R (R Z2381 u106 106) u112 112),Z6848,(R (R Z2381 u106 106) u112 112),(R (R Z2381 u106 106) u112 112)⟩,Z3536⟩,⟨⟨Z776,Z4858,Z776,Z776⟩,⟨(R u93 Z1528 93),Z5678,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2602 113),Z7687,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4235 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1083 93),(R (R (R Z5204 u20 20) u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1831,Z5988,Z1831,Z1831⟩,Z2999⟩,⟨⟨Z291,(R (R Z4538 u56 56) u120 120),Z291,Z291⟩,⟨(R Z1249 u120 120),(R (R (R Z5414 u20 20) u56 56) u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R Z2158 u44 44),Z6500,(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3274⟩,⟨⟨(R Z510 u106 106),(R (R Z4780 u56 56) u120 120),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u124 Z1443 124),(R (R Z5555 u56 56) u120 120),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u16 Z2455 16),Z7124,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3579⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4897 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1565 29),(R (R (R Z5713 u56 56) u100 100) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z7770,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4319,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1133,Z5256,Z1133,Z1133⟩,⟨Z1949,Z6068,Z1949,Z1949⟩,(R u124 Z3083 124)⟩,⟨⟨Z329,Z4615,Z329,Z329⟩,⟨Z1310,Z5443,Z1310,Z1310⟩,⟨(R u45 Z2302 45),Z6556,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3341⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4811,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u124 (R u76 Z1459 76) 124),(R Z5602 u107 107),(R u124 (R u76 Z1459 76) 124),(R u124 (R u76 Z1459 76) 124)⟩,⟨(R u113 Z2515 113),Z7493,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3639⟩,⟨⟨Z930,Z5090,Z930,Z930⟩,⟨Z1606,(R (R (R Z5743 u56 56) u112 112) u120 120),Z1606,Z1606⟩,(R Z2758 u56 56),Z3874⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4395 u106 106),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1167,(R (R (R Z5299 u56 56) u107 107) u120 120),Z1167,Z1167⟩,⟨(R u39 Z1983 39),Z6200,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u16 Z362 16),(R Z4703 u112 112),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1356,(R Z5475 u107 107),Z1356,Z1356⟩,⟨(R u109 Z2325 109),Z6617,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3462⟩,⟨⟨Z696,(R (R Z4834 u56 56) u120 120),Z696,Z696⟩,⟨(R u93 Z1495 93),(R Z5646 u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2553 113),Z7577,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3708⟩,⟨⟨Z972,Z5116,Z972,Z972⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5801 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u39 Z2803 39),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4170 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1036,(R (R Z5161 u56 56) u120 120),Z1036,Z1036⟩,⟨Z1789,(R (R (R Z5864 u56 56) u112 112) u120 120),Z1789,Z1789⟩,Z2956⟩,⟨⟨Z275,(R Z4492 u107 107),Z275,Z275⟩,⟨Z1215,(R (R Z5366 u20 20) u106 106),Z1215,Z1215⟩,⟨Z2048,Z6436,Z2048,Z2048⟩,Z3233⟩,⟨⟨(R u65 Z434 65),(R Z4763 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1408,Z5530,Z1408,Z1408⟩,⟨(R u45 Z2385 45),Z6859,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3543⟩,⟨⟨(R u16 Z785 16),(R Z4869 u106 106),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u93 Z1532 93),(R Z5691 u106 106),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2613 113),Z7708,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4240 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1107,(R (R Z5218 u56 56) u120 120),Z1107,Z1107⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6008,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z3018⟩,⟨⟨Z297,Z4549,Z297,Z297⟩,⟨Z1254,Z5422,Z1254,Z1254⟩,⟨(R Z2162 u44 44),Z6517,(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u124 Z3297 124)⟩,⟨⟨(R Z534 u12 12),(R Z4787 u20 20),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u76 Z1447 76),(R (R (R Z5568 u56 56) u106 106) u120 120),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u49 Z2492 49),Z7207,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3589⟩,⟨⟨Z883,Z5058,Z883,Z883⟩,⟨(R u29 Z1569 29),(R Z5720 u112 112),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2681,Z7786,Z2681,Z2681⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4335,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1140,(R Z5263 u112 112),Z1140,Z1140⟩,⟨Z1963,Z6096,Z1963,Z1963⟩,(R u124 (R u108 Z3088 108) 124)⟩,⟨⟨Z340,(R (R (R Z4659 u56 56) u106 106) u120 120),Z340,Z340⟩,⟨Z1322,(R (R Z5450 u56 56) u120 120),Z1322,Z1322⟩,⟨(R u45 Z2308 45),Z6568,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3357⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4815,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u29 Z1477 29),(R (R Z5611 u100 100) u107 107),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2521 113),Z7514,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3649⟩,⟨⟨Z934,(R Z5096 u107 107),Z934,Z934⟩,⟨(R u16 Z1626 16),(R (R Z5749 u56 56) u120 120),(R u16 Z1626 16),(R u16 Z1626 16)⟩,Z2777,Z3878⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R Z4407 u56 56) u120 120),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1173,(R Z5305 u112 112),Z1173,Z1173⟩,⟨(R u39 Z1993 39),Z6244,(R u39 Z1993 39),(R u39 Z1993 39)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u16 Z370 16),(R (R Z4715 u56 56) u120 120),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1362,(R (R Z5488 u106 106) u107 107),Z1362,Z1362⟩,⟨(R u45 Z2331 45),Z6664,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3467⟩,⟨⟨(R Z719 u80 80),Z4840,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1500,(R Z5653 u100 100),Z1500,Z1500⟩,⟨(R u113 Z2557 113),Z7635,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3716⟩,⟨⟨Z986,Z5125,Z986,Z986⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5809 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2831,Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4023 u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1020,Z5136,Z1020,Z1020⟩,⟨Z1729,(R (R (R (R Z5839 u56 56) u106 106) u107 107) u120 120),Z1729,Z1729⟩,(R (R Z2838 u103 103) u120 120)⟩,⟨⟨(R u65 Z227 65),Z4435,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1184,(R (R (R Z5336 u20 20) u56 56) u120 120),Z1184,Z1184⟩,⟨(R u39 Z2002 39),Z6280,(R u39 Z2002 39),(R u39 Z2002 39)⟩,Z3182⟩,⟨⟨Z389,Z4731,Z389,Z389⟩,⟨Z1380,(R (R (R Z5499 u56 56) u112 112) u120 120),Z1380,Z1380⟩,⟨(R u45 Z2336 45),Z6766,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3503⟩,⟨⟨(R u16 Z729 16),Z4848,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1505 29),Z5661,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2577 49),Z7642,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4203,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1041,(R (R (R Z5179 u56 56) u107 107) u120 120),Z1041,Z1041⟩,⟨(R (R Z1817 u103 103) u107 107),Z5890,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,(R u124 Z2973 124)⟩,⟨⟨Z284,Z4507,Z284,Z284⟩,⟨Z1232,(R (R (R (R Z5378 u20 20) u56 56) u100 100) u120 120),Z1232,Z1232⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z6460,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,Z3259⟩,⟨⟨Z478,Z4769,Z478,Z478⟩,⟨Z1413,(R Z5537 u112 112),Z1413,Z1413⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6988,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3566⟩,⟨⟨(R u16 Z793 16),(R (R Z4884 u106 106) u112 112),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1552,(R (R (R Z5698 u56 56) u112 112) u120 120),Z1552,Z1552⟩,⟨Z2626,Z7733,Z2626,Z2626⟩,Z3771⟩⟩,⟨⟨⟨Z88,(R (R Z4288 u20 20) u106 106),Z88,Z88⟩,⟨Z1119,Z5233,Z1119,Z1119⟩,⟨Z1925,Z6024,Z1925,Z1925⟩,(R u124 Z3030 124)⟩,⟨⟨(R u39 Z309 39),(R (R (R Z4576 u56 56) u100 100) u120 120),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u93 Z1286 93),Z5430,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2212 u44 44),Z6533,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3320⟩,⟨⟨(R u76 Z544 76),Z4800,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u124 Z1452 124),(R Z5580 u112 112),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u113 Z2508 113),Z7312,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3613⟩,⟨⟨Z922,Z5071,Z922,Z922⟩,⟨(R u93 Z1590 93),(R (R Z5733 u106 106) u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2719 113),Z7808,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4356 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1146,(R Z5278 u106 106),Z1146,Z1146⟩,⟨Z1972,Z6136,Z1972,Z1972⟩,(R u124 (R u108 Z3095 108) 124)⟩,⟨⟨(R Z350 u103 103),(R (R (R Z4680 u56 56) u107 107) u120 120),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1335,(R Z5458 u107 107),Z1335,Z1335⟩,⟨(R u109 Z2315 109),Z6589,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3430⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4824,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1485 93),(R (R Z5621 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2527 49),Z7542,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3675⟩,⟨⟨(R Z960 u20 20),Z5103,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1653 u80 80),(R (R (R (R Z5779 u56 56) u100 100) u112 112) u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R Z2783 u120 120),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4035 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1025,(R Z5143 u112 112),Z1025,Z1025⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R (R Z5848 u56 56) u106 106) u120 120),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,Z2916⟩,⟨⟨Z247,(R (R Z4453 u56 56) u120 120),Z247,Z247⟩,⟨Z1196,(R Z5352 u20 20),Z1196,Z1196⟩,⟨(R u39 Z2032 39),Z6408,(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z3206⟩,⟨⟨Z398,Z4754,Z398,Z398⟩,⟨Z1390,(R (R Z5505 u56 56) u120 120),Z1390,Z1390⟩,⟨(R u109 Z2363 109),Z6834,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3528⟩,⟨⟨(R Z772 u80 80),(R Z4854 u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1509 29),(R Z5673 u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2589 49),Z7681,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4219,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1076 93),(R (R Z5189 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1824,Z5968,Z1824,Z1824⟩,(R u124 Z2985 124)⟩,⟨⟨Z288,(R Z4531 u107 107),Z288,Z288⟩,⟨Z1239,(R (R (R (R Z5404 u20 20) u56 56) u107 107) u120 120),Z1239,Z1239⟩,⟨Z2145,Z6480,Z2145,Z2145⟩,Z3264⟩,⟨⟨(R u76 Z497 76),(R Z4774 u100 100),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z5547 u56 56) u100 100) u120 120),(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R (R (R Z2433 u103 103) u107 107) u112 112),Z7087,(R (R (R Z2433 u103 103) u107 107) u112 112),(R (R (R Z2433 u103 103) u107 107) u112 112)⟩,Z3575⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4890 u56 56) u107 107) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1556 29),(R (R Z5704 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2651 u20 20) u56 56),Z7744,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4308 u20 20),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1127,Z5249,Z1127,Z1127⟩,⟨Z1946,Z6056,Z1946,Z1946⟩,(R u124 Z3079 124)⟩,⟨⟨(R u39 Z319 39),(R Z4603 u112 112),(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1304,(R Z5438 u112 112),Z1304,Z1304⟩,⟨(R u45 Z2299 45),Z6545,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3335⟩,⟨⟨(R u76 Z593 76),(R Z4806 u106 106),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u76 Z1456 76),Z5589,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u113 Z2512 113),Z7341,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3619⟩,⟨⟨Z926,(R (R (R Z5084 u20 20) u56 56) u120 120),Z926,Z926⟩,⟨(R u93 Z1594 93),(R (R (R Z5739 u56 56) u107 107) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2744,Z3866⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4380,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1155,Z5284,Z1155,Z1155⟩,⟨Z1976,Z6184,Z1976,Z1976⟩,Z3105⟩,⟨⟨Z354,(R (R (R Z4694 u56 56) u112 112) u120 120),Z354,Z354⟩,⟨Z1353,Z5463,Z1353,Z1353⟩,⟨(R u109 Z2319 109),Z6600,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3456⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4829,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1490 93),(R (R (R Z5639 u56 56) u107 107) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2549 113),Z7563,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3684⟩,⟨⟨Z969,(R (R Z5111 u56 56) u120 120),Z969,Z969⟩,⟨(R Z1657 u80 80),(R (R Z5796 u106 106) u107 107),(R Z1657 u80 80),(R Z1657 u80 80)⟩,Z2787,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4122,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1030,(R (R (R Z5153 u56 56) u100 100) u120 120),Z1030,Z1030⟩,⟨(R Z1763 u106 106),(R (R (R Z5858 u56 56) u107 107) u120 120),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u113 Z2934 113)⟩,⟨⟨Z263,(R Z4476 u100 100),Z263,Z263⟩,⟨Z1203,(R (R (R Z5359 u20 20) u56 56) u120 120),Z1203,Z1203⟩,⟨(R u39 Z2039 39),Z6420,(R u39 Z2039 39),(R u39 Z2039 39)⟩,Z3211⟩,⟨⟨(R Z405 u80 80),(R Z4758 u100 100),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1402,Z5523,Z1402,Z1402⟩,⟨Z2382,Z6855,Z2382,Z2382⟩,Z3538⟩,⟨⟨(R u16 Z779 16),(R (R Z4863 u100 100) u112 112),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u93 Z1529 93),Z5679,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2604 113),Z7692,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4237 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1091,Z5208,Z1091,Z1091⟩,⟨Z1834,Z5992,Z1834,Z1834⟩,Z3011⟩,⟨⟨Z293,(R (R Z4539 u56 56) u120 120),Z293,Z293⟩,⟨(R Z1250 u120 120),(R Z5417 u20 20),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R Z2159 u44 44),Z6504,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3280⟩,⟨⟨Z512,Z4782,Z512,Z512⟩,⟨Z1444,Z5557,Z1444,Z1444⟩,⟨(R Z2456 u44 44),Z7137,(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3581⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4899 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1566 29),(R Z5716 u100 100),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u124 Z2663 124),Z7771,(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4323,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1134,(R Z5258 u100 100),Z1134,Z1134⟩,⟨Z1950,Z6080,Z1950,Z1950⟩,(R u124 (R u108 Z3084 108) 124)⟩,⟨⟨Z331,Z4619,Z331,Z331⟩,⟨Z1311,Z5445,Z1311,Z1311⟩,⟨(R u45 Z2303 45),Z6557,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3351⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4812,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R u29 Z1471 29),(R Z5603 u112 112),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2516 113),Z7501,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3641⟩,⟨⟨Z931,Z5091,Z931,Z931⟩,⟨(R u16 Z1623 16),(R Z5745 u112 112),(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R Z2760 u56 56),Z3875⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4402 u112 112),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1169,(R Z5301 u107 107),Z1169,Z1169⟩,⟨(R u39 Z1984 39),Z6212,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u16 Z364 16),(R Z4706 u112 112),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1357,(R (R Z5477 u56 56) u120 120),Z1357,Z1357⟩,⟨(R u109 Z2328 109),Z6625,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3463⟩,⟨⟨Z714,Z4836,Z714,Z714⟩,⟨(R u93 Z1497 93),(R (R Z5648 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2554 113),Z7597,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3710⟩,⟨⟨Z979,Z5118,Z979,Z979⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5803 u56 56) u107 107) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u39 Z2804 39),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4174 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1037,Z5163,Z1037,Z1037⟩,⟨(R (R (R Z1812 u100 100) u103 103) u107 107),(R (R (R Z5865 u56 56) u112 112) u120 120),(R (R (R Z1812 u100 100) u103 103) u107 107),(R (R (R Z1812 u100 100) u103 103) u107 107)⟩,Z2965⟩,⟨⟨Z276,(R Z4494 u112 112),Z276,Z276⟩,⟨(R (R Z1226 u20 20) u56 56),(R (R Z5368 u20 20) u112 112),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R (R (R (R Z2077 u100 100) u103 103) u112 112) u120 120),Z6440,(R (R (R (R Z2077 u100 100) u103 103) u112 112) u120 120),(R (R (R (R Z2077 u100 100) u103 103) u112 112) u120 120)⟩,Z3234⟩,⟨⟨(R u65 Z440 65),(R (R Z4764 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1409,Z5531,Z1409,Z1409⟩,⟨(R u45 Z2386 45),Z6862,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3545⟩,⟨⟨(R u16 Z786 16),(R Z4871 u112 112),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u93 Z1533 93),(R Z5692 u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2614 113),Z7711,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4247,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1111,Z5224,Z1111,Z1111⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6012,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,(R Z3021 u60 60)⟩,⟨⟨Z298,Z4551,Z298,Z298⟩,⟨(R u29 Z1255 29),(R Z5424 u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2205,Z6520,Z2205,Z2205⟩,(R u124 Z3303 124)⟩,⟨⟨(R Z536 u12 12),(R Z4788 u20 20),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u124 Z1448 124),(R Z5570 u106 106),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u49 Z2494 49),Z7233,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3591⟩,⟨⟨(R Z906 u20 20),Z5059,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1580 93),(R (R Z5721 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2682 49),Z7792,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4343 u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1142,(R (R Z5264 u56 56) u120 120),Z1142,Z1142⟩,⟨Z1966,Z6120,Z1966,Z1966⟩,(R u124 Z3089 124)⟩,⟨⟨Z343,(R Z4667 u106 106),Z343,Z343⟩,⟨Z1323,Z5452,Z1323,Z1323⟩,⟨(R u45 Z2310 45),Z6572,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3359⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4817,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u29 Z1478 29),(R (R (R Z5613 u56 56) u100 100) u120 120),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2522,Z7523,Z2522,Z2522⟩,Z3651⟩,⟨⟨Z936,(R Z5097 u112 112),Z936,Z936⟩,⟨Z1628,Z5752,Z1628,Z1628⟩,Z2778,Z3879⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4408 u56 56) u120 120),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1174,(R Z5306 u112 112),Z1174,Z1174⟩,⟨(R u39 Z1996 39),Z6252,(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z3158⟩,⟨⟨Z380,(R (R Z4716 u56 56) u120 120),Z380,Z380⟩,⟨Z1368,(R (R (R Z5490 u56 56) u106 106) u120 120),Z1368,Z1368⟩,⟨(R u45 Z2332 45),Z6668,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3470⟩,⟨⟨(R Z720 u80 80),(R Z4842 u106 106),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1501 29),Z5654,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2558 113),Z7638,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3718⟩,⟨⟨Z988,Z5126,Z988,Z988⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5810 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z2834 u103 103) u120 120),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4030 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1021,Z5139,Z1021,Z1021⟩,⟨Z1730,(R (R Z5841 u106 106) u107 107),Z1730,Z1730⟩,(R Z2839 u103 103)⟩,⟨⟨(R u65 Z232 65),(R Z4443 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1190,(R Z5341 u20 20),Z1190,Z1190⟩,⟨(R u39 Z2003 39),Z6288,(R u39 Z2003 39),(R u39 Z2003 39)⟩,Z3183⟩,⟨⟨Z391,Z4751,Z391,Z391⟩,⟨Z1381,(R Z5501 u112 112),Z1381,Z1381⟩,⟨(R u45 Z2337 45),Z6770,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3505⟩,⟨⟨Z750,(R Z4849 u100 100),Z750,Z750⟩,⟨(R u29 Z1506 29),Z5662,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2578 49),Z7647,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4210,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1042,(R Z5181 u107 107),Z1042,Z1042⟩,⟨Z1819,Z5956,Z1819,Z1819⟩,(R u124 Z2976 124)⟩,⟨⟨Z285,(R Z4516 u100 100),Z285,Z285⟩,⟨Z1233,(R (R Z5383 u20 20) u106 106),Z1233,Z1233⟩,⟨(R u45 Z2084 45),Z6464,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3260⟩,⟨⟨(R u76 Z486 76),Z4770,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1414,(R (R Z5538 u56 56) u120 120),Z1414,Z1414⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7011,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3568⟩,⟨⟨(R u16 Z797 16),(R (R (R Z4885 u56 56) u106 106) u120 120),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1553,(R Z5700 u112 112),Z1553,Z1553⟩,⟨Z2628,Z7740,Z2628,Z2628⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4292 u20 20) u107 107),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1120,Z5236,Z1120,Z1120⟩,⟨Z1931,Z6028,Z1931,Z1931⟩,(R u124 Z3032 124)⟩,⟨⟨(R u39 Z310 39),(R Z4588 u100 100),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u93 Z1287 93),Z5432,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2215,Z6535,Z2215,Z2215⟩,Z3324⟩,⟨⟨(R u76 Z546 76),Z4801,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u76 Z1453 76),(R (R Z5582 u56 56) u120 120),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u113 Z2509 113),Z7320,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3614⟩,⟨⟨Z923,Z5072,Z923,Z923⟩,⟨(R u93 Z1591 93),(R (R (R Z5734 u56 56) u106 106) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2720 113),Z7811,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3856⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4363,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1147,(R Z5279 u107 107),Z1147,Z1147⟩,⟨Z1973,Z6140,Z1973,Z1973⟩,(R u124 (R u108 Z3097 108) 124)⟩,⟨⟨(R Z351 u103 103),(R Z4687 u107 107),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1343,(R Z5459 u112 112),Z1343,Z1343⟩,⟨(R u109 Z2316 109),Z6592,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3451⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4825,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1486 93),Z5624,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2530 49),Z7543,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3677⟩,⟨⟨Z962,Z5104,Z962,Z962⟩,⟨Z1654,(R (R Z5781 u100 100) u112 112),Z1654,Z1654⟩,(R Z2784 u120 120),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4036 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1027,(R (R Z5144 u56 56) u120 120),Z1027,Z1027⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R (R Z5849 u56 56) u106 106) u120 120),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,(R u113 Z2921 113)⟩,⟨⟨Z255,(R (R Z4454 u56 56) u120 120),Z255,Z255⟩,⟨Z1198,(R Z5354 u20 20),Z1198,Z1198⟩,⟨(R u39 Z2034 39),Z6409,(R u39 Z2034 39),(R u39 Z2034 39)⟩,Z3207⟩,⟨⟨(R Z400 u80 80),Z4755,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1393,Z5508,Z1393,Z1393⟩,⟨(R u109 Z2364 109),Z6840,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3531⟩,⟨⟨(R Z773 u80 80),(R (R Z4855 u56 56) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1510 29),(R Z5675 u112 112),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2590 49),Z7684,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4227 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1077 93),Z5192,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1828,Z5980,Z1828,Z1828⟩,(R u124 Z2987 124)⟩,⟨⟨Z289,(R Z4534 u112 112),Z289,Z289⟩,⟨Z1241,(R (R (R (R Z5408 u20 20) u56 56) u112 112) u120 120),Z1241,Z1241⟩,⟨Z2156,Z6493,Z2156,Z2156⟩,Z3267⟩,⟨⟨(R u76 Z499 76),Z4775,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1440,(R Z5552 u106 106),Z1440,Z1440⟩,⟨(R u16 Z2445 16),Z7114,(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3577⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4894 u56 56) u112 112) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1557 29),Z5707,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7747,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4312 u20 20),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1131,(R Z5253 u112 112),Z1131,Z1131⟩,⟨Z1947,Z6060,Z1947,Z1947⟩,(R u124 Z3080 124)⟩,⟨⟨(R u39 Z320 39),(R (R Z4606 u56 56) u120 120),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1307,(R (R Z5439 u56 56) u120 120),Z1307,Z1307⟩,⟨(R u45 Z2300 45),Z6548,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3337⟩,⟨⟨(R u76 Z594 76),(R Z4808 u112 112),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u124 Z1457 124),(R (R Z5594 u56 56) u120 120),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u113 Z2513 113),Z7342,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3620⟩,⟨⟨Z927,(R Z5087 u20 20),Z927,Z927⟩,⟨(R u93 Z1595 93),(R Z5741 u107 107),(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2752,Z3868⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4384 u100 100),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1160,(R (R (R Z5294 u56 56) u106 106) u120 120),Z1160,Z1160⟩,⟨(R u39 Z1978 39),Z6192,(R u39 Z1978 39),(R u39 Z1978 39)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u16 Z358 16),(R (R (R Z4695 u56 56) u112 112) u120 120),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1354,(R (R (R Z5469 u56 56) u100 100) u120 120),Z1354,Z1354⟩,⟨(R u109 Z2320 109),Z6608,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3458⟩,⟨⟨Z671,(R Z4831 u106 106),Z671,Z671⟩,⟨(R u93 Z1492 93),(R Z5641 u107 107),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2551 113),Z7567,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3688⟩,⟨⟨Z970,Z5114,Z970,Z970⟩,⟨(R Z1658 u80 80),(R (R (R Z5798 u56 56) u106 106) u120 120),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u39 Z2801 39),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4124,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1031,(R Z5158 u106 106),Z1031,Z1031⟩,⟨Z1765,(R (R (R Z5859 u56 56) u107 107) u120 120),Z1765,Z1765⟩,Z2942⟩,⟨⟨Z264,Z4479,Z264,Z264⟩,⟨Z1204,(R Z5361 u20 20),Z1204,Z1204⟩,⟨Z2041,Z6428,Z2041,Z2041⟩,Z3216⟩,⟨⟨(R u1 Z408 1),Z4759,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1406,(R Z5527 u112 112),Z1406,Z1406⟩,⟨(R u45 Z2383 45),Z6857,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3539⟩,⟨⟨(R u16 Z780 16),(R (R (R Z4864 u56 56) u100 100) u120 120),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1530 93),(R (R Z5687 u106 106) u107 107),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2605 113),Z7701,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4238 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1095,Z5211,Z1095,Z1095⟩,⟨Z1837,Z5996,Z1837,Z1837⟩,Z3015⟩,⟨⟨Z294,(R (R Z4540 u56 56) u120 120),Z294,Z294⟩,⟨(R Z1251 u120 120),Z5419,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R Z2160 u44 44),Z6512,(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R u124 Z3291 124)⟩,⟨⟨Z531,Z4783,Z531,Z531⟩,⟨(R u76 Z1445 76),(R (R Z5566 u106 106) u107 107),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u49 Z2490 49),Z7147,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3582⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4900 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1567 29),(R Z5718 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u124 Z2669 124),Z7772,(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4327,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1135,Z5259,Z1135,Z1135⟩,⟨Z1960,Z6084,Z1960,Z1960⟩,(R u124 Z3085 124)⟩,⟨⟨Z332,(R (R Z4655 u106 106) u112 112),Z332,Z332⟩,⟨Z1317,(R Z5447 u106 106),Z1317,Z1317⟩,⟨(R u45 Z2305 45),Z6560,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3352⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4813,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u29 Z1473 29),(R (R Z5604 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2517 113),Z7504,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3642⟩,⟨⟨Z932,Z5093,Z932,Z932⟩,⟨Z1624,(R Z5746 u112 112),Z1624,Z1624⟩,Z2768,Z3876⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4403 u112 112),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1170,(R Z5302 u107 107),Z1170,Z1170⟩,⟨(R u39 Z1987 39),Z6228,(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z365,(R Z4707 u112 112),Z365,Z365⟩,⟨Z1359,Z5479,Z1359,Z1359⟩,⟨Z2329,Z6656,Z2329,Z2329⟩,Z3464⟩,⟨⟨Z715,Z4837,Z715,Z715⟩,⟨(R u93 Z1498 93),(R (R Z5649 u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2555 113),Z7607,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3712⟩,⟨⟨Z980,(R Z5121 u107 107),Z980,Z980⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5806 u107 107),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u39 Z2807 39),Z3999⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4175 u56 56) u120 120),Z35,Z35⟩,⟨Z1038,Z5164,Z1038,Z1038⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R Z5868 u112 112),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,Z2966⟩,⟨⟨Z277,(R Z4495 u112 112),Z277,Z277⟩,⟨Z1228,(R (R (R Z5369 u20 20) u56 56) u120 120),Z1228,Z1228⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),Z6444,(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,Z3235⟩,⟨⟨(R u65 Z446 65),Z4766,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1410,Z5533,Z1410,Z1410⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6873,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3550⟩,⟨⟨(R u16 Z787 16),(R (R Z4872 u56 56) u120 120),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1534 93),(R (R (R Z5694 u56 56) u107 107) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2615 113),Z7726,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4251,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,Z5226,Z1114,Z1114⟩,⟨(R u109 Z1906 109),Z6016,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z3023 u60 60)⟩,⟨⟨Z299,Z4552,Z299,Z299⟩,⟨(R u29 Z1266 29),(R Z5425 u107 107),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2209,Z6524,Z2209,Z2209⟩,(R (R Z3314 u112 112) u120 120)⟩,⟨⟨(R u76 Z539 76),(R (R Z4789 u20 20) u100 100),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u124 (R u76 Z1449 76) 124),(R Z5571 u106 106),(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,⟨(R u49 Z2505 49),Z7237,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3594⟩,⟨⟨(R Z907 u20 20),Z5062,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1581 93),Z5723,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2708 113),Z7803,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4351 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1143,Z5266,Z1143,Z1143⟩,⟨Z1967,Z6128,Z1967,Z1967⟩,(R u124 (R u108 Z3090 108) 124)⟩,⟨⟨Z347,(R Z4671 u106 106),Z347,Z347⟩,⟨Z1327,Z5453,Z1327,Z1327⟩,⟨(R u45 Z2312 45),Z6580,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3410⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4819 u106 106),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1480 29),(R Z5618 u106 106),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u49 Z2523 49),Z7531,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3671⟩,⟨⟨Z953,(R (R Z5098 u56 56) u120 120),Z953,Z953⟩,⟨Z1641,(R (R Z5755 u100 100) u107 107),Z1641,Z1641⟩,Z2780,Z3880⟩⟩,⟨⟨⟨Z194,Z4415,Z194,Z194⟩,⟨Z1180,(R (R Z5308 u56 56) u120 120),Z1180,Z1180⟩,⟨(R u39 Z1998 39),Z6256,(R u39 Z1998 39),(R u39 Z1998 39)⟩,Z3169⟩,⟨⟨Z382,(R (R Z4718 u56 56) u120 120),Z382,Z382⟩,⟨Z1369,(R Z5493 u106 106),Z1369,Z1369⟩,⟨(R u45 Z2333 45),Z6672,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3489⟩,⟨⟨(R Z721 u80 80),(R Z4844 u112 112),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1502 29),(R Z5656 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2574,Z7639,Z2574,Z2574⟩,Z3719⟩,⟨⟨Z1016,Z5127,Z1016,Z1016⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5812 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2835 u120 120),Z4007⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25187 ok25187)
