import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s39672 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2105589) (lf 9445669792535699652622) (lf 57349)) (node (lf 1368103) (lf 6346382602065745772560) (lf 1368103) (lf 1368103)) (node (lf 12953559197) (lf 7896026214343152943150) (lf 12953559197) (lf 12953559197)) (node (lf 6510338079) (lf 1130533259848810532) (lf 6510338079) (lf 6510338079))) (node (node (lf 900799099506311300) (lf 141304358772929) (lf 9445840933719586553878) (lf 900799099506311300)) (node (lf 130304812884109) (lf 116558836432926) (lf 130304812884109) (lf 130304812884109)) (node (lf 1468229559387750471) (lf 9298077857433082495048) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 6912794663) (lf 1130534360702631992) (lf 6912794663) (lf 6912794663))) (node (node (lf 1140973581) (lf 3506477) (lf 9445561719338782097446) (lf 1140973581)) (node (lf 106114751783057) (lf 1671244) (lf 106114751783057) (lf 106114751783057)) (node (lf 121509793800333) (lf 1044920334828765192) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856929839) (lf 1153052356893474926) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10256632915856606773254) (lf 3260771) (lf 8707800059272789360708) (lf 10256632915856606773254)) (node (lf 101717107957927) (lf 7084324430306089467934) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430134423) (lf 1130534357884059662) (lf 14430134423) (lf 14430134423)) (node (lf 8892402629997261095088) (lf 8781695088973470040072) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 2483101701) (lf 2072701) (lf 9445471637450629873684) (lf 2483101701)) (node (lf 3288653833) (lf 7084324422609508073488) (lf 3288653833) (lf 3288653833)) (node (lf 8523341879) (lf 9371900848231422787630) (lf 8523341879) (lf 8523341879)) (node (lf 15101305041) (lf 891803996086911014) (lf 15101305041) (lf 15101305041))) (node (node (lf 42334217805837) (lf 3227907) (lf 8707655926492527198244) (lf 42334217805837)) (node (lf 61026049777679) (lf 131952938975276) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729259986953) (lf 9371900864724097204300) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175145191) (lf 1098986071620747332) (lf 16175145191) (lf 16175145191))) (node (node (lf 5435957257) (lf 3359035) (lf 9445561724836340236336) (lf 5435957257)) (node (lf 12282405043) (lf 123159664394326) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192721) (lf 698140415009931276) (lf 62128917192721) (lf 62128917192721)) (node (lf 1144046262788341934) (lf 6493992579054663139336) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 237595) (lf 3342703) (lf 8707908146763358076998) (lf 237595)) (node (lf 9076653869361651826838) (lf 8855301933377975222302) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123159665344712) (lf 1130517865612050452) (lf 123159665344712) (lf 123159665344712)) (node (lf 13724936101522781798484) (lf 6493992581253686394892) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 13221798021) (lf 69826975227999) (lf 9076861015148939018260) (lf 13221798021)) (node (lf 1400875) (lf 112159850332176) (lf 1400875) (lf 1400875)) (node (lf 70922862534705) (lf 131953475846196) (lf 70922862534705) (lf 70922862534705)) (node (lf 1990891) (lf 828759098861748272) (lf 1990891) (lf 1990891))) (node (node (lf 95118293049477) (lf 3211535) (lf 8781532974780047196196) (lf 95118293049477)) (node (lf 131403384971407) (lf 112162266251316) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912455598217) (lf 138554572243056) (lf 114912455598217) (lf 114912455598217)) (node (lf 68727060930637) (lf 1044949473161969744) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7674638247921714299016) (lf 3342661) (lf 8781695110963702595632) (lf 7674638247921714299016)) (node (lf 64324987297813) (lf 7527046286976412385308) (lf 64324987297813) (lf 64324987297813)) (node (lf 1080978823225868432) (lf 1130531059214909452) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 70926084186193) (lf 7231916385199915925512) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 86441664369572064459407374) (lf 3187075) (lf 8781713156148537688168) (lf 86441664369572064459407374)) (node (lf 516147) (lf 7084360466799689891884) (lf 516147) (lf 516147)) (node (lf 1826971) (lf 828747553654112278) (lf 1826971) (lf 1826971)) (node (lf 139104664461493) (lf 8707754992490189996044) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 10134610055) (lf 70927023743073) (lf 8560081966206000955414) (lf 10134610055)) (node (lf 90673421184014633310388236) (lf 109961632350236) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 11953940565911115726917) (lf 8855337980866691924032) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 15906676933) (lf 1130537658700693552) (lf 15906676933) (lf 15906676933))) (node (node (lf 9961448974183116652550) (lf 3440927) (lf 9003056033251550101540) (lf 9961448974183116652550)) (node (lf 7583703087) (lf 109964048269376) (lf 7583703087) (lf 7583703087)) (node (lf 59928820162573) (lf 1130485978969063432) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057823949) (lf 1130537662458789992) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10182981059645553156114) (lf 3424597) (lf 8560226100085774745656) (lf 10182981059645553156114)) (node (lf 9002857885867424759972) (lf 112160655638556) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308438262509879316) (lf 1130494775464869902) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507192074449) (lf 8560172030501967134728) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 6510092317) (lf 85771570872336) (lf 6510092317) (lf 6510092317)) (node (lf 1400987) (lf 7822338316140471222316) (lf 1400987) (lf 1400987)) (node (lf 6241755165) (lf 747687700647411739) (lf 6241755165) (lf 6241755165)) (node (lf 16577781975) (lf 6789140487533087719438) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 155659) (lf 2007225) (lf 9445804900524521013262) (lf 155659)) (node (lf 127005875364007) (lf 7526974222785304559632) (lf 127005875364007) (lf 127005875364007)) (node (lf 16980091061) (lf 109962840309806) (lf 16980091061) (lf 16980091061)) (node (lf 15101321431) (lf 1130534359360454692) (lf 15101321431) (lf 15101321431))) (node (node (lf 1006739467) (lf 141304224686305) (lf 7305658340891777351716) (lf 1006739467)) (node (lf 8707709976289488486540) (lf 138549069316126) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1468229559387742214) (lf 139651399532616) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 15638257831) (lf 1153022670079524920) (lf 15638257831) (lf 15638257831))) (node (node (lf 26939175854089) (lf 3506479) (lf 8560226090190170095654) (lf 26939175854089)) (node (lf 132504104607917) (lf 138552156323916) (lf 132504104607917) (lf 132504104607917)) (node (lf 8707800064226900869260) (lf 1071941932593037320) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13503521126143666995246) (lf 1153059509825962102) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 100615985488019) (lf 3211625) (lf 8707908145663846449220) (lf 100615985488019)) (node (lf 135802505339063) (lf 8855211861385427648542) (lf 135802505339063) (lf 135802505339063)) (node (lf 14430036119) (lf 1153059502846640142) (lf 14430036119) (lf 14430036119)) (node (lf 1990771) (lf 8781713103371979554824) (lf 1990771) (lf 1990771)))) (node (node (node (lf 4630618117) (lf 114852675792889672121417788) (lf 9445480644649884631060) (lf 4630618117)) (node (lf 7046750217) (lf 9297933711458680799248) (lf 7046750217) (lf 7046750217)) (node (lf 12953575607) (lf 7379562419573154644020) (lf 12953575607) (lf 12953575607)) (node (lf 843877) (lf 1044926383417786406) (lf 843877) (lf 843877))) (node (node (lf 81000834017453136398098436) (lf 3482023) (lf 9445525689442251440164) (lf 81000834017453136398098436)) (node (lf 91277957943850287122169870) (lf 100067235512366) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 57729796874249) (lf 9298167931624653324364) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175145161) (lf 1153059506470518852) (lf 16175145161) (lf 16175145161))) (node (node (lf 79724190736521) (lf 3522875) (lf 8781532981377116962864) (lf 79724190736521)) (node (lf 16308953267) (lf 131956428636256) (lf 16308953267) (lf 16308953267)) (node (lf 12396716473473078722576) (lf 1130494775330652172) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 70926084202605) (lf 8707601867903835865096) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1269907) (lf 3482023) (lf 9076861042636729712710) (lf 1269907)) (node (lf 3825655861) (lf 117658348077086) (lf 3825655861) (lf 3825655861)) (node (lf 778323) (lf 1130533258775068692) (lf 778323) (lf 778323)) (node (lf 13724936101521842143284) (lf 7674584201973245181964) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 2617319431) (lf 115457138711704186097745982) (lf 6125057705276382412822) (lf 2617319431)) (node (lf 15772000427) (lf 131951059927056) (lf 15772000427) (lf 15772000427)) (node (lf 106115691389105) (lf 9298122882434240004148) (lf 106115691389105) (lf 106115691389105)) (node (lf 7852597349) (lf 891809493645049904) (lf 7852597349) (lf 7852597349))) (node (node (lf 7526974222789667537028) (lf 3457297) (lf 8707755005684329529380) (lf 7526974222789667537028)) (node (lf 8781505959783715651750) (lf 131953475846196) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15638077641) (lf 9371909876321398472788) (lf 15638077641) (lf 15638077641)) (node (lf 68726792233005) (lf 1071971070926241872) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1204243) (lf 3260743) (lf 9445795912016963928112) (lf 1204243)) (node (lf 101716973740197) (lf 7084360458003596869660) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839167571) (lf 1130534357749841932) (lf 5839167571) (lf 5839167571)) (node (lf 70926084153393) (lf 8707655911099364409352) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 999886538786652302) (lf 3416479) (lf 9076870070726705397868) (lf 999886538786652302)) (node (lf 1564861) (lf 8264952087519248678956) (lf 1564861) (lf 1564861)) (node (lf 2056395) (lf 891797948437413910) (lf 2056395) (lf 2056395)) (node (lf 69826975031351) (lf 9445669791436188024844) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 13355901063) (lf 70926889525313) (lf 7305793441184017317910) (lf 13355901063)) (node (lf 97318390292645) (lf 117658213859356) (lf 97318390292645) (lf 97318390292645)) (node (lf 125907840344261) (lf 9371864829330008408128) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 1153059505128341552) (lf 15369543845) (lf 15369543845))) (node (node (lf 87420906365063) (lf 3211553) (lf 9445795905419894161444) (lf 87420906365063)) (node (lf 3288702993) (lf 117660629778496) (lf 3288702993) (lf 3288702993)) (node (lf 100344827939109294114897932) (lf 747682759421771784) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057627309) (lf 1153059508886437992) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117110136283283) (lf 3490135) (lf 8781695115361749106744) (lf 117110136283283)) (node (lf 9002857885867424645268) (lf 123155772080156) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 117112149942421) (lf 1130504671069667342) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507191877809) (lf 7674737322161552801800) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1297089473536032784) (lf 98965710602256) (lf 1297089473536032784) (lf 1297089473536032784)) (node (lf 1548349) (lf 9298077842039919706156) (lf 1548349) (lf 1548349)) (node (lf 16980386013) (lf 792723704772952100) (lf 16980386013) (lf 16980386013)) (node (lf 140204310323383) (lf 8560027918612425900046) (lf 140204310323383) (lf 140204310323383))))) (node (node (node (node (lf 1204357) (lf 1908921) (lf 9076473705580984451092) (lf 1204357)) (node (lf 126455515504774) (lf 9371648630159615164432) (lf 126455515504774) (lf 126455515504774)) (node (lf 9298023808193998979228) (lf 112161863598126) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 14967038111) (lf 1153059504323035172) (lf 14967038111) (lf 14967038111))) (node (node (lf 11476787339) (lf 17248952513) (lf 8781397866791225835556) (lf 11476787339)) (node (lf 26941189349391) (lf 100067101294636) (lf 26941189349391) (lf 26941189349391)) (node (lf 1035945575462789254) (lf 9298167929425630068808) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16577781959) (lf 936856485035114564) (lf 16577781959) (lf 16577781959))) (node (node (lf 44533509398543) (lf 3506485) (lf 9445777892120896274470) (lf 44533509398543)) (node (lf 1080969475564880044) (lf 1835104) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1712209) (lf 1107970729612066824) (lf 1712209) (lf 1712209)) (node (lf 132507192058031) (lf 8707493781512778776584) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118208171532423) (lf 3195245) (lf 9445795923012080205892) (lf 118208171532423)) (node (lf 100617327796375) (lf 8855220868584682405918) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101255893) (lf 747682760227078164) (lf 15101255893) (lf 15101255893)) (node (lf 16443662515) (lf 9445840926023005159432) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 10000343173) (lf 139104664527037) (lf 7305793440084505690132) (lf 10000343173)) (node (lf 3825508361) (lf 8855220860888101011472) (lf 3825508361) (lf 3825508361)) (node (lf 12819292335) (lf 7527172400960118521908) (lf 12819292335) (lf 12819292335)) (node (lf 942183) (lf 1071947981182058534) (lf 942183) (lf 942183))) (node (node (lf 95118293049483) (lf 3211529) (lf 8560118002699601379364) (lf 95118293049483)) (node (lf 131403519221931) (lf 116559910174766) (lf 131403519221931) (lf 131403519221931)) (node (lf 14027399367) (lf 131955623329876) (lf 14027399367) (lf 14027399367)) (node (lf 16040960235) (lf 1130531063107223622) (lf 16040960235) (lf 16040960235))) (node (node (lf 114908697059465) (lf 3473729) (lf 8707755012281399296048) (lf 114908697059465)) (node (lf 64325255864371) (lf 139654889193596) (lf 64325255864371) (lf 64325255864371)) (node (lf 132506252353741) (lf 1130504670935449612) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856913489) (lf 6789149491433807593480) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 85837127663780156267462668) (lf 3309941) (lf 8707908152260916215888) (lf 85837127663780156267462668)) (node (lf 106115288719541) (lf 139648580960286) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827037) (lf 1130538756333289492) (lf 1827037) (lf 1827037)) (node (lf 139104664576213) (lf 9445480640251838119948) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 4764852231) (lf 9445881521099734106302) (lf 7305649325995941199894) (lf 4764852231)) (node (lf 1417261) (lf 9372026932528314974224) (lf 1417261) (lf 1417261)) (node (lf 869299194305118384) (lf 9372080995515052818484) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315693637) (lf 1044931880975925296) (lf 7315693637) (lf 7315693637))) (node (node (lf 7527046286980976582788) (lf 3277079) (lf 8560226089090658467876) (lf 7527046286980976582788)) (node (lf 8781505959233624260750) (lf 109963377180726) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8560226109437932765320) (lf 9372081028500401651824) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 110016824881924623630434348) (lf 1130538760359821392) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 14161191059) (lf 3457357) (lf 7674728341350577111096) (lf 14161191059)) (node (lf 103916265447589) (lf 9297969746852769595420) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916691) (lf 1130538755796418572) (lf 14295916691) (lf 14295916691)) (node (lf 111225898279995991998988336) (lf 7305739390291907379208) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 2080612369) (lf 3539325) (lf 2080612369) (lf 2080612369)) (node (lf 2056381) (lf 7527136367765052981292) (lf 2056381) (lf 2056381)) (node (lf 6510321749) (lf 1130531059885998102) (lf 6510321749) (lf 6510321749)) (node (lf 13798700558169410289718) (lf 9445795892225754628108) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1140924421) (lf 141304359002353) (lf 8560181045397803286550) (lf 1140924421)) (node (lf 130303739125901) (lf 139648446742556) (lf 130303739125901) (lf 130303739125901)) (node (lf 125907840311429) (lf 138551351017536) (lf 125907840311429) (lf 125907840311429)) (node (lf 7986815079) (lf 1130512370469748792) (lf 7986815079) (lf 7986815079))) (node (node (lf 6420178585566483398790) (lf 3227943) (lf 7674638259462424887334) (lf 6420178585566483398790)) (node (lf 62125695672337) (lf 139650862661696) (lf 62125695672337) (lf 62125695672337)) (node (lf 130305886871749) (lf 828747552714588168) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127393965) (lf 1099008061853302892) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 810733704834072708) (lf 3375457) (lf 9076861034940148318264) (lf 810733704834072708)) (node (lf 65424767508519) (lf 8265096193911231774748) (lf 65424767508519) (lf 65424767508519)) (node (lf 16443416725) (lf 1130512367651176462) (lf 16443416725) (lf 16443416725)) (node (lf 141303419347153) (lf 9076689871766028861448) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 99517413499013) (lf 1179664) (lf 99517413499013) (lf 99517413499013)) (node (lf 4094074925) (lf 138550008840236) (lf 4094074925) (lf 4094074925)) (node (lf 14832803997) (lf 882795697320525860) (lf 14832803997) (lf 14832803997)) (node (lf 2023669) (lf 9076536752677232869390) (lf 2023669) (lf 2023669))))) (node (node (node (node (lf 80273610948740) (lf 2072827) (lf 7231862348601457147924) (lf 80273610948740)) (node (lf 3825524773) (lf 86871082516496) (lf 3825524773) (lf 3825524773)) (node (lf 4362592287) (lf 117659421818926) (lf 4362592287) (lf 4362592287)) (node (lf 8657838161) (lf 828753601303609382) (lf 8657838161) (lf 8657838161))) (node (node (lf 24740957888523) (lf 3162371) (lf 7231916400593078714404) (lf 24740957888523)) (node (lf 61026184060943) (lf 1409068) (lf 61026184060943) (lf 61026184060943)) (node (lf 57729259987013) (lf 131955086458956) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 1062957274601717828) (lf 1908841) (lf 1908841))) (node (node (lf 3288473613) (lf 3473719) (lf 7305739412282139934768) (lf 3288473613)) (node (lf 1080969475564863632) (lf 117661971955796) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 53331750395921) (lf 698136016963354636) (lf 53331750395921) (lf 53331750395921)) (node (lf 1144046262788374758) (lf 8559928836122088685576) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 963857191810515078) (lf 3162479) (lf 8707800060372300988486) (lf 963857191810515078)) (node (lf 7010591510958326464662) (lf 9297969747952281223198) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761481) (lf 882790749048438804) (lf 1761481) (lf 1761481)) (node (lf 2007157) (lf 7674512144379207122956) (lf 2007157) (lf 2007157)))) (node (node (node (lf 11074117765) (lf 9445872513899808129212) (lf 8560181044298291658772) (lf 11074117765)) (node (lf 7046897713) (lf 8855301925681393827856) (lf 7046897713) (lf 7046897713)) (node (lf 17114325167) (lf 9298077846437966217268) (lf 17114325167) (lf 17114325167)) (node (lf 1925349) (lf 1107976778201088038) (lf 1925349) (lf 1925349))) (node (node (lf 112709673787525) (lf 3195149) (lf 7305793448880598712356) (lf 112709673787525)) (node (lf 105015240155279) (lf 139649654702126) (lf 105015240155279) (lf 105015240155279)) (node (lf 13490512009) (lf 139652339056726) (lf 13490512009) (lf 13490512009)) (node (lf 16040943787) (lf 1130534361642156102) (lf 16040943787) (lf 16040943787))) (node (node (lf 114910844559501) (lf 3195205) (lf 8560226095687728234544) (lf 114910844559501)) (node (lf 31339638464533) (lf 86871887822876) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085524113) (lf 1130512367516958732) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856716849) (lf 8781397851398063046664) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 990895282651873420) (lf 3277175) (lf 8781713142954398154832) (lf 990895282651873420)) (node (lf 105565532897460) (lf 9372026940224896368670) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810587) (lf 747682760361295894) (lf 1810587) (lf 1810587)) (node (lf 16980549813) (lf 8707655913298387664908) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 9597689991) (lf 2105473) (lf 9002749780780306956310) (lf 9597689991)) (node (lf 59926672416781) (lf 95667980976156) (lf 59926672416781) (lf 59926672416781)) (node (lf 1153027620231119024) (lf 131953610063926) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443580645) (lf 1130533260654116912) (lf 16443580645) (lf 16443580645))) (node (node (lf 25840603750411) (lf 3490077) (lf 9076734923155465437220) (lf 25840603750411)) (node (lf 26941189365777) (lf 117659958689846) (lf 26941189365777) (lf 26941189365777)) (node (lf 1679437) (lf 1130481580922486792) (lf 1679437) (lf 1679437)) (node (lf 132507057873069) (lf 1130533264412213352) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7748434236364146507923) (lf 3244369) (lf 7674737348549831868472) (lf 7748434236364146507923)) (node (lf 134702591025301) (lf 8855301932278463594524) (lf 134702591025301) (lf 134702591025301)) (node (lf 1744981) (lf 698140415144149006) (lf 1744981) (lf 1744981)) (node (lf 141303419363565) (lf 8781478916191355863048) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 6509813777) (lf 3441023) (lf 6509813777) (lf 6509813777)) (node (lf 2056383) (lf 7527172396562072010796) (lf 2056383) (lf 2056383)) (node (lf 6241820749) (lf 1130534358420930582) (lf 6241820749) (lf 6241820749)) (node (lf 16577880247) (lf 6493929531958414721038) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 110510650499207) (lf 17249067233) (lf 8707908120375079010326) (lf 110510650499207)) (node (lf 103915728511117) (lf 100066161770526) (lf 103915728511117) (lf 103915728511117)) (node (lf 1026937276696404100) (lf 9372026958916594040896) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7449927751) (lf 1130531062167699512) (lf 7449927751) (lf 7449927751))) (node (node (lf 783713206245908614) (lf 3375405) (lf 7674674288259443916838) (lf 783713206245908614)) (node (lf 62126769446929) (lf 117661166649416) (lf 62126769446929) (lf 62126769446929)) (node (lf 130306155323589) (lf 891797947497889800) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298240007368015970476) (lf 1153059509154873452) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 954862087519248516) (lf 3514795) (lf 8707755023276515573828) (lf 954862087519248516)) (node (lf 93694038668630720082395158) (lf 9298239962830412316700) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426780905495) (lf 1130531059349127182) (lf 65426780905495) (lf 65426780905495)) (node (lf 132506789224625) (lf 8781587002582412951560) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 125356406571173) (lf 131951059927056) (lf 125356406571173) (lf 125356406571173)) (node (lf 8389107757) (lf 9371909854331165917228) (lf 8389107757) (lf 8389107757)) (node (lf 9298167940976408625308) (lf 1130517866685792292) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17249001657) (lf 8781442890692871716878) (lf 17249001657) (lf 17249001657)))))) (node (node (node (node (node (lf 90117) (lf 17248985273) (lf 8707908115977032499214) (lf 90117)) (node (lf 3691372583) (lf 6420169578360718196752) (lf 3691372583) (lf 3691372583)) (node (lf 16980123837) (lf 105564793733166) (lf 16980123837) (lf 16980123837)) (node (lf 8523604055) (lf 1071946878649925659) (lf 8523604055) (lf 8523604055))) (node (node (lf 109960357789828) (lf 17249050865) (lf 6494001601647080685604) (lf 109960357789828)) (node (lf 6936768500368374268044) (lf 117658348077086) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1468220762355195910) (lf 9371864833728054919240) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16040927463) (lf 1130537659237564472) (lf 16040927463) (lf 16040927463))) (node (node (lf 26939175854093) (lf 3359023) (lf 8560172046994641551398) (lf 26939175854093)) (node (lf 132504104607919) (lf 116561923440716) (lf 132504104607919) (lf 132504104607919)) (node (lf 130305886822541) (lf 1130531058946473992) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856897071) (lf 1153059509289091182) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10256777031044682629126) (lf 3309923) (lf 8781587035567761784900) (lf 10256777031044682629126)) (node (lf 101717107957911) (lf 7527046288075924013086) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967038151) (lf 1130537656418992142) (lf 14967038151) (lf 14967038151)) (node (lf 9445818464107209818288) (lf 9003056017858387312648) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 4630585349) (lf 70926889558125) (lf 6789149498030877360148) (lf 4630585349)) (node (lf 7046832167) (lf 7527046280379342618640) (lf 7046832167) (lf 7046832167)) (node (lf 4228243487) (lf 9371909855430677545006) (lf 4228243487) (lf 4228243487)) (node (lf 17248821469) (lf 1130512369261789222) (lf 17248821469) (lf 17248821469))) (node (node (lf 80999653353768227677749252) (lf 3293443) (lf 8781442902787499622436) (lf 80999653353768227677749252)) (node (lf 91276186993368266130636814) (lf 138550008840236) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57729796874309) (lf 9298122895628379537484) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789404873) (lf 1130537660042870852) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 44533509398537) (lf 3391803) (lf 7305793455477668479024) (lf 44533509398537)) (node (lf 12148170899) (lf 131955757547606) (lf 12148170899) (lf 12148170899)) (node (lf 12396644407632368042000) (lf 738675560435449868) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1144045712696983726) (lf 6789140484234552836104) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 253979) (lf 3375473) (lf 8781695123058330501190) (lf 253979)) (node (lf 9076653868811560468630) (lf 8855337962174994251806) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778333) (lf 1044920335634071572) (lf 778333) (lf 778333)) (node (lf 13724936101522781798452) (lf 6789140486433576091660) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 1105927) (lf 115457138711704186634747998) (lf 9445795896623801139220) (lf 1105927)) (node (lf 3154485291) (lf 8855355968876922372112) (lf 3154485291) (lf 3154485291)) (node (lf 8657575993) (lf 138550545711156) (lf 8657575993) (lf 8657575993)) (node (lf 133056612319460) (lf 1130504673351368752) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 112710479093893) (lf 3244303) (lf 9445615761434799013924) (lf 112710479093893)) (node (lf 131404458746023) (lf 1474612) (lf 131404458746023) (lf 131404458746023)) (node (lf 15638012101) (lf 139654083887216) (lf 15638012101) (lf 15638012101)) (node (lf 68727060930605) (lf 1130531063778312272) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 936845489248256140) (lf 3162439) (lf 9445777897618454413360) (lf 936845489248256140)) (node (lf 93089501971846011145191444) (lf 94568469331996) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1080987069898653840) (lf 1062934733606715404) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 70926084186161) (lf 7305703361494888349704) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 105014031999119) (lf 3219847) (lf 9076861061328427384936) (lf 105014031999119)) (node (lf 516139) (lf 7527082324569524437036) (lf 516139) (lf 516139)) (node (lf 1728715) (lf 1130504671606538262) (lf 1728715) (lf 1728715)) (node (lf 9298262528114529304756) (lf 8707800028486463782924) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 11208351879) (lf 70927023743041) (lf 8781442895090918227990) (lf 11208351879)) (node (lf 90673421238059478307651596) (lf 112160655638556) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 11953868503918762827780) (lf 9298059838636526469184) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 15906676901) (lf 1107982275759226928) (lf 15906676901) (lf 15906676901))) (node (node (lf 9961448981879765196806) (lf 3473695) (lf 9076843009546522525732) (lf 9961448981879765196806)) (node (lf 62126769446959) (lf 112163071557696) (lf 62126769446959) (lf 62126769446959)) (node (lf 59928551661581) (lf 738675560167014408) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823917) (lf 1108013062084804712) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10182981059645553156100) (lf 3490133) (lf 8707800052675719594040) (lf 10182981059645553156100)) (node (lf 9002857885867424759956) (lf 7822338307344378200092) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308438262509764628) (lf 792718756098211854) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 132507192074417) (lf 8707745983091911983112) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6510092305) (lf 86871082516496) (lf 6510092305) (lf 6510092305)) (node (lf 2056363) (lf 7896125292435443646508) (lf 2056363) (lf 2056363)) (node (lf 8389369885) (lf 747687708499165220) (lf 8389369885) (lf 8389369885)) (node (lf 16577781943) (lf 7231862345302922264590) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1161938600137375748) (lf 2105577) (lf 6051207677487115059220) (lf 1161938600137375748)) (node (lf 127005338427527) (lf 85771570872336) (lf 127005338427527) (lf 127005338427527)) (node (lf 12684992669) (lf 7822320302841473335342) (lf 12684992669) (lf 12684992669)) (node (lf 17114603743) (lf 1130537657895387172) (lf 17114603743) (lf 17114603743))) (node (node (lf 9597722763) (lf 141304224686273) (lf 7674593222366639472676) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 139648580960286) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 126458200129735) (lf 8855401035659521736776) (lf 126458200129735) (lf 126458200129735)) (node (lf 16577847527) (lf 1153059505665212472) (lf 16577847527) (lf 16577847527))) (node (node (lf 44531361898505) (lf 3391797) (lf 8707800042780114944038) (lf 44531361898505)) (node (lf 132503030833297) (lf 139651667968076) (lf 132503030833297) (lf 132503030833297)) (node (lf 8707854109071898132620) (lf 1130534357481406472) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203907735787) (lf 6493884492663606050824) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 118208171532435) (lf 3228009) (lf 9076843027138708570180) (lf 118208171532435)) (node (lf 101717107859607) (lf 9371720695450234617886) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164759) (lf 698140415546802196) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986913395) (lf 9076861008551869251592) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 4630683653) (lf 114852565098911132447113276) (lf 8781442893991406600212) (lf 4630683653)) (node (lf 3825606693) (lf 7084333429808762830864) (lf 3825606693) (lf 3825606693)) (node (lf 12953575599) (lf 105565196386356) (lf 12953575599) (lf 12953575599)) (node (lf 876645) (lf 1130531060959739942) (lf 876645) (lf 876645))) (node (node (lf 86321394720907) (lf 3514795) (lf 7231952429390097743908) (lf 86321394720907)) (node (lf 91277957943850287122137102) (lf 105564793733166) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912455614661) (lf 9298239989218691383372) (lf 114912455614661) (lf 114912455614661)) (node (lf 1080992019110461640) (lf 936857584546742342) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 97316511015053) (lf 3350935) (lf 9445615768031868780592) (lf 97316511015053)) (node (lf 1089971177462849682) (lf 138553498501216) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 101553901350691461164236816) (lf 792718755963994124) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129856946257) (lf 9002749773083725561864) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1269899) (lf 3178869) (lf 9445795924111591833670) (lf 1269899)) (node (lf 4362543159) (lf 123155906297886) (lf 4362543159) (lf 4362543159)) (node (lf 778315) (lf 1071938083429924884) (lf 778315) (lf 778315)) (node (lf 16980549875) (lf 8560027917512914272268) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 4764803079) (lf 115457101795695841518534718) (lf 6493992586751244533782) (lf 4764803079)) (node (lf 11745452171) (lf 138548129792016) (lf 11745452171) (lf 11745452171)) (node (lf 106115557171377) (lf 9371909858729212428340) (lf 106115557171377) (lf 106115557171377)) (node (lf 7047258181) (lf 1130512369932877872) (lf 7047258181) (lf 7047258181))) (node (node (lf 7527046280383705464964) (lf 3277077) (lf 8781541981979301953572) (lf 7527046280383705464964)) (node (lf 8781442908838841073806) (lf 138550545711156) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027399305) (lf 9298239994716249522262) (lf 14027399305) (lf 14027399305)) (node (lf 110016824881924623630630988) (lf 1130534362313244752) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1543675923) (lf 3293511) (lf 9445804919216218685488) (lf 1543675923)) (node (lf 101716973740181) (lf 7379508363183486566428) (lf 101716973740181) (lf 101716973740181)) (node (lf 7718232147) (lf 1098963530625744908) (lf 7718232147) (lf 7718232147)) (node (lf 62129454063665) (lf 9002803816279254106120) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 999903581552459926) (lf 3441021) (lf 9445804952201567518828) (lf 999903581552459926)) (node (lf 1548467) (lf 8855247897879028072492) (lf 1548467) (lf 1548467)) (node (lf 1663131) (lf 1130512368188047382) (lf 1663131) (lf 1663131)) (node (lf 13798732086116386390102) (lf 8707908114877520871436) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 13356032135) (lf 70926889394241) (lf 7674728322658879438870) (lf 13356032135)) (node (lf 97318390292621) (lf 123155772080156) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713432342661) (lf 116561118134336) (lf 112713432342661) (lf 112713432342661)) (node (lf 9003074085041038983332) (lf 882806692436803640) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 96217938927759) (lf 3277089) (lf 9445804912619148918820) (lf 96217938927759)) (node (lf 7583703085) (lf 123158187999296) (lf 7583703085) (lf 7583703085)) (node (lf 114912724082885) (lf 1130494775062216712) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127590605) (lf 1071986461069115419) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 99516339626117) (lf 3539287) (lf 9003056044246666379320) (lf 99516339626117)) (node (lf 1499191) (lf 131951865233436) (lf 1499191) (lf 1499191)) (node (lf 14832803989) (lf 882790748645785614) (lf 14832803989) (lf 14832803989)) (node (lf 141303419347177) (lf 8560181037701221892104) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1351717) (lf 100065222246416) (lf 1351717) (lf 1351717)) (node (lf 4362575925) (lf 117659287601196) (lf 4362575925) (lf 4362575925)) (node (lf 15101304989) (lf 1130500274499485732) (lf 15101304989) (lf 15101304989)) (node (lf 9372058511608756486326) (lf 8707601871202370748430) (lf 9372058511608756486326) (lf 9372058511608756486326))))) (node (node (node (node (lf 1138823) (lf 1153056760913526968) (lf 6125057704176870785044) (lf 1138823)) (node (lf 126456052375686) (lf 6420178585559972954128) (lf 126456052375686) (lf 126456052375686)) (node (lf 1564735) (lf 8855355985369596788782) (lf 1564735) (lf 1564735)) (node (lf 17114587295) (lf 792724797103849499) (lf 17114587295) (lf 17114587295))) (node (node (lf 13624270987) (lf 17248821441) (lf 9002758795676143108132) (lf 13624270987)) (node (lf 34637904994343) (lf 105564659515436) (lf 34637904994343) (lf 34637904994343)) (node (lf 126458200121478) (lf 9298239987019668127816) (lf 126458200121478) (lf 126458200121478)) (node (lf 16577781927) (lf 1130517868833275972) (lf 16577781927) (lf 16577781927))) (node (node (lf 1140957193) (lf 3359031) (lf 9076861025044543668262) (lf 1140957193)) (node (lf 1080961229026328720) (lf 1966192) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53331750395977) (lf 1130538755527983112) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735727) (lf 6051171642093026263048) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 118209782210711) (lf 3244397) (lf 9445804930211334963268) (lf 118209782210711)) (node (lf 135801968418967) (lf 7084360459103108497438) (lf 135801968418967) (lf 135801968418967)) (node (lf 1761493) (lf 792718756500865044) (lf 1761493) (lf 1761493)) (node (lf 16577880275) (lf 6051171644292049518604) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 11074084997) (lf 9445872513900345131228) (lf 7674728321559367811092) (lf 11074084997)) (node (lf 7046897701) (lf 7084360451406527102992) (lf 7046897701) (lf 7046897701)) (node (lf 12819292319) (lf 109963242962996) (lf 12819292319) (lf 12819292319)) (node (lf 942187) (lf 1130534359494672422) (lf 942187) (lf 942187))) (node (node (lf 112710479093899) (lf 3227913) (lf 8707691955289546227748) (lf 112710479093899)) (node (lf 105015240155303) (lf 117659421818926) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107132035271) (lf 139652204838996) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726091) (lf 1062958374113345606) (lf 15906726091) (lf 15906726091))) (node (node (lf 114910844559503) (lf 3522881) (lf 8781541988576371720240) (lf 114910844559503)) (node (lf 29140480991253) (lf 6641539521041959993372) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085556881) (lf 882790748511567884) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856913457) (lf 7674593206973476683784) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 846763051944411276) (lf 3162487) (lf 8781695128555888640080) (lf 846763051944411276)) (node (lf 12416639157) (lf 9298113863140357341214) (lf 12416639157) (lf 12416639157)) (node (lf 1810643) (lf 1153002877058244628) (lf 1810643) (lf 1810643)) (node (lf 139104664576181) (lf 6789194529629104635916) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 2617434119) (lf 9445881521099733975230) (lf 7674584207470803320854) (lf 2617434119)) (node (lf 24741897609229) (lf 9372080975723843518480) (lf 24741897609229) (lf 24741897609229)) (node (lf 9445602264933595545776) (lf 9371810780636921724982) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7852564549) (lf 1130531061630828592) (lf 7852564549) (lf 7852564549))) (node (node (lf 1171471) (lf 3326231) (lf 8707800041680603316260) (lf 1171471)) (node (lf 1450033) (lf 112162400469046) (lf 1450033) (lf 1450033)) (node (lf 15772262603) (lf 698134917183275016) (lf 15772262603) (lf 15772262603)) (node (lf 110016824881924623227781164) (lf 1153035864219058256) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 12013723795) (lf 3490125) (lf 8560172056890246201400) (lf 12013723795)) (node (lf 103916265447573) (lf 9371756723147742019612) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309215443) (lf 1153006726154289164) (lf 16309215443) (lf 16309215443)) (node (lf 111225898279995991730552880) (lf 7674674271766769500168) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 4362330141) (lf 3359103) (lf 4362330141) (lf 4362330141)) (node (lf 1564851) (lf 105564659515436) (lf 1564851) (lf 1564851)) (node (lf 6510321741) (lf 1062934734277804054) (lf 6510321741) (lf 6510321741)) (node (lf 13798732086115580952630) (lf 9445804899425009385484) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 4899020805) (lf 141304359002337) (lf 8560226081394077073430) (lf 4899020805)) (node (lf 103915728511141) (lf 94568603549726) (lf 103915728511141) (lf 103915728511141)) (node (lf 1026937276964864197) (lf 139650862661696) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7047274567) (lf 936849887965347896) (lf 7047274567) (lf 7047274567))) (node (node (lf 711647915559436422) (lf 3260711) (lf 8560081975002093977638) (lf 711647915559436422)) (node (lf 4362477585) (lf 112163608428616) (lf 4362477585) (lf 4362477585)) (node (lf 112713566560397) (lf 1130504670667014152) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007368016167116) (lf 1130537662727225452) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 954848892909928580) (lf 3408225) (lf 9445804923614265196600) (lf 954848892909928580)) (node (lf 65424767508503) (lf 8855392004271011168284) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704470204565) (lf 936833944174329870) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419347121) (lf 9445624753240890982408) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 125906229502117) (lf 116557896908816) (lf 125906229502117) (lf 125906229502117)) (node (lf 4094074909) (lf 139649520484396) (lf 4094074909) (lf 4094074909)) (node (lf 16980353229) (lf 891802896575283236) (lf 16980353229) (lf 16980353229)) (node (lf 16577896633) (lf 9445471634152094990350) (lf 16577896633) (lf 16577896633))))) (node (node (node (node (lf 1089541) (lf 2089211) (lf 7305649324896429572116) (lf 1089541)) (node (lf 2617548809) (lf 8264852992934283558928) (lf 2617548809) (lf 2617548809)) (node (lf 8523358271) (lf 123156980039726) (lf 8523358271) (lf 8523358271)) (node (lf 12987084341976450695248) (lf 1130504672680280102) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 24740957921293) (lf 3187075) (lf 7305703376888051138596) (lf 24740957921293)) (node (lf 25841409253391) (lf 116559775957036) (lf 25841409253391) (lf 25841409253391)) (node (lf 40136939708425) (lf 138552156323916) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258185) (lf 1130533261996294212) (lf 7047258185) (lf 7047258185))) (node (node (lf 5435957261) (lf 3506487) (lf 7674674293757002055728) (lf 5435957261)) (node (lf 3691421747) (lf 131955623329876) (lf 3691421747) (lf 3691421747)) (node (lf 62127843418129) (lf 1130481581190922252) (lf 62127843418129) (lf 62127843418129)) (node (lf 9372026984762366017710) (lf 8707502788712033533960) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 963870386419851410) (lf 3244399) (lf 8781587036667273412678) (lf 963870386419851410)) (node (lf 9076653869361651925158) (lf 9371756724247253647390) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843413) (lf 891797948303196180) (lf 1843413) (lf 1843413)) (node (lf 68727329415253) (lf 6051207673089068548108) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 13221601413) (lf 9335178535360133824700) (lf 8707754996888236507156) (lf 13221601413)) (node (lf 7046832137) (lf 9298023783451228373008) (lf 7046832137) (lf 7046832137)) (node (lf 17114325151) (lf 116560312827956) (lf 17114325151) (lf 17114325151)) (node (lf 1990885) (lf 1130538757541249062) (lf 1990885) (lf 1990885))) (node (node (lf 95118293082253) (lf 3244301) (lf 7674728330355460833316) (lf 95118293082253)) (node (lf 131404458762415) (lf 100067638165556) (lf 131404458762415) (lf 131404458762415)) (node (lf 128106595147913) (lf 131956428636256) (lf 128106595147913) (lf 128106595147913)) (node (lf 9224444023324234301610) (lf 1130537660177088582) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114910844559497) (lf 3227973) (lf 8707800048277673082928) (lf 114910844559497)) (node (lf 64325255864357) (lf 8855148809891132719132) (lf 64325255864357) (lf 64325255864357)) (node (lf 132505178546321) (lf 936833944040112140) (lf 132505178546321) (lf 132505178546321)) (node (lf 70926084186217) (lf 9002758780282980319240) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 8117414155484147122316) (lf 3309943) (lf 9076861048134287851600) (lf 8117414155484147122316)) (node (lf 516157) (lf 9372080983420424912926) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 1130494776001740822) (lf 1827027) (lf 1827027)) (node (lf 16443547829) (lf 9445525676248111906828) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 10134560903) (lf 70927023841393) (lf 9445471638550141501462) (lf 10134560903)) (node (lf 59926403915789) (lf 98966515908636) (lf 59926403915789) (lf 59926403915789)) (node (lf 1153027620096901296) (lf 139650191573046) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15638241477) (lf 1071953478740197424) (lf 15638241477) (lf 15638241477))) (node (node (lf 25840603750407) (lf 3522845) (lf 9445669804630327558180) (lf 25840603750407)) (node (lf 62125695688749) (lf 131953610063926) (lf 62125695688749) (lf 62125695688749)) (node (lf 44535388921869) (lf 698139315229851656) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104127639757) (lf 1071984265065775208) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1220629) (lf 3342673) (lf 8560181064089500958776) (lf 1220629)) (node (lf 103915996881045) (lf 9298023790048298139676) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327135043605) (lf 1130485979371716622) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107217) (lf 9445561702846107680776) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 6510092319) (lf 3473791) (lf 6510092319) (lf 6510092319)) (node (lf 1466539) (lf 109962706092076) (lf 1466539) (lf 1466539)) (node (lf 8389369941) (lf 1130537656955863062) (lf 8389369941) (lf 8389369941)) (node (lf 17114783975) (lf 6789077437138304417806) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 110510650499205) (lf 17249067201) (lf 9076861016248450646038) (lf 110510650499205)) (node (lf 130304007577741) (lf 105563719991326) (lf 130304007577741) (lf 130304007577741)) (node (lf 1026937276964839556) (lf 9372081002112122585152) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7449927719) (lf 1062950677531951160) (lf 7449927719) (lf 7449927719))) (node (node (lf 783713206178758790) (lf 3391789) (lf 8560118003799113007142) (lf 783713206178758790)) (node (lf 106114751783085) (lf 131954818023496) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724033677) (lf 1130512367248523272) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298226494919463764140) (lf 1130537662861443182) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1237015) (lf 3539297) (lf 8781541999571487998020) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 9372026939125384740892) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104422856248672278) (lf 1062934733740933134) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303419117745) (lf 9076734907762302648328) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 125355869642884) (lf 138548129792016) (lf 125355869642884) (lf 125355869642884)) (node (lf 8389107741) (lf 8855446056262632734764) (lf 8389107741) (lf 8389107741)) (node (lf 1826911) (lf 1044925283906158628) (lf 1826911) (lf 1826911)) (node (lf 2023657) (lf 8560117990604973473806) (lf 2023657) (lf 2023657)))))) (node (node (node (node (node (lf 155653) (lf 2007273) (lf 9076861011850404134926) (lf 155653)) (node (lf 10847144912193109417990) (lf 6641530507245635469328) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12685058221) (lf 8855301942174068244526) (lf 12685058221) (lf 12685058221)) (node (lf 6376054815) (lf 1071946881670430756) (lf 6376054815) (lf 6376054815))) (node (node (lf 109960827576454) (lf 17249050849) (lf 6789149506826970382372) (lf 109960827576454)) (node (lf 8707709976289488486564) (lf 123155906297886) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1468229558448218118) (lf 117661166649416) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 16577798375) (lf 1107986673805738040) (lf 16577798375) (lf 16577798375))) (node (node (lf 44531361898509) (lf 3408175) (lf 7674737338654227218470) (lf 44531361898509)) (node (lf 132503030849681) (lf 117661435084876) (lf 132503030849681) (lf 132503030849681)) (node (lf 8707854109071898132676) (lf 1062934733338279944) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826572574767) (lf 1130538762775740532) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10256777044238822162438) (lf 3342691) (lf 9076734940747651481668) (lf 10256777044238822162438)) (node (lf 135802102669491) (lf 94568603549726) (lf 135802102669491) (lf 135802102669491)) (node (lf 14967038103) (lf 1130538755930636302) (lf 14967038103) (lf 14967038103)) (node (lf 9445818464106941382832) (lf 9076842994153359736840) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 1409392645) (lf 114852675792889672658419772) (lf 7674593213570546450452) (lf 1409392645)) (node (lf 3825524745) (lf 94567664025616) (lf 3825524745) (lf 3825524745)) (node (lf 8523341871) (lf 7527091336166825705524) (lf 8523341871) (lf 8523341871)) (node (lf 17248821457) (lf 936839992360697894) (lf 17248821457) (lf 17248821457))) (node (node (lf 81000833945388945089052676) (lf 3318163) (lf 9002803831672416895012) (lf 81000833945388945089052676)) (node (lf 91277957943850287122169894) (lf 139649520484396) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535120437257) (lf 9371909871923351961676) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257865) (lf 1130538759554515012) (lf 15638257865) (lf 15638257865))) (node (node (lf 5436219409) (lf 3440955) (lf 7674728336952530599984) (lf 5436219409)) (node (lf 16308936883) (lf 138552827412566) (lf 16308936883) (lf 16308936883)) (node (lf 12396716465226405969936) (lf 1130493675819008012) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1974385) (lf 7674584199774221926408) (lf 1974385) (lf 1974385))) (node (node (lf 1286299) (lf 3408241) (lf 9076843028238220197958) (lf 1286299)) (node (lf 1515577) (lf 112160789856286) (lf 1515577) (lf 1515577)) (node (lf 761931) (lf 1130531059751780372) (lf 761931) (lf 761931)) (node (lf 13724936101522781667380) (lf 7231862344203410636812) (lf 13724936101522781667380) (lf 13724936101522781667380)))) (node (node (node (lf 1006706695) (lf 115457138711704186634747966) (lf 9445804903823055896596) (lf 1006706695)) (node (lf 11745468587) (lf 9298077826646756917264) (lf 11745468587) (lf 11745468587)) (node (lf 8657575985) (lf 139650057355316) (lf 8657575985) (lf 8657575985)) (node (lf 1876069) (lf 882802294390292528) (lf 1876069) (lf 1876069))) (node (node (lf 112711552966797) (lf 3260687) (lf 7674737337554715590692) (lf 112711552966797)) (node (lf 131403384938639) (lf 116560312827956) (lf 131403384938639) (lf 131403384938639)) (node (lf 13490495625) (lf 139654889193596) (lf 13490495625) (lf 13490495625)) (node (lf 62129722466349) (lf 1062963871671484496) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 936845489248256136) (lf 3211591) (lf 8781713125362212110384) (lf 936845489248256136)) (node (lf 93091568025198314593337380) (lf 95667980976156) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1080987069898621072) (lf 1130533258238197772) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 62129722499121) (lf 7674638242969750470664) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 122606218043535) (lf 3375485) (lf 9445795942803289505896) (lf 122606218043535)) (node (lf 417835) (lf 98967589650476) (lf 417835) (lf 417835)) (node (lf 2056403) (lf 882790749182656534) (lf 2056403) (lf 2056403)) (node (lf 2023543) (lf 8781587004781436207116) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13355835527) (lf 70927023611969) (lf 9445525681745670045718) (lf 13355835527)) (node (lf 90673421238057828838834188) (lf 1277980) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 11953940561512800755716) (lf 7822338327135587500096) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 16443547845) (lf 1130538758212337712) (lf 16443547845) (lf 16443547845))) (node (node (lf 87420906365067) (lf 3490079) (lf 9445777891021384646692) (lf 87420906365067)) (node (lf 62125695688721) (lf 1572928) (lf 62125695688721) (lf 62125695688721)) (node (lf 100344827885064449117683724) (lf 1130493675550572552) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104396091597) (lf 1130538761970434152) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 99516339626131) (lf 3359063) (lf 8781587028970692018232) (lf 99516339626131)) (node (lf 9002839869819446395028) (lf 8265060165114212745244) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916741) (lf 1130500273023090702) (lf 14295916741) (lf 14295916741)) (node (lf 141303419363537) (lf 9076680864566774104072) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1297071879068286992) (lf 94567664025616) (lf 1297071879068286992) (lf 1297071879068286992)) (node (lf 2056347) (lf 8265060173910305767468) (lf 2056347) (lf 2056347)) (node (lf 15101305045) (lf 1130494776941264932) (lf 15101305045) (lf 15101305045)) (node (lf 16577650871) (lf 7305649321597894688782) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 1106053) (lf 17248886969) (lf 8707538824106122330132) (lf 1106053)) (node (lf 100067236438150) (lf 8264843985735028801552) (lf 100067236438150) (lf 100067236438150)) (node (lf 16980091053) (lf 8855337970971087274030) (lf 16980091053) (lf 16980091053)) (node (lf 15101321375) (lf 1107975678689460260) (lf 15101321375) (lf 15101321375))) (node (node (lf 11476770955) (lf 141304224555201) (lf 8560036937906308562980) (lf 11476770955)) (node (lf 8707709976289488437388) (lf 95669054717996) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 117661167575174) (lf 9298122893429356281928) (lf 117661167575174) (lf 117661167575174)) (node (lf 16040911047) (lf 891820488761327684) (lf 16040911047) (lf 16040911047))) (node (node (lf 3288473615) (lf 3424565) (lf 8707908129171172032550) (lf 3288473615)) (node (lf 132504104607889) (lf 1736788) (lf 132504104607889) (lf 132504104607889)) (node (lf 8707854107422429315212) (lf 1098963530357309448) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192090799) (lf 6789032397843495747592) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118209782145171) (lf 3309929) (lf 9445777908613570691140) (lf 118209782145171)) (node (lf 135802102669479) (lf 7084333437505344225310) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 738675560972320788) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577896691) (lf 9445795890026731372552) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 4630814725) (lf 141304224719085) (lf 8560117993903508357140) (lf 4630814725)) (node (lf 3288637449) (lf 95667175669776) (lf 3288637449) (lf 3288637449)) (node (lf 12953575583) (lf 8855301945472603127860) (lf 12953575583) (lf 12953575583)) (node (lf 942181) (lf 1062940781927301158) (lf 942181) (lf 942181))) (node (node (lf 95117487743115) (lf 3547567) (lf 7305739405685070168100) (lf 95117487743115)) (node (lf 97318524510375) (lf 112161863598126) (lf 97318524510375) (lf 97318524510375)) (node (lf 13490512069) (lf 9372081008709192351820) (lf 13490512069) (lf 13490512069)) (node (lf 1925227) (lf 1130517868967493702) (lf 1925227) (lf 1925227))) (node (node (lf 114908697059469) (lf 3375425) (lf 7674737344151785357360) (lf 114908697059469)) (node (lf 1482805) (lf 138554572243056) (lf 1482805) (lf 1482805)) (node (lf 123709085556937) (lf 1130500272888872972) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856946225) (lf 9445471630853560107016) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1286173) (lf 3195253) (lf 9445804931310846591046) (lf 1286173)) (node (lf 4362543157) (lf 131951999451166) (lf 4362543157) (lf 4362543157)) (node (lf 778267) (lf 1098963531162615828) (lf 778267) (lf 778267)) (node (lf 16443662549) (lf 8781388846397831544844) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1543626759) (lf 141304358953199) (lf 6789140491931134230550) (lf 1543626759)) (node (lf 15772016811) (lf 139647641436176) (lf 15772016811) (lf 15772016811)) (node (lf 141300197728433) (lf 9298239976024551850036) (lf 141300197728433) (lf 141300197728433)) (node (lf 7047258149) (lf 936845489918836784) (lf 7047258149) (lf 7047258149))) (node (node (lf 7527046286980976582794) (lf 3162391) (lf 9076689887159191650340) (lf 7527046286980976582794)) (node (lf 8781505959783715651726) (lf 139650057355316) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128107132035209) (lf 9298240000213807661152) (lf 128107132035209) (lf 128107132035209)) (node (lf 110016824881924623630630956) (lf 1130537660848177232) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10134659219) (lf 3342663) (lf 9445840948013237714992) (lf 10134659219)) (node (lf 99517816152213) (lf 98966515908636) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430150867) (lf 1130537656284774412) (lf 14430150867) (lf 14430150867)) (node (lf 70926083956785) (lf 9445525674049088651272) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 999903581552459918) (lf 3473789) (lf 9076897092324469669996) (lf 999903581552459918)) (node (lf 1548459) (lf 9297969755648862617644) (lf 1548459) (lf 1548459)) (node (lf 9224371956932425629850) (lf 1130517865746268182) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 13798732086116386390070) (lf 8781713105571002810380) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 7305658333200028598407) (lf 70926084087873) (lf 8560172038198548529174) (lf 7305658333200028598407)) (node (lf 130304007577771) (lf 131951865233436) (lf 130304007577771) (lf 130304007577771)) (node (lf 125908377247941) (lf 117660629778496) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 1130511270958104632) (lf 1892455) (lf 1892455))) (node (node (lf 96217938911371) (lf 3162407) (lf 9445840941416167948324) (lf 96217938911371)) (node (lf 35737416605713) (lf 131954281152576) (lf 35737416605713) (lf 35737416605713)) (node (lf 130306155323595) (lf 792718755695558664) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127590573) (lf 1071986464089030764) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117108525670533) (lf 3359067) (lf 9445777902016500924472) (lf 117108525670533)) (node (lf 31339772796967) (lf 138548935098396) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443416773) (lf 1130511268139532302) (lf 16443416773) (lf 16443416773)) (node (lf 132507057856721) (lf 8707754990291166740488) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3557138469) (lf 105562780467216) (lf 3557138469) (lf 3557138469)) (node (lf 4362575917) (lf 123156845821996) (lf 4362575917) (lf 4362575917)) (node (lf 14832804045) (lf 828752501791981604) (lf 14832804045) (lf 14832804045)) (node (lf 17249001717) (lf 8781388847497343172622) (lf 17249001717) (lf 17249001717))))) (node (node (node (node (lf 1204359) (lf 1024123) (lf 6493992585651732906004) (lf 1204359)) (node (lf 1035927981531652230) (lf 6641539514444890226704) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 4362592311) (lf 9371864819434403758126) (lf 4362592311) (lf 4362592311)) (node (lf 1144037465621446814) (lf 792724804284579878) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 7453250302387237781643) (lf 141303419248833) (lf 9445480653445977653284) (lf 7453250302387237781643)) (node (lf 26941189316623) (lf 109962706092076) (lf 26941189316623) (lf 26941189316623)) (node (lf 1646665) (lf 9372026963314640552008) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 1044942876092203076) (lf 15503777959) (lf 15503777959))) (node (node (lf 26939175837705) (lf 3408183) (lf 9445804913718660546598) (lf 26939175837705)) (node (lf 8855301943827497320592) (lf 2064508) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 62127843418185) (lf 1153006725885853704) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203773485231) (lf 6124958618387998687240) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 118209782145159) (lf 3260781) (lf 9445840959008353992772) (lf 118209782145159)) (node (lf 105015642742935) (lf 98966650126366) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101255881) (lf 828747553519894548) (lf 15101255881) (lf 15101255881)) (node (lf 16577880243) (lf 8707502790911056789516) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13221568645) (lf 9445872513900345131196) (lf 8560172037099036901396) (lf 13221568645)) (node (lf 7046733833) (lf 9371756716550672252944) (lf 7046733833) (lf 7046733833)) (node (lf 17114325175) (lf 8265042163909842763828) (lf 17114325175) (lf 17114325175)) (node (lf 1594336947366314084) (lf 1098969578946330662) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 86321394720901) (lf 3326217) (lf 8781478931584518651940) (lf 86321394720901)) (node (lf 97318524477583) (lf 131953073193006) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912455614601) (lf 131955757547606) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726059) (lf 1130533262130511942) (lf 15906726059) (lf 15906726059))) (node (node (lf 97316510998665) (lf 3547567) (lf 9002902917461288992816) (lf 97316510998665)) (node (lf 64324987412517) (lf 7084261378811794538524) (lf 64324987412517) (lf 64324987412517)) (node (lf 132505178579089) (lf 1130511268005314572) (lf 132505178579089) (lf 132505178579089)) (node (lf 70926084202577) (lf 8560036922513145774088) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 990878240020267148) (lf 3211639) (lf 9076843033735778336848) (lf 990878240020267148)) (node (lf 12953526455) (lf 9371909846634584522782) (lf 12953526455) (lf 12953526455)) (node (lf 1810635) (lf 1153059503249293332) (lf 1810635) (lf 1810635)) (node (lf 16980549861) (lf 7305703363693911605260) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 4764917767) (lf 9445881521099197104318) (lf 8560027923010472411158) (lf 4764917767)) (node (lf 26941055082509) (lf 86871887822876) (lf 26941055082509) (lf 26941055082509)) (node (lf 1153027620231151800) (lf 9298059833138968330294) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778560549) (lf 1062946276330831899) (lf 6778560549) (lf 6778560549))) (node (node (lf 17043571204107) (lf 3440925) (lf 8781587017975575740452) (lf 17043571204107)) (node (lf 3288719405) (lf 1490998) (lf 3288719405) (lf 3288719405)) (node (lf 13758980235) (lf 1130480481410842632) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091627) (lf 1153059507275825232) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14161207443) (lf 3178833) (lf 8781532985775163473976) (lf 14161207443)) (node (lf 101716973625493) (lf 7527136358968959959068) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 1152998479011733516) (lf 14430134419) (lf 14430134419)) (node (lf 111225898279994892218925104) (lf 8560117987306438590472) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 6509813789) (lf 3383707) (lf 6509813789) (lf 6509813789)) (node (lf 1564843) (lf 8265006130714777223212) (lf 1564843) (lf 1564843)) (node (lf 8389402717) (lf 1130533258909286422) (lf 8389402717) (lf 8389402717)) (node (lf 17114783987) (lf 6051198666989325418510) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4899086345) (lf 141304359002305) (lf 8781587010278994346006) (lf 4899086345)) (node (lf 97318390243469) (lf 95668115193886) (lf 97318390243469) (lf 97318390243469)) (node (lf 954875284611965060) (lf 8855446067257749012544) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7047274535) (lf 1130517868027969592) (lf 7047274535) (lf 7047274535))) (node (node (lf 783705509597364358) (lf 3326247) (lf 8781442903887011250214) (lf 783705509597364358)) (node (lf 7583834161) (lf 1638472) (lf 7583834161) (lf 7583834161)) (node (lf 130305886871693) (lf 882790748243132424) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007368016167084) (lf 1108015261108060268) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 954862087519248530) (lf 3473761) (lf 7674737355146901635140) (lf 954862087519248530)) (node (lf 65424633258023) (lf 9298122869240100470812) (lf 65424633258023) (lf 65424633258023)) (node (lf 9003002017000365523092) (lf 1130517865209397262) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507057660081) (lf 8560226073697495678984) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 125905692565637) (lf 117657408552976) (lf 125905692565637) (lf 125905692565637)) (node (lf 8389107765) (lf 7896161321232462676012) (lf 8389107765) (lf 8389107765)) (node (lf 14832738461) (lf 1130512369127571492) (lf 14832738461) (lf 14832738461)) (node (lf 17249001705) (lf 8560036925811680657422) (lf 17249001705) (lf 17249001705))))) (node (node (node (node (lf 872488965) (lf 2056435) (lf 7674584206371291693076) (lf 872488965)) (node (lf 7046750245) (lf 8855148803294062952464) (lf 7046750245) (lf 7046750245)) (node (lf 4228309039) (lf 131953073193006) (lf 4228309039) (lf 4228309039)) (node (lf 15101321425) (lf 882796796832153638) (lf 15101321425) (lf 15101321425))) (node (node (lf 42333143965709) (lf 3195139) (lf 7674638258362913259556) (lf 42333143965709)) (node (lf 61026049810471) (lf 117659287601196) (lf 61026049810471) (lf 61026049810471)) (node (lf 57729796874311) (lf 139651667968076) (lf 57729796874311) (lf 57729796874311)) (node (lf 7584161865) (lf 1071964473856475204) (lf 7584161865) (lf 7584161865))) (node (node (lf 44533509398541) (lf 3522871) (lf 8560118009296671146032) (lf 44533509398541)) (node (lf 3691405331) (lf 138552693194836) (lf 3691405331) (lf 3691405331)) (node (lf 62128917192777) (lf 698139315498287116) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080995317913796782) (lf 8707529810309797806088) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 963870385950048390) (lf 3285391) (lf 9076734941847163109446) (lf 963870385950048390)) (node (lf 9076653869361651925142) (lf 7527136360068471586846) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1745097) (lf 1130512368053829652) (lf 1745097) (lf 1745097)) (node (lf 68727329300565) (lf 7231799293808627335180) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 11074183301) (lf 2089087) (lf 8560226080294565445652) (lf 11074183301)) (node (lf 7046897673) (lf 9371810759746200797200) (lf 7046897673) (lf 7046897673)) (node (lf 1581121) (lf 117659824472116) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 1153012774474874918) (lf 1925351) (lf 1925351))) (node (node (lf 112710479126669) (lf 3260685) (lf 8560172045895129923620) (lf 112710479126669)) (node (lf 131403519221903) (lf 105565196386356) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027399365) (lf 138553498501216) (lf 14027399365) (lf 14027399365)) (node (lf 1941613) (lf 1130538759688732742) (lf 1941613) (lf 1941613))) (node (node (lf 792713258540826760) (lf 3260741) (lf 8781587024572645507120) (lf 792713258540826760)) (node (lf 64325255864341) (lf 6641602571436743295004) (lf 64325255864341) (lf 64325255864341)) (node (lf 132506252353681) (lf 1130517865075179532) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129722695761) (lf 9445480638052814864392) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1302559) (lf 3342711) (lf 9445795929609149972560) (lf 1302559)) (node (lf 499763) (lf 7084333445201925619756) (lf 499763) (lf 499763)) (node (lf 1827019) (lf 792718756635082774) (lf 1827019) (lf 1827019)) (node (lf 16443416757) (lf 7674674273965792755724) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 11208302727) (lf 70927023841377) (lf 6494001593950499291158) (lf 11208302727)) (node (lf 90671650296583557193433100) (lf 100066027552796) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1613893) (lf 9371909859828724056118) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 1130534360165761072) (lf 15638241445) (lf 15638241445))) (node (node (lf 81604190059559036492267526) (lf 3359007) (lf 8707908128071660404772) (lf 81604190059559036492267526)) (node (lf 4362477615) (lf 138550679928886) (lf 4362477615) (lf 4362477615)) (node (lf 59928820162629) (lf 1130484879457419272) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639725) (lf 1130534363923857512) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 46731190509587) (lf 3375445) (lf 8781541992974418231352) (lf 46731190509587)) (node (lf 134702322458773) (lf 9371810766343270563868) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308438262509879364) (lf 738675560569667598) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507192107185) (lf 7305793433487435923464) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 4362313745) (lf 3506559) (lf 4362313745) (lf 4362313745)) (node (lf 1466523) (lf 9371846803936382615596) (lf 1466523) (lf 1466523)) (node (lf 6241820701) (lf 1107970730551590934) (lf 6241820701) (lf 6241820701)) (node (lf 17114783959) (lf 6125057700878335901710) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 79174032212100) (lf 141304358904033) (lf 9445795897723312766998) (lf 79174032212100)) (node (lf 103915460010125) (lf 112160789856286) (lf 103915460010125) (lf 103915460010125)) (node (lf 1630279) (lf 112163608428616) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 1130533261190987832) (lf 7986798663) (lf 7986798663))) (node (node (lf 1187857) (lf 3440941) (lf 8707691956389057855526) (lf 1187857)) (node (lf 97318524526737) (lf 138551887888456) (lf 97318524526737) (lf 97318524526737)) (node (lf 130306155323533) (lf 936833943771676680) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298240007367613317292) (lf 1130538762373087342) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 47830836371475) (lf 3162467) (lf 9445624786226239815748) (lf 47830836371475)) (node (lf 93696104730989123407855638) (lf 9372080982320913285148) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134471) (lf 1130533258372415502) (lf 14430134471) (lf 14430134471)) (node (lf 9445818464107210014928) (lf 9445669789237164769288) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 125356406513796) (lf 139647641436176) (lf 125356406513796) (lf 125356406513796)) (node (lf 12953559221) (lf 9298167914032467279916) (lf 12953559221) (lf 12953559221)) (node (lf 6510338135) (lf 1130531060825522212) (lf 6510338135) (lf 6510338135)) (node (lf 16577798329) (lf 8560226076996030562318) (lf 16577798329) (lf 16577798329)))))) (node (node (node (node (node (lf 90119) (lf 16443580601) (lf 9445795893325266255886) (lf 90119)) (node (lf 100617059360903) (lf 7084252365015470014480) (lf 100617059360903) (lf 100617059360903)) (node (lf 12685058205) (lf 7527172397661583638574) (lf 12685058205) (lf 12685058205)) (node (lf 8523603999) (lf 1071946879522947108) (lf 8523603999) (lf 8523603999))) (node (node (lf 109960827576452) (lf 17249050817) (lf 7231871364596804927524) (lf 109960827576452)) (node (lf 8707655931444491223180) (lf 131951999451166) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12027736550504451858438) (lf 131954818023496) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15638257863) (lf 1130538758749208632) (lf 15638257863) (lf 15638257863))) (node (node (lf 1140973577) (lf 3457327) (lf 8560181054193896308774) (lf 1140973577)) (node (lf 106114751766673) (lf 131955086458956) (lf 106114751766673) (lf 106114751766673)) (node (lf 8117504253868195217548) (lf 1130533257969762312) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 110621361578709332567834670) (lf 1153059509691744372) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10256777044239291965446) (lf 3178857) (lf 9445669822222513602628) (lf 10256777044239291965446)) (node (lf 105015777091751) (lf 7895981169550786134046) (lf 105015777091751) (lf 105015777091751)) (node (lf 16577650887) (lf 1153006726288506894) (lf 16577650887) (lf 16577650887)) (node (lf 9445818463007429755056) (lf 9445777875628221857800) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 2483134469) (lf 114852675792889672658288700) (lf 9002758786880050085908) (lf 2483134469)) (node (lf 7046897703) (lf 7822194185559232315408) (lf 7046897703) (lf 7046897703)) (node (lf 8523341855) (lf 100067638165556) (lf 8523341855) (lf 8523341855)) (node (lf 1153045214564942032) (lf 1130517866820010022) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 81000834017446539126980612) (lf 3326211) (lf 9076590807967389319204) (lf 81000834017446539126980612)) (node (lf 91277957880799342247591950) (lf 98967723868206) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 57729259970569) (lf 8855446073854818779212) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145189) (lf 1153029267149291588) (lf 16175145189) (lf 16175145189))) (node (node (lf 82209907429028706310520840) (lf 3473723) (lf 8560172052492199690288) (lf 82209907429028706310520840)) (node (lf 12282388627) (lf 139652339056726) (lf 12282388627) (lf 12282388627)) (node (lf 12396716473473078755344) (lf 747682759690207244) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 62129856946281) (lf 8560027915313891016712) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1302683) (lf 3457393) (lf 9445777909713082318918) (lf 1302683)) (node (lf 35737953558581) (lf 116558836432926) (lf 35737953558581) (lf 35737953558581)) (node (lf 761883) (lf 1062934734143586324) (lf 761883) (lf 761883)) (node (lf 13724904574675183108148) (lf 7305649320498383061004) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1543577607) (lf 115457138711704186634616894) (lf 9076897043945958047764) (lf 1543577607)) (node (lf 11611234443) (lf 117657408552976) (lf 11611234443) (lf 11611234443)) (node (lf 96718788228421268288241712) (lf 9371900851529957670964) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7315726437) (lf 1130511270421233712) (lf 7315726437) (lf 7315726437))) (node (node (lf 6346382602072256233604) (lf 3326223) (lf 8560181053094384680996) (lf 6346382602072256233604)) (node (lf 7010555477762724118670) (lf 117659824472116) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128106595131529) (lf 9298122900026426048596) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792429613) (lf 1130533262801600592) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 936845489248239752) (lf 3227975) (lf 9076861030542101807152) (lf 936845489248239752)) (node (lf 93091568025198314593337364) (lf 7822203199355556839452) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8855446076609772716176) (lf 1071941932861472780) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 70926084153425) (lf 8560081958509419560968) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 855771350710796430) (lf 3391869) (lf 9445804950002544263272) (lf 855771350710796430)) (node (lf 94905178124558540946620442) (lf 7822230229749414133804) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728667) (lf 1130511268676403222) (lf 1728667) (lf 1728667)) (node (lf 69826975260759) (lf 9076734909961325903884) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 11208417415) (lf 70926889525345) (lf 7231952421693516349462) (lf 11208417415)) (node (lf 90673421238059478307602444) (lf 116558702215196) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 11953940565910847266820) (lf 8855355995265201438784) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 16443547813) (lf 1153018272033013808) (lf 16443547813) (lf 16443547813))) (node (node (lf 96216999387275) (lf 3178785) (lf 9076861023945032040484) (lf 96216999387275)) (node (lf 4362477613) (lf 116561118134336) (lf 4362477613) (lf 4362477613)) (node (lf 100344827939109294114947084) (lf 747672307484549128) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091565) (lf 1153049058358591592) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117108525670547) (lf 3473751) (lf 8707908139066776682552) (lf 117108525670547)) (node (lf 9002857884217955877012) (lf 8855355975473992138780) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916693) (lf 828747553117241358) (lf 14295916693) (lf 14295916693)) (node (lf 141303419363505) (lf 9445615746041636225032) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1297089473536049168) (lf 95667175669776) (lf 1297089473536049168) (lf 1297089473536049168)) (node (lf 9224227824150015983770) (lf 8855355984270085161004) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305037) (lf 792723697592205339) (lf 15101305037) (lf 15101305037)) (node (lf 140204310421687) (lf 7674584203072756809742) (lf 140204310421687) (lf 140204310421687))))) (node (node (node (node (lf 1138821) (lf 2105529) (lf 9002686729286012026900) (lf 1138821)) (node (lf 126456052433063) (lf 8855139796094808195088) (lf 126456052433063) (lf 126456052433063)) (node (lf 16980091037) (lf 9371846805035894243374) (lf 16980091037) (lf 16980091037)) (node (lf 17114587351) (lf 1153011674963247140) (lf 17114587351) (lf 17114587351))) (node (node (lf 13624254603) (lf 17248952545) (lf 8707610890496253411364) (lf 13624254603)) (node (lf 1433647) (lf 98967589650476) (lf 1433647) (lf 1433647)) (node (lf 126457260597382) (lf 8855446071655795523656) (lf 126457260597382) (lf 126457260597382)) (node (lf 16040911015) (lf 1130512371275055172) (lf 16040911015) (lf 16040911015))) (node (node (lf 5435957263) (lf 3473717) (lf 9003056034351061729318) (lf 5435957263)) (node (lf 864788446912544912) (lf 1753174) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8707854109071898083468) (lf 1130537656016338952) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203907735783) (lf 7674476113383164837896) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 100615985488007) (lf 3178861) (lf 9076861041537218084932) (lf 100615985488007)) (node (lf 135802102669463) (lf 95668115193886) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798001593970114710) (lf 1130493676355878932) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443662547) (lf 9445804897225986129928) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 9463472261) (lf 141304224653501) (lf 8781478922788425629716) (lf 9463472261)) (node (lf 7046832165) (lf 7822203192758487072784) (lf 7046832165) (lf 7046832165)) (node (lf 17114341567) (lf 9371810779537410097204) (lf 17114341567) (lf 17114341567)) (node (lf 876647) (lf 1130533259983028262) (lf 876647) (lf 876647))) (node (node (lf 112709673787531) (lf 3178761) (lf 7674674287159932289060) (lf 112709673787531)) (node (lf 97318524510351) (lf 1425454) (lf 97318524510351) (lf 97318524510351)) (node (lf 128106595147973) (lf 117661971955796) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 1044943975603830854) (lf 7449976939) (lf 7449976939))) (node (node (lf 97316511015049) (lf 3408193) (lf 8560181059691454447664) (lf 97316511015049)) (node (lf 31339638579237) (lf 139654083887216) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912724066449) (lf 828747552983023628) (lf 114912724066449) (lf 114912724066449)) (node (lf 70926084202601) (lf 6494001586253917896712) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1946329101) (lf 3277173) (lf 9445840960107865620550) (lf 1946329101)) (node (lf 1405158271937331252) (lf 138549069316126) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 104576584825608356753915930) (lf 1130537656821645332) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16443662517) (lf 9445471633052583362572) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 2617368583) (lf 9445881521099734106334) (lf 7231862349700968775702) (lf 2617368583)) (node (lf 1053937981860438154) (lf 9298113855443775946768) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 141300197695665) (lf 9372026952319524274228) (lf 141300197695665) (lf 141300197695665)) (node (lf 7852630117) (lf 1130517867491098672) (lf 7852630117) (lf 7852630117))) (node (node (lf 7527046286980775231620) (lf 3211543) (lf 9445624768634053771300) (lf 7527046286980775231620)) (node (lf 8781505959783715618958) (lf 105565330604086) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15638012041) (lf 9372026976508780085344) (lf 15638012041) (lf 15638012041)) (node (lf 110016382146554406048989228) (lf 1107999867945271376) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12013707411) (lf 3391821) (lf 7305793459875714990136) (lf 12013707411)) (node (lf 134702322573461) (lf 8855247889082935050268) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309199059) (lf 1107970729880502284) (lf 16309199059) (lf 16309199059)) (node (lf 111225898279995991999184944) (lf 7231952413996934955016) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 8191210140077751713934) (lf 3506557) (lf 9445840980998586548332) (lf 8191210140077751713934)) (node (lf 1548443) (lf 100067101294636) (lf 1548443) (lf 1548443)) (node (lf 1810525) (lf 1044920335768289302) (lf 1810525) (lf 1810525)) (node (lf 13798732086116386258998) (lf 9076861010750892507148) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 1122313) (lf 17249067261) (lf 7674737329858134196246) (lf 1122313)) (node (lf 95119232770189) (lf 138548935098396) (lf 95119232770189) (lf 95119232770189)) (node (lf 117111747289221) (lf 131954281152576) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449944167) (lf 891813891691561016) (lf 7449944167) (lf 7449944167))) (node (node (lf 96217938911367) (lf 3211559) (lf 6789194543922755797030) (lf 96217938911367)) (node (lf 62126769446957) (lf 138551351017536) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912724082829) (lf 1130500272620437512) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307497500845) (lf 1130534364192292972) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117110136348821) (lf 3318163) (lf 8781713129760258621496) (lf 117110136348821)) (node (lf 31339772698647) (lf 139648446742556) (lf 31339772698647) (lf 31339772698647)) (node (lf 14295802005) (lf 891797947900542990) (lf 14295802005) (lf 14295802005)) (node (lf 132507057856689) (lf 8781541966586139164680) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 6778363941) (lf 112159850332176) (lf 6778363941) (lf 6778363941)) (node (lf 8389140541) (lf 131952938975276) (lf 8389140541) (lf 8389140541)) (node (lf 16980353237) (lf 1130504672546062372) (lf 16980353237) (lf 16980353237)) (node (lf 16577896681) (lf 9002749776382260445198) (lf 16577896681) (lf 16577896681))))) (node (node (node (node (lf 1204363) (lf 1040507) (lf 6789140490831622602772) (lf 1204363)) (node (lf 3288653861) (lf 7084261372214724771856) (lf 3288653861) (lf 3288653861)) (node (lf 4362592303) (lf 116559910174766) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 1130500274633703462) (lf 1843297) (lf 1843297))) (node (node (lf 1155085) (lf 9482770506746634698944) (lf 6789194542823244169252) (lf 1155085)) (node (lf 61026184060967) (lf 112161729380396) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535120453701) (lf 9372081006510169096264) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266164902) (lf 1130531062973005892) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44531361882121) (lf 3424567) (lf 7231952435987167510576) (lf 44531361882121)) (node (lf 1080969475564880016) (lf 2080894) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 62128917192781) (lf 1153059502443986952) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773452463) (lf 6789041405042750504968) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 819742003734659206) (lf 3309933) (lf 8560226107782356140102) (lf 819742003734659206)) (node (lf 135801968320663) (lf 8855247890182446678046) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843415) (lf 1130504671472320532) (lf 1843415) (lf 1843415)) (node (lf 9224480056519836713138) (lf 6051198665889813790732) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 10000375941) (lf 9445872513900345000124) (lf 7674737328758622568468) (lf 10000375941)) (node (lf 3825606665) (lf 105562780467216) (lf 3825606665) (lf 3825606665)) (node (lf 12819226783) (lf 8855355988668131672116) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 1130537658029604902) (lf 1892581) (lf 1892581))) (node (node (lf 95117487743109) (lf 3178765) (lf 9445561718239270469668) (lf 95117487743109)) (node (lf 131403519221927) (lf 138550143057966) (lf 131403519221927) (lf 131403519221927)) (node (lf 15638012103) (lf 138552827412566) (lf 15638012103) (lf 15638012103)) (node (lf 16040943819) (lf 1071965573368102982) (lf 16040943819) (lf 16040943819))) (node (node (lf 114908697043081) (lf 3178821) (lf 9445624775231123537968) (lf 114908697043081)) (node (lf 64324987412501) (lf 7526983236581629083676) (lf 64324987412501) (lf 64324987412501)) (node (lf 132506252353737) (lf 891797947766325260) (lf 132506252353737) (lf 132506252353737)) (node (lf 70926084202545) (lf 8707610875103090622472) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 990895282651873428) (lf 3252619) (lf 9445777915210640457808) (lf 990895282651873428)) (node (lf 12953526453) (lf 9298239963929923944478) (lf 12953526453) (lf 12953526453)) (node (lf 2056413) (lf 738675561106538518) (lf 2056413) (lf 2056413)) (node (lf 16980549845) (lf 7674638245168773726220) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 4765048839) (lf 9408965512754617893054) (lf 8707601875600417259542) (lf 4765048839)) (node (lf 59926672416805) (lf 94568469331996) (lf 59926672416805) (lf 59926672416805)) (node (lf 1153027620231151792) (lf 116560447045686) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15906709733) (lf 1062946279485440048) (lf 15906709733) (lf 15906709733))) (node (node (lf 25840603766799) (lf 3473693) (lf 9002947946860493013028) (lf 25840603766799)) (node (lf 35737416622125) (lf 116560447045686) (lf 35737416622125) (lf 35737416622125)) (node (lf 128656552321162) (lf 698136016694919176) (lf 128656552321162) (lf 128656552321162)) (node (lf 132507057873101) (lf 1062977065811017832) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 14161436819) (lf 3211601) (lf 9445615772429915291704) (lf 14161436819)) (node (lf 134702591025317) (lf 105563585773596) (lf 134702591025317) (lf 134702591025317)) (node (lf 1089988771796639890) (lf 1153059502712422412) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 132507192107241) (lf 8707691939896383438856) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 4362330129) (lf 3408255) (lf 4362330129) (lf 4362330129)) (node (lf 1564827) (lf 8855301941074556616748) (lf 1564827) (lf 1564827)) (node (lf 6510321693) (lf 1071941933532561430) (lf 6510321693) (lf 6510321693)) (node (lf 16577880279) (lf 6051207674188580175886) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 9740205138888510980100) (lf 17249067249) (lf 9076734915458884042774) (lf 9740205138888510980100)) (node (lf 130304007577765) (lf 98966650126366) (lf 130304007577765) (lf 130304007577765)) (node (lf 1026932878649892996) (lf 9298239982621621616704) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7986864231) (lf 1044936279022436408) (lf 7986864231) (lf 7986864231))) (node (node (lf 783713206245908618) (lf 3457321) (lf 9445525690541763067942) (lf 783713206245908618)) (node (lf 7583703057) (lf 116561655005256) (lf 7583703057) (lf 7583703057)) (node (lf 121510062301381) (lf 1130511267736879112) (lf 121510062301381) (lf 121510062301381)) (node (lf 8855504637150434525356) (lf 1130538762238869612) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 954862087049461892) (lf 3490145) (lf 8560181070686570725444) (lf 954862087049461892)) (node (lf 65424633159703) (lf 9371909845535072895004) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 1044920335231418382) (lf 1761367) (lf 1761367)) (node (lf 141303419314353) (lf 8707800026287440527368) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 98967590576260) (lf 123154966773776) (lf 98967590576260) (lf 98967590576260)) (node (lf 4094009373) (lf 9298122878036193493036) (lf 4094009373) (lf 4094009373)) (node (lf 16980353181) (lf 936838892849070116) (lf 16980353181) (lf 16980353181)) (node (lf 2105591) (lf 7674638246268285353998) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 1409359877) (lf 2056427) (lf 8560027921910960783380) (lf 1409359877)) (node (lf 3825606695) (lf 6420241635954756255760) (lf 3825606695) (lf 3825606695)) (node (lf 4228309023) (lf 138550143057966) (lf 4228309023) (lf 4228309023)) (node (lf 17248821471) (lf 1130511269750145062) (lf 17248821471) (lf 17248821471))) (node (node (lf 42334217707533) (lf 3219847) (lf 8560081973902582349860) (lf 42334217707533)) (node (lf 61026049810447) (lf 123156845821996) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535120453641) (lf 9298113888429124780108) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282160193960349040712) (lf 1130534361507938372) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 3288473609) (lf 3277113) (lf 8707691961886615994416) (lf 3288473609)) (node (lf 7717969971) (lf 139652204838996) (lf 7717969971) (lf 7717969971)) (node (lf 62127843385361) (lf 1130484879725854732) (lf 62127843385361) (lf 62127843385361)) (node (lf 1144046262788374702) (lf 6125057697579801018376) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 963870386419851398) (lf 3309935) (lf 9445669823322025230406) (lf 963870386419851398)) (node (lf 9076626847213796245654) (lf 105563719991326) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843401) (lf 936833944576983060) (lf 1843401) (lf 1843401)) (node (lf 68727329169461) (lf 6125057699778824273932) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 13221666949) (lf 70927023792239) (lf 8707908119275567382548) (lf 13221666949)) (node (lf 10920940896786848202788) (lf 7527172381168909221904) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 4362543153) (lf 123157382692916) (lf 4362543153) (lf 4362543153)) (node (lf 1990887) (lf 1153059504457252902) (lf 1990887) (lf 1990887))) (node (node (lf 112711552868493) (lf 3162383) (lf 8707745998485074772004) (lf 112711552868493)) (node (lf 131403384971431) (lf 109963242962996) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107132035269) (lf 139653010145376) (lf 128107132035269) (lf 128107132035269)) (node (lf 68726792478797) (lf 1153059506604736582) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 936828446616682632) (lf 3293509) (lf 8707908134668730171440) (lf 936828446616682632)) (node (lf 33538661720085) (lf 7084324429206577840156) (lf 33538661720085) (lf 33538661720085)) (node (lf 1080987069898653896) (lf 1044920335097200652) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129722695729) (lf 6789194527430081380360) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 2080563215) (lf 3449251) (lf 9445804936808404729936) (lf 2080563215)) (node (lf 499755) (lf 95669054717996) (lf 499755) (lf 499755)) (node (lf 2056415) (lf 1130500273559961622) (lf 2056415) (lf 2056415)) (node (lf 139104664461525) (lf 8707691942095406694412) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 13355786375) (lf 70927023841345) (lf 7674638250666331865110) (lf 13355786375)) (node (lf 90673421238059478307651620) (lf 105563585773596) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 46734412161093) (lf 9298239977124063477814) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 1098975076504469552) (lf 16443613413) (lf 16443613413))) (node (node (lf 9961376916589078724614) (lf 3408159) (lf 8781695104366632828964) (lf 9961376916589078724614)) (node (lf 3288719377) (lf 139650191573046) (lf 3288719377) (lf 3288719377)) (node (lf 44535388872717) (lf 698140414741495816) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091621) (lf 1099005862830047336) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 46732801187861) (lf 3391829) (lf 9445624779629170049080) (lf 46732801187861)) (node (lf 6936804533563976614036) (lf 7527172387765978988572) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544200348022960848916) (lf 747682759824424974) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 141303419363561) (lf 7674728314962298044424) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 6509797393) (lf 3539327) (lf 6509797393) (lf 6509797393)) (node (lf 2056371) (lf 112161729380396) (lf 2056371) (lf 2056371)) (node (lf 8389369933) (lf 1153059503383511062) (lf 8389369933) (lf 8389369933)) (node (lf 17114783927) (lf 6493992582353198022670) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 900799099506311300) (lf 141304358904001) (lf 9076897045045469675542) (lf 900799099506311300)) (node (lf 130303739076749) (lf 1294366) (lf 130303739076749) (lf 130303739076749)) (node (lf 47833655336967) (lf 8855355999663247949896) (lf 47833655336967) (lf 47833655336967)) (node (lf 7986798631) (lf 1071957876786708536) (lf 7986798631) (lf 7986798631))) (node (node (lf 9346855575561) (lf 3457325) (lf 9002839861568947552294) (lf 9346855575561)) (node (lf 132503030849709) (lf 139651399532616) (lf 132503030849709) (lf 132503030849709)) (node (lf 130306960629957) (lf 1130517864806744072) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 1153052355081388059) (lf 1957999) (lf 1957999))) (node (node (lf 47832447049751) (lf 3195235) (lf 8560226106682844512324) (lf 47832447049751)) (node (lf 93696104730988573316399126) (lf 6420241643651337650206) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16577650899) (lf 1071941932995690510) (lf 16577650899) (lf 16577650899)) (node (lf 9445818464107210014896) (lf 8707908112678497615880) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1026919682631049348) (lf 5829873768000938803216) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12953559213) (lf 100067235512366) (lf 12953559213) (lf 12953559213)) (node (lf 8523620447) (lf 1062939682415673380) (lf 8523620447) (lf 8523620447)) (node (lf 2023609) (lf 8781587005880947834894) (lf 2023609) (lf 2023609)))))))
set_option maxRecDepth 524288 in
private def p39672 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a9afc9b711854d762c48490a6b700440068196a6b300340cc53578c7e0ad40318210a6ab26744685353899e021a9a8c065091d0da63ee87df03350d961b483cb06c9489e0359226a69f161c245534d8c6a1f2c4bf89c31369067e017807d0026032a0cdc19f002a066a9a5c7df24e54d2633886490f161a7c4c389c113661f329a3c03903ed4d161d483ad159d4d0e0a681708dfb005c059897c8df31bf431c86f8a683132c313533f9112189a99ec3d1079221cc42a533b902a177c04f929b0d92098c99cc9cd11ff26a447f5337836a05344be53359626146c580533384860aa2998c08b018d0e261e783c90c1a07321c2c389070a0f9a997c433086e0852996cae503ae29fa995ca7b14ee0e9c53c532988620e62993c14d03314c9631b86390e35458e8b091650e4e458a991c86115154c860ec8a74a627076453f51e98552205c8f448fba62623ea98fc6b1110e1bd298ec9871382250c24251058ce619d4882531b829a05da98cc08b01e94c5e04580caa62b078c572513d8f2a0caa89dd13b227a1c9c89c52bb878e4aec4e253139392275a8fbc1a723ee173297ec1a70b624bf2980c16726012ca659481d9150d4c463498214a61f29b40e88a86a61b0774532530b81ea091c045828aa6074a4c981530993be24a61e3893512514c1e1be930593b2245e4df8916a60729ac0e88a84a60317c40db52ffa5fe078c0ec8a7aa5ff2a140eb8aeaa5fb03d40e641b9834a06e2948d29103c64bee0ef8a5ea5f34be40eb81dd14a94be652f81d114f54bde0d581a50191153e2a78796a5eb2624979c9c313594bc604580f2a5df213438c52ed848e0062975c9e313c207544fb52e988561142973c68109094b9602b8486a5c726744d752e1821e3c6296fc3cf07c20a0a96ec03f02e54b6e34786428b0305542c08556a5b31a3c02e8210a5af020c04392d580b2050a969c29514594b464e188b0a59f4ad44aa52cd92864b2e4e088aea593005400b80f2a58f12a424e8cfaa58b09141634daf9d060ce46d7455d8aba4b0e4e58961937e25828efc81523bd4b0626292bf806a11e251cca39141e074c50e52bd8c8620743c985cca577275449052b9882e111a95bc3ef10494ad64e08942a567075453a52b18b72172c28352af835e2992412c81510494ab602d807ea557044c090811f1f6d4aa60e989ec93eb27d44f5817f13c51e3e40e878ea54f192c2518464a54b09b41f3478f8f1e1732951c14d02e54a860e5843b086e03e2068c61308762152066c0cd001e03423dfc42f10361f5443d88528f631efc3d88642a5370fe436488288397069c0e54839903610bc305888110a61a2c20185e910721696358817889d3182c94d44e589ca1694274529f903217bc3db883aa53b177c36091dea537206c4409299885e215294bc5b103994a564338a6ca527077c0ec8a54a52329ac0ee8aea8f1b17cc41c4179903220dc41c878d0cbe190a0bac175002205e2947c03308b7199c1ab81fc88b3116c1e48458810f021c0068084a51b016c042528b807e11d2944c00b113f227c44e52878d6e135a942c08f09de032a93fc06924fd4a0e40d87d510a616ec3cb5281a3b625c2903c2fb240d49fe2c68691092549f632d8472a4f719743555279856a49de34a8210a4eb0e2c1095273886a486a938c587092149be3448210a4db0ca41f3526b8bda142a934c3210735499e01f8176a4cb05340ce52639036215a48fc99d123d49860208018a4bf198427f8472933327044cc48a5914a26c26bfcd811afe173292ec669008211da92dc96f127d49663bc8316a4af1624258848ca4ab12cc929c687091d49462c484b10921493e0a783e6812b06ac04a42ad85660ab41f3524d812603ca925c68d24931a5416452478cc61bda922c6b10e31490e40d82150d1e1a4c42b52418d2a123a91fc693042548f60a98196a47705340cb48d98bd6236291cc16d02ce006291bc6950925487e0d2921ea46b100422b52338bce14b42835231927622ee4db88baa45f100c22b521d834a4872465c99d1195264e4db8992a45b179c283522b903220e2914c9c31271489e34a8212a44b264c4db893a92cb27544b25223939223ea910c9c712e525a64bc8968a42b069490a521f8bea487620081b8a3ab17d48ea51d78c6a475c49b52158bee485290dc81b10a1486649c89c31311485e0d381ab01e5485620781b8a427482c908c6b10de9269e4d38750a41f24344df89caa41b18fc3208718a41718dc31c871893a722ac4e749a793a627544d148a99152269a8f8c3f723e148268ed89c4a40f0ffc22852058746480e1ed82d0a403030c0dc51ff848a0a228fec819081a1bc441d51fba3d6111a8fcc0ef039947de0aa81ca9217272448551f58a9215ea8f9c6c304c547c62f186c3105147be19091ed848a10141f351eb938e24ba4bec1b9036a101c0bb48ed85520f141be47218cca11e238fc9c111d903e638f863d0e4103de07b801301f124ce4ef8447115b22b4499489b913625f431a51e99092479e4ed89079352241a8f2c2a91346240e4ea8902a3c7053400c51e1834e07328efc751105226944e3c9c9138d23764ea88dca3bb2774472c97911c9476e4ea89d2a3b30ff422851d7938225f28eac1a5018a236620581b8915722ac46c41b7834a06da8e9c4d30a09474635d83e10b99) (ReplayFast.packedGroup 6 0x1a4c10792cb0307250c4e088af27d50356792814b003e021486284a10ce608a4845823d215e434484e899121b24da42bc8945128625240c189c31382267444e88af11a201dc0c2836b041a0ad406a8fe6a69f1a449a7495f9392257a9bfc78f0b9a05560aa8556a6ef01ac91b482d8cbe20b29bac55b08cd4d763ff90d884db1ad413653118ce61212977c067072e4c42965c2b72769441607e90d1213a3c94042801326ea4ddc88250d19e4a08ec04249b38092011c8459053135f0e2c91349a1811e17324cdc06509252646349939a93031ac497748bfa59622fa416c82d0de50216042881121a123ce034935c8acf159c2e6458d80d216342484085810a434434393a5092a23cc02f848e91e723cc9f7908a91e743440428687274a1254035848e810b4344042939291e31d8c3554085810a23c4792805d2116016c829836f218a1a0402190d10ff6201486c90d70af21e2c3e889b9133a252424448f1810a003486293a5092a434424d90bb10221fec402865b271211e485790d921ae40741b28593067a0894563908b0af2019c8294851852a1a04428899b134226dc495894711e2231c244820502fe038a428c6af0e5a1c22356c9c3132102168688811215e43149d2849521a21fec405880521b2435c33e878b10a23c94042909d27ae40741b2833d27fa42ec23f89ab138226cc35686890d06422c86a837127851ab640290d7067a43143fd90d90cfa202c9bf908b00ae0dc43fd90d9100a435c3c5865308fe26bc4d5899d1382260447989b30c6a08149e187cd0d5a0a3c86a883d0ec61c6a9bfd0db21b24dfc10990d524e620fc6224085a1a2087c845868921a21fec86c880521ae1e2c9d284950422084c9eb836b203a0cf4042847f27ff42ec9fec035010511fe329855b0f4d0216868880521ae4e9424a828f0ff643643c5867d135e26ac4ce89c1118a26cc9e187d121aa15dc2bc847f058a414c04280831fce03f400880e327f706f40cc4851a1ae42bc9d290d1093642ec32d9389203a0d9419e8237213a0894845868921b643649d2849521a237e49bf926f21aa0acc355883f10a20c1403a8a34a7f303849fbc9c1117d4fd64db899aa7e7096432884e3277d4e2632d9388a7e321f49edc60b0c4d00260048180a71315bc9c4492193aa24841e353a5a1a24e949ed881100d6422c02f93ef9e4a089485753a786ee4e9a9f6c42f10fe115a9d9d3b3258242ea9edd0d1274a20449ed53eb820e01da9f4c1bd01ed4f9e9e782aea7c7007c9f18076a7b74f9c02d805d211642bc829836f099e1fec9ed53e7a18a3c9485793e700ce089484553e7a15e010c82987fb100a436486b867d0af20dcc9b4878b274d4f9632b86b10eae1bda06ac0d500154f8e45a892b129a120a9f0c6410e394dae2bc837326d54f7e018807ea7bb1a1c25d848ea7b70e7c56853a5a74a3c948688811099e42bc3fd880521b2435c3c58083003600d401890bb203a194c19e855b08ce22943d353d981ce00629ebc03101054f5680e90af21ae0d9419e8abea7a7015c09a812f1f523f9c04482a127a312149e7c0e1279b4d7c4a353cb8be206d29e4c6390e3923364e088cca76f00ec9db53c78c5a18a42bc936906e64e9e4a593a70fa14ece2b78571276642ea9e2c35306960f9a9e1c80b0ff6201486d90d921ae20fc3c587cca7833f9c07f8fa8a77f1abc36751d78d5e475a9aec687096e4d729dec2b524dd4eee1c183e6a773041c7f353b78a0611da280c50109e61732938c685096e49c29dad0d5055f19e4242426d855e09b4048824ea767194c86b53ad8faa190a9d2d0d1274a4eb49c953b1895e1aaa9d6c7fb21b2195c112823721164274344821304221dbc1b582b50d563f9c022937f21aa19dc25b880b100a431486d90d7090a20fc3c5894b274e1f324dec92b137925fe4e1897f0c694a9637986f710624a929d3c96f13754e969d293a6914b229449f53ab938226ca9d2d3a527561a1c109821108624eb29d7c83f0e0d4eb634390d31bf212dc40588051022124486d90d70b12208c1ce83cb106a2bf29d5c6870ffa42bc112908b04261f9424953a98fa601da9d2d0d3218a4e9434493a7a11608949c953a58096202c3fd881121b64364857867d044a08dc845909d04224dfc14790d5090a1abc39493a392961c244b7899e935b26b43d153a1811604ac07a539f8d621bda9cec2970e114e6e1c68212a733008c23353978d621c729cac7570d061c729c9c811215d4b4612683e68fa74b4449c47cf8fa618c43e753918d0e4e3e25b848ea71300fc9c4538d8d1249d29c5c61310a54e262618478a6ff0adc9375105a20a03f49bf8f25098a021a9c3c43b270b184c0e55383801a19942b68478a70315bc0b95105a20a3c949bfc1071fce018c114908a84d709e413583e6a6fb48a44a2537b801a00542b8835902ed441602190d32176017c862805d220a016c829908b044e42bc24c87ff101e436486d93690e764dce4a593730d3d4de62de8504a6ef09ec06584d90a0642ec0118464a6eb0034009864721a6192c13d90bb0a06032a9b9c96f13194dc60359240a6df015424c857926d74da49b58184a6db19942b692c08307121c0c1936ba6aa25229b4c67d26cf15e4243536580b6020a1d0c69100be12421cfc39f07a60e829b1c04d037e060a9b0c04d0112)) (q (ReplayFast.packedGroup 6 0x17c04393d7010604d480e801b1f52052c0df818126c2227c46749ad8d1a123a1d0c4b90b0e0e8249cd37d090923d633093b6913b10c48f742c380ba4b6434782bf058624e23e6c05d13211f2e49588f486a7022406f4185830a431403887cb092a021424c90bb0ade4a2c96086611366414c869936d21ae1f3433989bd21160d4c857880f0ffe436c86c88230af20ddc3c5889d0fa205244da926713860cb44d64353810a1f2c24a89bd06a526ce018805b136601fa4dec071137700c42c249b3829a4a8c00c80bd0bea250e26a850a9273084c1c083e68f9701c401887cb211626cc857894320a6016c0a693650b32167493283b302ed1f2e3e68071010a19cc02e89bd132224e4407880927ae436482990db21ae16642cf857926d21e2c590894b12de26344dd87ca937b01c402e8031215e2be482989bd213a01f407e8135025e3ea47f38f25037e0224461c947136e230c06f49bd937a42ba57cc07100ba00c46fb814d137a42749b2807d0b32167409a812f264e06749518433252e4cda4dec23901091f3603880850c8a192c9d941cd835e02920c2c071010a43143e6849921764db486b81cd030a422c80e8673127e414c0a5935d113b1e2c2bc8377113926c609780f28f9b07340c2908b218a1f348298943810a19cc3ff880921b2435c3c58579274e4da23e6d0c5203a07340c2908b00e2021433989bd21ae192449f90bb0056156c23389371382250c2438071127e42ec042880f0ffe2be486d90d906d61f3249fc035098a4d923e6c78b0c9219cc015855b08ce24fc4b7898d136226ec34f87a110b61f3257cc5770ffe4364407807100b602143398df903360674008936500fa13142ce80fd2176088c2ad909d15ae4f4c10187c921aa2ac458f82bb271526f640481cc91a3067400b80f4830b01c402e90c5010a061424a849927fd06160e6901d218a01c402e899121b20214339893920a6052c2bc9369129625244b7899d131a23440c2836b04261a3c4de90d4927301c402e80850ce60e2c10682130d1e435449c8577090e252c4b7898d137b202486b86490d3e1cbc40790da92730a3c038819b033a06f4008807d01fa03ac7f382af128e4d7c07148d3812603d2418c68b0d62190a0e6c831039922760c287d1137a234a418d0af010a0d4c0428071218a126485d8035092a161602e8082839b42bc04281cd06a7089c84541cda03a01c444e905315f242ec01580850c96016c86286731bf237dc1a992cb1fce3c948828945129616144e1896f127222e44c6846508ce1a7c26c855b0e4a435c418872500e2016c0428df91bee084c10686370c7a1a3c15990d5039a1c9c91e92a521a54b2e038805b025e48fe15a807d001e03d2882c02b010a192c038805b0ce637e46fb8f25128a252c4e1896f127222e44c6846508ce1a7c26c855b0e4a435c8828831872a0e4491f8fa9020206bc04484e30146434c128865f254a1be435a883107cd48fe09a826b033d4416392807100b602146fc8df7042608340ce86370c7a1a3c159815321aa4a9439390d2a1a30e5c91f4f25a5960abc108868f21a92be6038936d098a4f5244ed0af203a4314038814b26d643644d9908b00ba22741a949b3844e021244ed0c50d26084c108836b056a4b2c7f38949037e2674468818086a742bc042823921390d2e3fb8458830f4cbc0e34071810a3c9411e90af00e2012c4d990c4830706fc53f4071a1a242740428f250452422c038806b0d2a084415b90d5047a42bc4c890d9244e0dac40788092696436c86b872f107e4d245978075060a27f206ac28f01c101c606a901d010a43143398f2509420d2c2bb8487128e26dc4618229211608f485790d1213a061c829838b00ce48ec10681bd051e0ad47f380e300e2060a0c3c085218a19cc79284a1069615dc2438949133a23444a189c1115e25144e189390452422c0c3806306a63f9c03b800526c5061e04290c50ce63c94250834b0aee121c4a4899d11a2251c4db88c30452422c868909d030e000c0028071030a0dac106828f056a03847f341879e4a0214862867309420d2c2bb8487129226744688943138222bc114908b21a2427403b80fd277215dc15a820d06d64fa40c34353810a3c94114835321150356792801f010a08a4845823d215e434484e80d520a60e2c033820d056a3f9c0c1d0c5010a19cc79284a1069615dc0c1848686a70034031910527810d2e0428f25218a1284114908b047a42bc868909d06960e2c033820d2596251c4db88c321a242740428f250452422c033823d215e0e2c10682b51fce0a3c0cd81bd020e038a1a5c08520a6035480e8f25047a42bc9c9937b21ae192400a90c5094219cc114908b21a242746fc8df7113a15bc933834b06a60ab457c93b521b24da42bc878b129625bc407859f131a26ec86d8b210f971a7c43087caa76b0e349d2c693041d2be657c857926b92276792808520a608a4845939300c63f9c86284a10d3242ec268802315f222742bc90d8a7274e4c829539b842608441c082aca7273c94042823d215e4314114908b132243642bc8b0e8dfb17d437e40d5810a3c9486282292116007c06a80631fce4e4c44e90d8a727021479282292116018c7f3800d09424da42bc894527c6270c07f8939220a3ea244ec0851e4a1284114908b047a42bc868909d071a) (q (ReplayFast.packedGroup 6 0x196c9c492c108ee13644738143212e23d414a90b310a21d1485a88c70d061864355875f216d239e80b81351f464344957448983024f049b0805315d6239c24b900b210e4db49c48488a0172bac1b78aeb037e29fca018ad491cf01340439105037e4e2c07e81351f4e022440590cf0886079c82c88e695d7014c827936d2712402c1b28ac28913424c1b291f1202506069e0805326c2060499b84892765149e2de8626891306fc04380fd281a503c0269297006a149ca05813525fa4d8c14a822301c64d7c4a384888a4f06fc026808901be4fdc9af8955128e149c24e8489891215e45754527a18e49ec34e852721af18649ae4aeb8ffe438a0c0c08701fa4a5c01a8083002a50349d9804d06de435c1138135274e502c04480df118a4d540c0814b15d615bc2d081730bd625f2a07c6750d02431aa06d089093a4232a05cfab093a3e9a4adc10f13e1231e0718527118e256aa04c2391fbd501e20081b6a80b10b40e354038866071aa00c32302b14ffe856849721554fce60c817f17fd4fbe02e8080830f01743448186a7d7435c85890850446425a9f4c5f50369230e0268fa5217a42e40448673037e230c242504fa0a2125c82753e3805219cc94c937d090d24e601492990ce624e29eac05d21a93e6e7cd905520a2413c3398051005224e494c53d389be00a494c85232797249c49d5059a7ee037a805d00b209a0cf482c53c78012037a9e1c60d039115ce2b98720a783017c24649c980be27229dec613039d4ee626a8094a76f37cc6fa85cca767415424e9050a40b10c490253a7837e41529c9c1bf20914e360df904c8c5311943148484a6f7195c3ab86aaa6c3016c9b09365006200d40088199033a10cc9bd91e0a7174224856821f21354dee2dd85b10c1a16844028574a6d73f9424b8fe2a6c34d94029803526c22bd291ed23d215942ee85d80dea6c7431c844822321354d8602d848d252f4a5c86384a321714d7640790cea6931364292533da53a42ba99dc68d09214cde858849d21594cbe7f4849d1fc94bf684d849d213d4b9e7f484a31fc54b2e339874b254b121494ed2cf0a514a6e3a5873921bd4a6626f92a6a52f127424b90bca4f7136426f84e1217243243308476a4eb1d2c3a290dca4af1fec40287970c854946341875f0d5621e4905523da13608e4863520791221162900c0ab003147f687083a5203e47e61b291f0a3e7225422c51f1867a2b0a8f7c60d23c147464498458a20b186440590ce83d302240d78025014a07a447588bca1b717ac0da50d9821e046c7c950d7a1ae427c10f908ca1af089c11c9082a1ab0adc869c68f0421406e1b5819a95d7407c24e901a94d72bac54281d314d5414e53681e115d9275634a849093931a1c24849c380ce434a4e0c059091d21460278850937f069499b49b9902a4a724bec1a512f9061e0d38186936f01549e349a987f24cea4cec81f23a126161fc91f2930700bc82948cf80b2233a478c68311e125e639693f292ef205494d4839907213a24b7c5f5240120ae40a882a836306840d841c1834607024b6c43723f1211640b88449097205c4254847902e211a421c817108524d640a91f0904f20544134829902a20a2424c8171091247649a891c91b724d446d496392f225da4a9c97912c524ae4bc8952914f24ac45348c79256231a45ac92b1169228e4b788a2929725bc4a549519352254247bc9a911ed23264d488c8921b26fc48648a1939222824a7c9c9129d16be4ea85ae922727544894959933a26e2475c99d11d5249e4db89589173270c45c48999382226231ac9850c6924964c186348b5f25b42d743c7924a0f1a491c927078d228649183c68017228400548999132002a451c8a30015229e453800aa1a306949e550c58d1a122a157c051055d153e40e854ea15f015c973509d8c164cf23c6c8190f19422e2159206a03b206c94c4fe780d2495a7d4c06724e937e603492509bef1a2493d48d9834a23620acc1a902b11e5e40e8796909f206c42748539036214a42ac81b10a906ce0d281b2836b06940da41bb834a06ea35dc81f0d7520de40c8836906b206441a4833903220ca0e4c1a70391073e0d381ce838f069c0e3483b903220ea57cc06721a11636348858c90af019c9c641c580c64ef2068c81b01a106162f991fc810b014402b8fdc80e313ec23b4053810a01c4029805b15f243140c2805100ae3f9c84581c510ae04bc84e8239215e0e2c10680eb26b616640414857838a01c402985992519071657c90c5030a015c84580511fce01c4029805b010a071409790d3213a0e2c11c90ae838b2be4862818500ae422c038805300b6434486c80511fce02146fb8df9251a01f40078011006200bc0ce8199203a3ea41c58395038a42bc11c81af213a0a3415a868f21aa4bf442b81b514e2278452c859f107e1c1494890db112229b2869c19b01d6083285dd3f7126d414e09a807c95f32be4038805300b616242464f2581ca0062590c62b0e112be625c8070851b017415a8210850f0a1c1e6828c80a72be4038805300ba414c02a89bd21892be6038805300ba06144dec695136712e42474053a0a6014c84548cf825e01f21d0c7270d3d014e0388053030a12e404283a11fce233c44fc12f010d0e860388053030a0e8486c8377010a227c467c2232139227e03881850972) (ReplayFast.packedGroup 6 0xafe02882bf114e4a6c33992a4857f427c84c90a30ce6192c3989373055d079e0c084c501c60dbc02880530292125430c81e7101e439486190a90ce6192c3a58281a6e612120f3c0530c32017486a8983101e43948618faf21d6231c9be82ae81c7014c0878181099e0dbc0288053029201740c08495105a37f46fd90b1098a42f40718353213e10fc1d7807d0286229c347821104260a3c21882bf03ce2be41c890e307ce19f42428947124e14a4291872524ea1d3426c828121ca20bc37c41e7a0aa4e9c7cb81e711d62312453d0df25364a7415743af805e00c47d5901f09be07a21a9c05306de052402e8181092a43541a990df21ca0abc39a929c81c70dbc02880530302125430c90e506a6427c07184850cfa229a071c43f00a618648728051029201744a3894926be247c7d6868f0422084c147836b1f2e038c82a81bd264e0ebc80f833d100243827d6c0530c32439402890df05323e5c0719055037a4c9c40091fc86a706041b780510292017424a90d521be0abc4a3894d26be0d4c7d688a78fee438a1a9c135114e0d4a7d6c051148e15e44539054905b0dbc0288053029201740c084950ce612144a28947256a48a49af8987216a421c32588c70d3e1c943a587310e8e3eb485090a921461a3c3588211105a0a3c80a8f9701c6412c0de9326a10f014c02884950ce612144a3892700ba421c294874b0e62131484c90d52181421e2629086a1130a3c7cb508780a6186424a867300a2121495a8987216a017485590c3217e421c86a877321821cc458950878472426280dc63d0de53eb602e90d513063eb27cfc66f12aa249c4cc898b0e1218ac34f436f83020dbc80d8f9f20b2014c3a5864b0292125484387cd219a19c434f898b124e014c08890d70a51421e34c82d32479414635c904d811a093a7cbc04d1f2d3e7e0c080532036043c7cf501b8972133c8634f9f83020dbc0a4805d092a014c25c909b21aa260c8658f9f1f4d406686093d31f593e7e39888c709be1132158d2190d3d05261588fdd030205247ef84cf04463fa27cdc42d08ad0ac67cf8053029206047cd90830562133c84642b180a21254339874b090a4ad44c384c50562421a7cdc181099e060424a8f9f00a642bc4a687cb128e4d7c340810f00a2406414a80e31f36088c9d35019830212547cf80530292131480c90989f373e6c0715019a13e192c85792b5130e1a0434f874727d6203c854482d8056119423384d90ab620b4852500ba796231a7f5c651011200a412c80a724621192027c2950222013c044802909be038446093f71172255405382eb0a493e7e0c084cf0292060425c93629f3706f480d82049f2f06fc07148e789be3e4c09a84d909ba067c13d8fea918713749534489a54e11369e5852486df12e48054353a74e0d4c7d542bb8056043c04484df039905260c084cf0302014c82c81491fba3fa47f2940f010a13147f1864b092a0dbc09a8f930576231a1b7c64b0576231c7c9836f130e4ad4243898300b63f5c113857909123f821b7d0b50d3e3fac3928747044e09ec7f9927b1fc10aee91489890d3e1d1c1138ff3101e3f82158c64b0d3d052682c8181092a014c26281491bc637948469089210e0144339864b021e12144a28947256a48a49af8987118e42d434f8f9f211e1c943988747026a09ec18983192122425414782b10576113407183e7037a4e4c0a9805b0331052624a904d06de043c24a940f215e25144a6894726be4ad44c38149009e230c9d380df01123eac09a89f09187125485792b5130e251c9af89452452013ca0790b5118604d447380e301be0a3c15080031f2e192c953869f09b21c943a3819f062e09ec22790e89f2f42fc860827b0eba0c4a473c1350b3e203c4fb81bf0c32416a461d0af256a261c4a29229281e3e6c46188c711cd05263e5804f00b6260c86c88a70292037c0448fa511cf192c34f8747101e3eba0a4d229009e06f40cc819b264e05241b5820501b24a244738fa500563e5a473c8c7004a40621b7d051021e42bc4a49355128e4d7c02788e7216241549d3836f278d239e85792b5130e251c9af804f281e42d411390ab11ce4e34859864b01c609ec34f828f0e4a04d41895051a15e251c9af894d009e016c4c190d911ce089c453504d809e503c24a90c72172089c856904d20a206fc087864b21763e9c09a90d7252e261c4c593f7124e038c294828f0e4a1d1c18b844f219d4a5e85a869f21921c943a3827b219e49ee2278318a177022485d88c6a09b043c85c90c7009e016c4c1904d1f4d229e02d89831f56022406f81bd03324c9c0a4901f004a229a8fcc5e9106547c6323873d26e544161e681b8a16b191c39e869ea0b312e40c0438387060672826c089118e00a48268936a09f1a34249504da7ee226406f814927f5402e26290b882fb05f49444fef88763f5630991e095d7179c2824939a59e1492473d0b11f4624e4855416982d20562463c02925312146329846689131ffc7f8418195ea0604029848910220604029848913924dac9c48fd526da3fbc8fc8fe089134cbc973818780be4ff20c0d361030201744ea848900a601740418035209e061c0c14489830201744ea805327fa4a5a0c0c181102212223afc0350cb611da244c08701fa06049e0936100a61224826908527fe42b49c6804d006a)))) (q (q (ReplayFast.packedGroup 6 0x6fc826828f0566071c4f18139237612947cb88bf00ed002685383c9009e3e2c0e29005008a215c83d86892392071c08381bf209a0a3c475821306d600244578077092a1aac18289e2a09b013c7c581c5200a041c937806b209a46a2853c1c5200a1a248e4804f1f163bdc77a939b00d646a4083904da00a013c7c5804513e204e48dd849f058523ae8e481c5200a01ac8d4804f1f16215c83d8689051e23ac8dd810b093e0abc4a3935f1f2d23ae3bc889989921aaa137c04f1f1623ac8b8826f222608a4110889891d7013c7c58237047a22668a391c304ea2332137d1c9009e3e2c77b8ef504fa22648a3823b23861974825885703fa07ec031834904de40141f3829920f62abc21b8182913309f413a81fb268e18dc31c834927360ab4009820f049e0e1c1f342c3855e07a69668076809f3bdc77a81e9228e23ac8b8804f005e226426791c3045e088c873911304fa0b0c826427d86a209f2826c89903d2451c26791c3099646ec3a5878116252266027802f11d645c40f491471132020a027c8eb22e207a48a3804f1133017488982231022470a027c04f2376132c0438131200a03f4826907b1f9e07a48a393d70106410401980dd21cd013e0f48511009e00d426292d6809f07a48a38fcf023a413483d918f0052137c86c90a7200a0224026889900be01748d49113092e013a44cd04d20f63f3c0f4914727ae020c82080330296439c12a8899116e029a853c1e900b2020c01990a721cd43660f49147092a12e426791a9238601543a588a6a09b3f3c0f49147127e463c82684950996133c8dd91c3023a137c463874b0899435e4938524a09b07a48a393650066413487350d3900a4732867c4cf00664d92475c1e9228e23ac10f9112a19b18942a248eb83d2451c47582392385432e33381fc91d707a48a38ef71dea23ac11590e6a1870c84860c431073942fe31b848ea17702fc28448eb8066017482548cd8cba07ea06ec1bf01120954013804d035e028c45b88bd27ee23ac06e82dd03c9002602693f7119a002406e50a78a22463c0f591471f9e0a1c284825509be2a5a826c22f042e08ac8e1911310ae45c213ec27d03ed412e344865d042608440fe889d03f53fb633481fc913f0ffc22883d50511002e45d800a83d33fb40f4911327aa472402e889f200a412c8d48051055e25144a3922926be249c8268fcf0112428c8dd810501c20a3c9378211238618dc39888c70a4a463c26c8035098a11da851c13b2123132c04350878ef21aaa82cc0350982020282ac66903f541360f4911300ba260a825c1e922261a5402e89b2a03f09d40fd4fe380b601f20f4cfed1fc641040f484c50972132c267918f235246ec8e1802b215e251491492a7118e13647e78135033e09d482541e99fda3f8c043813b026a46ec0f4901f2385412e10e90e6a03f41047e781af14c208740d990e70816101c80cc03303ed3fb624a8fed23763fc609d80869fdb12547f691c3010e07a640591cf1fc6410444f900501fa04d47e78619102245c422181e909b2137c3af918e9fdb125424e84a32352061c8c74fe380623f8c8d48fe580be12e40414fe38062227c80280511fc603f409d813523763f3c7f68ff122264f547f282af23913fc67f1813b23763fb444f9005026a3f3c07e805100623f948574fed893a125c8e19389231d3f960448945128e48a49af80df037e41ec9b2893f099e463c46391c29fc700c47f291131fc6021a7f2c05d00f93f8e262918f099e470c26591bb113e40140288673092a12144a29229118e3f3c018822722e20874873827506aa07da7efc7250d3d3f5e02f93dc913f04bc02c807d1fae444c44f803321ce087426791c29faf04bc02c923e9f5b00d426380809f27016403e450f857a03d21bec91506f9142628485b50a1d0856162868f0429239e0a68f25264d15ae16290d28acf10cc1ce41818ce64c720a4c56b0acd038e0a4805d01c6060491b8fe48303239c07e80e3029201740c0849500a601f401a802f1fc63e4c08e8fdf21aa3fb47d684cf1fd13eb633c87311f3f192c57cc2b1118d247e3d5864291cf014c0c0814901c641647f288e71fae015402e8495099e13147f48fe30ce6192c48f8fe10f9a3fc49b48579256a4f8c4c38f9313063f7c3a5869e923f038c0c084c51fc6133c7f48053029241647f288e71fae015402e8495123e3fb439888c51f2608e44c18fde923f133c7f493d52811239e071814900ba06042678fe911ce1a3c9ea82131fbe0e2c11c8fe091cf038c0c08053029241647f284cf1fd213147f18af91fe2017424a8fed0e62247c7f0838b24ca08340cd819d051e10dc00b801123c201f42d885bd11ce050c16683cd048a06dc0678f9f2691239e7f180531306239c18285071931247e325867d0d3e262c493852511ce5022138c2710d6a4132462c02909be229e292895712aa48a495a8628905f01441578299279d20b60a692668a530c841af45238d2608421d7c59d02e50dbe194854e849b0934321435382b2006215fc9890d3d079e0df85791751038e029810f0302133c0a480e30f9a0dbc028805300ba060424a84c503ce0d4c15f868f25b2084c147838b0a464b2c87183af20a9148e02890a720960ebe7cb93cd26d10d4e0a4836f00a2014c02e8181092a43541a989830ce6406424287312539) (q (ReplayFast.packedGroup 6 0x2b2a1ec3ad05ea111aa1dc705109102b60568018a8730c841b154378b7a142aa1ac5072867198423c5431a3f6209aa17c44723d620a2a16c5c30a1550ae20688850bd220daa14d305108d483e1fa920f104d22262f48888a84f1a3c10754258bd606daa11c063059950864bf8944a837102ca0d541f8aa20562a0ec21b21e5222644493fea83717ac94e541986f206fc1515417885e0ffc43a8457282b48542fb827b2455504e33181fca6bb0ffc17d935ca82302ec90a437b84060deaa07c0bb0365503629e8b129223178c488540b80c60062a04c705134d4a6e31d929aa807016407d53ff8dce48aa9fdc9cf12c6186a9fcc355007a07f29f0c6e9017e0a22832c2e120c94f7621793d390f6115a4d3c9a71091253e4a784e6a79f10a41da8450a79b4ce412f53c78636080c49193b3920e0a929b1c8170f920c6c9b153b188520ed422a53a788064d82973c43725cd4e86348848aa737202441b491186360fd43cf815f068e244448688ab139606c441580970d7a0a22907d20f068d4e4e217888108ad4e36449937ca71705bc0db537d876e11629bac7b9106d4b3605092cca6d71edc41b5363a612212a9b0c30126bb10ac22b535588560b329a4c5eb280d4cde3e48846a65f0c6c49052cd88be4c7496684e4a63b0fc42ec80a125fb057c0d852e781d647ba96cc0eb05994b5e90591baa59f1a2410752cd92a2235a965c03301054abe4b489dca54b24ac4e7529d817606e294dc6410de5476621483b123b14a6601e81f6a3a30ed48e852978cba07e293dc5eb243949e65f78c9901422daa93ac1f903ee18dc0068210a4b317ac0dc523f80d2123291ec65d246300cc0fd49c9897627228f1c06123c548660a7832aa3fb120c1f3421580c608528e7c611039547363058852a39301944d651718b32124a428c55b10a115ae031856aa227248447c8262a1cf18fc9f04f8b8ec21aaa027c0092226013c7c590e7044a45c28e1c66703f146ee34186aaa28f196c9d850e79022470c0049113009e08a47c550d38cd2434a826c58909253f3e01e8fce8013439c8e1904d009e3e2c0048237228d46a630891e08f231e4419550e7809e3e2c004823b228d429e01e866706ba07f277bc03b08e91ae6334804108f511260479286870f12c42474381849e0f9a004c0090d1e013c7c58ef71dea0adc108820f002600342248763238608f411a917121ce0e1c1c090a707ce09a4241c6b9049d112600482b70d1e4f2400482b70d1e0844006820f009e3e2c77b8ef50906470c11e823522e2439c1c383810891120e0278f8b00123bdc77a881122e208c487381fb03fa09cc134832107ce10d407c417d890605f406f518f8b9a438e0a8855681ab0ad406a50d9829a0d540bb50d3808211e283dc4b12481160e2c1857d0b99412e15a93a0a08312b492e50058ade4a2a038c669097a01c225fc65b097e01c22b9c03f0ae501c601d80709f9f19741aa81fc9f2f195423244b38d0e12ca475c779097e1aaa45fc4d30d750ae634386aa84f30c841ce40d582660c4a004d1c9009e3e2c77b8ef50012003400d80d5238622fc15c8fcf007600e401b918f21ce410410d822d04621954889914722e21a240e2939b200a112c13c804511d646ec0858077116248a4233855b21a523ae09c8779063122fe0068011001e013c7c588bf228e3e5c8c784a511d61de48dd4f97809e3e2c930881121ce08c48b848eb892a013c7c5849b23521a1c40886ab22e2197411890e6917f013c45f8f8a857303548e1804f1f160ae48a388bf846e413215cc0d52386006c006804f1f160ae483d44b389664d4215cc04f1f1607149379005051e011404480ff00ee4fe445740d580360034007804f1f1608a411d82352226451c8738041007a00e48c790411f9e129c06a91a9009e3e2c16188bf2376401415a813301e90356325804f1f16129c11a90e70476451c11e91710452444c77b8ef51f2e1a54802939b008a03fc139835100ee07e4458866724524dd48e64009a392013c7c58ef71dea00247e780d50572439c47591c3045208f411d84a1222645c48a390d9235123ae15c90e7092a013c7c58ef71dea20448b88237044a451c889904b1bee01ac3bc91a9093e46ea15cc04f1f1608d4118904d238503560278f8b003a3bdc77a82b9235223ac802804501fe01dc45888af11724fdc06a91c3045208f411d8235222645c48a390e721b301ac34a939b214f09cc1a881f681ab013c7c580ff0112011485390e70436444c03580d524dd429e343804f1f16007477b8ef50cba07ec12880a709b212bc8c784df237612cc3558779228e0884889806b209512be257847691d7013c7c58f97238623ac8a381c520f7444c112904d902245c27cbc065009e3e2c114823b222649e48a342b9809e3e2c77b8ef5058646ec45f90050572470c114823d047608d48899171228e439c03182b5041a08441c083870c6e11260fe81fb06a209a41f342b9809e3e2c77b8ef511d6451c09981c52226086c11290e722e219740fe81fb04e609a41a483e70572112492c48eb809e3e2c77b8ef5044208b488990e700c6412a45fc01d01fe09ba161c6790096007408b82b383d21212137c045058500260278f8b04de439c10d9113045a451c11a91c3038a4014022823122e2215c83d80212392002432d918f020e) (ReplayFast.packedGroup 6 0x12ac286925b29ca485c29c94f109c62d045c181d517c9539612c8d6b1aee138c39f8a230a762f9a92dc1151fd653c2750c99d1d42138411d8ec09d43172c2dc850b022a096403783cf07c20a246d6c14714452676116899c97d316e42e5850d079e06942e3883b0aea3a845e18b4117d22f843cf815f1b593a8627194e51cd63a846cc8761067a2f2c3608bcc933b267403794e304b253641e783e10512172c0d485b90b8e06ac930803d0cba143411b925b29a615d41108e1d1b2238d4271855b17c1496e1108e18933b08dc3c48683022a53641e783e1051206a40d5856b0422084c92d9261252e26743868df7076612546b38e6b1fd7138c7f5525b902237b24cec3cf07ba00f432e929725b6265c3d78362932f0f742e389912a091e261e783e10512172c2e083d70b720f742e3899d29e60b24a7e822d047608dc92d87891c0a3b6c4cb8e7ea4b70f742e38d231a7e34bc4cbc65d0d122644a8347898b72172ca6c85c10b8e26741f083d729e60b24a7e822d047608dca7f850d059a006c1e7828904b21e244cb925b09c653942598e8ca4b709645ef4997834a37ec74a803d09c653dc6d147898f123a54328897909c6126c4c7c99724b611923c4c67904b21abc34495031bda39ac32e865112f2190c4c787891135540e34483dd0b8e215c4c895030cba541e3219505a9a61e5aa81c5c108fa171c2c78df11b6e3834271857917c553fe1ee85c7008237eca818deca9fb0f841eb94f3059216e42e085cb0b8e2674a6c83dd29fa53fc22e94f9045e08ac6808cf12a071a2432d89910c86201c3cb54ffa9fa334c12c83cf07c20a242e585b90a1a53d467a54fd879e0f8414494d907ae53cc16685cb0b7200d4019850d29ae53f409894e517bd53f60d581a707c20f5ca7980f305992f1e2ad8341178d53e6a7c8041006a338aa7cccf5006637c29adc38b26b553cea7994f929fa53faa80cdf1093637caa7fcce329c608ec10886891bf553f6a7c94f329c608b411782110d123402a7dd4e7027953e6a7994f91a4608bc10b8d3f24de349aa6ec1ab034e5372a7cc5b90b96536401a850d079e0f8414494f329ae00d4a7c94f51be153e601a822f042e2f7c2718e9524de3872a7bc1af168153ce2dc85cb035606a4930850d29b200cc1e783e1051253cc66982211a4e0844344823b1a7d53ce12c94f329eb138c5ef54f399ea088470e82110d1253c611d8e94a9df37e4a76c587073953ae1168d04a9af53aca6b8d42a9d7095412c8dfea9d353a414c82951c6153a62e585c10b72171c6af82971afd539e0d581a701f55396a7284e109ba34caa72cd3b09c63a42a71d4e3042e08b467454e39bc6088467154e1a9c208bc1118de2a9c337ec10b8e28a9bf04c490b54dd826203c2a6dc22f1a7d53660d481ab0031535e12b8d22a9ab14ec90b519783c6465aa69c35703f15346388848e8dc31b5c3708642a99f220c20785f7296e48ac3d587c0a99b17c4049808b0b9a0f440dc54cba42a00dca5254b383c227820c8c18b032200621aec35d29651f0636f86d50c851ece3d987c10c85532621986110326072aa63c433031e071aa62c6650ae611e4133c0c30375098613383bf04c1530e50381d5142d465e0ef81d9166945fe8bf8f750936465a9cfc75b273d530625284a31f0d52fe8c38f6709524632a5ec5f1110a1edca5b54bb880e025c92c54b98d66135aa5bc40f106d15fe2bf85cca8ab17dca2a54a58bee5292a58c3ed05ae52c2847c5f7081e220c41b4f299e524374114908ea96b17dc2078883245552ce33381fe859f1f74307885285970b3c1ea82ca92ef174c9fd8976a963090c13154af8e2652aaa56c60b10f252ae21c8854a95302f490a54a78bd2182c4398626a94b103c0db54a3881e485427e878ca94302f40da507f8f9241faa41c5e92905527e16a88fc9353090c16c89a8a93b10ac189549b910e1152a4cc4032455477630384270f924772a4bc0630419525616d82430d8a02841315493a0f206fc8015447a88e272aa48c705291f109c3038848868b24341a2548d885e21d422a548b88560c0422854898d82521e28b89a6a90b198c0fd54578bc61b0c42d94651051236e1fb931d0f3e236c4e89456a907223491554818bbe20a2a3fc243222551f60a887930aad48ee1c58067247551ee16d94088f2b1e5490c5479a60a212a8eec17f109647740e053db91024f6aa3bc92111f2097aa3ac3b708a923f61f8831b075207b41a188fd04cd51ce33181f8a8e31f7c42954198406248e20f81a3078e248c48b8907283151be10182a2a8db22449d841b1866606c22d5c5310bce4fc2273c4e70b56186aa35c2eb03da097c1e28344a8d3056c0d9546788021152a32c243138a273448188ff11520a9412f821d0e9d518e33386631075518605e921ea8bf10ac1818456a8bb145c30d545b8806221c9b0545984860b6c13154578d92177c4155455881e48aaa26c5df12ed0f061f6944d125e111c1e183c104c60d1c47ec90d11f95136911890b2899514e3cf920ea8a321dc389934aa89f056c2af544d84c60f141a3544b910a4dd2a24c65f273d511e4b08560a653081c99454458dc61b6432154438836211a9e9c30727a54df6448937ca8830fd43cf8826a87f4abc2bd494f934e1d442d5894f1349222618493ec816f103444440ad816e))) (q (ReplayFast.packedGroup 6 0xa0c68086830cc61d6c44c4959835606a49308495135a25648dd8d0092b312544ac849b23763aba4acc49523763a52026c1cd07c206a41e781ab009a31d46078a3924c20a0c4ac4a39892a26b4a6a84a7094228e2a6accf9093233d2607c04d070e06a40d5924924c2303ca7e5249a492129c2548e90a49333f42518cf498eb0e1c11d8c7529fa0e1a63ac04d092a0e1c1f081a907ae06ac9308c0f19ea126467c8a43059a088c93b8ce8981f08ec1c34a4387c20f5c0d581a701f649249a8404d870e08ec0264a399d423a324acc66129ed25262b684728a73048c08a8d3a889b042408a8d18809b0e1c0e683e10b820f5c0268d090a722524226895909621dc466b82cd1a2a215414c8c0f107e4d3c688444d809a34241c3873329fe33d46698cfd118e137c08e844c929314e40268d09070e1ccca7f8cf519a6172c2dc882f19fa141c26f811d028e290a417c4b115e914e61c3804d1a121ccca7f8cd30d320f3c0d283d7034e33e43e78cd7129225644178d1508ae04642228af514722e845ac853903aa31d24acd4d515e9252667a8cd30b9616e467e850709a2137c63e482f870e203c11c8cf08f9f0224081882e809b53fc1c381cd0d62540c3ac8223047233a4678868f042615ac4c88fa906d6335c6888cdf009a541c7508cf90af24da44a4871912b220f43e7550799a6335c0818cf50b9616e467e850702821d2c26f8a42aa0b01449e85503839a1ac466994ff19ea0e1c68a950319fa1d6c2e083d7044608e46748cf10d1e26444298718aa071d2432588c72452262434f866d0ce219cc6888cf90b0e124aa7fc387035206ac93094fd845e338aa7bc4f9273d121e0258486a6cf06a40d2803d02e51e2635892da870f1e247288d2b034e53641c38e490ce653dc6768035006639146f48499046608746128e411c2a39343e688c726b6398c49b8dbd256a01549b354f7847a12841148e411c2a2644731804b0036069c089935b1b7a53d60f49368870f536400d87891ca234aca7a838719d953d6a6c87891ca200cc25c8de9043a490470a4387835206ac11a823d045237a47208e1524c2495c34a8e45094e0e1c72688c7022e4ea2a68c1bf14a94dee0d481a70b12066292bc04b0092011c7248e15135e36f2612c4cb15e92e0e33084bd08ef13e423b4b419bd2087470a4789835206ac3c48018947f20145c14789968233b43c48e451a5607341f083d7184a3934958811709be129451f84b71c92012c92b86830d12311c72d8e150592358c938c2a11821495e32b83dd0b8e49c472d86b124ad49c646287351016399a51fcb4119da1e2472281cd184a39342528d2b09be045c95886570b820f5c51f8141188e1aac9bd876b0ff6396c73388551cc6496e41f8c82988f0f841eb81ab034e1a0c34482c901f5309632b876d099220443558e410d12089470a4b418f12073432b8031099e2d043b686ab0d06311a5a0c789099e39140198de900620f3c1f082831a56393495884df168207b46128e491cbf125c57a4c25879e0f5c1ee88f324e220446de839d1cc639041af8373184936b631e86fa9b371a243554d4b8eda1aaa623ce5b1b2639141e785c107ae16e41ee85c7100a202c3fd88111cbe15d473388551cc639041b1855b107e0cf46234789808200d46f4878919d92f461e785b90eda13e440286f91707202c41b478984622d8a0e6d4d90f1207347228041006a37a46768235046239445b1c8111c8107363c48d2b1cae53641e783e10512172c2dc845d0ca2138c2868bd104b637a401e8d93006633b422e801b034a16e42e38d4b1706119449d8941117622d40fc86671cbe15d42ad8b63013607325c1c495094e126c5c18e509a9700cc676803d079e0f746a584a71ca2204440283629a9700f46c9803319da006c232893b128222ec45a8113039b01dc00381cc97d3199ca694bd18b72172c22e850d0f1234ac72b83cf07c20a24a7a4b83a4a639225a0c1a5168200c40d78d928f1353641e783e105121e246a18b831a0a00cca6b8bd09447047426f8a2297a300c46a58da697071e241e783e105122e0c5e3c23b1dad2e0e1168dff0cba088411b81f91c5a39ec34483b3042526760448103014d1e261e783e1051253643c4899d178e09642e585b917d22e0c2858cfd09c204746d64b83933a0f3c1f0828929b22f1c12c85cb0b72366c22e84e30a1a069c5c181a516820f3c1eb81d503a62f945e8862508ad366e1e783e1051253643c4899d17d22f1c67a803f1b36336a7f5c22b045e33c44088d009b3709646a5c1a51a952fa65e38259034a00d40188be91b32352e0d78a5697d316e42e580350a1a00c4019825909c634746c68be91b3e1d1408e8be7144601ec5ec8217092e36446cd868f29a208425f4c4e30b72172c28683cf07ba132c4d68bd91b3612646d1880506ce20445f44d1d834a53da5e3ccd3006a00cc01894d71a4608bc69f88051a3a348c69983cf0b720f742e38d4b06ce15d45e34ea18d1a0e1a4cec99d0f1208ec69f86831a7e0f3c1f08289044208b411b8d271a4634bc109865d076607e24cec78929b20f3c1f08289133a3a8492d8feb047635dca7382c529e708847144feb84763fac74a804129e308b46fd4feb822a126c7f5525ba4b608ec75754e589c6129c232525b822a09642e581a50b72069c346848f092a) (q (ReplayFast.packedGroup 6 0xe1c0d481ab042e014c026c0330031011e01994d88017110404c8cfd070e01340058047046e20447394099889a02640d481ab1d4249845174099889a002c0f48d37093e0e1c2208539013213640e6804d008e195c1e785b9056619b433c867d1a8e353c3588757130205e437941e9870e0134220800b008e026426f81e90c521134746849f039a2c4c3ab82c28c5313640e68657070e1c9439c874d1d3a3a9c35886830e3221bc37941e9889a0e1c220809909b201340058047039a0f840d483cf034a06ac930828327ca07a493c8739045a38120f4c1ab035249842e585c10b72171c0f484d927ca0f5c2e0876b10aa06ac0d49261034a127c3148255014238147078b6f107e538ca8189911c1918a63548bda889b026426c8387009a11040058047039a0f840d483cf0b820f5c0d581a719a6047426f8cf524c20a0c67193e504aa342439c8bef144a1dac0a08d1510aa03ec5f982c9107e3444115899119e102660e68387009a110400580470b9606a42dc81ab0132334c2268ce324c2141c67a87d30c51001e24b80290a4a23144ab80071172029a3e9c75719321d344058d148c5333e424b8029023a06ac0d38d090e7219e43e781f119ae255c4aa80fb245226641478b2108c911361c3809919a6002c67c804d0882011c1f083cf0b82171c0f58255050608aca718cf110ae264466f858f1a2215e45f54099870e002c2e581a90b8216e42e381ab0132127c2528e8d24c207a611693b681330e1c220804d0016011c04c8237102234ba04cc387045a00741c384410a72013400580470b9617042dc85c7089a4edc025823703d20262226c387088201340058047089a08dc4088e6e889b110400e83870a72012c0f48441070e14e4026800b008e08dc408844c85870b0c74e444d809606ac0d49261003a39ac22692290c5107c639c85248133172c2e085b90b8e4edc6f6804b0132215c4c88db726d2383204cd0af1bc5011e2e581a9034a16e40d58d3f1a023b04757801d0a72127c025804703e209546fd92610a0e134474a8b5f0132006401e8da308c70574226c8b100ed0576914928902ba118a0f8cd3f1a023b047578539008e012c24f801d0b9606a40d285b9035608b46fd92610a0e134474a8b5f17b2006401e81f11b4630c40af80770fa6118a023c1a90356137c4a48e94801701341c393911a0228c41c3804d08824e44760800b1db61ce468085391a7e06ac0d4844d0032006c74a84a509be28246e7804700ee435c4594a098d2a4132005c387088201349c88d010a723b0469f81ab0352113400c85cb034a16e400585071d2a137c1168dfb007a368c2b58141035e2822513c7ab106d002e0e686b1009a4e4469f81ab0352113400c869508820e1c1f083cf0b72198493092db050637ec12a800b0dee1bec3ac817907ba171ca38400b807e368c68085391a7e006c0d284d908d611bc8e481411aee289c5008045011226740ae800aa8e31eac3cb526f902233c2521c65707ba171c3588643100e1ff43cb444da72211323f7ce251c3a378c26f825517b11136026844c88830e1c02684411a0249bc1f087ef07ae12c452182cd044249dc714526f809a110468083871a7e1fbc0d481ab12923b6c75786791a02045400e8e9509360aca6cdc1a9034a00f41aa81708567012c1594a31835206ac4a4d26129e1226625e8948889b3404a79838688831fbc1c381cd0cae1db422688991a120f841eb868919d20b2414b881110161102226c3cf07c2113414181cd0eda195c3f783871462366c2648df70d561a1c1108d271c6238843e78d5e9b370e1c1e783e1089a0a0c0e6876d092a06ac0d492610cae20443558687046e2f56737849b1cd528c61e783e1089a0a0c0e6876d0fde0f5c51884951bee2f4616494e6947f195c1e785b90d5618f4402880b106e1bca518c4c915e928be00e80231a6511360e6838717a228bc08f87ef039a2f445178a3f089a1db432b83e107ae28c46cd82c8967f49bc5ea8b3f03aa2e02937c43f088a3a22518c7ef039a1db41c394fb29ce28c2226c52f28e20e1c22683e107ae0b340e6876d146328c493794e89463287c1758a30947f132451f5503845a08dc6f64a3f839a1db432b86f70c7a1aaa517c7ef19a607343b68657070e06a40d58a3f0dea1be431e8019145e540c674821f29c6534c67855038fde073432b876d147e1be437a863d07c20f5ca814a2f87c20f5c5179503aa060b3410855038d5651c62979216945f34241f083d719d20b2414b94e719ae040ca718d0d19ea16e42e3803d19b615d4355855b0a5e28ba220ccf1079e0f5c68a84530e6e11046024997879e0f7494b94d9007a0d8a4acc3cf07ba1a2494b94d904261ee401e83b306c51fbe0e686b10eb625643f78996947f0f3c2dc8a3e9d43008400e8d2298eb1c6443794708fdf195c37a8683079e17041eb85b90e3221bc41b87ef10a5265e0e68959009a0e1c4cb8d009473125424d89ad1d5d0d7601e835c932f1ac4110822d046e38a46fd8e770d1e198c4cb864292b307343ad804d070e0f841e782830cc6256451c8c751a7e3a8434794f2a9ff15dc2434ea19d423abc0258115003a53fc7718221046e38a473b8fa929ea373aa7fc7ff29ef08dc73b4c758ff607343ad86b10b820f5c607880b10a5303e3418718947301340e683cf07c2) (ReplayFast.packedGroup 6 0x286c3b9876f0b72069c185862716be12ec5ed862900be30145e88c47093a3adc1508e20988f38a41508eda980b35dc24e8d6e97b7069c5ed8c05183630c61508bd0983735dc2518d6a980b3b6c2518e9c97b738a42518e1c97a32e3c60181db183511360d481ab089912ee0d481ab15ea01e425d4b5f8b72172c1e7805d042218a431b863d0a0e4e6c37d4a2f827e28ba59fc06b24ed24c647f8930945f28c45174b2194020f5c2e08a1b0ee621540d28d191b0e28dc5268a2510be1b945254a47834a2892521ce05046a3b6a512ca0b144a02845204a319462290c07f810519f9290e669810b1a7528c666b8d19022e35ca517c1a5034e288e50c92a91415286e50083e107ae002c02682cd14360174033806b276a05045118a2d05ba28da511c5c10b8e163c6de8e491cc615e45234a1b87c228041eb82cd009a288c0a08a1b1ac6396c70a82a1145928365038a0c9447002c02f83e114020f5c166804d0e4a050c9a98a170c2e288c50dd4e913cd28063ae875b1402050c50d4a239ca2393470a8e49093a4cf250dc7590eb61d7402685c10b72189c50bc1a7034a282651b8a0713fe076c5064a0783c2074c50d4a018eba1d5c005806300b2260408649c1835206949c049819302385411d8e28930308841148e50916708dc70c47ef9c5a089473d410d80160034676810d19ae018c45983cf07c21fbc14488cd29c51fbe459800b021a335c032806300c233a467683e107ae087c67889491a120b2414b87fd0fdd25263418a429167002c0868cd700c633a467682231a01215e67c849d29aa2e0c67e47ef99be33a467c85c107ae0f742e38d110746163c2bc837718010436005810d00ce337c0698cd319da01341e781a507ae069c09e81bf13fe3fac0d78ce319b6366c2288cf1087e285a260d4d51a0111de23e867329aa4f42086c0d319da0f841eb8ce9058e0a54026813d13cd040e32b86aa809b002c0268d2b0226040467680591ac5013608f8119021a334c02c8d1880170734005804d0566040a1c3c445053228aa161cd331a7e126469b42b38cc200d426084768207002c42b80310066040c159804d070e08bc6918d8d05860f3c1f0800b00660a0c1c38119035e2bd403d87ee8587538483d82c28fdf01341c381cd079e06941eb87ef14021dc41738457140d215e02687d3001511066998e6b035e0d546cc42c3845e110424c8df282070acc69f804d00160e1c0d481ab0586537c6bb80470206368c01880188207040ca708dfb0d1e08ac06e8e771f52373a3f7c00b070e0f840d483cf034a06ac50782eb0032280401982828fa7132c04142c38fa60acc76d838707c20f5c1668d7705320b0a3e9c04d29be002a161c2b31a7e002c1c383e1079e536401982831bf609545df42b3809a002c1c381cd07c20f3c1eb86570eda1334355863d0d061a24a6c82c90066537414194e90dea0f841eb82c9177e0f3c1eb82eb05ce3014042c88708ad013600581cd0b9616e404286290a0e0acc347804d0fa63b0416182128fa7002c042804d05661a3c1c381cd04261f4c331803303fa08e41d98e728fa701343e98386857712742518e8c809b0e1c3f781cd010a172c2dc800b0c52141c159868f04260b0c2b5804d035206ac00c80330062215c463893b117608bc6ae82bb1b19215e01984408fdf073404285cb0b72002c314850705661a3c10982c3070e01341f081a9079e06ac74a84df003200cc01882831bf6368c12a8d1c85871a3c35885c107ae0b0a026c08505661a3c0e686b10b9616e400586290a0e17041eb8213009a34fc161c6570eae31d4379404d870e002c0d481ab009a08bc69142b38586002c1c381a903560acc760801900661f4e1178052889b12ec57a42b3801606a40d5804d070e002c16182b30c520f841e782830b9616e42838bdf0882137c22644419d2a08bc6f842b3808e1f4c31482b30882128c69f82551bf5110631482b308821136a6d8d228883047412a84df1bf6381480581f08587002c0428629070e0f841eb81ab034e1a2410882cd088203cc2268251247a0b0c3a682b31cbe1f4e69d825500a50ace1598d328e9b06a40d584ba889b0f841eb80850d12002c10882cd035206ac0d380f3089a12ee03d8018800f137c003444d87c20f5c04286890016084416685c1039a195c10984410b7218a4355876b0c4e11342dc85c7100a4f5c2ba85a0889b0f3c1eb845700160e1c1f081a50b82171c0d387e50b1e20448678283167d110625d89c08587172c2e085b90b8e34dc12a93b683d31ac49ca4085870e02140f4800b0c520b0c24a94e10b9617042dc85c724a61102161c38705860f8404283cf03d20a0c00585cb0b8216e42e3850729c2113425d844188823882226d4e10b9617042dc85c724a61fbc220c217276d0b0e0f482c3070d02664378836810b07a41c382c307ae0f8422082c70b960f3c0f482830132002c1c385b90e9a18a4283844d09be5364042825517b201ec5114085823a378c0428d5d0d02022414a93d08c5306a40d586288e9b06a40d58497089a18a601a8018889b37c46b58e1d04aa0a545df444183d20e1c220844d29c114e624b8e94889b07341e783e103d20a0c0058657188e4f943ab92b1098e1aaa220c3e107ae2f42161cd27042e348a159c2551be107a60d581a9009a002a04cce250016))))) (q (q (q (ReplayFast.packedGroup 6 0x1fbe1f083cf034a06ac0178135038b0a1406741418012350c0e28e57025602946ff921700b234140318140870f0af407b41c5814a37fc0048d430a220f841e782d3050a057409494ea82bb172c0d285b903560334063803b0a0902960048d43035600e40d480190012350c01c83870cd202946e987ef203e395a052c15d014a071471680091a860f841eb817b16ca35ec0368b711cae0b1c0888b5f25a52dc601c81a5035609d409a80c696cb00246a18039034a06ac5b28e57025609d40634b6580b234140e282211c590e1e0048d43007214442e581a50b7206ac28280cf04ea395c3f783871ba51fbe0e28e2d00b6088468243878012350c0d58039034a14442dc85cb0a0a033c13a8e5725ee03f474c815d008602940e28e2d02f62d7c6bd81291a0a1fbc57a84d10cba0e1c0fe4b5f87c20f5c069829500da0b1c03c8c0882bb017c68281c51c5a00246a1851102ba09d4458c2211cad02960048d430072125405288b11a0a12a42528ed71d324e249c1865d13630f3c1ee881106c607f2458c0a5092a00246a1803900be3acc24e84971dae3a64466875f8ebe02fc9a941c58012350c28880a500ba34140ae82751cae071440882371cf50e1e0118fcf06ae369c77893a910a107165e38d0482bb00e42e581a50b7206ac06790550a0902960d581a90012350c01c80188013025c0048d7b014a0e1c0e28e2c814b05740528d050a22172c2dc80970a161254252925d1d310e1e0528d050092080400e8117001235ec1128a2f1cf60e1c03280611d66374c03b88af256a4da43fe8ef4870f05747e78da70cba0294682801d022e06a40d592611d32137c0d78077116248a445c885101523bc412894d282bb02946828dff02ba0d7611a8ed6838b018c0e6817d856a0e1a0aecdff014a34140048d7b045a395c0e28141843638b2052c0091af6025c0d581a700b226c40e640098012341408285110b9616e404b850b07c20f3c0d280a500be3acc0a08e9902ba289414584c524b9057602f8eb300f22bd43af849d1dad050626f8497148201e463e40a58012341428885cb0b72025c28581a9034a06ac3148e9909be2d8400c8031035e369a004c10501a614442e585b9012e142c1f083cf034a01bc004828902822892004cb5f003a011408280890a22172c2dc80970a16002473d817d1dda2d9491488b9091e08f476b84af1d32137c2528465014a029c329815d04a23bc41ae8da6895f130c92e448f846237fa0becb5f003a04140448097095e0adc02290d5167e019c7598dd300ee22c445792b527ee05f2004cb5f003a041404b848f1bfe00245af801d020a3bb411a8ed717a21a24035938e891f025c044810516be2dc4914801d0a22172c2dc850b00123bb45e8904100d61a5474c848f118e12dc76b4bd19d66127c1374b9d80ce0e2c1064009808a12bc34782b71f522cfc9da8dd31d6653d40044b71808a25145b28eed095e1a3c15b8fa9167e4ed46e98eb326d200225b2c94511820114070828f167e3acc24f82ae96bf2d7c71644af8a22172c2dc850b092a127c25484a51d663b5c74c865b095e49f4006859326752d7e1128a2f1643204473d4af9834a069c526ca65148f2b940e98a7e945f38b41148ed69437003407d4a179a02492457a4a0da796119225dc1d517390e1e0d581a71401011e0d581a7070e12ec02382b51403018c07d40478b72170425d87750ee60e1c313876f14021c94023830b025e285c50685cb034a16e450d8d3f1dce38a430c821b1bf6198c0fd8041007a141c74a8da309be06bc5b24a1b895208a411a8e311a4e378c337866329a607ec71a80410c922be470e4a178b72170431381a50b8e33f46808d1519d2334c30c821d19c6198ca6981fb1b36343402094f919b6156c2ba81af16e1011e25d87750ee61dbc1c38a1b0b7217043138a17008e046c5178cd2808f3b047128cfd00b2011c10e8052943716e42e086271436285a517c059242d286e09081131a75283676082291c4912ee1c38a01097528262f183fb105112ee1f083d70016018c1648059034e12ec0a380f68977002c0318059021a1db44c0444d9ca21284724438794020f841eb844d0eea1db43b8800b009a0b3425d8af5140e0e1c09e853d0566016c02e805f1412283472284991c9128361f083d7059a069ca748bd09413069c7288ee71b9e311c22281bf17190e1e005800d009a021c0868a091ca23b6c1c38ee69413129c11d8b831c89281e0058d631aee281c11d810c940f0acc02f8d6b093235ba25dc3d70b8221541f082cd0a6e14ec51b8a070976358c2228d86940f396c2228f00897712ec0d281a705420a647338e15276a281c731883f142112ee0d281a71419113650085c107ae16e450d87730ede215451784bb1d823b4c3138d731d9234ec5048305148e389402e8b3f0c523aac74884990899291e0d38c30941335cc0808ec907c206941eb81a714120b447128a37054228365038a02941306a40d281ab00ba1f3400c8ecf006220fc6cf81af142112ee5178a1b0ee628042e583e107ae16e425d82ff060a0b4402e87cd0c52141c5048d1902362c82504c3d70b8221540878a091a8e354c6a7883f149928260878a468977286c3b984bb034a17042dc81a70c4e282468c8d87023618645068a36941306940d3810f141112ee5178a010b82) (q (ReplayFast.packedGroup 6 0x26f41c58a07127e1de42ca874d11611de60438af502761de43f785398a723aba503c079102201ec9bd89bd8b82171c6e7821d1b7226444de858e858706a42e085c7034e065c6e7821d1b722644913858e80f7260c0d481a70332373c690821d1b724f544c886291bae37746e28677246e372403d8499041a0a3c15a82c31ab101ee3148dc51b92126457a807b051a08446ac828f05870224080950480f706940d581a729b20824018807b01e2362c6ac81af0202282a0e2c03301b901e603c82c3038926c697c8a2285870034017800b0586021c475c30715f10b0e2cf88ea838b01e4006802f001617042dc81c505861dd409d80870632113c9a042c38b8216e44078626838b0034017800b006200d44758087027604bc2e585b90a0e2bd416181c513621dbc51f41c5834a069c69d81c51ae526c60d38c1b037e2a142898a7c85731dbc32b82b8858736646cf84a3058523ae03d88b1834e06941aed30325d50736407883680f301e4a6c40ff879e16e437c86f70cbe20da03cc07906ba233c07f805d039a4d4c45881a70ef2060c6bb821d1abd22c60d380531aba060e0df810f143101e602f805d06ba233c0e680ff0b9617042dc85c700f220440c18053276e37ec457c49d15e9060e0d3877915ea060c60247ef843a127471047799c4a0874760435d839a536402e881106b9123e2bc8c1886bb53845a08e50839b03fc33180dd03f609fc02689f125aa002a0aec68b0e3903fe1599091026e04ec005807900ba017c07f866303fa0d540e640ff879e16e496f80ff0cae1db43558807101a18f441b86f481ff538457a8e511c2a03fc24c815c839b424409b813b0016017c02e807902620acc0e68d911b26088c161c8111b4507360d281a710222bd41618a07038b06bca68415d9d5e08746f940ff9be2087474a40dd84ee5212004c0091d8a03743bc80ff1bfe03740048ec509920d7207fc0dd00123b140e681c5007a369c0198d050036057474c80dd092a012c45888511de203fc45792b50fde4da424747ef838a03740048ec509923b5c24a80331a0a19cc07f88af256a121c2bb800d0352069c3f740ff81ba03fc0e280331a0a012c00d849500ed22c606e80ff038a00cc682804b003612549d447ef8332374a07fc1c50066341400680391a8603f407f8b70838b002476280dd038a132476b41c581ba002476281c50ef3132c68241c581ba002476281c5039b12c475941c582ba3a64011869901ba1254517823b047a395c73d8d9b1b4e0714776845b1de2214449b92b5055e05f46bd41c582ba3a6486a868f056e019c10793b51ba60dac027814b26dd057606e8009097a3b1206ec15d001a037474c8af5038a38b40e68d7b00ca01643bc41cd838a38b457a80dd1d32057400681cd1ba6016c03487799a0a3acc2508ed727062c849c4865b136115c64088362839b034c0e28e2d01ba3a640ae800d00123b141f083cf07ae069c0e68d05010e04dc09d8e57058e0a2414a9055037e535c5bf41cd838a05ec0ae80d300de01b406e8e9900123b140e68a2f0d0e1de48a341cd838a22c471641c595ea037474c815d001a0024762806b00ba3acc68284a11dae12fc32d868911d60f841e78e57051208b44668dfe81bb2bd40ae800d01ba3414253849b1dae3acc3f78e2d1642057400687ef1c5a1a1c0048ec5116205c632e908681bb11740ae800d00123b142e583e1079e16e402c805f00b635ec75984991dae037446681710a1a0a243bc813b0a8105c600481711d8903766e980091d8a03746a18171826e4d4a06ecdff03520f3c0d283dd01ba369c0b981710ae220441b040dd820206fc0048ec5034a069c06e81af1cae04ec4ff415d82ba3b5c0e281cd1d322bd425380871a092dc690b8d7a839b06ac0d48019035606a49308dff02ba3b5c01a82351a0907160e281cd02ba3b5c0048ec5035206ac09d8d0515ea129c74c9261046a37fa5afc665113107160ae8ed700123b141f081a9079e06940d58b5f026e04e46828af5094e3a64930803b09f607125afc15d1dae00247628b5f1d3253640178d0516cb129c57a4b5f807613ec97b4b21843637fa247c7f11de905760048ec502ba34140d481ab091e002c72b8019045a00e46ff448f80123b140ae8d0524aa3acc1f081a9079e0f5c0d58779091e04cc09c8af509363a64408880b24c2196c475845505161a0c34482d10621123e0048ec50ef2057468292551d66485c2a0848f097e3a64516c49b15e9123e3bc85cb07c206a41e783d70b7206ac28692610cb623ac14586830d120b44189415d8b9616e40a081cd02761de47d6850d0a81050609b80a5805e0202004c0091a86057401d848f164204d45af808116be00246a1848f164204d40a08d7b02ba0f841eb805d1c5a029476b865b11e23bb416882a1021e28b2052c48f00ba38b4052821d1bfd2d7e24784c502b92c86247815d014a37fc72b8b2115ea131c1178ed6964305046bd8b211d66123c0ae80a51bfe0f3c1ee81a7093a3b5c9b693891de20d9c6d38341172a06fc314805b1ba52c860ae80091a8600ec247805f29b11fbe0d481ab00d600620aec0a51bfe00246a185110b960f841e785b90a0a2c841428e5702ba1fbca754b218a2216e42e585050012350c0d281ab091e00bc09a80c8891f02946ff8d05046a3b5c59080a5091d) (ReplayFast.packedGroup 6 0x3f403c8cd319ae022415c8d0105861254258852f19f201441d78ce301e608746788ce901be019c23b828f056e4f9c684447780f2337c67c85c10b8e069c9da8d110b1e079a06fc05121aa342415793e7128e0a3c9af820d01be0e2c0df8cde875f01443ba80790cc6037413b800d273e1bdc684863d27ce0a3c150821119d10b0e03c82b91a02008409c8cd30eea06a41e781a507ae06ac57a869d058625241d781eb01ba09dc01e926129f2336c0d784770cc607e41ab880119e2345422a844316b111de66d81a50b72171c68685750ab62dca1d7cce3043a490467442c3879e06941ee8cf929aa215c24c84f90cc2226401f804129f2343466d8367068206bc5a742b980f21dd41e785b90cae204426486ab100a33c457a82b9101618f441b82c304ee1bd215dc53908ed060e3a680d581aa08c41128de281ab386410d8dec8043069c15d84c901aa260c010800d00c6019c3f780dd11720ebc11a8d5d030636da1d7c8b9034e35dc6e78183837e278a010c98301aa0aec25884bd099212540c190d5075e281c11a80211d5e35dc5018eda940f172c2e085b90b8e4edc6f88d5d1c0a008c501c10704dd26b673b82351bd9028e11e80a29173041c0898d18875f12f43ba83cf07ae0f7433180dd04ee00f41d781f911720c624c1c0d5057612f426487750982037413b803d06320ebc26484c10cc607e41e783d707ba22e61b1880108a913062608e29043637ea260c229046a378a23bce77045238621d7c2770632198c06e80390b960f3c2dc94d3089e20dc37c92331161035615d84bd099201e40d285b90b8e340467a80d519d2089c10e8cf119c6198c06e82771b36534c01c8cdb0aea343466981af0ab6299a06ac2bb099201e468084b119f212f43ba81a9034a069c06a80f319c633c423b800d00c6019c3f78cd719be334c0df810113fe06bc1d78cda88ef12f467a802d096233e424a81a9034e060c86a899119ae342468882af128a48a47cb84d90a8616540cc81e719bd03563ba807901ba09dc01c831301aa334c1478cd7011204040288476857701e41eb83dd05760ae42608d01129222e4678822719d21a5491394ef13a9252603c800d00d60374475cce9043a338a45ccaf5057201e4680869d0eea0f841eb89ad242e335c45c8ce905a20874189827719c522e60d281a7135e337c0df930f1439130615d877511d61302314c3d707ba0e9411e82251c521a54913806b1bf253b424844c195ea01d43ba84c10d3a27e2260caf505721dd41f083d71d2a4dc4714821b1bf6037413b800d062628e490b82d085772bd43ba80790c5222e426088eb05762f5411a88111d5e126c74a44c195ea18a43ba807919e2204426088eb89f21984239859b0a8d22e63ba80790cc6037413b804103f20c6445c926f098122e61db8bd48c531dd41e783d7074a0b0c13b8319219a115229cc23d044a38a2161c77500f203cc051874d147e13e415d8219046233a215dd50119c503ce119823d19c5028e68082311bf501e650c81c5014603cc57a82c300ba18a43a680790d2a0aea03cca19038a01e4161805d01e62bd43a686290146084c45c82bb9fe214e411982bb00a514e629c8ec0917301741eb83dd11711d363b7868902050b0e07980a31432071403c85c107ae25244c186570ede23c4081868524c60b0c7188e391bc60f3c1eb83dd1016201422a8e3d06c238d4221883f067630ba161c3d70b8228640e280a300f225244c1865701e623c43b781030d0a498c1ee839b079e08647028e0d06e2202c22a8e0f088620fc62940f3814628640e2807901e62524267898281e7286405181c501e5060e0d581a7056a03c2079c05d02fa1d3445884cb099e06a40d385950332038c1198d771d82060c6e740a3943201e407982c311d62bd40518af891d7017431483d707ba281c91388b9a46e1624a7640a389721d3424a83d7079e11543b981c51bda01743148e6b005a4f5473f81a51cde028c15a908b1ace0abc4a292291f2e13640668d2f02022892051c1c51bda01743148e6b005a4f5473f81ab034e03c418994d91ace094413d8031055e34bc6ca8945011204040d788b901451d3602e874c8587195c3b78689099e1aaa079c0790356069c4758d6700b20b0c07948eb80f228640e289491cee38641f081a9034a0f5c0d580d3145e016c4758a2304f634bc0808a8505a239fc1508a03035e00640188d94950b195c5424a238ede195c1f083cf07ae0c4c18c82d1263e1152475c0d31c32172c1f081a507ae16e409d81351a5e23ac51182d11cfe0a845df8b450c5202842838c10945f01e450c81c5129239dc32b8dc1037e28bc542c4cf11e128be0698e1907c20f5c0d382d11cfe0a845c74a23826a04ec32b88f127ca131c9584a1987ae01e41e7845115f1281e73b8e6f093239aa4dec66304fe07ea4c1cdfb043238a24a4c9490466089c6f149499bda087470c47ef89fa4bda161c129025e002a03dc2a127e62e3a03cc07900f60b0c02e805b1b7236f411188111b9d1de62ad8c16858701ec005802f29b101ee03c81a9034e071403d8db700b606640cb838b1306378c69188111bf6428c029937b0aee172c2e085b90b8e4edc24e8057127e4f8c6f8407b80f601e41f083d700b2017402d8d591b7208746e789491bae0b441508aae80f701e4408807b0586))) (q (ReplayFast.packedGroup 6 0x25be2ed944092db100ca464851805621424acc40b253925362f8938a84fb00e413e494980aa4da249cc42d23dd23ae396867905321abc38448c1834a25ba1a7c1a712d909fe331827e839b0d3c0e648b980824152459c403290522c62fb94b6914b01ac4ea4831885e40744188852913306e4a6580ca90af06dc0dc808b2471211621388468fdf180c99b47078fb21f8c37046558c1610d4429462988e617d4a6245ad90fe407229cc71309ff21dc0684375a3b6212442285ad06ea2482278c30708ad12ae445922e891f183444a86268913106c38282e3134d11de309843b10a5118ea1f8846889f1ee441a444d85920b34045940a87bb17d40dc43af8de21e321d0c4390e26486a1b6c7db27590d9e21d861301a2214c38793ac858710ec9de42bb86da0a8a13fc03904fe07fa15cc4f109fe1732137c6af0e0d07360a787908357191c1d0402d805a195423341838d124fbc29a86aa82fb016c932410d854203ca084c4f90de503fe14c8c1c81e70ddc5ff40df8cae352a06ac1e103b62952051c1d514bd01e64f4815f13c101363258464804312ac27c925c8017002401080d500f2260407f80dd001601ac06a807901fe037400580df1302018c03383e10b820f5c2e3804d04763abc6e78d7701e6028c1668edb0b1e3b8c14c848e809b013403c40ff81fe394411a8de881ff08eca78407981aa01e40868ced1a020374a7e40f38d6203541ee85c713021a3c06f8fa9009a08ec1168eaf1aee373c6fd804b0212198c06e800b1a7e003400e808925b607f41aa83571b461e5c0a593b5051e038494488c0809b035406f844d1c92394492b82350ce637a424280dd129a013469588b5003a01da06fc0df047a08ec72040dfa9ee394206ac7fb01be035406e8079021a1a2440880f311663852079c221044a390206fc0d501ba002c00688cd0cae07f44088657079e0f742e388050f2e0d8c32186d9020616749b340dd807226f206ac07901aa33b46718079045649ba06ac0d51bd22044a8140d5846208b45b140a387c20f5c9da94231321011e02080dc804300840044045a5c61e9a010c079079e0f7402380a30cc6037413b803d03f20d8c402804502fa0082022c2bb1a0233a41138cf08043172c01085b90146037402080390a0e006c006803d04ee07ac023807921aa035406f80451ce608f47604045808a35dc11e8d66808b28c42e585b90a0e069402280f31a7e3a546d1808909be12942318b6081e728c42e585b90a0e069411e8d2f027e289206fca31003633f4a7c8cd31a12137c68087312492122206ac2770ede256437c40a3808e01e41e785c107ae0f7406a80a319c633c40798d010ede1fec402880b075e498c68883611a1a3454684883f06763112051c02100f2011c06a85c107ae028c4d68e730ede1fec40583af1d0a498c74480df1cfd028e0108079008e03542e083d70462028c029876f0ff6202c1d792631c1a383c70280df907e1cd466140d581aa338c674821919e1011e01080470b8216e457c844f0c4e22c2023c02100f206940d580ff001a03740c1876f0616011c13780df019e140c03584d0830720440e6827b01fe003406e802100f2060c13741cd81fe003406e80fd004201e40e684d9102209bc035806300ce0ebc1b38a4308ee0ae4161853900a608d47604539893e0abc4a3935f124e149439a87311dce113c844831086cf33f466b8d011a1233e442b82af0e6224e20e6c0ff001a03740108079034a06ac0678183102209ba0c1c063027d03fe01081a9079e16e40d580ff06ce037413b803924c2534c0c18047039a1be2023c30d008d0d9e408836681f703ec09f4367804201e41378367167e536403c826f02fa04fc06f803b09a10d9e4078366898300fc4e040df80f223d406f436780f209bc010817d035206ac1b38019007604fa1b3c1a90356006418282fd00420f3c2dc818327361be207fc02100f218dc31c86610cae198ca6c818304de084418280fe84df13044758d008307172c2dc80b90a0d037e29c8a16804301e43ba802101be09bc0c184c90a5e0d9c05184c1135a18a431b8639042203fe17e880f01fd18a613781830992037c1b384c100f2028c4d680210a5e1dd41e785b90c520bf4108863d08fe1bca314c1830992037c1b38079014626b4010852f0eea0f3c2dc86f908ff20240e643678042060c29784c904de037c3ba83cf0b72198c13b86f70df218f41b394d303990d9e1e782bb0422522c57c418384de037c010813302721dd40c1866301ba09dc01e8367102220144cb4441914a11fa1b3c1f9035606a493081a515ea0d9c11e869d094e1104536436795ea06ac0d4926107c206941eb85b90b8e3a5469f8da31aee28e424d81af1d5e18a473b94d326e215d476f8c4705a2156c5a3418384de037c01081390eea0f3c0d283dd0306536429c84f90cc2226401f83670fde37ec69f8da31dbe06bc1a08b4c8fdf2bd40d282350d3a348c6c681af14d914e657a8539046a129c6f8453995ea130474a937109360ae20c1c18301bd09be06f800d01ba2e0c1378539030720440c14539898201ac57a82b90936128474a426f81be008409c800d01ba3a8409980fd0eea125426484b109820ae41d78a4304de11de6bb82351ab90ebe34782b7272d0b0e6e782351b6d0ae675782351be5037e01081330272) (q (ReplayFast.packedGroup 6 0x198c37947918f223bc600b801501e93bb63ef92629dcf10749974ee38dce39fc41a4edf86520e6a76dc42128f20dfa064c017002203223ddc6030f753b5e1fa8a189da718e43914ecf876a114a764c5ef26d53b16193839c9d830ffc22b4eb78dca20ca1a2c345078d1bae2f986ea9d67034415e8fee8dd71bac48fc7b510651b6e2f9878d106e1b6c375891e9d5f1a1c3214eab8f6e20ca0c9c4330325243648683c69d4f10d43ef8ea190f6214a160c8771a5d024616080909d3b1074382860326c524a621087c9260e1fba412c92913a220923d6c32707cd153e14280390cba07f2155c7ad0a9d0a9e15583c3054d3a661188fe89d2b178c0af94529d234e94a1392629d1b01047f648d591aa24341a14e89860610ac2294e858022005403e4e7f85120a1473dc039219539de20493749ce710241ac84548f5310ac18184aa8f4b10241db949a8c5b1ea431687a49cdf0fb412f4a3f8e2a28fa69bce511a6e032a735c68f0e31399e1f682629cc700340b94e5b8812378c41d4df1a54637c272bc363007a0d82728c013001a032a724c02f27dd390621b8e409c8b00d42844e419aee03bc02d81c69c7b1394952944c9c73345c39d8d069c6b089c79e4e319a1e208c6834ca78d92329a716c24b01664ee2714c6571c1e040a0c7c18f2651389603382ca9c4322a43a74e1da672209270cd11f212e096c7d94df186be37c40fd4265a6720992425c6630de91eee3e4884a8f5f0c843dd87af0411385640f92d09c1f18f437a4e0d831e062400c4e059bfe019c1634b73903a2dca6ffc2cd058e37ee3478212813310243dc80988907003407a435986b222c2048c091090536e62fb94551b721ac40684df98f7221bc4584b47968e01fa133c5f5080e099a6f9ca23180b101c0d285f511821bf46028a168fcb10cc3f24d118f3234426f8c35f0cce0d8a6f6c3f904c637a699c882a94630c845184de386c2198c6084ddd813e1b2413045e18bc202744a745a38b4620a21bac42512060dd212ec24304b9375e43d8d2e8553109438282a89ba710b48f04dcf8bda14122d1c5a31091064e3088193039d37260bf857a8577237c47188a1120e0aea6e2c23321e537067988f1f04663cd236bc70b0dad0d661ac94a4929f146c17284250e0a253a6dbcdb7213e50747a34db79b6e08a411a90829317264c4c54dbd80b201741634db988ee034434581789b6f3c8410e8f2e9b4f10b422a4da38d1e1c6a6cfc3d308a9366e009820c9b3308dc11d822121f50c962a987d70f5e0c926cacf87045e3cb26c9c5b7142d364624c8f689b1b3cf47a682231f0d2d1e02d8b469b173d2c7a688231e91361e0e5806123c135ee202816b018206ca6bbc07d1ace00c40d94d73938a35be8ed87ee9ad74c640e34d67805e01f26b1cd5f19e608e46814d5f99de390c11e8e52832f016c0cb4d5d9c86385c1128cee9a47348c79e40c58be203126accf131e2e08cc78c4d539d163ba41198e109a9f3a2c774823d1a2d352e1a683e69a8f440479e82312129350e02d819c9a7f019c86a4d3ba84e4e9490d4d3780220672699c05d042534be3ef847696833d345a090f69a57180c4e04a078dc6281a3f2c7e503260e72693c00d0419348e796821d1f0d23b630980d108ee072c8f086ff0f8a05ec06988ec904f0fbc4134d218f72423a369c40911060582368c6e71106113a315c6d30c561b4236bc6d7117d347635e82629a331a0c3214d158dd20a1a1b3c0d10e160d9a688c1eb06c1314e21d861318a5343687792cf2239058e1ea828a82c31b943c6400582c600140b04d098b6250da682c81f04920f9a0f9c40503e61eec1b0437586ea0a92680c059010133f6361824304bd33e60f987bb06c933d6250916099e306a419191ec85470a8c1e2837e983703bc60d4ced840643d2133c16b04cd235e47f88d699d31e2c2204ce3a3c2022c5b84cdf8bf2173266dd2250d9d335e0b2816b0031334e0c881ca98eb13545b84c53a486018c7ea4c478c6e4f22618c0670421234623b87df11a130be1ed83cd06c1306e0768018982f072c8fb819c864b0c943cb444188822142608c36106c600f40fd4be58d862f9251cc32300311fa63f48a38929b17d4203894d118206dc1a786fd180b059400c4bd185922f441664bc7836e2f1c0dc424d849a0f9a5edc03911992f5601c933097a3018c1094bc7806e032a5dfc1b9036e00dc98b4b8f8d5221dc3c24b73864a0f9a5b8c1cb23c2018407a4b63930e4ad4157447b807611ea468c613087611dc0e591e10fba01844684b61802e06725a6c4fd0a852d1e02c82c2968b080c87b4b4180ba0832590c47702ba03421a4c34907cd2a16309843b24c5290e2ed86c3105128fe38b864294731f9c32148578be2215a518c43307cd28be47f94b0944b00e480f4a23880e2532062c40502de03140dd4a198d825202104c6430fc608241cd479b8f3625fa3f1c7d90fc6190a2b3c3210acd285e20381b6940f101417f81f3048a0a12386c70d0e22190a501c42528f5231624b88c48913218c2444183899a060a4eac1a529991bf600786fc8c53199431449c1884a50ea278c42d09e126f62fe91f4835719bc0d549ad83c652ca4d3c40d2829265e18593e08a1f04cc287438382a60e0a422c60710891fbe21087ee889f1024227498380c6412a4c0c133070d) (ReplayFast.packedGroup 6 0x129c9cc53e180820f8c1e893e0a7cf191c3248ef31d9a008475d5381903e206c9c053e59cca1e2c73053e3903e0f8c1ec881b0d1a47241638722a7c301c45c18288a7a31ffc7724eaf903e207475753cb807209d49e4c12b262d4eb63ba93ac803f192c3238ea91d361dcc9d6401d803a007c68f53c7a4de434a9dec01d0c8e53929dbc4e308c94ed67138e1f1c46008471753ad903e20649d653af903e206439287271a0e4eb613b884aa753161c3f5539f8942129c747538f86ee15e49c7539b9d52126c68b53959a263af424d8ea4a72333ac711849b1c3d4e3e14b8c0094d7028c535538b8b1248fa9c1d383093a128c74753839d5a126474953818d1a1c8a9bdc81f103a19a432153758ce619d4711536f9d623a5c24d8d02a6d7192c3248ea2941b13743288a0d0a554bf620192fca6d30144988408180ba02029b3c4a115e94d8e5b08b70a6bf2194a214e8991220edc7445353880206ca000c49709ba1944242800108c94d0619e8440a67b0ffc1848456a66f10242f4944a9d4310bc75053318c1a10b40e5532f89960502618c03904ea07ec31b8c309cf70d5c73d51ed880a47b4682871c9e5b016c9eb4d479a8e089410c8f2ca65302f428452e584ea22e24c7c27517b51a0634092e492f3138c014898f12f14c7e10c8f32a633138c12d8bc29ff710047fd530988aa4ec421787ea9cc70054731530787fa48c422a5305880620d233bc677275d4c0e44288b0a5fb223441b52f98806223422b52f7910e526291bc7b9246d4bae1778446a5d3100c4458160a5bf0e9c2234f97910e3e5a96ac43924354b4e0f680528d0f1a1c24552d191063aaa8fac81704864c244e04fe192de1e7ca2341c1884e07026accd591fc11bf60d286fc8ddb10343764e49883e47d2278c1351c910f861ff84f080170f8400586bd079e0a2295ec41d278d4ac61709464a5570fc4a3548a7892e229a473c06111cd364e0d283551b260d22954c22f042e4422952c3610ae60d7a94ec3c9073949de009800d019d2ed62ff86010bfa2ed26e7c56f1b9d49be2b68362892301a424852618026003406352578d2a190a23dc50308f54956993839ca49308d410d91089e9f3d3c24c8f50a487454c24d915aa48324bc2235237881220ea7e1c6c91f8548c61e983c906c143ce00b8011019505ce0a88172a16317dc41d508d9b6e0d247298cef1ac708a470b4d5f9ac6357a2a8c3fd25d1049630b812482d315440b44a31834e28c26b1cd63046e08ec73c4f2f99ae06da6cccd991e5d31962e985d118c9421633186fa9e6b4974239928b0cca0d9232cc6590cba0d82798c65b08f10dfe210942906fd31a65ae8c69013a28f2092d303024a185c98189e2824b07544f0411982324aac08d81251e1536666cc8f35044608e47984f359b323cd410f8f549b5b101c51c8cd706c50c8e05c801882d30c8c0b44b378cc648c22c6c6371b5912ee542843b0b1a072a06ac0d509762d5206ac1db03c22cda051c0d50146035453d4f278cc211ca23dc66108f53c8e02f8081806602021a8c0331a010d261a883489b833c9c8428f23043a08d46e050859e4e08f41138dc09e473c8c11490849e4f3c9c846821904623702846d0fb04363d52793d0b1211a089479349ad8c2e26b494889ec9e5f465c87790f3047a3cba8cbd1971e8e089c79f51978452089488e4a218c7e155a4ffd197298607840ed89fe8a27144c4bb4a1f943e2882919c407034a2ef651c83e6944328845de82e91455287e1798a1e87bb02f41ee437b883a0dea912c5d50ba6174464f52178c2e4bfc4f181db13d9287e16e82e7143d2d860098b6094430b7c16a8a20a3fb17c44ac51f58c0a05fc0e048fba8b223ec4e04eab8bde3aaa737c4170c0e218c40b82ef07d6090c4e089d713be488c78b88ad1cde0cbc22350d785aa435a8f5c1a71f7a073a710ce2113b5451e458944928a93e6e21082eb07e2205c7cd513d860e48d287ac289007a504a86bc2430549433e0df8378a19b1c141fb9456a19722e4a3993470a1142460f682eb215142262f787b1106d09ae1358ca8a10f27049048a18a0ab4824414502d86363c5a811d347253206ca7fdc5f10371066603081989f7b0e4c1f34f0f802e0c9c8fe4db9881e36e26d3c43b1a5e0b3c0ce439387264152135c4770802369c21d861303960e3c6c38fef01a2069440d905507ce024413581b3059e499208cd2ab1e1e04647a24f0d9f7a046c0908f0c9f7b3ef40898f528907003c2414ec1885e3b02742ce851a853a66019807c81e3005c00a80f09ab3356411e8e989fc33f847fd82351ab1405e811902d043a405a376c6ed20f71ed441a505582a644f23ddc4210f921eec982837a8bbb0fcc2ee92fc926724cc3f7504d87de0e9c4b7904ba3d64ae2153d1e7054d41060bf8928a03f08a487b500b934e32a27f6c21d1ee93fae21087ba904b527422a425387e2094c19d832f10493f568e1947310693eb604b92149d9f10a47674f9b8e0a090c9e34f9788063b221a3c3eb068d3da613d83149e7b0fbc4144f1f8d224af263ac5bd18e93b4e31b8ed29e2f090c1f888a0995310047cd4ca787ea20aa5fec6150b992feea5294cb02ed0cd691188a1066a097a5f2cbe519522ff43628ccc97cb2fec3608be497f7329c5fd43af881a0eba513c40d144d3c0620683e69deb)))) (q (q (ReplayFast.packedGroup 6 0x1446588bc818b008403d816f092a4974869859b018905be9cf8cfb093233da062c0c5004201ec0f384950cee05bc4cb854493ef4eb4228499787b2224499e416f818a19dc010807b03ce17242df83d90b6e22e40b789970a1a2f548f0835c932f207c1e883d910324eb4425877108ad05be03d80211172031433b849507a216fc1ec85b70b8a06dc0dc88c10166408c1aa816f02ca11542d080190fee163c033939111e308a445bc22719e519de1e885bf07b216dc1d181b723aa06e446080b32046059400c8d8708b7485c97f89f687474a444d689f683cf4b1c67f84a11d590316010807b258e12542df83d903ce128424c8cf7018a33fa0f3c02100f64b1c24a85bf07b233ec75684a71d1e031645c8e8d24ba434c6008533018a04cc18381c5a3c229aa07fc13702760a22079d38f1d2d01ee1ec92cb00b216fc02d81cf00ba008424a83e307be17140f380f301fe0a540e2865d0ff623c41d1858f05a2116c24b8d751c4e373403d8eca88b70f8c1ec82d10b7e073c70f8d6d1b8e01ec74f42958d3649720e2d38308b503fe0f3802101fe197433493831d6103fe01080f3038a3ad4965805d1c4601646b881e71d5a00cc24a85c90b6e07ec12882750a1634e492e84e1020a02249c18e8f1d6200a43fd88f11016029c75e8eb91d7e22dc150872b0d5e266433b40f3a596016401081e700b601741f183d907be0b1c4cb938301fe35c47118dcb1c963ac414a87fb01e503fe965802103ce265c9c1805b00ba016440f881d08b6197432186a101fd265e0f392cb0042125445c937b24ba021c1ec83e300b20174163805b07a2206c4cb80f901fe3ab46b88e231c96360475c40ff87b20f8c163881b01f2505407f8dbb1b7e37346ad8dd91b031ce414a8c1c81ff16fc1ec83e3058e206c07c81cf07be171407f8e531aca385c72e86850746163c03d40ff903603e46c08e271ac238cc39c80fe9b03206c07c941d1aea3604a14c739052e3072a0ec295155d505624e934c83cf4b2c02c805b00ba008424a83e307a2021c09b813b282a079c24c938f11720acc144538f9c3e088c7234c01a7c222e20f3c0212596016402e805b092a021c09d941507b20f8c163881f103a16fc2e281e71ba236fc32e86430d0a1a0c2c788111801079ea0a83d90b7e073c40f881d0b8a4e3c7158d610cba190c342858f03ce38ea9c7d41507b20f8c163881f103a16fc1ef85c5283a35e46b2865d0c861a1434183a30b1e36149c78d80a83b207c40e81bf283a0a541508e531cba509e32e8d18a83b0f641f182c70b7e073c53a541587b20f8c16385bf039e35c47118dcb1c960a540df8a7481e70e8c0798ebc98030f641ef83a30b7e073c6008dbb043e370a600cc011ac2087c6b44c01a82a386c71d8e330af20dcc14c8c00a82b01ec10f8e80a59700cc24a80828cff3ac422dce97092e3b0a086c3e307a207dc0fe86630511008624a8021259619fa010c10d17fe125422d8e9724ba434c9da80470d363b64010864f0ada3b829dacbff0cd226ae92b8995a84e38aa34dc5c90b6e011c972850a8043116c5ff810d1d2e19a424a937b0d1a3b740108ed90d5e16fc2db881f0b920f9478f8ee521a615643368e8d065a15b4770878b0f4e226c4d5445b821a1254254869b0d3a08f4114804526e2387a022c47d103e17241f285bf0b6e010445c86691d1a4dec92e90d304a2495c78f832d0d1a13642ac93b51c3638ec719845b277e38dc4ca878b00894d464078e7ca17f1abc39386ce936b3a6c9d68e468cff04345ff84951a0633dc74690d30cfe19243de8d0e8cff043467b866924ae33ac9bd868d1a1616fc2db881f0b920f9478f8d1317fe340c24a90d30ab24dec3368e8d065a15b4687878b0f4e26ac44d86af1a0e088c0238cee821b207c1f185c9103a0f942df83d90b6e0f7c33f84a7217e495c78f86430d1a26d4034806500be33841d182d119b233ac689810d1a1526d633f84a7217e495c24a84a326a233ac40e881f0c861a3468585bf0b6e17241f28f1f1a2633fc336864b1fce1234670857706ee4ea41138cf31012343c3c587d1136a25fc35793ad1a0d4ea6675822319dd4d4692b83e30b920f7c2e280331e4607ec9b293d702b200640568095025e04c49a6ce4f0446389a85fc67f0946129c24a8635259633fa3e5ce75044e389a31ac6670cc618dc32583d907be4d4485f804300d201ac02f8ce119d6341c6878cd90cea4f8c68586af054218d468987ff07324ea231ac78b06ee18d43e582048cff2ffc33f8d03092a4b2e02f92ca9d5f0f8c2e483df0b8a04c409b809500324f5c9b2815897ff1974757467f894a125476194150ffe3b947f38dd1283a489c71583770cfe4f8c76e8bff00ca12349a694278442394a9a6c57710123b843298133269a165c2a2534d8f161dec3ba8ee91db220fc357934ca7c7207c40d868d27c6508e3b4871897ff35e471583e307b23b7416882a117fd50763ff83d907be4dc41d15415892a3f9c73c83d907be4d04a09c2251c554ea640e881b0d224ea29a0d22729da229257ecee11d2e3b946d2878b26812bce57e8af30d922a52461c0231185495e40f881d24ad1e6e356879b0d951afe35f897ea4df434c2b7926ea8171d2c3988e5ca1b300f486c53f389322142084c81f10321c943a5873f19fe042468353ef8c96) (q (ReplayFast.packedGroup 6 0xf441ec881910363254649885f10463184770884b901211523e9c8bd1d2e1f3c76c881f10361f4c7358e2a8fa722f43a1801d1032088410f8d031cf2132c4048c9310463b823e7c01d103e206406e8663275a1bcc4258d411ca6136412880290f9e119449d80cb117638ac4ce856b1af11f3e00e86531dc2202473c89b71ba2119c6af40cba75a394c00e8937256a25241108dd108ce340a02bc01b022a19f400e881f1032015c74f864b01963bbc06e8663275a1bcc6a48e5d09b200a43a488ca8197192c33e801d07b21cec34f8989130e48a495a89491bb2119c685848700464ef411d857708ca352472e84d9007204e413a831901964d1c066946707622d82140cd7d1d36014432582808a8f207c40d82b71b45015e33e801d103e206c07c920b0e320a3c3478057130e151c70f864b0d3e1cec3a48e2f275a385a2a3c67d003a0f8c1ec82230a8e1a7c39d82290e3e428c16384cb02620d4238fcd07275a33ba2a3c64b0c8e26d202bc8bd003a4ad44a480570c96191c9b58e1f1b8e3a6c404822308ce4eb48cb4057803a4ad44a4871f0cfa151c02b8223044e08a410286810f921f3c26584671fe236fa3e7c5c90b6e206440d8cf719de33cc9d68a251012341c2868cd51c62138c6564547803a387c6dd846719d608ec70b93ad144a38bc694873b05624ef2233c03309964d9200dc115117a207c40d8ee91e063aa400d8e690e321a3c233401b8a8e3be440d920b003a006c5128d5709c6013449b92b51292377c3e787d31a7e38fa3e9c2291a2e04ec7f147cf903e207401992db1a2e08a471f401b803600a40fd82751aad151e325801d103e206406e8663275a1bcc4258d571cd21364128802908ca24ec45d899d1b1215ac233c2231c7d045608a854708ce1ccc393872f1cd24eb477c4467917a119c31b81150a8e19f43e2801d10361f3c9b588130d3e262491493f90fa6210641f8b2e8fa73c1c75493f31b691f3e23e88bd08ce18dc08a85470f8a1bfc34b867d003a207c40c90a710121f3c7548db50c9600ac34f8989130e48a495a8465129213646ef86f300ce3be42718d57265e353a3e7c01d07a20f6440c881b107e3254668859f199e21ac22a8c788a8f216408a87c50dfe22f423e84670d2e19f4288801d0b9216fc1ec85b71032206c3128801112e203c9b589f70f9e1f4c34f8987256a25241578afd191e325464985d51082186c4b888dd03822e8c6e981cb02660ad42a38c310a192bf633e936b0d3e261c265898f0d5e2bf411e8a511d052bf6357867d26d61a7c4c38d0f14a31e2c44d498f9cfa08f468347d387a20f6422847cf8e4e263a08ac7c50dfe22f423e84670d2e18dc00e81151002203c73c8afd007a07ec52880dd275a350472987cf1af2018c3e98d5e94a3203c40d88190c4a225c1e883d908a23b6440d88190c4a225c74b85c90b6e0c1c85182751a063504286811309c627ba4fbc3d107b227da08ac01d103e206440d8ee9107e300476c80dd275a1bcc6a08e530e6e3254265852f1a0604545284c01907e1ca46004467903e207423386428c8b20fc4078d1688cf19f43e288bd003a1914331866708ce263c39386af0e521cb47708ee91ca61e2c4078e7915fa00f48518d03284219f4a7f8c8a931f22f476c87330e5e396477c880f1cfa08f485193ae88cf22f433386630c8a19f400e83d10b6e263c76c8e9b1de61a7c4c4898724524ad49f98949055e36a46ea8d7d007a053403080190116351401484670ab206e49514afb92fe26224c7c01d131e166457d498f8d5e199c322867d0f8a22f400e898f1dc21e2c600883f1dd2203c73c8afd007a5084645c7c507b20f7c4a482af1ba235e4030814d264e067460d82110735300640d8b2e931f1abc33e881b0d3e261c95a899912920abc44d878b1bb6360c030898f0f8e325413784cb051e343c1088bd5845238da4c7cc8b090e132c68748cb8562119245ec4c901891ef66ae880d1cd1125672e82211c6503fe6448705190d031600e8af480f70f8c1e880fe80e31a943214021907e342a00ec495004201ec00e865d00e249743fd9395018a22f4282880b0f7a4e6c4c78d0b132e341c46588051a1d265e40f88190eda1bca465c83f1195263e03d849500e24974062801d004222f4405939b0f7a197428287fb272a207c40c849b1d3e20fc4c78ea3132e1bcc74d88cb8e52232a4cbc7250eda232c74d498f900a0072465c8191036208c3508cd0917b22f424f849b1d2522f667f849719ed1ef600e85718cba05be40e881f0c85031600e865d103e2074062811f8d12190a062c07b092a01c492e8021003a33ec9c88811044a39c2038c01d018a3a3424a90d3271201c2062c01d0cba01ec010849507a20f6405487fb272a05bc28280c519f63ae4725811f0ae2202c22b4571903615c44058ebe8ae31cdc41f844518f214d451e40c5892a0074054816f00f600842b88531018915c624a801d015205bc03d80210f7a14d4062cdf710224e442b880c48f7b007440583d907a205bc22b86768ae3126c72382371cd914163418f8a82df02a42e485b7275a263c28640c599de087c67940a98b9216dc28380dd0a0901c61e883df0f7a15c200ec0c500f6008424a936f1a063ac445c8e8d24ba434c24f8251065a13642ac8ec300e215bc6a08da5003a001608981af0152) (ReplayFast.packedGroup 6 0x7401c827527920a02465c81f103a1974321865d003a207c40c86890d421bcc3d0816f144a351426f86a518f905be1f183d9059205ba3d0c4dd0e5632620b7ce2f2852396200fc01b0152007440f881d1032206c00f8e970cba05bc74d86f30eae1dac74f8ea90c861a143518ea50ca720fc644416f803e3a5c00d8e93103e206c0b787250e56303c74f416f91963a7c33c801b0ca6007c74b865d1d2602a400e881f103a1afc0b784e1133e34d44a584850086012c3d048cb803e3a5c45ec65d0f47207c40e8d188f4333dc365c1291d3105be00f8e970cba006c74980a9003a207c40e86bf09c234d45128e4702de19b434186891d3e387c357939c8d7f326463e86a30c85194e00f8e970cba006c749801d1ada1b2c4a389270ca61afc7238a251a691b2e40f881d215e0abc70f92db1d3d194e40f881d27ea23ac68c8e9e803f006c74980a9003a19cc00f8d6d26d2252c4c686531c8e19f485a8e9a8d7f138408285248cfb207c40c866304ee1bea329c01d047208ec3a58e6d19ee4a3c9b5869e803f19cc00d8e93003a007c72382390476088c3a58e6d19ee387c0198059251e26449b58ea50d3e261c95a8481129215dc6e38fe30716270a00fc01f1cda08f42bc8cf6803f19cc34c801b08fa007440d857919ee134402582292622387c4a58063132215ac15a898d1d4a3a7c6048c890e0a20fc00f869e8af300cc4674537903e207440c80dd0cc6350432186a30de5121e40f881d1032197432186850d461bcc02743738c96194c770419f84ea04d40cf418180524eda062c4dd09be36a406e8d1e80af341c11d8e588037006c06284cb00ae0dcc3248673030222f400e8d4f1abe4eb44c788230e761a7c4c489870d5a48a497992b5090e33cc67b822727e633ac66e803d0a6e1b2c315863304a21e8c19681f68a6f007426c84e319aa09d409c89831ca2336486a82af1a15121e02b83730c92060400e823d045239b470d8023277a119469884d904ea04e44c18e511ad243541578e8080370dcc0c0801b0fee3a1c11e87cf1a250dce02b8181003622f477287cf1a061fdc7748e79003a20741e8881910362bd42cc859f06e64eb476c882316622cac11288651c562bbc349930888cf1da42a34057803622f402b8ee10fe23b9202bc18100ae060400d84670fe23a1a233c23d0f9e1fc468940579d0608f411382391a1e38dc02b8e608303006c40481810ffe3c120c0c809003622f400e87ff1dca3a94339936b0f9e344c4078f0908ce1a7c4c4922927e64e646d8855921b20602233c73b0e92013c9d68e64830322f477285bf07b203140e581810f9e344c40c823b1cca4eb4027826f1046167c5968b2b151214ec22dc1d913f509be39d8181901e3c22065c73b0d3d00869b5867326e5006e062802100361c9433e88bd003a2024265826f0196340c687864b0d3e26244c39229256a4fcc4a48cdd19c24fe486c855908cd032e00d8021018a14dc29d80cb06aa4a642df83d90d7e203c0e5933d08b5032e00d8021018a09bc404867d117a00740c08ee11b4a194c3c588510ab624dc49e92b525c625242438dd10aee203c22087a11dd20cb44118ed90cc6032c0fe8e2b002200341c5819c8303012c33e801d0c9606042bc426f89962024392867d117a007474b8cf726d61a7c4c392b5133225246e3880f1d5208a411d8e1f1c8e3ea41c580670d1e4eb41068e9f1d360a3c41f826e8d7f167486c45798e4a007434f4467803a18dc3318fa9026e2f5468741378c961e2c34f898924524bcc9f784610f421afc6834115a6e62522010c1150036008439288bd06e61dec3b481371db90dce00e8c251abd04de45e8ee91cf219f441f837308ce340c6af8225026e38aa1b9ce790f8a11f42df83d910360f7c2e28dd10b1e0e742bc837318b904de45e93ad1db21944011801d026e25144a3922927ea119413784e3051e30c46a041379dd239e42e483d107b216dc40d82af1af204cc4c18d410a1a06e409b4021822a006c392867d117a0074325802111961a7c4c4898724524ad44cc89491b86119c6798d5f004608a49d68769009a386c73e8e8109c609bc698828f1861232e392867d117a00742e483d107b216dc40d8227047a08e434f8987256a26644a487cf1abe3384675871f275a1dec3b48d171a160abc1378cd9051e04cc618850d0372335409bc455088631a2010c137047a1f3c6af877b0ed2008468b41378c961c9433e801d026e3a2c41f869f1d02261c3b492b51abe25242338dc2826f192c00e87710ef61d9473e8e431abe3a044bc8223099634c470d813701011f3e00e8c24822b22f474b8e6d047a089c11c8cf71c3e391c02bc4cb0276020200dc0c50036045445e84cb101e1f3c76e8d031cf2015ca0947cf8036203c26581150f9e207c40d8e6b1a161f4e11e8e808f9f006c40784cb11e233ac11e8e1a80af207c40d8e6a8037045445e88191036006c02b8e971dba1f3c76c87d31ca6151c71588cb0996340c4da89b710123b844118cd10b3e16646668ccb10ca1f2463b83b518bd26de4db8e2a936b132c68189b510463b8440489b7844a39e24dac81910362cc4430859f1621232e76c801d07a2206440d88cb136a325c431886118c632442cb93b1191a1f2462a49b5803a17242db881b10b61b0c3608bdd190609d428648cb803a))) (q (ReplayFast.packedGroup 6 0x60449d899300ee094485f8ecb08c6389c114822700a101de33381fb17d200cc73a8071847a33fa02bc23b0472014667f928f1ce9001e402865d103e207408f800100363b34054865d000e0084765881f10321bcc3b58ed50cfa393c35e801f003a0f8c1ec85b71036171471382c9052e087c73a8fcf1b4215d42ad8c21181620fc24340078cba000400f801b003a207c1f1881d07b216dc2e28ec7117a3b2c33c86af0c861a143448ed11c4e001c69e8bdb04ea393c16482970442087c67f8e75251e3f3c7668da10aea1de2003c651030224dc44d878b100a3b32000c81f103a001ca1380008043207c40c87570de5000600f800109ba137c0108ed901ba3502010c021000e007c00084df103e207402880dd0cc64b6c1b94051800e008400f800109be120433984dd00a21c9400e82808043001c00f800109ba137c0288725003602a400e867d1db2351451293cb0cce35f4010936880a3006c054881b00563b646a2805124162892028c48100050006003801f003602a423e801d1032000401580511db2015c0018e530ad61d147158cab18fe087c2688e7900b24a3c7708e99104604a4774816f1a81015e0158ed90a8e38ac328801d1036482c8578a25128a3504914818080a3006c00080a91932001c00080510a8e006c054802b0e7a1d1c7178ef9044e4d42028c01b01520004015800708fa00741f183d11036000c240809705120144019920b03f5014602b84d10e7a31fa001c81f07c60f6440d871901f21a3c1634001800e007c00d80a9003a1c9403b800101ba19f46a083510902346a000c0770e4a001c00f801d020a1d9c1088ed91ca635040008d790ad638ac11080711a050006328805102221494453895712aa000c3569229256a4fdc00080e10c5e0b543674211800e04143b380770e4a007c00e86730c9612041088673003a35f402a8d650d1e08ec11c8cd91ad21f347d48d851ab647c44a444818ad60dcc2408e17047601c467544818452088c0388cee86e734b41118d28820b01dc3928007003e006c054801d103e206c3c38463020a0d441b993cb1a5208a42bc8cd486e70f8c1ec8d611a3608a4113827519b235a49a381351b2603321a8c64b0ce608469b99368820b206476c8ee91a8228943338ee11046326a03bc725000e007c00d80a908fa007440f8819103601dc082835106e61e1c23182111db23ba46bc8e2b0ca2060415e8937256a1a042bb87230d163b944a48dd1090220242bc8ee109a2208c64044819c560f641ef8e7907360894681812f1d09084600f801d0421118e15b868f0e450dce392801d0ece08447294351820a007c392800700360074169878702df01dc1088d790ad638ac10f880f1cf1041600f872500ee00a4003801b01520074331867d0eb208447298ee9023a04146bc856b1c55041600f801b015200742db881910361714110821f1a0639e494793f906e63b842ba8da508ca156c49d8ca1193e249c42e852a80ef014408288c480ab35e46b282231ac1001e00f801b0152007440f8819000e015439280771dde037433186fb1a9205bc76e82118ce63e7a0b7c81d0d42511203bc055000e007c00e865109ba05bc685804b004611944a09229116a262410883511cba048c03b43518cba008c392801d0eee28947818d49022e186450642119dba19cc85a416f803e137435e80550e4a001c00d80a9003a17242df85b70b8a05bc76e87810af235fc9b48947124e043c292416f8e4a007440f881d0cba1afa038c0590d950156003801b003e02a400e881f103a00ac77784dd00aa3b7432e816f1cba1d140388c7e82df19740158eef09ba194400e8a251a9200a40c0893b128222ec45a816f1a16012c08b807682df19745128d490b9216fc2db85c5247a09440b78d7f020a0224053416f825e133c1a84055803e001c00d80a900563bbc26e873d1931001e00d801f0152232c00387a100563b643988c99003602a400f847d1196001c00e87a100563b643988c8709a2137c6a280550c6e067c1f183d902de017410882cd051b04a46b34055803e137c00d80a9005635142db85c5144a396411c8e7d27f239ec2ba80c51de6156c658402b903e206477a4007803602a400f88cb103e207440c872500aa198c37d9445003e037400d80a90cfa207c40c86630df60944003801d0056137c69682390476088c6988cd51a524fe494780330d2603146a681fd1aa2010e1968ce88057007c06e801b015219f440f88190cc61bec12880070c9611f400e8c7d09a200ac23292290085001e6a08e53023a001a015c67d0cc6037401580291a3e14dc69693f9047234c2021c0330cf200744a28957090a149402180fd00f90156392801b0152007c4658679003a1e043be8859051a18dc51280551db23e7c6a24055803e006c054847d003a206c32884dd193a31f4268803300aa07ec4a282510d5a4efa146c8590e4a19e400f801b015211f400e881f103a206c146865109ba1abc64e8c7d09a2190c33388cf00aa25144a386ad2452249c36784610a4a09443cd80fd1a9a394474c40558d5e194433c8001090a120449b80550c06266444d87090f8e152c2128462919f137432881811276249c08d8524851b007c00d80a908fa007476c88cf1a8a137c4638c7d126e134495a9369215e35f41468e2e919f1c9433c801b0152) (q (ReplayFast.packedGroup 6 0xb4493840438036007c67b84dd1a0619bc323872b0dfe1af428880a9003a0f8c1ec881907be1714169811512f21e046098cd51956015416480391abe01944d78991089a20240ac8d131a1e0d5409b879f186d007e00d872b0dfe1af428880a9003a00cc021804d05a61e0400f805e80ab0b4c37f83e307b20b3459f8c130532015202fc2d300be1cac37f83e307b201ec05382cd167e088c70f40a7825201f203dc2d30d7a0f8c1e882891a6a138412c8be6809b013403d4057a452015a00fc4dd003d01ee021803300361cac37f86bd0a2202a40fd807b04ea391c3c084dd193101ee01981fb04a2191c00d801d00f634d427080818356262c85f407b806607ec128866f0c8e006c00e84dd217e1ab402bc9892169010e019801b0e561abc35e801d1d2e194426e80431ca601340fd8a2504a203846a0404d80be18dc4d940438dfe006c28880a9003a0b4c3c0801f897231fa00dc0010036013435e801f0086015c0658eb080af19745ff8cfb099a48f4282807b01023ae2021c01f00360134000801d103e20740218e8f1d62194432e80571f9e20246ce8ebb10a224dc32180778cda1a0c3428eb91d7a1abc52840578002015c352857080af39c402b8171046e392a02bce710d12089471140438086006a00fc1050036007c00080570f9e33ea02bc0a700ee342a00fc1050036000400f8eb9047608a472584671c45007e082801b009a007402b8809003e3bec0c1873b101e3c0a0c1c647030608a47194183a44e0dac1c68efd0ce21e2c34f8987275612c43e885771149007e0c1801f03eb08ec6b14057820a006c25880570fa5060e40f881b0d1a508a082c01b020a010c0c1866f009a1c9c3238001003a3a3c7258cfb03ea0ac400e81811a7209d473d93471d760d544288d9c83eb08f473841838002029c725813b0996020601986ff003a0f8c1ec80811a02388c6b882d105423022082c01b020a060c019805f096a020a0c1c183047633da0c1c01b020a19bc02687270c8e00744bc81830476335473d8d0f056200744288cdd27f212c431a418385a605be34c8d5e822b0a3c14b8b3f19d50416000804d003a191c74789791a72088c11d8e2319f60174997404d800200740218e8f1d6a198c9d68e4b020a3ac408a8cfb006607f4196804d1d721ccc11c8e71251e0d5475d80071b39013608a8cfb166e094406e8d390052041475893ad1c9600743ad802b09b2013449d88bb133a35c42b5811f8446388a08ac1051d624eb4088c23b1c9504169d68e4b0cc6207c40e89970eda041467d8221023e388a086cc0f1d710416725801d07c60f6401984cd030614147118eb905920a5c6068737043e3afc4068e708197340c053c03300be12d47578f2280ef12c402bd37127c5010e00e882e803f12c49b8401b800202a47568bff1d86006c76386630cfa495c9a6401b80363a4c0008ead17fe3b0c325801d003e39d40218ecb0356262491481811a7a09d411c8e4e8087007c73a80011d5a2ffc02b8ec2803f00047568bff1d86010c7668e930c96007400f8e27244e01ac1b5838d1da21e2c33880771d964354727873f0d3e261c9d587d10aee4cec25c823b19fd01de338878b0c961abc03b401f80023ab45ff8ec300863b3400d82511d26192c00e8675014e18dc0fa80cb1d961abc39381ab13121ab44bf86cd0f16208c00f40cb97fe3b0c325801d0196262491481811a7a09d41118e4e819719d440f881b0d3e1c9439f82290e36393c67f82fd00be01f2053cbff1d8619d4325801d103e172440e83e50b7e16dc78f93f90c863b446d0868d0f1621448eb8eca808700047568bff1d86199c92b88090f95006e0008ead17fe3b0c054801d003634f40288ec71d26192c0c092291312010c73a81ab1d96015e11c823d044e393c67f93d51c4d014640f88192109010e749864b030248a44c487ff101e3b4476a86710195006e0008ead17fe3b0c749801d01ba00e49a38ec703f60cb43338ecd00360d546d08441000e1e2c39d801f9da21fe476a401b80023ab45ff8ec301520412003c64b10a211049148631057d000600e801b0152007c00080071d8619cc32580511d9a010c7638057014e34f401c934703f604141aa8da127e624dc91492b513120434727873f0d3d0436339801d10364f2c6ba82af1d963f7c90541059cea08f411c8cff033e393a053c01b0152007c00080071d860144766804300ae3b1c3258673003a207c40d818124522624053929906aa39d411382391c4e393c0d584631d95029e3258181245226242718ecd0b6e20642e28da10aea156c5f08c9f0d861a7a021c01d01ba198c33e8e4f047608e41118cff1cea389c01987cd27f2043476880431b41015e128801f003600040038ec30c96007476380571d961abc39380a71a7a138c070ccdb0301029e000801b1d8e001c76180571d961abc054801f00a23b343258673003a09d4727823b0472088c67f8e751c4e1f34768878b00ef2bec0d540578002006c763801f000e3b0c3258673003a015c69e82751c9e08ec11c82230e7e33fc73a8e270f9a1a3c7688fa9022a373202bc00100363b1c128801f000e3b0c325801d103e0f8c1e8881b012e00a42718181051224ec23188bb1c4e08a467f85791aea022408080a680a3192c00e881f1036199c02b8e4f0cfa28947638d3d09c6) (ReplayFast.packedGroup 6 0x33bc08487391a061a0c68540238086008c3a58739092a0004014937a8047010c000937b1d1a012c0118e5280971a0c72e87350f79010e000937b003a010c02a804d0096394c70b90af128e249c02b852480970074000937b0086015402580298d0600a200dc6e900364972025c04d009600049bd866d003a08847158e33090a251c49381f100af1364257405587c60f646778ceb1a061a0c1648d0b052e30243518c1c80a3008c746404d8006048c08b8e5901ba34b2021c69900023a3401193a8800f33bc681925700bd000e0218003000e01346818cef00be001c001804d1a061cf400086bd008614449bd8669103e207440d92db0d261e046858d13198619146af404d800200742628af4800f000445c86bd07c60f44021828900064dec336801d0d322ffc3418689000e0134263875e809b33ec6778d0b19d61abc14b93a3215d010e000851100571a6c35c859d052900862568294800f1d143958e530d063972001c5110002000c010802b00024dec74680030986001c3478022805700049bd80070d1e000c2618994804701bc1f183e507b2357c11d908c800f00040018511000e008634d801b8b3a1ae2003c001000612b4261806f0d7a4dec33688b9003a0f8c1e88289000e08ec1108e2b0d26357c73d8eb11dc23b74772804b0c9e1abc3c594210909001e000800309861af445c83e307a20a24256806f26f619b4746801d07ca0f647258e5d1ca6012c3578647090a357c84689451cf61a4c9f2897e80070004869859b00020f44869856d1d1a0f7c2e486bd0a2249746e78363117216dc28580bf076e19da000c00100061a54035917126e1000e001800117fe001c0fa8994800f001c0008bff0006006c28880a9003a008474b8e2b0046194426e8465126e00ac1128e7910123b840288edd009a19ec0214051903e207440c881b0d1a190c391920b060a1d9c52288231dd101366bc8e2b07c60f640268edc80873a5c32880431dba1abc44d878b27a1010e15e9380805700045ff800300361444054810b022e35e49e58d408043000c01082291c3d008600d8007000600744619229131208a411e8e1b216a19c43ff8e3a800f00045ff800300563b64003801f845238ba003c02b0002001c777806b21aa007a003c01f00563a6c00d800117fe3b6439880431c5e495c3338ef300d6489c34a8b3f0042137c6a28039003a09d40fb8493065a16242c390c306aa001a021c02b00022ffc76c8229000500ae010800117fe006c28880a901ba198c33e92570056137c1b98d4080570004331925700361444054867d17fe03ca010c01b0a2202a40108e9b0cfa007a010c00117fe000c00d85110152008476c86630cfa26aa014c2211c55008600180230036192c953922913120004001801b0a2202a400e801f047a08a433e8e7d1c5e1ffc03590d5009e3bbc33887310d3d007e00f800117fe000c7298e590452198c92b8e16803f00045ff800300361444054881d0476088476c8e2b0056014434a94448003000c00d85110152000400f8eb100423ad433e811080430004747801f1d62006c001801d103e206c4619229047608a44c48e4b1c46118c0d58eb8803f000c0008e8f0046006c00e865d00423ad432884dd08ca24ec4c9801f04a200a43d18eb880531cac9df401f80023a3c00d80211d6a13740018023003a194423289370cba207c40e92970c861a2403b8e231d7608941ab8e708007006c28880a90002007440f881d000619745ff8e8f003e008475a84dd0d7d00860008bff1d1e197400d85110152007440f881d1036037401580211a721dac75c84df1d7e190c34286a324b63af200fc00100062ffc00f8e4b0036144405487250e8a00ac75a401f800600045ff8cfb247a0944747865d00361444054801d103e206c33e8a251d6a34e432884dd030224ec4c9801f0e4a1cac086401f903e20749df8d191d71000e00d85110152000400e801f1d1e33ec758803300863ad439e800300ae34e4014800100863ad402e937500a900a669c802909ba0f442df83d90b6e06e408d8a0d00fa04bc8f080d5061a2c1a02bc00300361444054819e80ab006c0008e8f003a015a001c0011d62392c08f800100363a3c75880431d6a144405480031d721e043d040038002006c75880431c9614442b580030f0e203c11c8e7080870004747864b00361444054801d01ba19f401580511a72392c39282510052137c463893b245222ec4c4899d1ae2047c2b58eb90cde1a7a00fc01b0a2202a400f804300aa341c331867d24ae4ea202fc22319d5001e00380c480ab007425c8af48087007c00d85110152007440f83e3103a0f6476c8e971a060374331867d1a82495c3218e5309be38ac3468edd05920a5c25c8c06803f007c0198fe4803f007c00d801d103e20746818d0b19ee191c39e868d09ba190c3338d0f0086335402a90b51312261c91493ab10a2118466e879b0c66017c675822319de09d49a38355116d017e346922700d60dac24985770b0e1f4468940559a0619d43388ceb1a2601ac86a89911abd010e26e873d0c8e231c49d92291326262434f862f0cea1b3c675825900d64354677401f8036007400f8d0319ee19bc0218cef00aa335402bc057118d015600d8cf709ba1bfc28880a9003a0f8c1ec8a25279618dc66c8c7d0b32124c0358ceb009b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b5219cc0011c220ce4774821d09c1151e774833990220ce2270d3711c7d0ce674580011c220ce41188d1686733a2c0008e11067208ac734433989c204ec74580011c220f8c2e483d10b6e0f7c2a38d53043236d41af8e3f067213c402e874d1aae416477c828b0a1a4c64754453780624ab2270c0011aa6138474580011c22152c278874d0a6d138674580011c2213842a5c2191c7d138676a83d907be13c42708ee9093a128c75f8ea9127e4d02270cd571daa000470883e30b920f442db874d1df20a2c285825b09c22f7a2a3c0011c22152c74582310432151a2a5c0011c22152c734855b1a2e08d44088ee88ab70f442df83d90b6e4f5c02d80871fe201646ef81cf026a3b546c481b9092a2bd453581bf175614741868bac8a970004708822d042e151e68b89bb1c7d14de77c8ed5000238441f185c907a216dc2858d570516138412d8bd88a5705448fb8525879206da130c1ed04c10c8e05783228a0b02d490044e59ea23d5424e8f5289c7198c3c444dd80224d6226cca7303aa295a266c3eb2879131612284b4898703ac21b84bd848a0bf416644b5886e4b62258c51d01522702257c611009512b6305884e892b16dc2df862688c7184c2314487910e0eba242c887201512061728425281111f62ff89c088cf10b499e446581760a0a231c87520391186443844e88a7348c10d8235222111361c183e686874fac1a1822b045e085c87d4343868608646e24441904a11621f2c42523e90ec6217921a871f1b14501438d912232a21b9c49d09523d721abc80900050d464478626868743bc10e911c85a3224401042c99a422fea15fd187233e126c7be4223a1ca088c84a42b19012114a14acf67052a3dca025c0eb00950abe82a948e853321d4917429790f2189a14ac4991f0d0a0618383ff272509d6a6094be84df4d84407948a80e30bec0384237910e4ec210fc40108a108460758fee83fb03443fb8a8483f712847af41f590161fec23b41f190d6209a08ac4390229007621d82ce8037007400d41bb8dca51520d5c4350c26072c23b838f08b1067e7cb8bfa8307202422c41818f72221c458411f8bee103ca2a8161023d05c620686e7106904de20693fe824707b41739096823f1b9c44c41098212490c7aa411d861a4df208dc6e72931045e4868342822b1c4c1664111881e06ea070c3fd01c104362fa94a08217286436089cd12a21392084cf4f0942129c8a7410587de50c2079c3f523f625ba070c32107620d8a06ac42d28e9032e3548786818b17fc9af40a9a502186a053c101020e3c42040cf1b02263e5203dc42d235101de898909b04b63ed2038c42b258901ae2218445222d017e16280f480af0ffc44440558ffa11da028c4fd2429013643d83e0809710dc8f04047894e3642022c3fd1d11010e21b81ca80570c048ec402987fa115a012c1d514d9008e31b863d0ded0086200945e803f0fe436185d510510076117801b0466446a00dd161045644e2002c2e12811000e2f492fc8003000474683d107be001400184bd24dd000e00e800300363b0a00ec00500023a341e883df09864e249e3401b8006007400d8ecc803b00140018e7500024db4038401b8d3200140008e8d0cd20f441ef879906c615bc35c92c10d36357a002c00300024dec3368e8d0cd2007440f881d06ae006c96d8005003e3b347658649004206ac34f8ec70e66011c7274021803e000c0008e8d06ae3b34002937b00361a4c76886490f1619a4196898925e61e9c2ac86b925821a6c67f823b1c9d007e002800126f6006c40f881d0cd24b6c74683570cda0cb4020801d170612f440790d30ab2007c7778f031df6191c411873b0d3e4bd4316401f800212f492e84d900822e0c002937b00361a4c33688b904a2007400f804f04de191c85f898b0d3d007e00e80011d1a0d5c0208b83097a203c92e84d9000a22e4128881b0ca63c1c77c864901010016000937b00361a2400188b9000a4f84761401b8006000445c801b27c2007c4088ec2803f000c00088b900364f849a6401b80023a341ab82d3008e2044002801b097a203c92e84d9003e3fc4000937b0cda22e4128801d1a2e1c7c6878e391046191c34f898b0c55007e0008e8d06ae1ffc40880050036203c25e8047074a000c9bd845d003e1a5c23e93e7045238bc7198e3f0e52011200fc00110220014023801f00023a341ab8811000a006c3b4880f097a007401088191c7e38dc411873b1925008640882290009006e00080031c4e0a54262822919fd00160008e8d11724b9433493f900060cb41288ec31b4a350425e87cf004a49748698d0309b215640024003800222e402085110006131492e82950106021c02c80bf0285001e3e4804e8007000c000801b000e00840118bff276a011c76c402380024dec75a8eb1008e1a2472582211c45008600380010036000c0108eb5008e0442010c51100020084000866924ae1a6402880078002006c00186691a0e33ec0238bff000d006e2888001005600049bd80230d12357c00d8511103e000440e866900464b6c9bd86930d12206c4078785005208ec76e8ee51dd21ce442040298a221e1440d8e531cba3994734940b1081006e288881f00022074334802325b64dec34480031172341c6778d0301ba502c66a811d0036051c524402380024dec33480430046) (ReplayFast.packedGroup 6 0x183429883508f97219452947c78f0a1ac43c347bd910a47e21cac39507220f9a320c6410ded1ebe33493f88f5b1b2471e408f811e13bc94347a78f6e423a3d1c40f2161148e0e481c70b62148a27bc4f709d615942e647a1802200340ce479b806616123c5c3ff26c11dee3b288968ef3219442e8aee8cc73a34284401b8036014a2c7c431048a0b1c1038819081a163c05681a90f59163e206881908620914005926d0b1d0cf643786630f6e0cf2194c43107b60ca4166476d8a6a4ca23a6c4250e991c7e1d9871e856b184c15a40d587fa0352023c4a3008d1c5e16d87168de70c2c379447d90c211f232ec8710cb917160188fe289eb00442e241c18c0e07021afc87906bd09be27a826e803f219c00f476b883a23b219ac3f10669094e12d82528577107415d47699b0e305a1bac81706e90a8e20e82a2841310c41044767834639ba3afc1a91e1d1d3616d90cc8e6f2d8469b471f88621eba38dc4071e5d1c5e1fc8cfc8977184c25d434980020d221b3c87706cd1c2619487968df721bc76446f5885e21ec1674633a70a18cc7f7456d90e615b2379c0bf1a291b3e10190288d9b2064780446588161192365c17b063624a235fc31b20811aee10b822f22210d1e1d3831b068d1ae63dc81848237222c97484030bee046c5e346b38bfe1202357c5650b011ab6710948e8d4b21743f746a390fa11da34fc30b02851a6e30681ca8d2b14f49f841f18baa07c2340c5ff109119fe3ff8476822317dc088467d83da0b54854467b84864aea33cd0b3223e09547df4677a1e2087489c4675939a274447f88ad1cce0f0c223467387a206da338c1cb086e03d2337c59f08f1029e0f690e88103029c040466b90b6472a333c8790039198e3ed87d50f824b4232ec6d50cba21542d885bd24560f3435d465d87920f5491585b50d75195e3f492728cab2c4c29089f08ca72c4c28b8b00859b0b343c482c68ca3306c166464f885a18346c393311272069c40c84031166223497c845504da1132326c60d0509192e21b91ee8c9310dc07581c68c8f1f6c38b92d48c8b10dc2c342978c160a5a31ac2d7257118ce07291e28b4b10042f592590b4a06da2e4d1e11b0e215a2e2c017002a36b22d2d3310a8e24e2271c24509c5163e12284bd05fa138e16391ff09c60a0a2c4c60b110210bc42945878c1a47bc8f181ca8ae31af497b456d8c1617a442983df10a9156e30580f88a9720dc2d8836d10a5017e031805e8a8f022c01b91e28a8b4784291c3c9037113c61fe948a87c7103451386ed24561b7432143df8d161694915435f8fbe19521a9c06509190cf676492d107960f24941921b06731c3c3e042b5903610ec8fb42858bce14cc313408588060212137c6b3011e135a0f3c60f0fba213a0e2c305059505062a58589028218ca0b7c56f10590566a19850b08e905062a5815902820ce4400800107be0f441af833d186505664dd854b0b1200040ac8def047a33920acc233046a33ca0a0c1590a9616249b88699028205bc0e284a10c6907160008ce5046633ca0b7c3d907be0174291893f1fe2156a0a0c16f00ba0ce42c493710d32050431293fd0ab505061e8854b07b2114400083df07a2152c19c880106c21fdc0b7805d0b124dc434c85bf07b216dc2e281e7067a4f7c2c7855b028204c40dc81c483cf05bc02e81590a9616249b8869907b20f7c0f3855b127e148a0f3c339100200041ef83d10a960d8400083e307a20ce440c881b112e1dc4142805d0b6e4f5c99781b70a8e2f0459e81e1179105be2a5816f0b11056619c854b0b124dc434c800107c617241e8881910360f7c2e2880106c2056415a81e700ba13c49eb8095067a0d4c2c3877b04dd0d4e49f803506a5079e0ac82b70672152c2c49371056a1fdc322880107a2206440d81e70c8e09be312889704de15120f3c5710d320004392877b03ce1a7c31a856d16c635620acc54b0b121a640ac8d5e8c8f079c57a45998a9215ae2ed8fe082b30f642a583d108a200041ef8339100216249b88699103e0f8c40e85bf1032206c2e2805d27ae15ac1668599111e191c49f803502b24f6403e464787c60f6416683d10b6e01749eb81b70a960cf4228800107be0d8419c858926e21a6432387710ab630d461481e11695191e2c486990f0204c404345999032206c44b86250b32020a2b5c8010fee4b6c347856b1a6647841ce893f26ca19ac26e87590b2e225a2c7c56f24ce16840a6858e8c8b19c43378efc8c6b000473882331be9148e291839d041918ce00086350c6637ba31ac0010466089c6f246338466087470d46318c6218cc5e186c1179518ce36486c3186d18c661c8bcd0d8a31322c4c58910160ce2317c03100b605340ce859102ed0cf6000862f1bde382c19e8d8e8c5f36bc19d83411b2d18b632b862c8a8f00042a38deb1a5a096c72c462d8ed61bd22c4c54b0b1200046fe8e790456394a2c4c0011bfa152c73c85890462340a315c03f0ade05da2c4c54b0b1216147f893710b3300d42ad8af48b1300046fe8e79043238aa2c3c55b186515e626c8a9e8ae3000432686491c1515b60008e09046a342a2add3830cfd151e000855b0a8e38022adc25704aa35122a5c80f0671151e12c8d2489c332e460c8705196903fe07f8c088673151c19c8ebf0002384411782351cd2345c043813b115e)) (q (ReplayFast.packedGroup 6 0x2a22145c28b1772219c5dd428b90ba21845db40c193e2076453f81a70c22532460b840b23aa0d3421b824523c2072c0768b37032203046bd81b3117a00f42db828305160f9c17f929b24310d361a689f08ad716a42b5434d947610b460b89b708160d3442c8455267a308c1358c25984a2cbc4338b30984b21744308b2c869b28ec1a686f5162d0d3651d834d182d308e308842d0396062c6c381a71af64bb4671921d26a616dc9e2434d8bfe184421681cb0316361c03d89b723aa102c0d389ab162a308c6bd92ed19c648749a985b707ce0d3498586bd155e4cd42408b12984747546118ac1159224945534c23955e18444c891d518462c0c4928b1a984725bc4e291db184311f45894a3ba62a27c23e5ca3b10d61f2a51dca3d10ba28ea60ec47d1833145c0544c1793e2304e0ef8a64854f0b8438282a708f919061ea8e7e839b073490c87a30c761902220c47f08812ff61378bfc981f1fa41d04c0d802a00340bb436d86da1c3c453432b8bee0caa1c0c017029e0e0208dd4cb0bee501c40c88871f2e060408d8bfb029a501257ecfc91f8a20fc7e34a27881a3b2248fcafd058d197643887130cba52bc2d883a10fb61f5451387c1123d28fe376836c944f0db496a49458f4e251236dc86f0dda03443c9847686570f8c21c840f034a20646fc886f0db622c4a2a87ab0f6a008c51f824d2696073419590f302211b6e207886f11621bac36d87ab18190f8e43786ed07c6289c606ca3f0fb64b523c9c7d5147d05563c98154981721b465a4c098e0a090c1ba89c4980f14c46844c018d3a32125ecc41b17b111ae235850897ff24d44c2d33913092fa6382882e924b217428c86c10d65228e451892497cf08f471a4be38d821b0c5f14be1810e370240ec81d24d902c62f580b097bb091c7064a5188560ffc12293bb21150efe1ff8a5087771c14360851b05ca26e43a883bf077647925edcef72516436a2d3c9c7102a3cf495b85a706692f6620b8c2297ab0c6c1bd4bcb86060e325e4d21f11824c040598e0d13392f0668291eb1de20caa5d1c87b26b92e0e20093dc96c710bc43d947485770fe412182ba96bf17fc4339488931721ec4c54b4ba92e08340339404967f02847df4983a69249ec2f581a51036182c274858927b6023c4c1947d0b992cf62f59259036e00dc045c43311d6022c8f74b37a94a151c90a4299885e0a621acc35908b115b6206856c96571b843c3448f8bce14c42474afd82a6019c0ce4afb8d164e5c2274abf8856224491a4a9f912a00822a8c2fb076e1542529c8932761294618488911d9d1a461f7886905c626e2161c69105852636216898c892717bc3d888328587124c93f806505850ce640986a70e12190a04cc099089e10243dc85b30b621b7c36a854b06da0f4c3cb8339109d29163f087d70c8528961da9206941b267c8f04a03880621d441b47e7886a1f9c93149c181425162385c70b0cb926d62168611136a01ea314ce0d038d073e3088191039d11ee20789c10c5211ec088484d8166030c00c43df909a0f7a319c43b0c652686448945e8a9b18442a685f1034a07248f0854503220f644d049f7848620ba4e1c40b281d26ce308899f039226cc2a249c1807e15cca1987a29377515440087a288f711ec3d149b78c2201ec2169215294a26d62a381ca936702ac0c849af885e21fc4c449ab91220c2465449a5a89a0b5c82545558aaa062c0b2940083cf1c3c0f349a3885a0212291c523133f03a4792499d886e306c0e34999932e10cc2f881c723c206242de850511da264a4cbc0e9298d046e654842d08020694a2a900b023609b418983e7029e306a4cac9571fdd264e91c90d092af03a44ab4991880210b42e44937926e275a4c7c89101a926361868084931703541354989861a48d24c3d387242a52942a38fee930718742f5940724f6069440d84e9011e05224bfc88d075d182630488950a62189a4bcc4f916be20ca4afc4d30c8512ee7f791c90975255e0729239021925563c189518f561c324a5c03b0e41236644283ae8163102c46c80b1036e0304322455d8f3e15724a4d3870ed22d8494349478bd618342cd8819242a5294a658885266e05dca2a826f0a55251690a90f30591250643c80d0927b10e42b6493b8bd6102c46c8547036d24de4af855e924f225499e43518bce0d42486c60d0bd6189a2c7c2fd0b1d129e3608a08894345b47c382252221126e250918d0936469a250c4a7094245f2478c6e710e25152439c8730bd220243ff883707924732476c505220a0252475c60d119f38340e544f989f23c9a465c3ed25d51a562f586948a57069429585cc918f1af442c9454918b0edc7cb817491870bd44319120917b102c0dc48bb8636514a45bc3d3240522d6a0894a900465152453c87b0761226e43c84ac8b47268c4d291db138e168a44ccabf14c2057c57b48898be63ada43ec59f0d5521562cb819c90a320141b248418fba2a12417c42523d120b630685e90a7a4cfa413cf29104e443410d8f7e904f08d410e8f368eef1ddc3b79454904b101c1ee46fb881e1bea154c24305510f5e1eb85c110a909d6a5f8275236e129c7be481f9a8e440485b821b1eb520361fc944d0d924f32229c4531a46425411490e48fbf1b0c8ef47d384063f723e8c3f125791f3e2ea93fb12dd1f362c085cc86a3) (q (ReplayFast.packedGroup 6 0x2abc15889b3066e00144db807b184a034c58b89b70bfe1b9c0608b2908fa276c48382a913ca0eec5514b29965a27e44d48aa08dcf26dc0888b13162a0c945614005962e0ac40028861162500162ff82b1000a030468086e703ff185c59489f8800b0cdc00294111912145c23e870513b622a40ff8a98800b322428b85ff162a1b040024c8985622c4a495c5170009139e2e989631256139a19bcb1713660ac467d807b085a3224201833710b2186443080d50b26115c5368ceb159205d458d8307025604cc0af92791f310cde2ff8337018233cc3738ceb94da077c4fc4337936601ec069842d162611f44ed890705520cdc54c4cd583aa29fa644cb170bfe248e5898b1514ca1dd61fd8b628dcf145c1c74337860e0212192c3f516c50ac655789b30c2e22444918403064a4ec415880c1128a0d74066842d03263f54255845519e6322430c8413066e4b4a209ca5b03be27a219bc8910eea202498242b193662244491832505621b9c18680850826224422c84031faa263430b88c50af2338416a8243102e0cdc41aca5b03aa29da19bc3f103da379c80a8809106a429435e833728ed248e4d98923018233ac6818cd519ef338c42e8cf69a0726cc4488ceb01aa532449180c119aa338c6798815048626a41fc944d13fa27ac4f489e1138a109418d81a1124133ae4918cea9a0327940ec8a72924726cc448830d08b24df41da8923085a0f84654845707d22c5c5328b1515862b5454c8817084a068405086c90636090c16a911299ff090c16a88150d921074101831b03da384ca3b4923936622441868459076a0e949be8cfb080226241ea8465204633fc17f8d01154a2cc456f8acd04860b5440a83f904060c6c4914d01902e21745518add1596090c16a820306360fc44914cff861a2a6416a90a903da2b0a67ec1d514dd33ee47e8a7e99ef29c40ef89fc991333dc0ef809f1912297267bc9e113d602846444cf393ca077c52b4b41846a2d025a2c2d5168933be4fe81d9151533ae53f8ce983b227c2672c1ed1019338e53781df13f5338653881d51515321652a8a8914ee236c54048fd83aa2992421c5ff0152210a3f0c2db11f91dbe4c483d526fa1192373c403061a17dc23f84588c8332143c34465880202ec23290f526a5146628c89f0864b1ee41928461076e4df43e0876f0fc2204a158c30d080605c437386d10c8205c420182b099bb217458a4cdb884a205c8164cd987fe0c1c9e74c858b1a321266ac401085a18446e9899109064c5c4c781cb263606ca668c3fb19a1334e92e829499a30fd45994ccf954251345964ccd8d821b145514cb187a6378a644c2031f6131f604e809f168530a62128a749847145c28c89f896c7216c84343bb90b60eea520c86919611d163a28c88947f21c463e48eb985229021adc35b184519764378a3e86571974195436d8c7a0db2154c2db05511ace21988ea85f72184359409990de02620f3c87703cd0a361fe8b6285070164146400ba116091421582fb00160ffc141476b88761daa2a5c86f0a95094e40a82528ceb0fb433a4005884a0012328c4370ca10b263d382c8929b06944a6482f81a620ba665c1db14fd305620b841b18293306a268a928f6710243d98836996b219458b4cb18d823cf2656c5d30ba22c0a655c2d71541327e52c8ab7094e2ad20ffc6c503fd032e29d80ca99331b1424449b395ca076c53f8aaf16022b9464b89b31932321c0f189f10c222c5464f852301d2039442b8993079202d46694c9f8222532464f8ca195aa0e9c5614c9f934a2b545618b0d15321e7c18d840b017651a49074c9990b22194435801d166126ce30888191365325e5728bb983c2299251dc48914d918d61f68634934b0fbc4d2469f9cee43cc0bb454d815a1a7a291c5f10c22153405a8544822318442aa8111016a02ac4cf819103910446308855502d6148c0c8899f022126ce2fb9215299628ec4d9852b04de26ea0b5c40702d606ca0ffc2db0ea104468f083d51772151201ed19b236612648c1403983fe00f401c81108327525c0c94c93846a42a233bc34900a5064e0c98d9b192508ee11d8221222108b611d822d21c90d26954867685070d241414c958b624de261ad3971869324e0c98d27039d30d661a871c8a9f153c1444c91a1ee450c10e90a897cf2f9c7a9821b21f12f9e118931e894312845f38f5b04524402647c6372035323631d8c8b8c7e1aaa399d13b191246c439991b899131cb439f91b2835306a49274c878baa174c5844c858f0a1f1c3914c83955e035c53f4c819572217455b4c7f949621ac51b4c7d83ce1c2c3214c7990d621946624c77946e21b45244c6198c221b4432886b19a131a64358cc098cf31bc631c86118e53186630885d10c231da630cc7910ce31ea62fc3fb1371317662e8b9e8c1f183ca5746b38a421aca62ec0d71805315643b801c987321bc00e4c37a36e1c9c8de407980f227ca520ca490a2e290261ac249051106561448287007a4bb20c6c195031a0062619c6c105ca1d42618c5210a32319a527c5d50ba2293a5f3cbe7094130a6290851919310d8e3f687f906c5308e0008d4a83f745fc02381fb22e9126e56f83a715990a5624d829497771c1464c4bb98b6a02525dbc00f02ee044259bc519160116a603f92ad00b207221a6d35d101e422a17fca8b10ba) (ReplayFast.packedGroup 6 0x2a64589949113ae488c5728a4729623eb45324931926218d26c1caed03a629b24a7cb17051e2c543f8c8790c16253c1e4909d10a61a2c3f893970f79253e2f48879245620dc01187f1272e226a1ddc71307421f6c5e841018bbe1b041dd8101129d3606170815f205535fe43d881c870b21d41c24d7d86361eea6bdcd75162d35e655487c9156535d656a87c9161d35c652e87c914d135b656e87c9164935a644a84669acb15fc58b4d63875629726b0c6a70dc61e1a6afc3cd04962f1a6aecf2724fa1e1a0b2c407142e059428281b89ab7217c58b490992d224226accabf038d09e608882789aaf247c36645e194aa178453a4d538b2e193a6a8c88d274d1a7e442869e9a9f0bbc17c89e49a9b29fc59e8ad49a970e9c99b8ac0985f30bc5574d49981e2aba6a3c51b13e135165738863163d34d60298f79046a46ca658ca5f15ce057c55e4c7d95c2218c57f4c2f81f2452c607c705162d2ede88b911b09be3eca5b3cc7d16cd2dfe1018a9096cf278405089e496ab1c14557498391260f822bfc5890c1613a440d81a50bd649ec4c193db011e15fa4a4cb1515ca21a458948f190f2034433385eb12911ece3768af1165e21a459846ed8dda216c4318aee8ddb2bb442f8b2c849f515436f88f10bee1c2c20781a5103610d43d986ed049d2526309843b1036252251ccb5510da2d9a1b1c407103610ec30986dd270e361c7f78b610f4228e49198cd7012203441b18a8496f74e1c4cb8fef031214140b5899e8f6721c438587b30caf18dc32b4b5b812e0986361801f2672098232bc70f0cad2bee44380d4889f216406a435b86b6092c00c4409889e1ee420486d1076e32c43d246db8db610ec0688477270e2bec0ae83931a091e465ac886716b5152e06884770d16184c2018819085a069c697854b0cba1b6c9cb82491a0a4c143c891ea94630f842264a03942221845074385885e39cc1c2499990ce31c240ec40126c11d7e1fe93b08c7b2dec42e8b78849f195c387875f21121f0440e9051176e093a12ec2d504b90e06a67863d081e206421981a5133252941c082c8933303ac1828d3090af265c4cc80e510ae264c91c83cb016a1414706941e8acf10243dc844f07660c846f144619962118213cc40b01760c2c13c816b036625640b285b1133e34d20f9c405034e10cc1d983212872395c1b08d0503e60d6c3f185668edf0c243b748d182564852427cb9105de2dfa376c70b10e2303c36f922a8dbb102c05d86dc82e31c2c438813702e216c4376865d0f56213c38786428a7321dc29c88d091cf11dc3ff845888c7145c9fd43b190ea51542fb8a030cbe0db4a674385935e100421781a5103621d4a2a94a5242a4e9c4b688b5272e09c41d883e7070a1e52226c6130876361c9c38fef034e206c201846312da024422646d9861606540a386e30db21dc43ad86568dbb4e1c7f787a111ce06ca2a5c40510de1ee422786ed0dba152a45ec307043d1ad62fb8819080e1ad22dbc0eb0096265c32485b10b7a0624476871a84f302ec2058d7b117a06cc4cb85b702ca4bb45184247864210cc0d386cd048e101468282788d6b34843dc86b5246d2f763dc83b31cb5159e5ee85668d6b28c41d986b5248e30ba6a0d31b1d8a05da69fc40128d934f6201823684c30bac1304d39885a02ec4ac93530b62361c93281ca84f30ecc3dc81f31cae1f8c70682789a6f0c0421682451a6534d60e4817d027934c621991e1038e16c469841c58802517c18680eb009619242d88d31280e05f40e292649a6703ac70286489a63265c4cc81890a0a25f409e803103692afe20788831a423b243cbd4cb0f2d29461828abe8f2f4c6ca5241c580ce07140a2470d81d62894324945f079a381225ec5bb0f2d084e5b9870c80e3192402585bf01d610dc0d38071097a29440338711042534b644883e0944b0c345124d298bfa32e25e1c3ed07d62f0a002c005160111964438e7685a3488400f400588ca216416880051a520074631cd2d10da318a696cb2f10ca2bb2694c465000a1bd4692cb1310c22c5a307caa110c22a92002c46510b200143078b171a4a11944328ae49a4b119400287a910b2183c66eccdd162d26de4fe885d13f514664328a3688cb119428c846505a226dc4f881e303be2b944c58a64936f0b442328d2513e22c5c0f181df0bfe2b9453289b712ee2c52692c0c1153118464f281e315251196168861100960012168ca7f03b62b940ec89f1000a10ac168830101090b460ed8ae503b227c4002842b05a20c0447e821f08020edc23286f920462a646948d25000934a65968acb1a4f333468f4d25880210ac180821f076e119481186c916262b0c68fc2eb03da4282168c0051a3e485c16881249a47076c5724d1f83b62b9400281d5085622444c48a648aa7154ca38469f881e17dc90a94cb294a3b2434f4d179a2e21ac5be4d1b97e21b045f7420b84160b2a68cc86510da330a68bcb5b10ba2d7268ac80f043d1196180824508c9343e18082451a1e1192689c4011ff64c042824d0f8176002a0e2c7650389342e5be886116f1340e0f69020866b242c91182eb066a4aaa675c2eb2291322628b89769367050c0a2802f019d00164d986f500092ca636286e78a2e139c480945885631074158433793de076453e4005800a2c02158c20321ad0aa699089e6800b)))) (q (q (ReplayFast.packedGroup 6 0xe941da8a7f03062a745518a8f1522216c35f4183962a216c6754103999a20f407c8b552396216c58a403d9126167c41e84031aa222cc0018f97046e4cdc07c86bd0046040c793848b16262d5428a803d03062a6428a8b550d2229fc40b86748d23296455392cd156119d60d1824305b62b0c3e88ad4830749ec09c81828a9f2c1c54b8a63155a1d3458444db953a29a458c88db158d111609d8b11088a0ffc140830716162cbc59388930b3e33649c683e126ba115c57a819b15be2a2c55c83d50a2a05fc34e82e10406418482f905d0a9e1a2406f444582762c445808b17107215fc146859b162a299458683c19532236c5614275954229b458d88db159104ee572813b162209d458087f10b3e223c2f58597161e0dd437681bd0a7224342cd8511162a177c58b885f0782102c0db8af502b62c346a6854908be24dc3f743c193e22c3457a8a9908be027c3d64375816e251213acb01162204ec29e8275016e0c2c1e0888f0b3e166c6b08d5d06ce2c546ad92e7155e223c2cf859b06162c3457a845f05ba44aa13acb11027609d441684db06ea111422186751ab62c5233ac5970a7a166c2cf882d0d463fbc9c384ff06be07d425d87ff01ca1e840678475176e1d740978109152a29845798b3e86eb09d426d882d25ce2abc5328a9906ea2c52147c6c9051e513226dc53d111e243213ac2070b36167c57a869517b609d42218b1710be17ac2cd8a99161a2c5422f840f266e52d490a847f158609fc0f690aa84eb1a542cd888f0a7a2c5c13a888f155e2a64586830508be0b9c8954275902e17ac31385fb0b36165c53f8a99161e2c3413a81a30bb2136a13ac59b15322c5458682d72606485422f8805225604d413a466792a624022d7cd732899136e364944d0a92117c4e289cd230e16bc47f84db296115b66428a7286eb1b24a2680a1051f28bc4e6413b82762c020a9c5e9113104ee5728b110276054c5898675051e1d5421b8aae851f0a3c0ae856d10c61ecc4a383748adb351c6078691051e03e458a8885105e46fa0aec60d270e10ec1af866726c5054e589813b162219d49738153155e506c33a92e701f2303c0ae856d10c6110c3d9859b14e250ac99b8b1f101205d4566815f205d15b62cb92e701f2303c3b5941b0ad91daea158885266e2024650917282bb506c30681a7299210cc8f781cb01ca05742b6cb17161e180c491415d903217a4206942b110a289c9bf94b92455054e58892e7034e206c7f79387087621e41af80e90ada034423b8da70fb605740a991ed04920f9c1f48aaf05c62b5456183a70ed621a458a476ba57224b448189130ed51d5630691ef039624ec3f8467595ca29fc0eb814f13e10f06a0d8206829f506c526413b9622053c1e08b1315ca2c0409d8a9910d20fbc50c89cd115223fc3608d4f1a8e1d544f8809f1bba08cc33a43c196262b945808b11029e04ec41086f911962a64973887307de21a450c89cd11fe1b0497385eb01f22abc20b89a5181e3bac1e048cb95322c4497388f110e72abc1f788691432273447f86c110e652c209dcb130276232c58a48f186be23c2465c5e90c1a22664428627105f167c2a047f1a61a27c21bac9fd03ba29c209dd2e702762b8c54b8b09155a0fb417787f1082e090c585870510c620bc5698375125a352c465482fa5ce2ab4a648433160a47bc301882e82772b9458a92e70c1a17a44a387f1110a4cdc313859b0b3e144409d88631a8a31f45528a71159a1b14966413b8c1a17a4313897925ce1fc407c817515320bbc5578c2f181e04cc09d904507124f0c44c88371fce201414a487381422992422c93128b1053e0a7871795ca1bb653f81d713e1053e0a78b00899b1c14157414f96262b940a782078ece29fa0a7c14f16221bb438b8a7f153221a42ef8a41138a476c42287c5083617ac4e888ad11960e94557820707562b52103c207099a2b0a103c43102ca081c93447178dda2a6443483ef05de1c5c28889b90dfe2abca568b168e2f17ac14b8b168ddb32ac5898ae5104233342ef841707de21a452089cd13a223fc45692b90e2e208466685eb0dda29fa38bc7170ecf074c532471794e6270452a46ed83462a641e0d4590e2e025c12981b9080e2b0a0a7cb110dda1d9c5838ae3152e2ab45848a7d05de20640e981d714c627bc0d2840f242a529449e809702b62c2c4318885266e52f49819455116a2b045fd87990f6a1eac35e814f078209341d3843115a51d9e58888730ece1a7c4d84873962a2c4c5888ae514fe2a640e98a6505de21cc362886310321bb40d2840f242a529404b815b110a4cdca5e9303116a2b0c5fd87990f6a1eac557814f078209341d3843115a921ce3768b1514fe253c57281d310e6291a4a7cb2f129e360a523caa514ae253e207893c90e7074c2f4894f10b2110c5238a71294e165c1af859f0b3621cc5348a5d03362bd4533897902fe117c8334a47881e24f458b494f83a6299436282ef103206942079215294a025c0ad893d1572221499b94bd260622d45668bfb0f321ed43d5814f07820934218849a927b24f43f846ed8dda2c023b3caef1512075c4fd46ed929e291c5968aef15462a243768ccd03a60fb4303876714de23eca5d8aca948f29fc5238b131b0b218c5724cab9b0a32ac5764d8585c60b6c5494a47948e2a643628b12948f) (q (ReplayFast.packedGroup 6 0x33a0d8c5e3102a0fc40508265289a27144e78921115606c21bec31b083a3c5c1be47758a6a02f40a141178636107408b470d885a224438641ab90fe06aa132c6c901420994a26476b8802408a3aac53521951c560fc8ed328e64a5c3bf46eda1524a5c80c92752286407c6c645d99bd2097a198c3f3048624d40f686c327990cbe9cb8637242108a61148fdc84a7090c361881506620cbc12985d88a47255c29146df8866233a198c81528ee0cc470e825e88db1424935846d12bd1a8e3518f2b21c208a48494295852a2bd236dc1331fdd02460488fbc8dab1d743b980d08d471a8c10e82351e751a8e887821b1f0508f635186d5044e08f479b46d5a21a08947bf46a3a2ce3d5c11490fc8d3f439c62387c281f7003c00680fa8b83003c50d45b9829a4b721efc12b1fdd0f5e2dc85c107be0f5a34ac7a126851a4e170869184060f1233ac63724162f42165c1790d260b2a06dd1e70561036606d80d91145197687b93a52299195e12082c68c9f1b5436f87c1148a154a194c883060a17cc37285350dd6255441942cd8a6a15b2155c88308624b4476486d50dbe0ca41e687e305560b3203ec8710e16195c03e456d8866265c0e3856d0285093e438824e8c534d1c80c813c88c30edc20187a50f7211822f0c5f30806221c4258836866b0cd448243f787ee52522ecc2db28fd169e21986288adb062419145678be611922afd0e70fcd146e1908bdc89b70fb442243df87be214a01cc40f0bee518c01c43c7a63a057c46a41798e160e84a5785b102f10dee18d8817257a0f1c41f891706f5124e1a3848184860b5c487890b11fe24bc13188c70c69117e441856680fb1c2c43884930f621b7c03e87c0886b0fbc1d385a724810f8e1d6942e878b181c212817f0f923fac76d89db078a4eca1ded041077a0f0620d893286eb1c14171914a81e70eb4079436f886a3bb21b4c13900a504ee21c886f027509fe437840d034e1b6a13ad397269504ee1f185b12956214c38a865c80fb1fa41b74029962204ec014859700f902760e88a6480fb166c580807d013a09d413f8b0d1ad2225406a83c084ff01f404e827502a601f404e82750ada22544f0859f15ea117c13f83ff0612249c1df91f3271a0f544f583a5122227a213fc9e1019a2d9c4f288db13d20ff41db8f352762066c4fa8f9c84eb2c3c2ef8895269210042d2815b1aca167c9d88af5161a180c2a4845f0abe25744b28a7f1aea372456a4183884e30a204ec09d162a193c0aec9f102a72994078c1d114fd027603e8375162901f6580859b1626224c03e8b0f013a180c0ae85a5085a035458a85df0d82216c01e815316c60ffc9ae8a59276211540788aa715520e940af88ba82bb01f4587809d0c06224c0ae80d70d82216c0a9935d0306146c2f0848103a229620c1c9e10eea279a0aec07d161e0274301889308024ec40cd8b150d82216c6a389f109022abc53f8ad526ba03260bf86f920f90276449807d0306169406a8b150bbe1b0406489fd163e29c404e8acc819318342168d872662169444985891b4e03240ae935d1d661be45b38fb90ff63f443a48fca8307224c6b2827f0ada035c30585891d4e1efc14686c106d2060c13a8a64830705d44fa8079030620c480642758bb2074453b809d813a1e7c65389d30bb908de52a817f14b9060e0ba89f513d201e4806879f0cbe403a0a9c6f9019a2d9c7e840f193e6040455840d793f62a240e88a6e80fb193c03e89ef14fa07445318f972692532c3278a7d160a27bc583888d0006100c3dc869f046e2fec98d89a726ba2b4c0788aad02fe035c1728fd880fb3e5c327888d000620e4201807d04fe11143dc823702ea136c9ae81531a8e03e45aa867508b20e9413a81828ceb22cc00182770c3a167c40280871a6915b654089f303a2299a26dc64f080608dc03e80030f56111441c827f1166197c44680230dee03345b387eb0d62054c6a3861d15f9111698789f884ff27f453881d1151501f6459864f111a000c41c840324f64d24a658b0f0f721a7c11b827f181a269c9ae8459074a201c03e820d088a09d655782750e0a2c4a13ac27513e22b5406b91dc888b27f45978ab905ca36da014cb110b2e04ec014830d1622225422c853d088a20f440488110006136c6b492e70c81136e44a830d08b2202400183b50ffe166c9c6819b09b62c1453e8b0916062b04569879f02fe41fa26dc8950a7a0c3422c88110f0a1bfc4048003076a1ffc2cd938d074a136c1ff892728364d741ea8b150ada29a458c8ad912222b1a2b6c175033609d45328b0d15aa35d4561815f02fe404226dc8950a7a0c343c286ff107a19042158a9f28be136c1e680d3028649dc6ff44db8ada19d48ee84db164919d656e8a9115ae2aec46d8a5c888b04ec014830d1622225422c87ff0b122c5a1e0c3c114c9040e2f4888d0c4d00a6588859702762c4422280291306040a2a7c603161d040e183941b07fe224c9ae854f162a2c4c41e80f916aa216c081914b05c22ab22a7c89308b217a423f427594ea29e46be8a76830729a45598ac71b022c62081ca7f16aa181ca4789d7138e248c64f403d87ea0fec52d4029888a04ec588889300521694973864f01aa166c37c854f107a03e458a8275199a2d5433540298b3e2bd45808893007a1be45898ccd020610ac180802908b2) (ReplayFast.packedGroup 6 0x3042262c1fb0a3a2c4a202ca910fde2a921f7c3ef15e1084e21b81a7048a281c20282130989155636a8b1489c72cdc4f8420b8e22082a250c4a1119a207a1edc3db123d129e0758437034e0bf41228405098a02fc5b984e2858701a416141cf886e15541338c1b1c5a073a230c6b9155e044449e8567023a24f42b38461094e0754146889f14e229b443087051a56275c4e38a6f003e295c66c869314b911861db8887121e118244fc93d0302159c1468c25114624c4a3085fd190e227a498c28d030230944b8897323b6271c4988d2b0fde333c66c8ada92630a3458b48a3a8c2321c61285fd16162c1c69589dd12c6227e329861a8367335c0d94567894e076414683fd0aee04944fe8181144627ec4f98a4f10ba159c44893b113ea22661d589ea8acf217409285fd13f234ac4eb89dd138e258c00f861b13ca308c8ea8336894f2514253811d150d129e1468a8b12620edc69589d713ba488c4e38963113229542b38a7d094e0fdc5448a73110e243a2b3ca55076e159c54488a314120c1c05f86bd113d226614689310bfa060451194611132517453e4945851a2a2c212893107fa17f409289e30302288c44c8945150e22449be93b1061229e453987ef13b627744838963119e043c30d49458bfa14840548d2a927b348c49dcccb14f51fa643585170fd124de56e885d15bd24ce56d886115bd24c642c82ff151610244308a86925b2a1c4338a888fd718ec31b87ea924f29e43f78a8a924b17f458588691549248e64189f0922717542eb8a6e848f091c4cc8aec8da72b8c3698af08a3717dc28d49119506075453446b98d722c3a31ecd0b10ce18f235cc8fb0d7233a4002946111f9243e18384588d03308458b40db884a036c34048bf917e190a478c8f1176123ee0888a7e8f071e0c3c286a10dc123e612182db130a007a478c705175923564358cb6919f090c16a946e9197051c0a188c780b2020a45ec1432806051a35cc6b902222ea40ed8c6c9177209490b46b982221ae400281db242e07844128b38914729545398935151122662ea85d117651ae60028111173e07640ea86b9146d133636183f9099921ce43982e305ae2e22439cba105b62e02434c8671911214e2ea801f0a3a4fea425c82514d5118e23184a682230444557484590ce129a3dfc87514611c3e43f830d0c2611dc22c85350b5b16b4387887f0f7e1ff459542798a6a09e2088c1111585210e1708cec82cf215c4ab8167038e350c09f483f83be2d22124cea70f7e21ec75086130876206c0d38b2104922f02419d31b181a35aa418c11b105f005c5fd47f1989e217462646ed8dda450c10e8b408edb0d0c80c8d988d6b21845a94363988a217462142c38586413c542411186c604441468ae4889f080c32e41f390c20b6c0f9436382220d8c35a8ae5089e1db45b78ae50eda10b41fe8afb076e263c2288307084a2db45b58b430e0a1b0c1fc92b1003d1db65728b1703022c54a30842d076e263c45e8c2113ae271c36acb01289a2a62369ca93084a2bb465581f28d7320945ab46b586c6044435a885901aa04441b186b514be2bc46318d210ef11ad635c8afb0d691ae635a8a5f13da2bc42fb92371a421af417d8aec8d6b2b9421683b70d6a1094532898f043e0b4c35c89fb13f21c1423e8b5f13ae27bc4e391d5003e279235cc6b916022c544928b128d73475458a8a9916261b0c17d46b587fa29c44fe8b31131e175459785210d721ad4368c5fd0c351ae6290897312ea271c454801f154a47545858c0f18651ad6587846b800a17d4a0389b50371117e00f8ada86c704441b18afb15c90fbe3f78ace86c70b740888b1715ca10b41fe83b7131e2c542288b13060e1d3454c42dd83be27c213cc0bd021a18cc018803f028e1b543b641f38bfe1c14362948682232b0c55787e302221fc400281f31771091e4368c6883e72dec1b141f18a5e03a44cf832308d507ae2fe8b0e82231f8c08881f11a3207ac0f994110a5107ce0f881eb2822078435c8247000a298c6b88a6d0ba6145c382884283e31b440f5c43d03d621940f88c6283d707ac0f881e103e62c2c5528a71165e0fb43629215012e1b9a0f9c1e129522dba0f8c1e11a4229c20f5c1eb03c217fc3dc81f1000a07cc35a87a3242a1af404b827907da23eca588b2318b235bc47c42798bfe2a5c5508517091107ce2ff8a6314ae29b428b8c9883e352a453241eb83c2117c3698d21000a295c52e8a6907da0b72088c7e3087a07ac088886518c209e40f08d16822307840f587e303e22cc453885d507de09e40888825165e2c9c58585170bfa4fec50c41f183c207ac3f18b15105e07c41f785ff16022d8c58941f187de105c8ea8a6d05c611f44eb89df138e22b40f884470f3207cc6b1482f84f229920f5c7e318f207aa294c1e116dd07ae58b8b1515321fc45dc84071446001412182d707da17542ff8b01161e2c34a2686c9134a20342a489c5139627341d281eb12ee476c4b088ff018a098c6ba84df289e14a23f8c82517710eae3e487ef255e26f216ec2dd07560f023f4d3fb14811f9e2f98e768fc7078c4f846f383c627a2331c535017e1ba433186f28fb74d0c01b803102791f46a30876b0df242823e1c251229251cc8484091834e206c21d80d108ee3fbc04893868f83181c0bf87c906fd09960a2813d0a6a))) (q (ReplayFast.packedGroup 6 0x23602585bf0c9203ac21b81a7000a06ac05680230822084c29d8143136602345b08395058d084e10981e115c61c345778a930a262b82109c00514c629a452b8a6f0a262982056c64902f6012c2fd80eb086e091410984c3058e1bfc1008067015a06240d8800504ce0784578870d159e1f24132426794e229746b8826586363b6a056c0ad0a9a04f429d875b0f360a1a0d5c64901d610dc0d38005015e06ac01181b194b6078455e41ab800a069c21b80eb0c9202bc02585b10b760cb43ed81ab0f422d844d982650f6e4b441598574835703ac15540af848a163c6ab407d91f602bc03e8a7f10fe11641d28057053226bc230800503563fbc9c3847718a61a543d080e502f61f140678aaf04ce20540d88a9714c62b4c0d0837c836329940d08a99048602840d88fb105263eea133caa315ba29bc0d085cf06f901f6057807d019723ec00291fd0df6032c53d8a7d14e629d45448131875a2692065c5f110364e1c42b8fef0c2610ec5b080e90ed2264c22484fe80fb118400280a31fde039403e8a6503c2099c0518005270e0b0c7f7836710ee1b8c3538d61019604c40968ae119a60a1a232ca5903c22aaa03ec43b0c26206c2f7807d0e16135c3b4418381d2501402d8144815f11943e08005030610041c68a831f2e4f3c057418388ca1f0447d869314aa29f45398a751516060c0d082430362227e7cb8a888d272abc512889116962a645a28ad488cb1f0464b88fb14fe118442b87a708ca2c2c5528ab915e22cc424d89a488cb10d42308693155a2a5c5718bc308ca2b4a349c435018a226444f83ef24121a4a44fc3f51532119456a489995462b7457783ed08c903160028aab156e2a346bc80c5289910d60028ab315d22a74592887117b22b6412186c905ae10d23f4c005161d1f068fe8c9711220f8453f4751822229da231c5d708c50a9e0d681d511450a6e382831b03463a743e0829b23b90a7e18d84230752080c86782a68523237421181a3063639244908291053e1d4228dc31b0a35158e2ed85628a2717f428944cd90b613323eac025150d177e2ef87e88e1b0014574437586061c3213fc86306e9040642d810082e305c413f401380261f5220ac3eb0829084e185821290e723ac0144871800a2c12235c40108d505e6438817883570c340d547558cc61d523b7c8910edd138e27180288ca7194c01447d7995a00a21ebc40129150f3e1e783d68aa71f5c2a9486f990e00a21b6c63706d9118619684608d730cb435c484f881a3b8a3eac01711d91f4643d91bc8f7707b47d7456b8ad61f3a3dcc7b9142a077c59947b983b2075450247838486339232ec2d50cb91dee0f682eb0fa11d860af85988e37090c16a86b0878750bc1e1880c8abb1574a264415882a4b7a2b1c79f12de4b0c2b146e783b62eba358c31b0752506233dc8770a6a0c1438983a10faa1e0a31ad31d11ae0fda091c3ad02450b2e439884e822b04541e682ca8b6f07545cf433d867a16da2e8c31b074e24a22e7cdb3035e35522dbc86f01a22c843588eaa8a370ea43dd43c187d60f02240c3f10dcd0d1e12182d707d60e9c2408635068e24bc3cc92231a3a1e8a232c2d707830e9c1e04267882221dc048423b883a233a0e7c31b0cf5059618d83a9125103be54081d913e5008e01185d70ba2174c0778a6314462c0a077c0230bae17542e780ef144605942328a6e82cb03bc51180230bae2ee452f40ef804617442ea8165104a03bc0c08b1c82cb17442eb8a668047038498a802313e103be4d68a23065a118490b894d180a073c1338613002a03bca638b0f133a05ec57281e313e622644fe402381c2227c49d832d08c2012c2d880eb0c92084421b8023060a233400280e10c2e146c20385b71ab206dc0b2817d0ee2019c0a2877b0ec208ea28dc0e1192d117e3d08b6104ca26cc02d853b0105008e466800501c2227c30b802314e62a1c5418a7d14d6145c2fe861b12ee25c454491db0a3637e44934023865a118407080230b6e325a011c0e115ca0cb42308649119a00145b0804b0b62194c0f5821117721c6c0338023083f186c0028973138e107c22f82d080470cb4230804b0b6208445dc840701d61ee491b8023248a22dc23f8e5a919b03844128c9690a717f442948a3967607845d0471f89ae337a368c6d11422078451e46d183be078c5ae40e1865a11840c7828d065a1184022832d08c2228c1fe8c1708d62c3c0c086d1076e069c21583fd0642385438f84f501c11b4632a82d106b6186c22fc97112e6476c4e384050fde117c56e42d1965e2cc455282d10da1228e44f8a7e8fbf0fe43ef489f83b62b940ec832d07fa0edc230948b13e120ee475861a903f05fc1d542cb8e2621c416592d48ef3159415c477180c2389238cc8370ee220ea36ac86b16291aee593886515d11a4e6608ae2815f02bc5458d7314f1107e5828b25289a2a72073c427083e2b7a057ca7d1512513453940958496039c26a80af012919fe6de80828bff474c38c4199a5920662111cc910bfe088a32cc779162d17fe35d8c9089e3175c2e98a6286c3203c33f435b8bfe34a20c7c3b709e103861fe8437034e0c840c780e106c2395c1ad4555938e15522d9d24b1335031690480c48acf16cca16428385063912116c567045a36522b3d14319263d3211dcd8d0476407c8a1451d8cb2) (q (ReplayFast.packedGroup 6 0x2a1c2fe83eb0351032e002898703d6194c1478653130e2c5415583f5000a270c36e815b04e21bfc4dc8b230b322c6a055c8fb010a325c0098005015a1f5c0558a7d14ea2a2c5da81948157001406580ab01e62c145818b090bfa194c3e740f3800a07ac067c65304a502ae065828707d61f5c23082d3000a4854a6588d10156169c0f58653155e186c4b8897b23b622b4610849b2571032e1698005138650440ad80cf031d031621987a0815b021464b801323fa0c42042cc9700260c1447d8085019629fc18282d3130e2abc58a8b0d15ca105c079408580260c1447d8c97010a29fc3eb830506160b4c05680c5020a04c20c7cae9164a2c645ec80f282632c0c5848ae3182a03ca082cb1515ca04c454c40c595622aac55c8ab708360eb43cf8104815b0c2c01183050eee4854a5294cb007223440558135181a169c10683b91b810216009830511f60c2c64b808514fa29ec5398a75075a26943d38a88810b0b4c42b830506161e9c21a80c5010a02b413f40c596162b8c1e08ad2815b008c5728a9919422692042c0c5157101f653781e115dd004e009807d015a29fc1c6898b085a0214329800503d610043eb93cf1a72107a056ca7f00fa004c002842d03d602b40e68111010a063c52d8ac91582118c56541cd8ca600140f587d7039a08444d182450416107a0e6c005085a185c0e682991fde4e1c07280e903fa0aac21681a707fe34141c1845083fb17e4309881b034e135c38f8769056a157c2ab41cd800a07ac21689a3155e09940fe8a69164a2c8c43883f316c502b603e80ad0d2634b403ec07d14fd06a62ef8a89242a504404b8b2914e5065660e8a8680fb004c002807d0422012c07586490b6205ec64b8d3112b21e84011931b294a065410981cc832b00145628ac7159a0eac55d407d8026001447d8c9700fa3fbc9c3898701d206a40ca82ab8ca600140f5828f04a7094c58a4195930e270c36e814d032a09c2147cb030f9e2c220cac5051386102c61a8c8f032909c6309836e8353001423081a905820d9c43b86a708c22b9454c82e70dd906a67f780e9270e270c05d840b0dba4c6c0a680310db101f60028b0f11f601f40d4827084ff22645984271960200140f587d7162a094c5578a99161a2b94147854909be1572129c7cf12ee2a6a0d4c9c302b6033e58a808d8b322c3203ec461000a2fec90a94a52996504404b815b03d6033c32982870352023403e8ab316462c9c64c8a9c80fb0234329807d0d7a26ea0d4c40f103210cc0d4827128aa1e8c40187ed1a81033e1c08aaf15322b941a38ad4811b2ab45718ad3068e2a5a03ec4e713ba240420283ef29622aba009c07d011a004c53f80cf07ae203c40e40cf819e063c56140cf8c9203ac00286171f2e082c12287a116c2033c4d9813d099614fa122c32d04162c4c37c865301d64f3c1e68629096a1bfc2788a991a4e2c2417587de8417336469b4013811a01f453f82110c9205ec0098c9723fa288c42b8ac3039b1be430b8897000a082c0d580af003e1b0c4e2914923b60bbc12240af96462bb459785d118b1004e02585bd0b62192407584370422069c00280af0046325c42b8013081e52940e692391c2a1dc490586f7253d023603e800511f6023453e8a83150e29d42fe82531f2e2a2476b89cd11fe09fc1fa8b6314aa2e0c545427f87e62d8c545887b1d820fdc5394253811a29d403e8a8714fa23ec30b8a6b14f647f420b83eb059629cc36281f315161bec37c8a891caa094c4d2408d91f601f4046842d04fe3454654410b85260fd43d6810b15410a4e5518b2d071e2cc213fc08d04fe4e1c3098461000a375c43d8ea118a61e841f084590ffa07dc111427f885a00147cb8aaf04ca30840fe89d7164a2c8c43889c71dad09963298b0b165e29c45988c0f07f60b844dc41fd9842275c4e381c507fe336422883a51626303c0fe8d7d15a507f676b8b14838b30842aa89d6811b0014046881b1fde184c21d80e501d2325c2f8885713261da422481fc811b02348fe885704ca10d430b8897050e03e458b80c5195609fc0e240c5818a2ab2132d1fd050e215c0029215294a025c0ad826515662a741a38ad884cb485404b840f23fa0a1c42b84610bfa4a7c35e8265165e2ae4552849b09b50a1e3698aaa84cb194c5578cab091207161e08ada811b001423281c5084a0994133905303e60a1c0468a9303c2295a143c617112e119407c8c2113ae271c1438aed15de211452f428783c209fc536426795d20784534408d881a0234232426594c60784571408d8bfa0714329929f0d7a023457241c58a522bc2046c1e1147501f603e808d14fe02b60388005038a19240758a2508bd023603e80050c2e0234389821114d629f454191fd0df629cc544851315ea14ec5c7408d8c2e02345358a7b14fa2a2c8fe8a230ba6106c5398a7707e21e9c54486c905ce0f8a046c07d000a069c025843701d619242d885bd02f602348fe8a2310ae004c1ed80ad04262b2c5608acd158e2a3c2d78aba842700141058213160a2c2c57185d115a5084e00281ab289a27148ed8213048b0fbc3864213800a06ac1228b0f289a27148ed85130425091629d814520320ee4091421395a21fbc57f420b95ba2cc457785d1164906ae5528a9d1526174454840ad881e529470a817d2472051410587b10e31) (ReplayFast.packedGroup 6 0x2bfa08ecd73003d0386005820b1042004c070811d0a5e2a6c4298af6826319240bd80eb086e2bb45978b1b0602047456d831b08421fbc3e4837f13ae080432b88a0823b082c180804b0b7a16c43248095132e4f3c0c48e0d079a0c8c23784b524261432085c0a7177229940d083f50baa002c009810b15ca2c5c557868113ae271c00f882915321af41ff830719b202fc1448ad504823a72085c00b1625029e00980a7192e10b458a81058bc2004a070c0eb060215b2065c3dd0792043405e8166819352a40094071a5d22c52005c0130192032ca3092e9122601c4079883501c202fc00540f388c223ec0ea8a5a80e30324065811100e2033e0118ac28197004c30b80cb109629dc0ed8abc8197004c29a8111060a03ac3ba8143036202fc01140c9802614d419680c928c20c34331889108b21d54065867b019e136433e80e7a5662962067c8910c2616b423b40cb819222441868459076a0cb400987550cc651842bb80cb09b233840cd81ed20b608dc0ea8a790ffe1f2487640cb91220c3422c83b50aee0dd45a58085019619f454c40cb951a35e40f682230ffa43b2064c013192e14d4056893c81772a040ed8ae6815b004c1ee83cd079204340ad80bd0aee029c2cc80ab2772071c09f817d00623832055c9571619029ea548b14805b1b9c577402594e6076c54940138fd2001c01680a71afe02ac053801303aa02b45378a63004a1b040168301000e06f443d935d0df233ac26c40a7802607540168007085e02b40de800508c202ac0538ac115962b2452d86c1080221ec9d8913d0336032455d40a7805a001c21780ad002623f420080a7155a2c2440a83f510f64ec489e923515a62a5c16982430d61029e0168013015a001c05588fd0802118421781bd000a21ec9d8913d246a1dac0cd86f905a6029c05d85170d8246f483e8133037e401a05dc1051569029e5968aa3199a029a055c01303aa001c01689af14c9001e056802d002618040de8005000e21c44888b27164a02ac59186c101760c041eb83b71a1e2b1c3bd8a9c817711845598325158d02ae18688910ede294408e876b153a2acc33e8ac6800f02b401680ab019e100405d8301103a0f5c9e787f9076e343c37c80cb159a2aec318800681970e9400980cb16161afc56940cb805a1dac1d280ad0026032c5978aa5199a1dea065c6f901961afc6668d1f152102ee05580ad10de004c300846101762b045668ac9155e145c0549490817702ac056886f005a004c05d8aad16162c2458383f5099a0a6c54b8cd915a502ee06780ab015a02ec0738b2f124a2cc2073c0ad002618040d18817084e039c1fa80f302162d8c56d8aa1039e333a085ca8d0b5e2aa2079c0ad0026109c07383f5005a100430093cf05a603cc5b181058f062a82079ca8d10d22ad2073cab7154607cc59640bb819e02ac056802d002633648fe80bb02164d4c0ad80e71662166458f40e790de18040988c191a5502ae00981d5005a0c34448845926fa0e941da80e70ede1dac52880ab159a2abc55d8a8f04061f2432e40ab874a02aa073ca7114b61afc52e40ad805a02b41c280cf91fa004a056c02d28b602b2065cac90d7e2b6a056c0ad005a004c06580cf110e3e5c07980e716162b4c40f8b0281cf042c0738461020a4854a2a80970d7a063c5668b2f09022a920c7c601125604c656d881f1635042e55c8aa9103e2ac2082c1d5037a009426c8a7103e62962079c013037a00140cd81d5015a00b4a088307004a296411b9064819f004c06580e7015a06f40028ab310e224445938b23282207cc54e40cb9a7a00b2056c02d0f5211845618005161e00b4186888b08b20e94255842907aa1ea423082990806004c4278fd50157021435f8aa90cfa2a42042cab90cfa2a92016cd23002703f400982d3010a10f41838301061a008c47d80ab035a07944749229005a29f453a8a8714e6145c12181ed01962034544402d93160c1c01180ad10de0c34329830105a62abc0168b0b160e2eec54b87df161100b6183830d004602b40798005060e008c056830d0ca607ac3b583010ab23fec6898097027204ac09a8aaf0216014ca02845d005a01a4262880b057d02b646894051f2e1e5a055c013010a0c0447d830d060e0b4c0558a7d14aa29d45438a730c6a0cc444f8a8081570c341838005015611341ef86db16021be432980ad199a1f42056c6f9165a2a8493c8fc281572c04169830706020c34055865309e2001406780ad155e071416840ad860e0c0418682d30156008c20188871a7a3f545a580ac819f2acc5348b23163218d454e40ad804605d407c8653000a07ac5898aaf181e41148df8eff21d6445419f813906662dfc7e983e501422dba055c0ab155a2c2c7cb81c48157194c00281eb1f2e2abc1498b1314ca303c62f408580260b4c64b808501560bf401180ad042229f453d8a8714e629dc2e983eb0a2e1b140f683ad01960f0c54440ad802602ac17e8023010a325c0028617020a012c32480ad0bf61e5c5618653019e0a3a082c01301560bf40118085192e0b4c53e8a7b15162a1c5398a770ba61b141f5841b0a2e0eb40f6942f1512032e90a803906d102b617e88570c920ee43d0865302f607dc56181ab268a07b485b80530272485444b40ab810a325c00982d3000a23ec05580ad019629f45418a7b14ea))))) (q (q (q (ReplayFast.packedGroup 6 0x1d54029836303da042a047c01d0dea01160228b0e803b02bc047801d1a3102be0478c67003b02bc42c8617003902be022808f181602ba047c08f026e0ca4002811c811f06c40dd8865011e14a20ddc859023a00140d881370376222430b816114d60f2c40487e483772aac30b81b114d606c40478859008a1ae408e80050cb2164c0b083c903262b3c0ba85350c3232c410190248363023c08e800510b206ec32c411583da04520d5c3f10e3504de0478658823b011435d808f808a2164047811d15d2076c13389871505023e42c8617011e0076002801d059e0f241ee8a6a811f0114047411d83ce0b3c1e983c90aa6193c83d8a3e815f011463640ab87ea04c2047c8d518d9011642c80ab015e05e408e8045011e4e9c09b417988560c040bc41a9860210ac3ea8179a6c211641e683b51a6504760558859023a4e9c0478045015605e4433821102e105e610887d4823b02ac108811d02f221b42db41798156084408e8045054d04760558859011e0474436886714be4e9c5b640ab811e02ac07940e78d6a2d3a055c0ab02f2100c42c93b110b2023c05580e702f206a44308a7108c23e5c0ba8045126633847cb8b1f02be2ae41f981a107c203e46078aa51b56090c16d92bc8353011458941958fe2219c4308c5082f3011461280e781ce02ac69e80e70156375c0bc40e781ce05f62308ac282cf2e644338b96822f2d3c4338b5081cf023c0b380e710b202ac217817d1a76023c0b3896d05320c1c08b8a5d031f075453c41178156100c42c84611faa023c0c784031f2e045c2f9847e831f15dc0cd84d9040607b411b904882fb059c0bcc045011e1f54433817199fa2a220b3c0ab08c20114047857710b20f843df809107d2059c55b88671569059e0b388671629059e62c8b6b03422a84596813185aa04c209bc63d03aa0a2a098c1ed0486205420e831b075251dc4118344823b01140478b6a81570474022808f10b2185c535905310da318c55581711a5e11dc0688fef270e0cf45498cab159e1f1437f80d302f62b9c20e80aa825b0f2c94e411d808a091a02ac79110da21ac5bc4045815e0154022846080ab02bc0478055131a33ea08bc1d507e629cc53e8a7901fe2a0408ac31b07520f1a085caa510ba2a8a07fc8fb03da29ca02ac0af061a023c42c861908b20ed407f81d500aa0bfc49b83e106ea23ec5a58a990e2a07b455782d50406420a02ac1d5061a11641da842f27da015c1e683bb1a7623ec02a8535061a11649f68057076a10bc1e683bb1a76075447d8055022a042c1b08a7c821711641da842f27da0f341dd810a822b07dc31483610b81042e47d805706c21ffc26c8a8914ea229c0f686c905aa1d6c850405580aa014c13e9019028d01560f6834900aa136207fc8590c3203fc537885d14e103fe1868459076a10bc9f6836d00ae0f2c1f483cd077634ec07f85350eaa1b5c33b86a7100e4a0c32140ff94c629bc52d8a5d14ae33fc52c40af811e325a056c3cd17a102ae4de89092665023e42c80ab011e17dca2a86bd015e02b41c29411243a501c04b815b08c234f449980ff10c22ae456687e1154903fe2308ac91542527c55a40e1a6462a1a056c0af18c6023ca54808f0df602ac23080af10b2504445a94a502b62164a2a9215012e1af445887991b7209d4070886d18b2076c5c88b89172e0e9c05640e198ca300c6158c6b18de2f4c2a482db04860fc42b0866704c502be42c808f28aa17dc40c81a50aee185c057830d070a26341ac921d280e3e5c5fd815117f902be0578cb515c902be691808f10b236e40558461049e17dc09b88b10f3229dc53d8a7314ea29e499580ad87d64854a52809702b6124a047c08f015a518412340ad811e30940478247080202ac2308859085e09ac91a913d08aa0b4c1d2876b015e205443380ad15922a1c2f883f50346501c0ad885915422ad49d8824303da045c56d40af8df2091c5658b090aee2164596892d154633349d881ed03362b740bf9056815b4894230886715922c1c1fa8aa1156a2c6c12186c903da1e7c2ec408f815a023ca308658811f02ac0568659061a1dbc047853b0d5202ba047c0ad10b219641868ca9080215dc3b780ab13120f6422c81a50c2e168440885f11ff606dc0578615029209bc047877e815f216432040ad8daa26bc57240ab815e02aca548859015a5154458865f081e10e440d81a51bf2191c09d87ab049a451c96a934b0f2a5292056c40f07420c14389811502f21a143c2812d242902ae056886b01561b9a057ccb5015b216440e8ae48157216440e82110c92318c55f8658814f1bc485d408d811a04445618013094e008a046c013014e02ac0568995021a056c04640ad815608440538a65015a1d8458640ad802617b45dc80ab0876184c40d800b0aee2b940568dd7015502b63b484d310f62c82055c01301c2518457280a701c2004c086815b0b3202ac5868577001603840099461014e043432480950c2e208444b91d5017a0cb442b899302da05f403383b9094102ae05380e1002604340ad859907ba0f248ea9461001615dc05680ab0a2214bc0e3817b015e03fc54d8857035503fe2ea885305de03fc3ef40af9636215c05740e19772029c1fa8821102a002c2fe801314ca06843b0810b02622b9410580e102ce2a6408e8ad482cf2c7c55288530b3a) (q (ReplayFast.packedGroup 6 0x21ec9ae81ff024a015c32a84012046340413081ed012e014c90f8542807b05f401e8875085e0f3c201832d009a015401e88750042007430b80ad00a223ac0554051807a21d42018021003a1e3409280f70caa248c0289000815b00f41c28a648157150c07b892320010156196803d10ea100c01086f500aa1efc2a5809080ab00f47cb81ad065a21d4201842f03aa04944b682991a7a29d454088c5060e29e469d815f040603fc7ea9012809b11dc4b68299270e3fbc04883930fe61b341369304807b00f402a804d007a0154088832d0c260ffc010824880ab015401c82a9007a015401c80c1161e11841ff802100ae4754439833703fe4c4c3608815003a278c4f483f51dae27144e6887b11524ec414889ea813300e44f84055807a0ffc21793d3024900f602a898b00aa007401e8a5903be279c04686f5156500f600e802300aa2c5401e8111013202ac60b4099803a008453681df013102ae0468a650342027c37a8a9c813f00740468815003e090c4e28ee7161e532456a409993f2023437a8b22811f007401c8057011e29cc54389e311f226a404b921f066d023e00e803900ae175430081d913ca27e400f88f9139e025c4b1921f1075015e22d8a888073007401c405590f60084217801d19f6100422b831300735184009402180ae21fc0558021158600e420089af10fe0084135902301ee00744918ff303da03fc0ec89e48073007401c80550e1e004a02ac53900731bd400e812500162442010c01d00ae008a00ec0991a4a0264047803910b20074436802100aa36e46fc8b968043007443680990042414a02ac6d5003b023c010803910b2007402a8db91bf22e4a02ac0990042091a00ec02100aa027c00e813b17a500760108039003a04444ff409f813206d202ac1150132023c0108039003a216430b825100aa039c05687e7019a03845ac8a39166a0bc404f811101a23fbc15e85431f6d03860ef8114815b04540108039107d015608a80990042077c02a4099815a02640f180e08133042c690809881c300845ab81df0159026604c80e0815b042c04c8021015a34840f2411580420712085ccdd0133042c04c81148217042c435808f026e2eba085c137011e00845cf40e78a42008401c885918621f9c616408f83b2023c01081cc811f076404740e1804200e462288651855023e04781bd004200743e580ad1a4227fa056c0210072007451988651469023e0ec801d004202b404c8c7e80432164010808f01ce042c06a80e08217076400e808f0042042c0c080e703aa280a085c021184a039e146808f8216008400e80e71f2e045c0988831004202b408b808e826300e45cb88611735045e07380ad0072007408b832b0261045e08580390ea1039e056810b004200e40ca81671316077c08b408f8072077c073402190b20084204808f007202b453b88fb179604c60ef8a5a811f008442c840902150086010846107fa2164a2f4021804200e41b14021822a023c42c802108c1045609b8039172a042e0ec80ad807200744f440ab86da10bc389830328a202b4a2f408f826e00e400e828d0f7100e6055886110da00e40478c728157042c43280ab011e00e4633410b8156023c6614039807204c408580ab011e04540d8848503b2038201cc32d0262042c12880391f2e007442c81ed0c3248545fd8053294643ca0d8c0ab011e183a098c11503be02ac0478a6d10c229c208ac0ab011e00744fc886113f9042e055808f184902ae047801d10b20454055811f0cb102ae08a801d10b2047c08a840110b2023c05581d927620084196893719020bfc20e82df04060ea44d58b4b2046042c1f8824303da37841bd8131166102ae08a801d10b202ac08fc1b1023d02ae04780aa822b071c047801d022a1b4443292fa838f023c00e81cf022b045400e88590c2e0d742338cf2822b304c1f881e7038e00744f789e11a7a3e5c4f5811513e5079e0e3808f25d20074368886525f6071c04792e903cb00740e7c5190da1071e047801d19ed06ee67390191bc106c600b82c8815700744db408f803a06c40dd808f065626b2047c1c703b2078c30c81bb036202ac00e88590c2e073c4c385f7081e51540dc808f01ee2e8462e8f69169a0b947fb41cf838e077c0f181b116ad071e0dd80ab003a21640e3886d03b6078450e8db9141d073600e8c76838f06c40e2c01d146d06ee0d880ab048d06c6055801d10b21bd40d881bb0a9611320ddc1b1131602ac0dac01d036a077c94a8ce2836b00744fc886713f506c621780ab003a21640da81b10802076422b892d0656505c18941b5803a06d443381bb0362505c4fd41bb836a219c21780ab003a2164092840108ae0c4c19589fa836b02ac00e8a48815702ac09bc01d0a7102ae09b801d01560ec409240ab826e015c217832d003a216405581b5080200849d88a79124603fc53a80f7204634ec3e941b5836a077c0558b38836b02ac00e89e2815704dc02b801d10b2068c0ec81b1080200849d889eb13f6279405589e6836300740924137803a14e400e9216823b0ea45ea40afa68e4a640da408f811e076c0ec8a2a811f284c0f18b8c808b10b48e7401d803a216408e8403008a00142f9883728c202bc047880910b2115421687d510c2338208ec0af011e3092057c01d008a00149748535061a023c30c937d0cc6) (ReplayFast.packedGroup 6 0x34c072818b03220c8c0a382830d7a20a44e2890315aa08ec54c40398cfa2a7200fcaaf0042008c002801d011a00e458794c9003e06b407981a11842275c0288adb19b62a82028c023004200140038039035a03cc1fd81a1013e2a6201cc02315ca00841f08307085a0ffc407845080432b9400281ad01e6118400e80230026075453a80210faa2244331830d0eaa19f426c4021800a06b4010891103aa29d400f80f3003a001c23e89d7138e25bc2c98a80804300140ea8a75003e06b4079801d0046001c2eb800b0ec21f5454080210159007e00281ad01e6118400e80230026007c57880390a6a2244331830d2196021201cc01f000a06b4670801d0046023459394c915be2bc42168ab901e6001c1fd81a1165e03e404f8c0f154a0c1c0c9884280470b7400240218bfa00742584007800a00740038013004201c45724021800a001c0d6801d0042008c257808d04ce044459240238c2e29aca2d817080430014003802115ca041458a4021803a001c00981d5035a007c30b8a6b02e229d454587d51a7a121c38280db031d001e0ef81ad003a338c09289ad080610b400388870f4a3e5c9ae84131faa0452003c1df13ce11840d689ad024a00744438d3d1f2e27ac0ba807916961b3a002ca65000e008457284011342007402891d500462b0c028921f012e100446091d5000a00e432a846b161e0074064805500fa023c0859301133a05ec130816518b1023e1308b1a80fb100446091d5003a2a6c08593011522039c4ce4055803e2cbc1308aa480a3007402880cf0aa22b0a028c039000a185c2a1865508d62c3c2008e410856069419680c9069a408c0298b0d0be23fec4c88d5f178e2efc72885bf280a0f9c5b0838307222f9a002c03903fe014400291d5243e2d6c680405180aa15440284005807207fc19b8005161e21cc03e801d1dae03244e280ef23b63fec352809704c2340484583b515a900860038ae5155e028c2128039011e02a404c802108d62c3c4f88461017647541fa88151a7e16745a58a9904862b5457a86a50636080c03a81ed13ae06ec4504099a6260262010c0390152023c2008021019a030455740cd8072138a060c099007200145878401003a032406085f11ff626ac69f8bbf0e6e5012060cb03135226ac54d40a988c223ec0ec89e8804301f41548005161e007405481d900420c2444883bf01c229e2054c01d13c622449d889eb07521afa047c08f08d600e406091d5243e025c0668aaf0caa2c3c2fe85d5003a02a461040cd803e2ae459788f915490306047846101462abc01c846b161e17f458980cd1601023e01c81ff08c2208400f82a9011e03048ea835b066e01f4066c10116c60fd44f4407d803e33ba003c00701fa01f40688ce3000e01f406881d901fa007430b929125264ba43d484031116298c23088fb08ce03346798b671faa1eea068cb1501fa0344572407d962a2994572800700fa485407e811f0166046c989411f803a047c011921501fa43cc0cf411f823e221c9ae411f8bee121407e81d903fe29d42b882fa800f04c408f8b6d0262047c00f801d026e4ba400389e0826f04c452f811f823e04ec638811f807a034408f413182622db40988ae51416516c03e8137020b10b400e810481b7036c26c41378faa296423e89d9122e34f4230883514ba0a7c52a4131826204dc09dc039149504de6388131807a27c208fc03d146d01f600f8cc5003e29c408f807d03b203f400f8a8b02363e5c0c0882e823f007c098811f0262007c01e8a708263007c4fe411f98f600e45be4117895e2b1a08ac17513ca01e46814111910e05e2085c4011791042653f80ff895e2c3a073c3a90d95038616f87c9089d032e29180ca81a3221c08f40bb885a17d4200921f280e230441940a3803e2c5a03ec01f18e5008600e8a7d135229ca00fc01f1036007401080230176069c309843b02224e1c1a7821119e22274060819c8043007c03e802104220442010c01f0042076c53b407d803e1bcc010c01f00422af200fc01f0042007405186131fde26b4025808d08ca099c3ee8c55108230e4a649053042a01f42c980d103c20b8c52e904d14cd0346567831b14be01f4196801d19622b9c0ba869f0f3e3a548238371204d03262fe801d0f9d028e00f80210145007e196801d0192007c00980bd021a00f41ee91d502b60f2405d8613132a012c9c38279011a3fbc6c38633029a00c401f8da7162a2c3c42094c9065e07c428484bb0a22203c0fa8ca10ad6042457b40bb99960322016c01d005a166442980bb015b167457a401f8192008400e80ad0c2610ec4c381e30a7227ec4fc85d501a227cc2e4840b0c22013400f89d1115a10544f582710dfe19543ef40d193f600744b789d1115a034458780c12992013420a89ea81a300742fe86550f9d03260108ae4815b008490b40ab879a4ee202bc15102ed01366a789f905da2a8201ec01d0191008601e8ba3009a00f41808299003a008c0268013007a5184108883510f60074011804d0026518401e8211060200840d484d902e21b0c17587c2809b00f45d18057003a008c026898b0825015e0268055803a008c028c9e903b229da026c03d174600740268fef270e184c196803d10f61bd46978ea11d6611643d087fd1f2607dc116404d807a01341958124809b0cb401e80210c2e))) (q (ReplayFast.packedGroup 6 0x1847f74071938e488c1fc882b1a22097a02ac0930291012e402877c803f224c00ec42b0602115c1e68459000e167c00e801f009614cc29e87ff0b36162433a8472809710ac1808457079a11642cf80070ffe20442cd8589028e00ec47a84790f0e19d200fc0350cfd007618084590856115c1e5801d0a7a1ffc40888090f0a1e1c388801f0009008607984a3093a41a200fc285097a1b8200ec3010856115c1e6878b25f2001c00285e70a660a1464a8297019203045e84007800e0ed4180834a801744fc3959140800f0ed41808431043e1164003889300a9001e1808459000e224c4488070800f0c04010948b079a4d54069843107960e740bd84b50806116442c908b0016007400381c111be271c49a8893003d001e180802108b2224c4538006803b1164449801c8017224c00540218602008422c402b80f63862010c3010dfe10c410f802b29160f2c1f4840307fe0e6c1ce82c5013e02544498021022208442b6852f0095044642c857900aa002c038801d0bc61b0c157887b000d00863148765059a05140a1802f031a038c2bc81ed0041027e44983012916100c1ff81111122027c015843107960e6c16286291016045408b90a10472437208bc233045644fa08ad11f22ce08bc85941118eb21be2085c10b1f121cbc7c6410b8e4e1cec7c740eb81d630dc395873123890426361885b181220a2081d163020645bc39e91688207458c081873122cd040e395916281ff352458940ef81de3c647fa821b1fd103be0778f15043a3c4a077c235045103a635b850a818b014c9248fed1e6500060008050814f311c2cf91ba813312e49e040418ade16e2000c005017e179c29980ff0132000413b826904e6250c85d850b1a12010474685cb0206042c09f80e9133e2ef40e181690cdd026600285330bce02fca0d830b05fa0c1c08485072176029c26a80e70d7a031442c80050a66179c1698597052e166c2cf880f0fee20044058111025e038c04c803106ca081c0778ae081330b4c04185851cc602649b2839e81330d9404c8ae4822304fc5008dc0818b001429985e7017e042428380e70b7a165c2cf880b15ea031408893c3025e0d4c0234111a7164d9402340c5801a1234023812f23de03140e4410981fe0c1c0848102821704bc49f81c882130014326880b0a66165c2cd859f101e20049608479007e0d9457a8479001a123408484e5021642b411a915a8217127c67a410995ca0eb4561410599424d1455e4103860e053a077caef15da2aac578869d01dd04062cd859f258203ec23c40ff800a14cc2f380bf28360bf437789432176142c684866908d211c407388590b2e0a5c40787f701fa03fc0808a010b0a04fa080c0050dde42ec332818508e211a432d866908ba18dc05f863b08da0c1c1698dc1025e24fc0718083073e398c67c809915de2af4658856315cd0266650901701320d045668a7715760ef45634099a1fe087404c40ff800a11c432d86690c6e1acc10781cb127e370207ec3c902c503b626e9364808f03b40fd804706e503ce8399071092e41b2077c7050d5a10943a78cd10b4503b60fd80ed094a125c7b540ed9ec2127c8bb40eba396471c39e91be81cf16d429340e18bce0a1468485bd2869036e412800481ab1004529404b8c9203ac4cb81890096051406a813c8097265c02585bd0b6203ac21693cf079a020c9aa82c7005e00d4905920d0f12050c286853e81ab0c8c29f40a18e0a316a048c597127203a499892e70e4a028444084e90b120a04590868b25de18e42cf80d503f21aac06a80911bae1e8404188e708963702050d2e70e4a03e449c80d301b602ac067889301aa166c32683e101c2039c07680a117be1c1430182db13ee216c64d40ed8e0a180c5a182db13ee216c5b640a18e0a1c9437c80a11a36472c42d8bf081431b1405040e799662dbc64e8bf30c6a3112050c2db014245140958fcc81c31c9437c80f909c2039c0708b77194a312c66488db17f1039e6638b7519462fdc31a8c4881c32f8c33540db885a24e430692f90266040a068c85b183d033e9738aae819b49d4a399297203208f2064c6371c1d030692285fe81772254a2f40ad9ff206fc83140ab8b4a0142054c65b0cc21e1a051c7450e661ce43a591c08053131c95f4005800a00a204fc00517c9026688790e1043245aa047c0ed0d65023630691ef13aa161a03ec87900fa021621c91cc80fb1e4ca56407b85a619e412b82591f4501c60028cba80ab00145b44051800a2c42022c065209d00f63728889192a252c68440398bea213400c80ab037100b627d8ef6804b217c22940238fb21c22010c005187d007e0028bec803b00145d540138846068c1fa881502fe0c6c3e48e4923ba237c47188e11142241c48b829d0545002e0028cbc800f32fc002c00503c22994005801d000e004c00281db104a007c47d811714ed007e003800b000a076c0848007003a004c010801f23aa002c0028aaf161e2a6416b852329922c348268ad48043332c002401f800e00f458a400b803a001c009800503b610f430b800b011a2a1c53588bb007a04348ea8a7702b600b401240078fc600160038023003a001404680fe800b33540024007955e0074011801308c22b9400f86630a6a432c010830d030628944488005011a06b4079800707f6175c01c807b008a) (q (ReplayFast.packedGroup 6 0x4d405c80a715d61c840388c41076e4c1a038c3f103da097448088ab16d6177458d402180a204f4048805111260c040738021026a0284002402180a2224c2cd80e70b2e0244001859f061a0c0400080210df2029c05c80a08043014444980e7004206a4186830100e22bac0024071812201c401d80fa80e3224c2cd85970122167c23a8479016e18dc992865b11e2122c07580cd004f3de48d9936723350086048800300a2167c449830d060200040028533016e0a142cb80e701f2166c0c68071014204d405c80a7192a11e432d80eb019a02540108729004d033639a87470e824702053c0c91c5250cc0d640a18bce14cc916850b0cc2040204ac0531ffe06fc83a819b01da0ed47bc823122c901c602888930a66166c2cf83010b8204ac0704027804e01442cf88930602000462d819d17e61d7c1da8179188a03340f690dc804f01442cb8027012200045c2805100060244013809506d6167c0d482d3040601c409b859b174e2ebc1fc85db02122e9405b8bb0812b1b0c5d7407180a2167c0bc80950122000c0388bae812b000c028859f061a0c0400086f9019238a4299820f221101c60bc809103520c040288071027249ec59c80950e9a2ec204ac60b0b1210bc74887fb221901c68d892cf2215009e013836b000601442cf81a9061a0c0400082d317d632dc60083f90d86080c2cd8caf0bb6042465c80b70c1613a42178e910df2029c8864027804e01442cd8b0c804f05fc302805103520c341808001004e1bfc2a480f90b120a343e2857b12ce25ac483891d056204745e240278c0a05fc02884e9014206a41698203036206cc0d487030e020dac0c28243034610740018051112600041698cc5032a31140ce88150bb60fe404a83fd076e11541e981a100e21e64482882b1bda05844e2802701b224820d9c1a900a213a4302817f01420b4c0d8818504861074001889300020a944828cc5032a31142ed83fd076e367c03841b18e0a0f120c2c00117e502862a480510b3e06a420e800105a60c6c0bc820307520de448c891b11ee25a411f857b03da06ea001c0510b3e06a4186830100020b4c2cd8839000622cc6a981630b2e34f407c879923861af40d881b3014206d40c281a3037218142a4817f0636107410183a906f2245448d9223121625a4955857b03771f245f941b997d63e6c65c418591e206e428d8185170d06e620e8b8b048607b415883a91c06381c19a41b5972a311461e87050d2102868e180a1184e2f3c0bc81ed100a437a0d9c00100a220e46a981a9174e315c0d18cb318761c147cd851b17e906c60288d3d02c6354c41c81a9061a00041698bef1882316466183f10486205c3588a86835b122c02341a986022aba0d0c8130fd630420cfc8050a39067618680510602029c27480fe832b33143618bf28327166c2cf9432831f2d5458940a98152482a04ec30d13e2064c04e818e8327004c028418f800a01442478a7e831b22e457580dd245906167cd81ed1c05060e346849081b308ec18e831f01b106068979107042e431a0bed103224e085c85e41798d3a2bd203ac07515e901ce0398af482ef147c57a4171894a2bd20b6c4a315e905a624f8af482cf126457a416589522bd2098d24b0261049619081248183005406040a78ec6029a046c16d0119023e047864a82ab162c0aa40298cb600a2048c09100a1033e067805082c74cdc028416187f217620afc5eb21b600c44be415b951a2a9c0918aaa829f47540024121942e03562fa800481a3165c02840bb8622000418b409f813e3ff40838f74813f048497040378b36188430e918e80431c140684013800a004c2988b130b2e359493d8005002613f44598b1510b6475454c86c3015629fc06a836b161e066c0bf889320f9004e2cb801301aa35941b5927b000a02f49a48037015615fc587819b1126167c2cd8a7f15ea0dac0bf809f0fd64d3c3fd84790041027e0bf87c920ee420404f87351fd5027e4ee88e512b63922009c01324f6001405e89f0802749ec00280bd01561004009892301762c4a009c0ab14fe359406a836b000a475493d80bd015617ac0d18b1315322a7c30492e901ee2abc587819b162a0b64009817f1c92027c56183b71fb5035606a8ad481471e04524800b81461ccc00587330e621cf48a2413f809a2bb209ec533000904ee0088015010504de28a8af4826719849604131a6ee266c163401d912a0072063d1e103961da406385470ce5031e5b087a1018d01de03b81311f4e095c7e0413184aa0964864412f91724a92092c3b32549047e054847882374b9c028404789a2011a079c60717d102c618b80b1063102de30588810509012e2cd8050808f011c57a403d807a1b94002403d816e00f444180510a7a012c3de40b7910652d401e800525d202dc3be8531074502de35086a7007a220c44481610f560f3445f403d80a200f43ab88050f7900f6441803d11120012010c02120e641ac24c906e807b220c08b85970b3e166c3da80f302362bd42f4875d1166431405b830f105a047c09a8627008e00f4239411f861e040428480048237045c3d587b5101202dc99b88830f8e4b6c3b6411780a20456298800482231ef402840f38f6a2542060c017080e37cc87981b2813f205415d409583de1e7436385d8812717ac86d81b7014a01641c4407ba70e) (ReplayFast.packedGroup 6 0x429980bd07ba032c086814707921bf40188586816b05dc0cf8d98816302ac05840778b364c6a02ac5eb07b20f442c381b6808b036c076402b8bd61834061884d09de022c0a6818b0a4a031a014c051016a053c055804502fa00a408a83188053014486d814d0bd6183402a9259079202341e58545242a02d402d814f015e00a42cf81810966165c40887fb100a1e841cd868901be00ac1188f411b16054c03b8bcc80573cfc88b802b01c1060602885eb0b3e053c057802921b6053402a92590792023405a805b1fce165c3d08181046205fc1c58db683033d047a181671e8d05fe88c8f3f26ce447202ad25907a20f2430685eb0a8a436c0d3858700aa25f20bec62500a1023693385690119011602890db029a49641e683c90c1a17ac2a29215016a016c0a780ab121a18ac42a94c901ca011409ec80b008d0116a6488f3008a04f408c80a30b1a266a09ec88f06310396284850709a618b463a80470b661dcc18c405b81ca016c2e28d6721b5039630693c3039601641e48d76816b05f402883c90d3605fc1c480e507921a6c00088570d66062405a815f027a051a0bfc005000214cc05e810d0c5e051a0bec3dd000905de05583b906aa20446db41358d061aac96b92510ff604d20b0c001028d056e8c991ad145a3e3a03ac075230d054e014815306763cfc516911882a744d45168f4a827f4bc4926850c826f001429989e281db04dc8c040e1945a03b451481131f6901de0148077145a038209cc0510c4a47e209bd199145a3dda09ac4ad010a311a07dd1291cbe44ca06dc0db1cbe05a47b140dba2f205c47b640d782fa397c0c040b78b3e122a001c81110a10006001805f026e000201ec03d1629000603e81350832017c30380fb108e00040e983ed13ae271c028859b016e0c1458980d714de290c53340d780be04d4303841901f6211c4ef88ad05a600041f68447074a01442cd8597000a035c06d83dd021a03dc65083cb079230343fb9254816f04d40e9800500a202dc44780f714c903ee09a876700a2166c2cb80d701f61f1400280db07ba043407b83cb079230344079327073a35ea000c001153103de299810d017a03da09bc07d10be2c5209ac0d714fd000e0018ae4825704ac72f81691ecd04ae7b9817122f9049e8d881711efd04760b68b651eed009e39e8727004d03c67c691ab145a464206bc00500a2046c0018351017502de00180ba815b28b47ad409da2c245440b391588137021c08c4091a25644dc5168f4c80eb3df4516919e803b001402880750b56004e58b8817000a01d4028809d091e004c5328a7f01222a6407889f1003a2abc8e8938d15aa06ac5614091800a123c53f801314ca04743748895017e301c142407580a2004c00285e7162601d49988a6514fe02b454c897f162a0fec2f180b7162e048c0e889f1000614cc00f80bf013622f404882ae816f001444080b701ad02b602f805100ea2c3c056933114fe004c5328b13024601f458a8935138a476c3f781d115aa001c4f840ada66229fc3028b13155e0b6c04d8127162e03e405689f70247216c09140ada662034c49180030159049e0098a65000a02dc08ec1d113e1026e37f84e91a91024635e894280eb01440488b1313e204ac03a8a9907fe224c9d8935d023901d66a98b150026299458986c300ea282442d805e80eb004c532809b1626273417888c91272034c050817700ea049a095c09113e2004c0a9412380fa2c52048cb13000602448e8819a823b066c5b0842d012218345b840f78bce189c0738d09245a00fc0c940d7800a0ebc8ea8109162e038c9ae80f901ee111442d80d681ef248c07b900916aa1112084c83d00bf2c5c02f80fb00a104069968a4881f7182c43c8005050a05742bf871680bf017c58b40eda26a44c4411913680bf014421d86131b0e072c7f780d1000a179c1af859f10f20a5c4a087a116c219341b081f50a1e017c5a38d9881d7090c16d8bfe81c700148ea89b081c33c2c12d8f4880fb00140708051110a01f400184030be6236401e844081c30144442800500fa236401e83190c9a52a4526407d80a200140b1803d110a236437581f900fa0384561800511b200f40718aa103da0b9c01440e381b22a6203ec357110a116400288850dd6058c46c81f9007a038407582f501c600a41af859f00fa32840bc815b1a1a080c5bf81ed157503ae62081231541038e00288850dd6058c46c81f9007a0bd401480e3154a07b456640e385ea230c43182330432450c87b868910f903865768a93157a036617580a783da00a2026c13f009a27b41788a9280e3203c486406785e60bdc1748bd6803305346db806707162e7491d8dfb0032092c3284029814201c40148db70052427c0388f2126ce0362038c05100e2014c053800481b34dc484d40a78a66021a038c029213e05b44579099030e426a014c0712136029c79084cf00a203640298e5f213200a401a8591118e038a06cc0510c4a42a4408909708b203362218ae4814f0144053805300e2426c2648a2d213212fc7d09389202a436c0d78113000a14cc4f040a780e2426c0b480a18b3e014204ac00d08f101c625b8fd71e4201442cb8811114a425c112908280434f041a98144800706a4186805106020004449859f00060084a06859701ce166c5f780050c9a51840c680a1012e)))) (q (q (ReplayFast.packedGroup 6 0x2782042c17d1f1a20447ab80738886034400e8ae480cb01ac065847508e6003c31d86390d5e135c0bb4053807e05444be8172809f16040aa80848093064c024804f00a63dfc0be800501722c4c08580d12189014e9c58b651db201ac065804d00a6041c08990031f9601940a492f080a72d9476c806b0196013422e8149022e150409b949300ca04fa027c19300920474093404980a6030c9b8819502f24434024822100e6209c11e913f21a61ebc97280c7207e3f2c245923f06a643149d0866d20f2400c0a0804f06ee052c044813482f305e40cac0532312064e068868682f3196c3439253001a031c23c405380a6030e7b180d10325014e0bc8165001200140618193018e434c11a80528327012c04ac48d091618dc04a40c380d6032c27580c302ee15f4246848b002a28820bcc1652302001405c8179162506160c291891ec64d9c8bc4185830a2d940b38f6c83230644457816d2061064681c8e5f206906360008086815702ac7b881652339062e8ca91af145a3e420a6c04d0002053489c4189a34e05947b94083805e020a0c3c72d0e86056a061c0c3019615940bb4185a34228b47bf4085810a48320c0c181030a1c9c39f914a830b06048e3872d2285060639487430e76450207fc58102ed021607f808521cd05c60b8816726ce3d9a026c04d003d05de00985cc82e33e1c516918c82bf10cc0c48a0c82a7449489388af2245050e0a1903c829f22bc836414da25a059c8924149834e036c0e5806506a610dc4698582828740dc0b390328283443480182a1238104d694488ef0409014609a8050826f04dc028413da3f2014207bc0f700a102de05b80508263064c028412f831a0142095c15f00a100de01b8050825348b4028412395d60142049c09300a1039e0738050811f023c0284085810a014208acbdb00a1022e04580508213226c0284103852e014207fc4ad00a103ee1a8805081eb0d7c02840f38b0e0142076c64d00a103ae325805081d34d2402840e5a6620142070d30300a1037e92c805081b74f0c02840d9a1b60142069c38900a1033e30f80508197187402840c78b220142061c5e500a103064478050817f183402840b98a620142059c62700a102be311805080d7188402840558bce014200fc01f162500ae02a802b02ce01aa04bc0510d1e179c3c480e90c85007e028859f00a2165c02880050a660004010801d015e051c05f809715322b9400f82ef22723d149b3912c815f028402880d1015e025c00285330e4a000405393c101721a640598e4d225a059c05a91250c1a046c02d80c10016042407c40c18ef250ca05cc0d1015e030405c80b4818301440578097000a14cc0009139018602d2059c0b301730b8406740b381a200740578a4c812f025c057c051000a0004412941b0bce02bc54c80d91585025e028859700a2001404b80b30a66000405c80470b3e008205cc051000a14cc04b80010166051c281800b09e602e40a285e70e4a02d408d899f056a03e2059c0a100a2165c02880050a6602cc02d80970e4a000400e8a4d0236012c9609433188e002a059c05101a2007400285330bce1c9400093c1149a046c06782e1052e03e407f80fa812f01442cb8051000a025c05985330182166c03440c180a200142998001012e051c4e4801d0166031c2f387250a0e2934073811b019e1fd406082e101f62a146a440c780a200042998143028e016405993d70219025e04b801e818301442f3868303d2474c38e401f80a200040028533028a034c05f80bd003e030c02880050bce2a645578a4d14fe090c16d93db162e048c079401f80a2001405e811b003d025e0288005017a04a404b864b00a2007e00f8a4c812f01440028725012e156c4058284812f014400280bf017a025c5328a99155e20440608a4d0187202c32640c180a200042748459162e223409180eb162902d600e8a4c816701442998001099e051a058c89300a102b605680b11ef605b47c240b196ca05c48da40ada3163d940b29184815722bc9b38f7a802701442cb80a11036045c00981411032206c3d940578b9a052402b40a780a2050442c849480cf1e14051800b00ce2fbc0538c40811b50940284077a0d641bc0b3907280eb040c52440718fb23b7a034cf3100b7000401a805a80c704ac03a405b8076051a02ad13702ce44aa026c535000900c68af80ad22ad00ae88c8443226d00a6068801c80330144002803123aa18342fa81a500b600a44609259036e02cc2c3805507a600ac6f98a23018200644868071009a04bc28084f3117216542ab878f2461013602693c300ca04f2026c0690279006600291d5006200ac51180ab0bea00a40db88c124b202cc3228a1f061e161c1e9805500b618340d292850a5a14c42e6804d278606449bf85810c7618fc60893f90d560062026c0050bea4754018805b0052230492c80b3036e161c0158df30156191450f830f07a62cf403180b4805700142fa8029006206dc46092590166191403b93c301ea166c6064029800a00c402d91d50c1a17d41e483cd07a20e246c381cb005221340158ef1031614ac48684f3009a0d44058404d826204f2014c00523aa00c40468531015601341e484070c1a072c6c38028811b101c00293e9079218340e5814d011a103c1c483cd0062016c8ea85f5015624342cb80e48063) (q (ReplayFast.packedGroup 6 0x36c004800500ba015401480d1018202cc0738c950dd200cc01c932d13e900e602e8001025e0d0a01ac0a10106001400480a10252039c060801f010d009e03b8071008a41a2011c04d00cd006e025816301c205d2007c05f10c62c4a004c0ab005202840258009009a00b402980d913620024009806b019605f405580a101a2012c00784330396006c03284eb0111006e009806b01960284025927d0cb602e427585cd19161602007c0090196013405080d10096003c01f8f30801f0284004804d0196006c0558053009600b406c84f90116434c01480d10046009c007800d0f4219c2013c00900d605f405080d1009611e43908475102613ac3f582b5270e01ec6d34023a3c2036c06980eb07a603f43d08df1143e0c3c082817e803700d42d440098142006c05f8009004601d49c3402381a2006c01c80bf004e008c01fc7a10392072c21b84828047012c06880a10156006c01f8039017e002401380a70116434c01484790e4250cc23a836501f6010490580231b0e0d3c07e83150136028a011c07f020a008a020c0550c7602fc27985010ed216042ab84371de2072201fc0bf014e434c01f8573251611e4a19863b0082438c280404180aa250c07983c92462037c0ba4039803602fc00480a100710026050804b1016002493e4039817e10cc00381ca804f006c05f805b004e10cc0af81ca804f006c00080a10096434c03480490c6e046c107834280370284025801b022a00ec01380bd0109009e02580a1003600ec23c863b28663cc406a8103022a029c055808b00520344587803901821fdc067806d002a01fc0278061008226fc06f812d24164b2408080d1161e0284013809f00be1f244f5404181160284025803b1e62018439080d10156029c08a84790c7601b427a801523aa11ec06a84f30082015c046812d00be2c4c3e48d6d0d862a42036c03b01aa25f42ab85008073012c050801b007611e43908f3101aa040c23d808b01a2027440987eb007202040438106807300ec23c86390c6e50cc7988115023e1df4391838708620adc1cc8087064e01b401c403b807600fc06c401b8052006c4d8409d81a21374050804b1e62001a00dc0a10096000402d809d003502ae0148af8813b030400f408f834a069c02689b08117034402580a1012901c60b68e5f20e1019e0508086808b053c03b40338e0e0e7a011c0f1004645640b2915a80474d9c0b49160800f03440118183000e24fc038880f020e00cc002808f00cd00ce003893f0046060c02280710066012c407810707162024869803b11ea022c00181110332025e35180c501de208c08789fa80e3012c0118007008a01d401990d300e200ec4a584790c7618dc31c85812416030419c839717c101c6003800500e2023e06080e700aa03ec28584dd026101c600380330096008c03a90d3000a4834905809717c1010601d84f308f2536431d87cc80470104003938b008a0274057880f0162030440087f700e20014589800b0176008c0478a4c804700ec28584710ace134c01182090c860e4434b4071809602744078033019e029c0038045127e3c9c09888f509ba069c21991e1057216040389357023227c204ec04b000e4e2c49f80ab0262497c04e40ab820e1df4033c07d0101010602580a7000e0114020803321a6069408a801901d203648ea812109ba23d423c863b0b02140406780670efa0c62020d0d3008205bc2038124811317349bf8155102501d607a804480c302ac8da8f8502d24692022c0d10112018407388010112018407380450066001c49f804b21a61e840cd8475286611e400c80fb0206203c058804124160d940828f0d00e90226003804b00aa1e8423a4061808a001c02587a102b10116003804b00763bdc23c863b0b02029c06880450a0202fc0cd4045834e066a019c007127e012c0b0803b08f218ec2c08ef700020514053806129b21404067802f8076000400dc11f003d001e085800526ca00bc007813b0226000408e81970036001c45e401b823a04ec0cb8f2d26ca00bc9c581130066045c0618001021a011433b935b0035011606380450716022406b816d115e42e2063c43f0456297c0d780c6823b03ec00f8112822f06440a14113a51a042e9c58046820f042c0c4810702d23e1a085d1b7233e4d9c7be4107915e0622078cf531ea222bc7aa409d89ba02fc0594045808a0272061c04d0002030c0a640c79f5605b47d240c382a6397c0b6912e811308bc06b4085809a00044654045808a397c0b6915a8093013402d8478808b454c457914e801301540594003801201240018045009649f402a8f3100763424059804f90160026001804900123db47bb88af1efd0026004816502d24682004d1b126ce4662001c049009e000c0c280050012014c042817d009a02e427d93e91626034400e808900be46ac7e08863022627b2044d3671f96044c0d78a0a80a701ac06590050ade13ec275805302ed021681f93672075000e001804902fa03c408b808501a20202042c805027101e600280b91291000e32d84bf009e01340be938901a2012c40280d908e6434c09e80b9000600744a48fd12086044c03c4081803a2522027c117010a3dfc024818502fa3e3403580cb1a0e0134004854109f613ac27b8f110b9a2c4c029810b0e923c7406c804f1e9206bc95089810102) (ReplayFast.packedGroup 5 0x12c1da800901c9005e02580a1005a0364026815c802b001c408880f01420a54068807d001d0046003880f1012204405080d100360044007829480231304029400f803a01e2004c06b01961e840cd847908ea069c31d84eb01fd001e003804d13e200a45728005000e02e4008805f107a03e4068854f16261bfc02580a1005200340be85110012003c20d82f903ae21244ed88a90ea600ac15e80eb14fd00460088029000e013400280b9019605f400480a1002a005c02f8b1313e22b945aa81d703ba003c53f8a650086008c0b84015809603440508029000a001c0068011009a002400a8019009603440508029000a001c00680b9019605f4026805f16262d544f88ae503ae07740078a7f14ca3dcc02180238a6e024a00cc0d101420024003817d000a00440258029001a01bc14a807322b62d948a7401580460062006c0130196013402a938b0292123424589b1002a003431f81a512fa155c27781768047468c5b2917a803300640438f6e8033229404c8f391f02089c7ac40178022001c0be80090142005c03991c702ce464a00bd16902ce4552008c029000e001405c80270022008c00b8019006203347ac40318052001c00280b9004e004400c802301a202843438009006245742218aed1b0a017a018ca2d019a4552011c011004e03440508005000e1a1c05c817d0012006400b815a8033063c02f40178046001a008c0a1000a001c05c8c8d0022001c00280d1005200d402680550096005c00c89f1261a2b9200bc4dd137e26c2008c805000e001406880a100521fec3438035002e00cc2768111009a032c0be80550012012c00880431362037c095897d02d601e40968105006100460038005005200cc0508007000a13b4008804d002a01fc00188050222172c3fd80270212034434380b9002605f40048029162601e40c3818b012235ec1cf812d064e0ab200bc7fb004e042406880a1000a001c34380b90026032c0be804d001200a402585c30b8e155c01b80170022005406c807f00be2c4c6c2818b13621b7c6bd40358ff6009c08480d1014200140038687100a05f402680090052012c27e84ef022200cc2c08557002a055c0528079031643046bd4033819601540478176804f0284002800701720142003c02915ca0344013805f0142001c343880b001200d442f8032806b034401380a1000e1a1c4058009007a003c019c08700c5009e06880071016007e00280f701da02d2003c0090142001c023938b01420344004800700be20f402388a5274202b41cf8d7a800f034405080090132007c0038026803f00d402c817b0052036c019801f0e2d00ce0bd803500b2))) (q (ReplayFast.packedGroup 3 0x3c00480071022011c40780e710120284068801d000a015409180b70166431405f878501c626c407080c8801f001c408880900120284000800f01a2011c45287ff015a203c073800500be048c094827b091a0d4c862926101c209ec000801d161e1f2406e830f240a35b40128ace801f00240038811008e02849c5400d831a04cc3c3400980120284068804b000a00740064009809a0284043801300d6032c0268007101e202440880a101a2012c008801521a613e401681110006005c00c8005001e02e42758b13003600243b48043254203f418a81808037032c003880f102210cc0e5838b08a5006600380a101a2) (q (ReplayFast.packedGroup 2 0x63409992c1001a02a40058b1280030024003880f000a015405980bf00be20f4068801d0142012c00790d31012204400089b101c200eca1984790006025431b8639020e02043c3877d0e460e1c15b8096800300040178146801f02840078087000e203c068801e801f0024003881101420344023800f0042) (ReplayFast.packedGroup 0 0x4b0142001c408880f0012003c02f883d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39672 : (runProg 6 (evenMask 217) (s39672,get4 s39672 0) p39672).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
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
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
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
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6219 := (m.poolC false [9, 54] [60] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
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
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [12] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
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
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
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
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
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
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h20 h39 h76 h80 h84 h103 h108 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4089 u12 12) u39 39) u76 76) u103 103)
  have u81 := (R (R (R (R Z4090 u12 12) u39 39) u76 76) u103 103)
  have u33 := (R (R (R (R Z4091 u12 12) u39 39) u76 76) u103 103)
  have u97 := (R (R (R (R Z4092 u12 12) u39 39) u76 76) u103 103)
  have good : Claims4 f s39672 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 (R u108 Z3090 108) 124),Z7151,(R u1 Z3 1)⟩,⟨Z936,Z4753,Z936,Z936⟩,⟨(R u93 Z1529 93),Z5526,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2386 45),Z6384,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z190 u84 84),Z3300,Z7397,(R Z190 u84 84)⟩,⟨Z1141,(R (R Z4930 u12 12) u76 76),Z1141,Z1141⟩,⟨(R (R Z1786 u33 33) u39 39),Z5759,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u49 Z2591 49),Z6520,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u16 Z355 16),Z3533,Z7587,(R u16 Z355 16)⟩,⟨Z1235,(R (R (R (R Z5021 u12 12) u39 39) u76 76) u103 103),Z1235,Z1235⟩,⟨Z1968,Z6006,Z1968,Z1968⟩,⟨Z2791,Z6698,Z2791,Z2791⟩⟩,⟨⟨(R Z533 u12 12),Z3771,Z7743,(R Z533 u12 12)⟩,⟨Z1388,Z5211,Z1388,Z1388⟩,⟨(R u108 Z2219 108),Z6156,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2889,Z6870,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3158,Z7214,(R u1 Z38 1)⟩,⟨(R u20 Z995 20),Z4802,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u29 Z1566 29),Z5571,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u108 Z2472 108),Z6414,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z267,Z3321,Z7507,Z267⟩,⟨Z1167,(R (R Z4962 u12 12) u76 76),Z1167,Z1167⟩,⟨Z1828,Z5801,Z1828,Z1828⟩,⟨(R u124 Z2659 124),Z6558,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u16 Z371 16),Z3589,Z7642,(R u16 Z371 16)⟩,⟨(R u93 Z1281 93),(R (R Z5042 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2050,Z6038,Z2050,Z2050⟩,⟨(R Z2838 u103 103),Z6794,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3825,Z7782,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1411,Z5264,Z1411,Z1411⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6204,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨(R Z2967 u60 60),Z6947,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3228,Z7285,(R u65 Z71 65)⟩,⟨Z1042,(R (R Z4868 u39 39) u103 103),Z1042,Z1042⟩,⟨Z1624,(R (R Z5628 u39 39) u103 103),Z1624,Z1624⟩,⟨(R u113 Z2515 113),Z6450,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z290,Z3384,Z7527,Z290⟩,⟨Z1190,(R (R Z4982 u12 12) u76 76),Z1190,Z1190⟩,⟨Z1857,(R (R Z5833 u39 39) u103 103),Z1857,Z1857⟩,⟨Z2748,Z6606,Z2748,Z2748⟩⟩,⟨⟨Z402,Z3641,Z7674,Z402⟩,⟨Z1327,Z5093,Z1327,Z1327⟩,⟨(R Z2079 u103 103),Z6080,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2854,Z6819,Z2854,Z2854⟩⟩,⟨⟨Z750,Z3866,Z7833,Z750⟩,⟨(R u29 Z1473 29),Z5432,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2321 109),Z6250,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2990,Z7004,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3272,Z7337,(R u65 Z125 65)⟩,⟨Z1118,(R (R Z4911 u12 12) u76 76),Z1118,Z1118⟩,⟨(R Z1733 u33 33),Z5713,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 Z2554 113),Z6484,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3463,Z7554,(R Z323 u39 39)⟩,⟨(R u20 Z1208 20),(R (R Z5002 u12 12) u76 76),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1940,Z5968,Z1940,Z1940⟩,⟨Z2772,Z6664,Z2772,Z2772⟩⟩,⟨⟨(R Z482 u12 12),Z3710,Z7706,(R Z482 u12 12)⟩,⟨Z1355,(R (R Z5157 u39 39) u103 103),Z1355,Z1355⟩,⟨(R Z2159 u44 44),Z6120,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2872,Z6842,Z2872,Z2872⟩⟩,⟨⟨(R u16 Z793 16),(R (R Z4733 u12 12) u76 76),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1496 93),Z5474,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2338 45),Z6349,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 Z3033 124),Z7084,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u124 (R u108 Z3094 108) 124),Z7169,(R u1 Z12 1)⟩,⟨Z980,Z4759,Z980,Z980⟩,⟨(R u93 Z1533 93),(R (R Z5543 u39 39) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2409 109),Z6388,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3304,Z7492,(R u1 Z195 1)⟩,⟨Z1145,(R (R Z4935 u12 12) u76 76),Z1145,Z1145⟩,⟨(R (R Z1791 u33 33) u39 39),(R (R Z5767 u39 39) u103 103),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u113 Z2605 113),Z6530,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z359,Z3542,Z7606,Z359⟩,⟨Z1242,(R (R Z5027 u12 12) u76 76),Z1242,Z1242⟩,⟨Z1973,Z6014,Z1973,Z1973⟩,⟨(R Z2810 u39 39),Z6712,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z550,Z3794,Z7754,Z550⟩,⟨Z1393,Z5218,Z1393,Z1393⟩,⟨(R u108 Z2224 108),Z6168,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2893,Z6874,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3182,Z7226,(R u1 Z42 1)⟩,⟨(R u20 Z999 20),Z4811,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u93 Z1580 93),Z5598,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2490 49),Z6426,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z273,Z3335,Z7511,Z273⟩,⟨Z1172,(R (R Z4967 u12 12) u76 76),Z1172,Z1172⟩,⟨Z1837,Z5809,Z1837,Z1837⟩,⟨(R u124 Z2671 124),Z6568,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z380,Z3596,Z7648,Z380⟩,⟨(R u93 Z1293 93),(R (R Z5047 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2055 u39 39),Z6052,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2842,Z6801,Z2842,Z2842⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3830,Z7789,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u20 Z1415 20),(R (R Z5286 u39 39) u103 103),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2302 45),Z6216,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z2972 u60 60),Z6951,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3235,Z7307,(R u1 Z91 1)⟩,⟨(R u93 Z1077 93),(R (R Z4879 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1637,Z5641,Z1637,Z1637⟩,⟨(R u49 Z2524 49),Z6458,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z295,Z3395,Z7534,Z295⟩,⟨Z1196,(R (R Z4987 u12 12) u76 76),Z1196,Z1196⟩,⟨(R u108 Z1861 108),Z5842,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2754,Z6614,Z2754,Z2754⟩⟩,⟨⟨Z406,Z3647,Z7681,Z406⟩,⟨Z1335,Z5116,Z1335,Z1335⟩,⟨(R u45 Z2084 45),Z6088,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2858,Z6824,Z2858,Z2858⟩⟩,⟨⟨(R Z772 u80 80),Z3875,Z7844,(R Z772 u80 80)⟩,⟨(R u93 Z1484 93),Z5438,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2325 109),Z6258,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3018,Z7015,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3279,Z7353,(R u65 Z129 65)⟩,⟨Z1122,(R (R Z4915 u12 12) u76 76),Z1122,Z1122⟩,⟨Z1750,Z5724,Z1750,Z1750⟩,⟨(R u113 Z2558 113),Z6492,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z331,Z3470,Z7560,Z331⟩,⟨(R u20 Z1213 20),(R (R Z5006 u12 12) u76 76),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1950,Z5978,Z1950,Z1950⟩,⟨Z2776,Z6672,Z2776,Z2776⟩⟩,⟨⟨Z495,Z3722,Z7719,Z495⟩,⟨Z1359,(R (R Z5167 u39 39) u103 103),Z1359,Z1359⟩,⟨Z2171,Z6128,Z2171,Z2171⟩,⟨Z2876,Z6848,Z2876,Z2876⟩⟩,⟨⟨(R u16 (R Z803 u12 12) 16),(R (R Z4738 u12 12) u76 76),(R u16 (R Z803 u12 12) 16),(R u16 (R Z803 u12 12) 16)⟩,⟨Z1500,Z5479,Z1500,Z1500⟩,⟨(R u109 Z2358 109),Z6354,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3043,Z7089,Z3043,Z3043⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 (R u108 Z3098 108) 124),Z7186,(R u65 Z21 65)⟩,⟨(R (R Z985 u81 81) u84 84),Z4767,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1552,(R (R Z5551 u39 39) u103 103),Z1552,Z1552⟩,⟨(R u109 Z2421 109),Z6400,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z232 65),(R u124 Z3308 124),Z7497,(R u65 Z232 65)⟩,⟨Z1151,(R (R Z4954 u12 12) u76 76),Z1151,Z1151⟩,⟨(R Z1815 u97 97),Z5781,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2615 113),Z6538,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z363,Z3569,Z7622,Z363⟩,⟨(R Z1249 u84 84),(R (R (R (R Z5031 u12 12) u39 39) u76 76) u103 103),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z2030,Z6022,Z2030,Z2030⟩,⟨Z2820,Z6726,Z2820,Z2820⟩⟩,⟨⟨Z556,Z3811,Z7762,Z556⟩,⟨Z1400,Z5231,Z1400,Z1400⟩,⟨(R u108 Z2269 108),Z6182,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u113 Z2928 113),Z6883,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3202,Z7248,(R u65 Z63 65)⟩,⟨(R u20 Z1003 20),Z4822,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u93 Z1590 93),Z5608,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2496 49),Z6434,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z281,Z3352,Z7516,Z281⟩,⟨Z1178,(R (R Z4972 u12 12) u76 76),Z1178,Z1178⟩,⟨(R u108 Z1849 108),(R (R Z5819 u39 39) u103 103),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2708 113),Z6580,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z386,Z3617,Z7655,Z386⟩,⟨Z1311,(R (R Z5056 u12 12) u76 76),Z1311,Z1311⟩,⟨Z2070,Z6060,Z2070,Z2070⟩,⟨Z2846,Z6807,Z2846,Z2846⟩⟩,⟨⟨Z696,Z3848,Z7803,Z696⟩,⟨Z1440,(R (R Z5291 u39 39) u103 103),Z1440,Z1440⟩,⟨(R u109 Z2313 109),Z6228,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2978,Z6970,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3259,Z7311,(R u1 Z101 1)⟩,⟨Z1095,Z4900,Z1095,Z1095⟩,⟨(R Z1653 u80 80),Z5652,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2528 49),Z6470,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z299,Z3427,Z7540,Z299⟩,⟨Z1200,(R (R Z4992 u12 12) u76 76),Z1200,Z1200⟩,⟨Z1867,Z5871,Z1867,Z1867⟩,⟨Z2758,Z6624,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z441 65),Z3675,Z7689,(R u65 Z441 65)⟩,⟨Z1344,Z5125,Z1344,Z1344⟩,⟨(R u109 Z2116 109),Z6096,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2864,Z6830,Z2864,Z2864⟩⟩,⟨⟨(R u16 Z779 16),Z3879,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u93 Z1488 93),Z5455,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2330 45),Z6272,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3023 u60 60),Z7030,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3292,Z7364,(R u20 Z153 20)⟩,⟨Z1131,(R (R Z4920 u12 12) u76 76),Z1131,Z1131⟩,⟨Z1757,(R (R Z5730 u39 39) u103 103),Z1757,Z1757⟩,⟨(R u49 Z2577 49),Z6500,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z347,Z3501,Z7570,Z347⟩,⟨Z1217,(R (R Z5011 u12 12) u76 76),Z1217,Z1217⟩,⟨Z1956,Z5986,Z1956,Z1956⟩,⟨Z2780,Z6678,Z2780,Z2780⟩⟩,⟨⟨(R Z506 u76 76),Z3758,Z7725,(R Z506 u76 76)⟩,⟨Z1369,Z5173,Z1369,Z1369⟩,⟨(R u108 Z2178 108),Z6136,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2880,Z6854,Z2880,Z2880⟩⟩,⟨⟨Z926,(R (R (R (R Z4743 u12 12) u39 39) u76 76) u103 103),Z926,Z926⟩,⟨(R u29 Z1505 29),(R (R Z5486 u39 39) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2362 109),Z6362,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z7093,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u109 (R u93 Z3141 93) 109),Z7205,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u20 Z991 20),(R (R Z4776 u39 39) u103 103),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u29 Z1556 29),(R (R Z5560 u39 39) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u16 Z2455 16),Z6406,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z255,Z3317,Z7502,Z255⟩,⟨Z1158,(R (R (R (R Z4958 u12 12) u39 39) u76 76) u103 103),Z1158,Z1158⟩,⟨Z1821,(R (R Z5792 u39 39) u103 103),Z1821,Z1821⟩,⟨Z2628,Z6550,Z2628,Z2628⟩⟩,⟨⟨(R u16 Z367 16),Z3577,Z7634,(R u16 Z367 16)⟩,⟨(R Z1253 u84 84),(R (R Z5036 u12 12) u76 76),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2045,Z6030,Z2045,Z2045⟩,⟨(R Z2834 u103 103),Z6742,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z560 u76 76),Z3818,Z7771,(R Z560 u76 76)⟩,⟨Z1407,Z5245,Z1407,Z1407⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6194,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z2946,Z6909,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3208,Z7259,(R u65 Z67 65)⟩,⟨(R u20 Z1007 20),Z4855,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u93 Z1594 93),Z5623,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2507 113),Z6442,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z286,Z3373,Z7522,Z286⟩,⟨Z1182,(R (R Z4978 u12 12) u76 76),Z1182,Z1182⟩,⟨(R u108 Z1853 108),(R (R Z5827 u39 39) u103 103),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2720 113),Z6588,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z395,Z3633,Z7661,Z395⟩,⟨Z1321,(R (R Z5065 u39 39) u103 103),Z1321,Z1321⟩,⟨Z2074,Z6068,Z2074,Z2074⟩,⟨Z2850,Z6814,Z2850,Z2850⟩⟩,⟨⟨(R Z721 u80 80),Z3855,Z7808,(R Z721 u80 80)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5309,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2317 109),Z6242,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z2985 124),Z6977,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3264,Z7317,(R u65 Z115 65)⟩,⟨Z1111,(R (R Z4907 u12 12) u76 76),Z1111,Z1111⟩,⟨(R Z1657 u80 80),(R (R Z5683 u39 39) u103 103),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2550 113),Z6476,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z314,Z3456,Z7544,Z314⟩,⟨Z1204,(R (R Z4996 u12 12) u76 76),Z1204,Z1204⟩,⟨Z1924,Z5960,Z1924,Z1924⟩,⟨Z2764,Z6656,Z2764,Z2764⟩⟩,⟨⟨Z455,Z3691,Z7697,Z455⟩,⟨Z1349,Z5144,Z1349,Z1349⟩,⟨Z2136,Z6106,Z2136,Z2136⟩,⟨Z2868,Z6835,Z2868,Z2868⟩⟩,⟨⟨(R u16 Z786 16),Z3883,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u93 Z1492 93),Z5464,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2334 45),Z6280,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3029 124),Z7056,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨Z174,(R u124 Z3296 124),Z7383,Z174⟩,⟨Z1135,(R (R Z4925 u12 12) u76 76),Z1135,Z1135⟩,⟨(R Z1762 u97 97),Z5749,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2587 49),Z6512,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z351 u103 103),Z3527,Z7580,(R Z351 u103 103)⟩,⟨Z1221,(R (R Z5015 u12 12) u76 76),Z1221,Z1221⟩,⟨Z1962,Z5994,Z1962,Z1962⟩,⟨Z2784,Z6688,Z2784,Z2784⟩⟩,⟨⟨(R Z511 u76 76),Z3763,Z7736,(R Z511 u76 76)⟩,⟨Z1381,Z5188,Z1381,Z1381⟩,⟨Z2209,Z6148,Z2209,Z2209⟩,⟨Z2885,Z6859,Z2885,Z2885⟩⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z4747 u12 12) u76 76),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R u29 Z1509 29),Z5498,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2381,Z6372,Z2381,Z2381⟩,⟨(R u124 Z3085 124),Z7114,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 Z3091 124),Z7158,(R u1 Z4 1)⟩,⟨(R u20 Z941 20),Z4754,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u93 Z1530 93),(R (R Z5534 u39 39) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2394 45),Z6385,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R u124 Z3301 124),Z7489,(R (R Z191 u76 76) u84 84)⟩,⟨Z1142,(R (R Z4931 u12 12) u76 76),Z1142,Z1142⟩,⟨(R (R Z1787 u33 33) u39 39),Z5760,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u113 Z2602 113),Z6524,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z356,Z3536,Z7591,Z356⟩,⟨Z1236,(R (R Z5022 u12 12) u76 76),Z1236,Z1236⟩,⟨Z1969,Z6008,Z1969,Z1969⟩,⟨Z2794,Z6700,Z2794,Z2794⟩⟩,⟨⟨(R Z534 u12 12),Z3773,Z7744,(R Z534 u12 12)⟩,⟨Z1389,Z5213,Z1389,Z1389⟩,⟨(R u108 Z2220 108),Z6160,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2890,Z6871,Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3169,Z7216,(R u1 Z39 1)⟩,⟨(R u20 Z996 20),Z4804,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u29 Z1567 29),Z5576,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u108 Z2473 108),Z6416,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨Z268,Z3325,Z7508,Z268⟩,⟨Z1169,(R (R Z4964 u12 12) u76 76),Z1169,Z1169⟩,⟨Z1830,Z5805,Z1830,Z1830⟩,⟨Z2660,Z6560,Z2660,Z2660⟩⟩,⟨⟨Z372,Z3591,Z7643,Z372⟩,⟨(R u93 Z1286 93),(R (R Z5043 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2052 u39 39),Z6046,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R Z2839 u103 103),Z6795,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3826,Z7783,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1412,Z5273,Z1412,Z1412⟩,⟨(R u45 Z2297 45),Z6210,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2968 u60 60),Z6948,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨Z88,Z3232,Z7286,Z88⟩,⟨(R u29 Z1044 29),Z4872,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u16 Z1625 16),(R (R Z5630 u39 39) u103 103),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6452,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z291,Z3385,Z7530,Z291⟩,⟨Z1192,(R (R (R (R Z4983 u12 12) u39 39) u76 76) u103 103),Z1192,Z1192⟩,⟨(R u108 Z1858 108),(R (R Z5834 u39 39) u103 103),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2749,Z6608,Z2749,Z2749⟩⟩,⟨⟨(R Z403 u80 80),Z3642,Z7677,(R Z403 u80 80)⟩,⟨Z1328,(R (R Z5094 u39 39) u103 103),Z1328,Z1328⟩,⟨(R Z2080 u103 103),Z6082,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2855,Z6820,Z2855,Z2855⟩⟩,⟨⟨Z767,Z3868,Z7835,Z767⟩,⟨(R u29 Z1474 29),Z5434,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2322 109),Z6252,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2997,Z7011,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3273,Z7339,(R u65 Z126 65)⟩,⟨Z1119,(R (R Z4912 u12 12) u76 76),Z1119,Z1119⟩,⟨(R Z1734 u33 33),Z5715,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2555 113),Z6486,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3464,Z7555,(R Z325 u39 39)⟩,⟨Z1210,(R (R Z5003 u12 12) u76 76),Z1210,Z1210⟩,⟨Z1943,Z5974,Z1943,Z1943⟩,⟨Z2773,Z6666,Z2773,Z2773⟩⟩,⟨⟨(R Z485 u12 12),Z3713,Z7707,(R Z485 u12 12)⟩,⟨Z1356,Z5158,Z1356,Z1356⟩,⟨(R Z2162 u44 44),Z6122,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2873,Z6843,Z2873,Z2873⟩⟩,⟨⟨(R u16 Z797 16),(R (R Z4734 u12 12) u76 76),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1497 93),Z5475,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2339 45),Z6350,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 Z3034 124),Z7085,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u124 (R u108 Z3095 108) 124),Z7174,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z981,(R (R Z4760 u39 39) u103 103),Z981,Z981⟩,⟨(R u93 Z1534 93),Z5544,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2411 109),Z6392,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3305,Z7493,(R u65 Z221 65)⟩,⟨Z1146,(R (R Z4936 u12 12) u76 76),Z1146,Z1146⟩,⟨(R (R Z1812 u97 97) u103 103),Z5775,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2612 113),Z6532,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z360,Z3564,Z7607,Z360⟩,⟨Z1243,(R (R Z5028 u12 12) u76 76),Z1243,Z1243⟩,⟨Z1974,Z6016,Z1974,Z1974⟩,⟨Z2815,Z6719,Z2815,Z2815⟩⟩,⟨⟨Z551,Z3795,Z7757,Z551⟩,⟨Z1394,Z5221,Z1394,Z1394⟩,⟨Z2231,Z6170,Z2231,Z2231⟩,⟨(R u49 Z2895 49),Z6876,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3183,Z7234,(R u1 Z44 1)⟩,⟨(R u20 Z1000 20),Z4815,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u93 Z1581 93),(R (R Z5600 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2491 49),Z6428,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z275,Z3337,Z7512,Z275⟩,⟨Z1173,(R (R Z4968 u12 12) u76 76),Z1173,Z1173⟩,⟨Z1845,Z5812,Z1845,Z1845⟩,⟨(R Z2677 u84 84),Z6570,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z382,Z3613,Z7651,Z382⟩,⟨(R Z1304 u81 81),(R (R Z5049 u12 12) u76 76),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2056,Z6054,Z2056,Z2056⟩,⟨Z2843,Z6803,Z2843,Z2843⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3842,Z7790,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u20 Z1418 20),(R (R Z5287 u39 39) u103 103),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2303 45),Z6219,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z2973 124),Z6953,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3237,Z7308,(R u1 Z92 1)⟩,⟨(R u93 Z1082 93),(R (R Z4881 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1643,Z5642,Z1643,Z1643⟩,⟨(R u49 Z2525 49),Z6460,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z296,Z3417,Z7535,Z296⟩,⟨Z1197,(R (R Z4989 u12 12) u76 76),Z1197,Z1197⟩,⟨(R u108 Z1862 108),Z5858,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2755,Z6616,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z408 1),Z3649,Z7684,(R u1 Z408 1)⟩,⟨Z1336,Z5117,Z1336,Z1336⟩,⟨(R u45 Z2095 45),Z6090,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2859,Z6826,Z2859,Z2859⟩⟩,⟨⟨(R Z773 u80 80),Z3876,Z7845,(R Z773 u80 80)⟩,⟨(R u93 Z1485 93),Z5439,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2326 109),Z6260,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3020 u60 60),Z7022,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3280,Z7354,(R u65 Z130 65)⟩,⟨Z1124,(R (R Z4916 u12 12) u76 76),Z1124,Z1124⟩,⟨Z1751,(R (R Z5725 u39 39) u103 103),Z1751,Z1751⟩,⟨Z2574,Z6494,Z2574,Z2574⟩⟩,⟨⟨Z334,Z3472,Z7563,Z334⟩,⟨(R u20 Z1214 20),(R (R Z5007 u12 12) u76 76),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z1951,Z5980,Z1951,Z1951⟩,⟨Z2777,Z6673,Z2777,Z2777⟩⟩,⟨⟨Z502,Z3724,Z7720,Z502⟩,⟨Z1360,(R (R Z5168 u39 39) u103 103),Z1360,Z1360⟩,⟨(R u108 Z2175 108),Z6130,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2877,Z6850,Z2877,Z2877⟩⟩,⟨⟨Z883,(R (R Z4739 u12 12) u76 76),Z883,Z883⟩,⟨(R u29 Z1501 29),(R (R Z5482 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2359 109),Z6356,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3051,Z7090,Z3051,Z3051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z3100 124),Z7202,(R u65 Z24 65)⟩,⟨(R (R Z986 u81 81) u84 84),Z4770,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1553,Z5555,Z1553,Z1553⟩,⟨(R u109 Z2424 109),Z6401,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u65 Z233 65),(R u124 Z3309 124),Z7498,(R u65 Z233 65)⟩,⟨Z1153,(R (R Z4955 u12 12) u76 76),Z1153,Z1153⟩,⟨(R (R Z1817 u97 97) u103 103),Z5784,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2616 113),Z6540,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3572,Z7625,(R u16 Z364 16)⟩,⟨(R Z1250 u84 84),(R (R (R (R Z5032 u12 12) u39 39) u76 76) u103 103),(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨Z2041,Z6024,Z2041,Z2041⟩,⟨Z2822,Z6734,Z2822,Z2822⟩⟩,⟨⟨Z557,Z3813,Z7765,Z557⟩,⟨Z1402,Z5236,Z1402,Z1402⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6186,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u113 Z2933 113),Z6887,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3205,Z7249,(R u65 Z64 65)⟩,⟨(R u20 Z1004 20),Z4827,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u93 Z1591 93),(R (R Z5609 u39 39) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2499 49),Z6436,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z282,Z3353,Z7517,Z282⟩,⟨Z1179,(R (R Z4973 u12 12) u76 76),Z1179,Z1179⟩,⟨Z1850,(R (R Z5822 u39 39) u103 103),Z1850,Z1850⟩,⟨(R u113 Z2713 113),Z6582,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z389,Z3619,Z7656,Z389⟩,⟨Z1315,Z5060,Z1315,Z1315⟩,⟨Z2071,Z6062,Z2071,Z2071⟩,⟨Z2847,Z6810,Z2847,Z2847⟩⟩,⟨⟨(R Z718 u80 80),Z3850,Z7804,(R Z718 u80 80)⟩,⟨(R u124 Z1443 124),Z5296,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2314 109),Z6231,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2979,Z6971,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3260,Z7312,(R u1 Z102 1)⟩,⟨Z1101,Z4903,Z1101,Z1101⟩,⟨Z1654,Z5662,Z1654,Z1654⟩,⟨(R u49 Z2530 49),Z6472,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z300,Z3430,Z7541,Z300⟩,⟨Z1201,(R (R Z4993 u12 12) u76 76),Z1201,Z1201⟩,⟨(R u109 Z1905 109),Z5954,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2760,Z6626,Z2760,Z2760⟩⟩,⟨⟨(R u65 Z446 65),Z3677,Z7691,(R u65 Z446 65)⟩,⟨Z1345,Z5126,Z1345,Z1345⟩,⟨(R u109 Z2121 109),Z6098,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2865,Z6831,Z2865,Z2865⟩⟩,⟨⟨(R u16 Z780 16),Z3880,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1489 93),(R (R Z5456 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2331 45),Z6274,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3024 u60 60),Z7033,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3293,Z7371,(R u20 Z157 20)⟩,⟨Z1132,(R (R Z4922 u12 12) u76 76),Z1132,Z1132⟩,⟨(R Z1759 u97 97),(R (R Z5731 u39 39) u103 103),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2578 49),Z6502,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z348 u103 103),Z3503,Z7572,(R Z348 u103 103)⟩,⟨(R u20 Z1218 20),(R (R Z5012 u12 12) u76 76),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1957,Z5988,Z1957,Z1957⟩,⟨Z2781,Z6680,Z2781,Z2781⟩⟩,⟨⟨(R Z507 u76 76),Z3759,Z7729,(R Z507 u76 76)⟩,⟨Z1370,Z5174,Z1370,Z1370⟩,⟨Z2182,Z6138,Z2182,Z2182⟩,⟨Z2881,Z6855,Z2881,Z2881⟩⟩,⟨⟨Z927,(R (R Z4744 u12 12) u76 76),Z927,Z927⟩,⟨(R u29 Z1506 29),(R (R Z5487 u39 39) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2363 109),Z6366,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 Z3082 124),Z7094,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R u109 (R u93 Z3147 93) 109),Z7206,Z35⟩,⟨(R u20 Z992 20),Z4779,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u29 Z1557 29),(R (R Z5561 u39 39) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2456 u44 44),Z6408,(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨Z261,Z3318,Z7503,Z261⟩,⟨Z1160,(R (R Z4959 u12 12) u76 76),Z1160,Z1160⟩,⟨Z1822,(R (R Z5794 u39 39) u103 103),Z1822,Z1822⟩,⟨(R u20 Z2644 20),Z6552,(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨(R u16 Z368 16),Z3578,Z7635,(R u16 Z368 16)⟩,⟨(R u29 Z1255 29),(R (R Z5038 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2046,Z6032,Z2046,Z2046⟩,⟨Z2835,Z6743,Z2835,Z2835⟩⟩,⟨⟨(R Z561 u76 76),Z3821,Z7772,(R Z561 u76 76)⟩,⟨Z1408,Z5246,Z1408,Z1408⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6198,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z2952,Z6918,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3209,Z7260,(R u65 Z68 65)⟩,⟨(R u20 Z1008 20),Z4857,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u93 Z1595 93),(R (R Z5625 u39 39) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2508 113),Z6444,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z287,Z3375,Z7523,Z287⟩,⟨Z1183,(R (R Z4979 u12 12) u76 76),Z1183,Z1183⟩,⟨Z1854,(R (R Z5828 u39 39) u103 103),Z1854,Z1854⟩,⟨Z2731,Z6592,Z2731,Z2731⟩⟩,⟨⟨Z398,Z3635,Z7662,Z398⟩,⟨Z1322,Z5069,Z1322,Z1322⟩,⟨Z2075,Z6070,Z2075,Z2075⟩,⟨Z2851,Z6815,Z2851,Z2851⟩⟩,⟨⟨Z722,Z3856,Z7810,Z722⟩,⟨(R u29 Z1468 29),Z5312,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),Z6244,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z2987 124),Z6981,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3266,Z7319,(R u65 Z116 65)⟩,⟨Z1114,(R (R Z4908 u12 12) u76 76),Z1114,Z1114⟩,⟨(R Z1658 u80 80),(R (R Z5686 u39 39) u103 103),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2551 113),Z6478,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z317,Z3458,Z7545,Z317⟩,⟨Z1205,(R (R Z4998 u12 12) u76 76),Z1205,Z1205⟩,⟨Z1928,Z5962,Z1928,Z1928⟩,⟨Z2768,Z6658,Z2768,Z2768⟩⟩,⟨⟨Z459,Z3696,Z7699,Z459⟩,⟨Z1350,Z5146,Z1350,Z1350⟩,⟨Z2156,Z6108,Z2156,Z2156⟩,⟨Z2869,Z6838,Z2869,Z2869⟩⟩,⟨⟨(R u16 Z787 16),Z3884,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1493 93),(R (R Z5465 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2335 45),Z6284,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3030 124),Z7057,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨Z180,(R u124 Z3297 124),Z7390,Z180⟩,⟨Z1137,(R (R Z4926 u12 12) u76 76),Z1137,Z1137⟩,⟨(R Z1763 u97 97),Z5752,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2588 49),Z6514,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3528,Z7582,(R Z352 u103 103)⟩,⟨Z1229,(R (R Z5017 u12 12) u76 76),Z1229,Z1229⟩,⟨Z1963,Z5996,Z1963,Z1963⟩,⟨Z2785,Z6692,Z2785,Z2785⟩⟩,⟨⟨Z512,Z3764,Z7737,Z512⟩,⟨Z1382,Z5189,Z1382,Z1382⟩,⟨(R Z2212 u44 44),Z6150,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2886,Z6861,Z2886,Z2886⟩⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z4749 u12 12) u76 76),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u29 Z1510 29),Z5499,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2382,Z6378,Z2382,Z2382⟩,⟨(R u124 (R u108 Z3086 108) 124),Z7122,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 (R u108 Z3092 108) 124),Z7165,(R u1 Z5 1)⟩,⟨(R Z962 u17 17),Z4755,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u93 Z1531 93),Z5538,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2395 45),Z6386,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R u124 Z3302 124),Z7490,(R (R Z192 u76 76) u84 84)⟩,⟨Z1143,(R (R Z4932 u12 12) u76 76),Z1143,Z1143⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z5762 u39 39) u103 103),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2603 113),Z6526,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z357,Z3538,Z7597,Z357⟩,⟨Z1237,(R (R Z5023 u12 12) u76 76),Z1237,Z1237⟩,⟨Z1971,Z6010,Z1971,Z1971⟩,⟨Z2796,Z6704,Z2796,Z2796⟩⟩,⟨⟨(R Z536 u12 12),Z3774,Z7746,(R Z536 u12 12)⟩,⟨Z1390,(R (R Z5214 u39 39) u103 103),Z1390,Z1390⟩,⟨(R u108 Z2222 108),Z6164,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z2891,Z6872,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3180,Z7219,(R u1 Z40 1)⟩,⟨(R u20 Z997 20),(R (R Z4805 u39 39) u103 103),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u29 Z1568 29),Z5589,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u108 Z2478 108),Z6418,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z269,Z3326,Z7509,Z269⟩,⟨Z1170,(R (R Z4965 u12 12) u76 76),Z1170,Z1170⟩,⟨Z1831,Z5806,Z1831,Z1831⟩,⟨(R u124 Z2662 124),Z6564,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u16 Z373 16),Z3593,Z7644,(R u16 Z373 16)⟩,⟨(R u93 Z1287 93),(R (R Z5045 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2053 u39 39),Z6048,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2840,Z6798,Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3827,Z7785,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1413,(R (R Z5277 u39 39) u103 103),Z1413,Z1413⟩,⟨(R u45 Z2299 45),Z6212,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2969 u60 60),Z6949,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3233,Z7289,(R u1 Z89 1)⟩,⟨(R u93 Z1070 93),Z4874,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u16 Z1626 16),(R (R Z5631 u39 39) u103 103),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2522,Z6454,Z2522,Z2522⟩⟩,⟨⟨Z293,Z3386,Z7531,Z293⟩,⟨Z1193,(R (R Z4984 u12 12) u76 76),Z1193,Z1193⟩,⟨(R u108 Z1859 108),(R (R Z5837 u39 39) u103 103),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2750,Z6610,Z2750,Z2750⟩⟩,⟨⟨(R Z404 u80 80),Z3644,Z7678,(R Z404 u80 80)⟩,⟨Z1329,(R (R Z5107 u39 39) u103 103),Z1329,Z1329⟩,⟨(R Z2081 u103 103),Z6084,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2856,Z6821,Z2856,Z2856⟩⟩,⟨⟨Z768,Z3873,Z7836,Z768⟩,⟨(R u29 Z1477 29),(R (R Z5435 u39 39) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2323 109),Z6254,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2999,Z7012,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3274,Z7342,(R u65 Z127 65)⟩,⟨Z1120,(R (R (R (R Z4913 u12 12) u39 39) u76 76) u103 103),Z1120,Z1120⟩,⟨(R Z1735 u33 33),Z5718,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2556 113),Z6488,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z328,Z3465,Z7556,Z328⟩,⟨Z1211,(R (R (R (R Z5004 u12 12) u39 39) u76 76) u103 103),Z1211,Z1211⟩,⟨Z1947,Z5976,Z1947,Z1947⟩,⟨Z2774,Z6668,Z2774,Z2774⟩⟩,⟨⟨Z491,Z3716,Z7708,Z491⟩,⟨Z1357,Z5160,Z1357,Z1357⟩,⟨(R u108 Z2164 108),Z6124,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2874,Z6846,Z2874,Z2874⟩⟩,⟨⟨(R u16 (R Z798 u12 12) 16),(R (R Z4736 u12 12) u76 76),(R u16 (R Z798 u12 12) 16),(R u16 (R Z798 u12 12) 16)⟩,⟨(R u93 Z1498 93),Z5476,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2356 109),Z6352,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3035 124),Z7086,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3096 124),Z7183,(R u65 Z19 65)⟩,⟨(R (R Z983 u81 81) u84 84),Z4763,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R u93 Z1535 93),Z5547,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2412 109),Z6394,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3306,Z7495,(R u65 Z226 65)⟩,⟨Z1147,(R (R Z4952 u12 12) u76 76),Z1147,Z1147⟩,⟨(R (R Z1813 u97 97) u103 103),Z5777,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2613 113),Z6534,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3566,Z7618,(R u16 Z361 16)⟩,⟨Z1247,(R (R (R (R Z5029 u12 12) u39 39) u76 76) u103 103),Z1247,Z1247⟩,⟨Z1975,Z6018,Z1975,Z1975⟩,⟨Z2817,Z6720,Z2817,Z2817⟩⟩,⟨⟨Z554,Z3799,Z7758,Z554⟩,⟨Z1395,Z5224,Z1395,Z1395⟩,⟨Z2235,Z6178,Z2235,Z2235⟩,⟨(R u113 Z2921 113),Z6877,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3195,Z7242,(R u1 Z45 1)⟩,⟨(R u20 Z1001 20),(R (R Z4818 u39 39) u103 103),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u93 Z1582 93),Z5604,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2492 49),Z6430,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z276,Z3339,Z7513,Z276⟩,⟨Z1175,(R (R Z4970 u12 12) u76 76),Z1175,Z1175⟩,⟨(R u108 Z1846 108),Z5816,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2681,Z6572,Z2681,Z2681⟩⟩,⟨⟨Z383,Z3614,Z7652,Z383⟩,⟨Z1307,(R (R Z5052 u12 12) u76 76),Z1307,Z1307⟩,⟨Z2067,Z6056,Z2067,Z2067⟩,⟨Z2844,Z6805,Z2844,Z2844⟩⟩,⟨⟨Z671,Z3843,Z7793,Z671⟩,⟨(R u20 Z1424 20),(R (R Z5288 u39 39) u103 103),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2305 45),Z6222,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z2975 124),Z6955,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3242,Z7309,(R u1 Z99 1)⟩,⟨(R u93 Z1083 93),(R (R Z4882 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1647,Z5648,Z1647,Z1647⟩,⟨(R u49 Z2526 49),Z6462,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z297,Z3422,Z7537,Z297⟩,⟨Z1198,(R (R Z4990 u12 12) u76 76),Z1198,Z1198⟩,⟨Z1863,Z5864,Z1863,Z1863⟩,⟨Z2756,Z6620,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z434 65),Z3651,Z7687,(R u65 Z434 65)⟩,⟨Z1341,(R (R Z5119 u39 39) u103 103),Z1341,Z1341⟩,⟨(R u109 Z2110 109),Z6092,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2860,Z6828,Z2860,Z2860⟩⟩,⟨⟨(R Z774 u80 80),Z3877,Z7846,(R Z774 u80 80)⟩,⟨(R u93 Z1486 93),Z5441,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2328 109),Z6264,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3021 u60 60),Z7027,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨Z139,Z3284,Z7356,Z139⟩,⟨Z1125,(R (R Z4917 u12 12) u76 76),Z1125,Z1125⟩,⟨Z1755,(R (R Z5726 u39 39) u103 103),Z1755,Z1755⟩,⟨Z2575,Z6496,Z2575,Z2575⟩⟩,⟨⟨Z340,Z3498,Z7566,Z340⟩,⟨Z1215,(R (R Z5008 u12 12) u76 76),Z1215,Z1215⟩,⟨Z1953,Z5982,Z1953,Z1953⟩,⟨Z2778,Z6674,Z2778,Z2778⟩⟩,⟨⟨Z503,Z3733,Z7722,Z503⟩,⟨Z1362,(R (R Z5170 u39 39) u103 103),Z1362,Z1362⟩,⟨(R u108 Z2176 108),Z6132,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2878,Z6851,Z2878,Z2878⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z4740 u12 12) u76 76),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1502 29),(R (R Z5483 u39 39) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2360 109),Z6358,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 Z3079 124),Z7091,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u45 (R u29 Z3115 29) 45),Z7203,(R u65 Z25 65)⟩,⟨(R Z988 u81 81),Z4771,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u29 Z1554 29),Z5558,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2433 u103 103),Z6402,(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨Z244,Z3310,Z7500,Z244⟩,⟨Z1154,(R (R Z4956 u12 12) u76 76),Z1154,Z1154⟩,⟨Z1818,Z5785,Z1818,Z1818⟩,⟨(R u113 Z2617 113),Z6546,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z365,Z3574,Z7629,Z365⟩,⟨Z1251,(R (R (R (R Z5034 u12 12) u39 39) u76 76) u103 103),Z1251,Z1251⟩,⟨Z2042,Z6026,Z2042,Z2042⟩,⟨Z2828,Z6735,Z2828,Z2828⟩⟩,⟨⟨Z558,Z3814,Z7768,Z558⟩,⟨Z1403,(R (R Z5239 u39 39) u103 103),Z1403,Z1403⟩,⟨(R u108 Z2273 108),Z6190,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u113 Z2934 113),Z6896,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3206,Z7251,(R u65 Z65 65)⟩,⟨(R u20 Z1005 20),Z4837,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u93 Z1592 93),Z5612,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6438,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z284,Z3359,Z7518,Z284⟩,⟨Z1180,(R (R Z4975 u12 12) u76 76),Z1180,Z1180⟩,⟨Z1851,(R (R Z5824 u39 39) u103 103),Z1851,Z1851⟩,⟨(R u113 Z2714 113),Z6584,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z391,Z3620,Z7657,Z391⟩,⟨Z1316,Z5062,Z1316,Z1316⟩,⟨Z2072,Z6064,Z2072,Z2072⟩,⟨Z2848,Z6812,Z2848,Z2848⟩⟩,⟨⟨(R Z719 u80 80),Z3852,Z7806,(R Z719 u80 80)⟩,⟨(R u124 Z1446 124),Z5302,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2315 109),Z6232,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z2983 124),Z6973,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3261,Z7314,(R u1 Z103 1)⟩,⟨Z1107,(R (R Z4904 u12 12) u76 76),Z1107,Z1107⟩,⟨(R Z1655 u80 80),Z5670,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2532 49),Z6473,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z302,Z3454,Z7542,Z302⟩,⟨(R u20 Z1202 20),(R (R (R (R Z4994 u12 12) u39 39) u76 76) u103 103),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u109 Z1906 109),Z5956,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2762,Z6628,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z447 65),Z3689,Z7693,(R u65 Z447 65)⟩,⟨Z1347,Z5139,Z1347,Z1347⟩,⟨(R u109 Z2122 109),Z6099,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2866,Z6833,Z2866,Z2866⟩⟩,⟨⟨(R u16 Z781 16),Z3881,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1490 93),Z5459,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2332 45),Z6276,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3026 124),Z7039,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3294,Z7373,(R u20 Z160 20)⟩,⟨Z1133,(R (R Z4923 u12 12) u76 76),Z1133,Z1133⟩,⟨(R Z1760 u97 97),Z5743,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2579 49),Z6504,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z349 u103 103),Z3506,Z7574,(R Z349 u103 103)⟩,⟨(R u20 Z1219 20),(R (R (R (R Z5013 u12 12) u39 39) u76 76) u103 103),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z1960,Z5990,Z1960,Z1960⟩,⟨Z2782,Z6682,Z2782,Z2782⟩⟩,⟨⟨(R Z508 u76 76),Z3761,Z7733,(R Z508 u76 76)⟩,⟨Z1375,Z5181,Z1375,Z1375⟩,⟨Z2187,Z6140,Z2187,Z2187⟩,⟨Z2882,Z6857,Z2882,Z2882⟩⟩,⟨⟨Z928,(R (R Z4745 u12 12) u76 76),Z928,Z928⟩,⟨(R u29 Z1507 29),Z5488,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2364 109),Z6368,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u124 Z3083 124),Z7101,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u109 (R u93 Z3150 93) 109),Z7207,(R u1 Z36 1)⟩,⟨(R u20 Z993 20),Z4780,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u29 Z1564 29),(R (R Z5562 u39 39) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u108 Z2466 108),Z6410,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z262,Z3319,Z7504,Z262⟩,⟨Z1161,(R (R Z4960 u12 12) u76 76),Z1161,Z1161⟩,⟨Z1824,(R (R Z5795 u39 39) u103 103),Z1824,Z1824⟩,⟨(R u20 Z2647 20),Z6554,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z369,Z3579,Z7637,Z369⟩,⟨(R u29 Z1266 29),(R (R Z5040 u12 12) u76 76),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2047,Z6034,Z2047,Z2047⟩,⟨(R Z2836 u103 103),Z6759,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z562 u76 76),Z3823,Z7774,(R Z562 u76 76)⟩,⟨Z1409,Z5259,Z1409,Z1409⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6200,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z2963,Z6922,Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3211,Z7266,(R u65 Z69 65)⟩,⟨(R u20 Z1009 20),Z4858,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1606,(R (R Z5626 u39 39) u103 103),Z1606,Z1606⟩,⟨(R u113 Z2511 113),Z6446,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z288,Z3376,Z7525,Z288⟩,⟨Z1184,(R (R Z4980 u12 12) u76 76),Z1184,Z1184⟩,⟨(R u108 Z1855 108),(R (R Z5830 u39 39) u103 103),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2734,Z6596,Z2734,Z2734⟩⟩,⟨⟨(R Z400 u80 80),Z3637,Z7663,(R Z400 u80 80)⟩,⟨Z1323,Z5089,Z1323,Z1323⟩,⟨Z2076,Z6072,Z2076,Z2076⟩,⟨Z2852,Z6817,Z2852,Z2852⟩⟩,⟨⟨Z724,Z3857,Z7811,Z724⟩,⟨(R u29 Z1469 29),Z5420,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2319 109),Z6246,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z2988 124),Z6984,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3267,Z7320,(R u65 Z117 65)⟩,⟨Z1116,(R (R Z4909 u12 12) u76 76),Z1116,Z1116⟩,⟨Z1712,Z5697,Z1712,Z1712⟩,⟨(R u113 Z2552 113),Z6480,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z321,Z3460,Z7552,Z321⟩,⟨(R u20 Z1206 20),(R (R Z5000 u12 12) u76 76),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1936,Z5964,Z1936,Z1936⟩,⟨Z2769,Z6660,Z2769,Z2769⟩⟩,⟨⟨Z466,Z3707,Z7701,Z466⟩,⟨Z1353,Z5147,Z1353,Z1353⟩,⟨(R Z2157 u44 44),Z6114,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2870,Z6839,Z2870,Z2870⟩⟩,⟨⟨(R u16 Z791 16),Z3885,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u93 Z1494 93),Z5472,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2336 45),Z6286,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3031 124),Z7082,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3298,Z7391,(R (R Z188 u76 76) u84 84)⟩,⟨Z1138,(R (R Z4928 u12 12) u76 76),Z1138,Z1138⟩,⟨Z1765,(R (R Z5753 u39 39) u103 103),Z1765,Z1765⟩,⟨(R u49 Z2589 49),Z6516,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z353,Z3530,Z7583,Z353⟩,⟨Z1230,(R (R Z5019 u12 12) u76 76),Z1230,Z1230⟩,⟨Z1966,Z5998,Z1966,Z1966⟩,⟨Z2786,Z6696,Z2786,Z2786⟩⟩,⟨⟨Z525,Z3765,Z7740,Z525⟩,⟨Z1383,Z5192,Z1383,Z1383⟩,⟨(R u108 Z2217 108),Z6152,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2887,Z6862,Z2887,Z2887⟩⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R Z4750 u12 12) u76 76),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u93 Z1527 93),Z5501,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2383 45),Z6380,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 Z3087 124),Z7146,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u124 Z3093 124),Z7166,(R u1 Z8 1)⟩,⟨Z979,Z4757,Z979,Z979⟩,⟨(R u93 Z1532 93),Z5542,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2398 45),Z6387,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R u124 Z3303 124),Z7491,(R (R Z193 u76 76) u84 84)⟩,⟨Z1144,(R (R Z4933 u12 12) u76 76),Z1144,Z1144⟩,⟨(R Z1789 u33 33),(R (R Z5764 u39 39) u103 103),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2604 113),Z6528,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3540,Z7599,(R u16 Z358 16)⟩,⟨Z1241,(R (R Z5025 u12 12) u76 76),Z1241,Z1241⟩,⟨Z1972,Z6012,Z1972,Z1972⟩,⟨Z2809,Z6708,Z2809,Z2809⟩⟩,⟨⟨(R Z537 u12 12),Z3793,Z7747,(R Z537 u12 12)⟩,⟨Z1391,Z5216,Z1391,Z1391⟩,⟨(R u108 Z2223 108),Z6166,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2892,Z6873,Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3181,Z7224,(R u1 Z41 1)⟩,⟨(R u20 Z998 20),Z4806,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u29 Z1569 29),(R (R Z5590 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2485 u80 80),Z6420,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z270,Z3327,Z7510,Z270⟩,⟨Z1171,(R (R Z4966 u12 12) u76 76),Z1171,Z1171⟩,⟨Z1834,Z5807,Z1834,Z1834⟩,⟨(R u124 Z2665 124),Z6566,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z376,Z3594,Z7646,Z376⟩,⟨(R u93 Z1292 93),(R (R Z5046 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2054 u39 39),Z6050,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2841,Z6800,Z2841,Z2841⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3829,Z7786,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1414,(R (R Z5285 u39 39) u103 103),Z1414,Z1414⟩,⟨(R u45 Z2301 45),Z6214,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z2970 u60 60),Z6950,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3234,Z7290,(R u1 Z90 1)⟩,⟨(R u93 Z1076 93),(R (R Z4877 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1628,Z5637,Z1628,Z1628⟩,⟨(R u49 Z2523 49),Z6456,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z294,Z3390,Z7533,Z294⟩,⟨Z1195,(R (R Z4985 u12 12) u76 76),Z1195,Z1195⟩,⟨Z1860,Z5841,Z1860,Z1860⟩,⟨Z2752,Z6612,Z2752,Z2752⟩⟩,⟨⟨(R Z405 u80 80),Z3645,Z7680,(R Z405 u80 80)⟩,⟨Z1330,Z5108,Z1330,Z1330⟩,⟨Z2082,Z6086,Z2082,Z2082⟩,⟨Z2857,Z6823,Z2857,Z2857⟩⟩,⟨⟨(R Z771 u80 80),Z3874,Z7839,(R Z771 u80 80)⟩,⟨(R u29 Z1483 29),Z5436,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2324 109),Z6256,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3011,Z7014,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3278,Z7343,(R u65 Z128 65)⟩,⟨Z1121,(R (R Z4914 u12 12) u76 76),Z1121,Z1121⟩,⟨(R Z1736 u33 33),Z5721,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2557 113),Z6490,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z329,Z3469,Z7559,Z329⟩,⟨(R u20 Z1212 20),(R (R Z5005 u12 12) u76 76),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1948,Z5977,Z1948,Z1948⟩,⟨Z2775,Z6670,Z2775,Z2775⟩⟩,⟨⟨Z492,Z3721,Z7718,Z492⟩,⟨Z1358,Z5161,Z1358,Z1358⟩,⟨(R u108 Z2166 108),Z6126,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2875,Z6847,Z2875,Z2875⟩⟩,⟨⟨(R u16 (R Z802 u12 12) 16),(R (R Z4737 u12 12) u76 76),(R u16 (R Z802 u12 12) 16),(R u16 (R Z802 u12 12) 16)⟩,⟨(R u93 Z1499 93),Z5477,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2357 109),Z6353,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3038,Z7087,Z3038,Z3038⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 (R u108 Z3097 108) 124),Z7185,(R u65 Z20 65)⟩,⟨(R (R Z984 u81 81) u84 84),Z4764,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R u93 Z1536 93),Z5550,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2420 109),Z6398,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u65 Z227 65),(R u124 Z3307 124),Z7496,(R u65 Z227 65)⟩,⟨Z1148,(R (R Z4953 u12 12) u76 76),Z1148,Z1148⟩,⟨(R (R Z1814 u97 97) u103 103),Z5779,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2614 113),Z6536,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3568,Z7620,(R u16 Z362 16)⟩,⟨(R Z1248 u84 84),(R (R (R (R Z5030 u12 12) u39 39) u76 76) u103 103),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z1976,Z6020,Z1976,Z1976⟩,⟨Z2818,Z6723,Z2818,Z2818⟩⟩,⟨⟨Z555,Z3810,Z7761,Z555⟩,⟨Z1396,(R (R Z5227 u39 39) u103 103),Z1396,Z1396⟩,⟨Z2241,Z6180,Z2241,Z2241⟩,⟨(R u113 Z2927 113),Z6880,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3199,Z7244,(R u65 Z62 65)⟩,⟨(R u20 Z1002 20),Z4819,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u93 Z1583 93),Z5607,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2495 49),Z6432,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z277,Z3351,Z7514,Z277⟩,⟨Z1177,(R (R (R (R Z4971 u12 12) u39 39) u76 76) u103 103),Z1177,Z1177⟩,⟨Z1847,(R (R Z5817 u39 39) u103 103),Z1847,Z1847⟩,⟨(R u49 Z2682 49),Z6578,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z385,Z3615,Z7654,Z385⟩,⟨Z1309,(R (R Z5053 u12 12) u76 76),Z1309,Z1309⟩,⟨Z2069,Z6058,Z2069,Z2069⟩,⟨Z2845,Z6806,Z2845,Z2845⟩⟩,⟨⟨(R u16 Z682 16),Z3847,Z7796,(R u16 Z682 16)⟩,⟨(R (R Z1436 u12 12) u60 60),(R (R Z5290 u39 39) u103 103),(R (R Z1436 u12 12) u60 60),(R (R Z1436 u12 12) u60 60)⟩,⟨(R u45 Z2312 45),Z6224,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z2976 124),Z6958,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3258,Z7310,(R u1 Z100 1)⟩,⟨(R Z1091 u81 81),Z4887,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1650,Z5649,Z1650,Z1650⟩,⟨(R u49 Z2527 49),Z6464,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z298,Z3424,Z7538,Z298⟩,⟨Z1199,(R (R Z4991 u12 12) u76 76),Z1199,Z1199⟩,⟨(R u108 Z1864 108),Z5865,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2757,Z6622,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z440 65),Z3672,Z7688,(R u65 Z440 65)⟩,⟨Z1343,Z5123,Z1343,Z1343⟩,⟨(R u109 Z2115 109),Z6094,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2862,Z6829,Z2862,Z2862⟩⟩,⟨⟨Z776,Z3878,Z7848,Z776⟩,⟨(R u93 Z1487 93),(R (R Z5446 u39 39) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2329,Z6270,Z2329,Z2329⟩,⟨(R Z3022 u60 60),Z7029,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨Z141,(R u124 Z3291 124),Z7362,Z141⟩,⟨Z1127,(R (R Z4919 u12 12) u76 76),Z1127,Z1127⟩,⟨Z1756,(R (R Z5728 u39 39) u103 103),Z1756,Z1756⟩,⟨(R u49 Z2576 49),Z6498,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z343,Z3500,Z7567,Z343⟩,⟨Z1216,(R (R Z5010 u12 12) u76 76),Z1216,Z1216⟩,⟨Z1954,Z5984,Z1954,Z1954⟩,⟨Z2779,Z6676,Z2779,Z2779⟩⟩,⟨⟨Z504,Z3756,Z7723,Z504⟩,⟨Z1368,(R (R Z5171 u39 39) u103 103),Z1368,Z1368⟩,⟨(R u108 Z2177 108),Z6134,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2879,Z6852,Z2879,Z2879⟩⟩,⟨⟨(R u20 Z896 20),(R (R Z4742 u12 12) u76 76),(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R u29 Z1504 29),(R (R Z5484 u39 39) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2361 109),Z6360,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u124 Z3080 124),Z7092,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u45 (R u29 Z3121 29) 45),Z7204,(R u65 Z28 65)⟩,⟨(R u20 Z990 20),Z4773,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u29 Z1555 29),(R (R Z5559 u39 39) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2435,Z6404,Z2435,Z2435⟩⟩,⟨⟨Z247,Z3314,Z7501,Z247⟩,⟨Z1155,(R (R Z4957 u12 12) u76 76),Z1155,Z1155⟩,⟨Z1819,Z5788,Z1819,Z1819⟩,⟨Z2626,Z6548,Z2626,Z2626⟩⟩,⟨⟨Z366,Z3575,Z7633,Z366⟩,⟨(R Z1252 u84 84),(R (R (R (R Z5035 u12 12) u39 39) u76 76) u103 103),(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨Z2044,Z6028,Z2044,Z2044⟩,⟨Z2831,Z6737,Z2831,Z2831⟩⟩,⟨⟨(R Z559 u76 76),Z3816,Z7770,(R Z559 u76 76)⟩,⟨Z1406,Z5243,Z1406,Z1406⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6192,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z2942,Z6903,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3207,Z7257,(R u65 Z66 65)⟩,⟨(R u20 Z1006 20),(R (R Z4851 u39 39) u103 103),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u93 Z1593 93),Z5621,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),Z6440,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z285,Z3372,Z7521,Z285⟩,⟨Z1181,(R (R Z4977 u12 12) u76 76),Z1181,Z1181⟩,⟨(R u108 Z1852 108),(R (R Z5826 u39 39) u103 103),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2719 113),Z6586,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z392,Z3632,Z7659,Z392⟩,⟨Z1317,Z5064,Z1317,Z1317⟩,⟨Z2073,Z6066,Z2073,Z2073⟩,⟨Z2849,Z6813,Z2849,Z2849⟩⟩,⟨⟨(R Z720 u80 80),Z3854,Z7807,(R Z720 u80 80)⟩,⟨(R u124 Z1452 124),Z5308,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2316 109),Z6238,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z2984 124),Z6974,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3263,Z7315,(R u1 Z104 1)⟩,⟨Z1108,(R (R Z4906 u12 12) u76 76),Z1108,Z1108⟩,⟨(R Z1656 u80 80),(R (R Z5680 u39 39) u103 103),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2549 113),Z6474,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z308,Z3455,Z7543,Z308⟩,⟨Z1203,(R (R Z4995 u12 12) u76 76),Z1203,Z1203⟩,⟨(R (R Z1920 u97 97) u103 103),Z5958,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2763,Z6654,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z452 65),Z3690,Z7696,(R u65 Z452 65)⟩,⟨Z1348,(R (R Z5140 u39 39) u103 103),Z1348,Z1348⟩,⟨(R Z2133 u97 97),Z6100,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2867,Z6834,Z2867,Z2867⟩⟩,⟨⟨(R u16 Z785 16),Z3882,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u93 Z1491 93),Z5460,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2333 45),Z6278,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3028 124),Z7054,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R u124 Z3295 124),Z7375,(R Z163 u12 12)⟩,⟨Z1134,(R (R Z4924 u12 12) u76 76),Z1134,Z1134⟩,⟨(R Z1761 u97 97),Z5748,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2586 49),Z6510,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z350 u103 103),Z3512,Z7577,(R Z350 u103 103)⟩,⟨(R u20 Z1220 20),(R (R Z5014 u12 12) u76 76),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z1961,Z5992,Z1961,Z1961⟩,⟨Z2783,Z6684,Z2783,Z2783⟩⟩,⟨⟨(R Z509 u76 76),Z3762,Z7735,(R Z509 u76 76)⟩,⟨Z1380,Z5182,Z1380,Z1380⟩,⟨Z2189,Z6146,Z2189,Z2189⟩,⟨Z2884,Z6858,Z2884,Z2884⟩⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z4746 u12 12) u76 76),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u29 Z1508 29),Z5497,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2365 109),Z6370,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u124 (R u108 Z3084 108) 124),Z7110,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u109 (R u93 Z3151 93) 109),Z7209,(R u1 Z37 1)⟩,⟨(R u20 Z994 20),Z4799,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u29 Z1565 29),(R (R Z5564 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u108 Z2467 108),Z6412,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z263,Z3320,Z7506,Z263⟩,⟨Z1164,(R (R Z4961 u12 12) u76 76),Z1164,Z1164⟩,⟨Z1825,Z5800,Z1825,Z1825⟩,⟨(R Z2649 u60 60),Z6556,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u16 Z370 16),Z3585,Z7638,(R u16 Z370 16)⟩,⟨(R u29 Z1267 29),(R (R Z5041 u12 12) u76 76),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2049,Z6036,Z2049,Z2049⟩,⟨(R Z2837 u103 103),Z6793,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z563 u76 76),Z3824,Z7775,(R Z563 u76 76)⟩,⟨Z1410,(R (R Z5260 u39 39) u103 103),Z1410,Z1410⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6202,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z2965,Z6946,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3216,Z7278,(R u65 Z70 65)⟩,⟨(R u20 Z1011 20),Z4859,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨(R u16 Z1623 16),(R (R Z5627 u39 39) u103 103),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2512 113),Z6448,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z289,Z3382,Z7526,Z289⟩,⟨Z1187,(R (R Z4981 u12 12) u76 76),Z1187,Z1187⟩,⟨Z1856,(R (R Z5831 u39 39) u103 103),Z1856,Z1856⟩,⟨Z2742,Z6600,Z2742,Z2742⟩⟩,⟨⟨(R Z401 u80 80),Z3639,Z7673,(R Z401 u80 80)⟩,⟨Z1324,Z5091,Z1324,Z1324⟩,⟨(R Z2077 u103 103),Z6078,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2853,Z6818,Z2853,Z2853⟩⟩,⟨⟨(R u16 Z729 16),Z3861,Z7814,(R u16 Z729 16)⟩,⟨(R u29 Z1470 29),(R (R Z5423 u39 39) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2320 109),Z6248,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2989,Z6987,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3268,Z7335,(R u65 Z118 65)⟩,⟨Z1117,(R (R Z4910 u12 12) u76 76),Z1117,Z1117⟩,⟨Z1723,Z5703,Z1723,Z1723⟩,⟨(R u113 Z2553 113),Z6482,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3462,Z7553,(R Z322 u39 39)⟩,⟨(R u20 Z1207 20),(R (R Z5001 u12 12) u76 76),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1937,Z5966,Z1937,Z1937⟩,⟨Z2771,Z6662,Z2771,Z2771⟩⟩,⟨⟨Z478,Z3708,Z7704,Z478⟩,⟨Z1354,Z5148,Z1354,Z1354⟩,⟨(R Z2158 u44 44),Z6118,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2871,Z6840,Z2871,Z2871⟩⟩,⟨⟨(R u16 Z792 16),Z3886,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1495 93),(R (R Z5473 u39 39) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2337 45),Z6292,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3032 124),Z7083,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3299,Z7395,(R Z189 u76 76)⟩,⟨Z1140,(R (R (R (R Z4929 u12 12) u39 39) u76 76) u103 103),Z1140,Z1140⟩,⟨Z1774,Z5757,Z1774,Z1774⟩,⟨(R u49 Z2590 49),Z6518,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z354,Z3531,Z7585,Z354⟩,⟨Z1231,(R (R Z5020 u12 12) u76 76),Z1231,Z1231⟩,⟨Z1967,Z6000,Z1967,Z1967⟩,⟨Z2787,Z6697,Z2787,Z2787⟩⟩,⟨⟨Z531,Z3767,Z7742,Z531⟩,⟨Z1386,Z5208,Z1386,Z1386⟩,⟨(R u108 Z2218 108),Z6154,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2888,Z6869,Z2888,Z2888⟩⟩,⟨⟨(R Z934 u81 81),Z4751,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1528 93),(R (R Z5524 u39 39) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2385 45),Z6382,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z7148,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39672 ok39672)
