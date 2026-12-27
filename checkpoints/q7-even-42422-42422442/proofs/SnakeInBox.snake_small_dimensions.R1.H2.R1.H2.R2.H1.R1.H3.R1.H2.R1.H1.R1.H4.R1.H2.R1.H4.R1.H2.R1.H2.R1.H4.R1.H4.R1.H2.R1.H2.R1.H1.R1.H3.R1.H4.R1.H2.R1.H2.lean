import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s34055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445881521099734106302) (lf 1044931880975925296) (lf 57349)) (node (lf 3154485291) (lf 1008900885470511148) (lf 8707800048277673082928) (lf 3154485291)) (node (lf 97926681115943859833552900) (lf 98966650126366) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 8855446071655795523656) (lf 1990891) (lf 1990891))) (node (node (lf 1155085) (lf 3309861) (lf 1130531063778312272) (lf 1155085)) (node (lf 35737416622125) (lf 918839882200670272) (lf 8707908152260916215888) (lf 35737416622125)) (node (lf 59928820162573) (lf 7379517379178834346028) (lf 59928820162573) (lf 59928820162573)) (node (lf 1908937) (lf 137998641561608) (lf 1908937) (lf 1908937))) (node (node (lf 954862087049461892) (lf 3408215) (lf 1071947978161569800) (lf 954862087049461892)) (node (lf 65424633159703) (lf 17046986878) (lf 65424633159703) (lf 65424633159703)) (node (lf 990909030104334484) (lf 8265042160611307880494) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 70926084202601) (lf 738675560569667598) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 253981) (lf 878297595318222876) (lf 6789194534027151147028) (lf 253981)) (node (lf 8389107741) (lf 7379508363183486566428) (lf 8389107741) (lf 8389107741)) (node (lf 6510321749) (lf 8265042165009354391606) (lf 6510321749) (lf 6510321749)) (node (lf 69826975260727) (lf 1130534358420930582) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 1335435) (lf 141304359002353) (lf 101160975794203) (lf 1335435)) (node (lf 59926403915789) (lf 918841538044854318) (lf 8560172056890246201400) (lf 59926403915789)) (node (lf 12027736550504451858498) (lf 8265006123018195828766) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 6778560549) (lf 9371900864724097204300) (lf 6778560549) (lf 6778560549))) (node (node (lf 95118293049477) (lf 3244337) (lf 138005084799064) (lf 95118293049477)) (node (lf 16174686383) (lf 1135012667535679552) (lf 9445804952201567518828) (lf 16174686383)) (node (lf 8707854109071898132676) (lf 8855337969871575646252) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722466349) (lf 138002668584968) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 963870385950048390) (lf 3195235) (lf 1071957873766367240) (lf 963870385950048390)) (node (lf 9076653868811560468630) (lf 1080981565829988419) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164807) (lf 8265096203806836424750) (lf 135804116164807) (lf 135804116164807)) (node (lf 132507192107241) (lf 1062934733740933134) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1466531) (lf 1008895937198424092) (lf 8707655918795945803798) (lf 1466531)) (node (lf 8523358271) (lf 9371810766343270563868) (lf 8523358271) (lf 8523358271)) (node (lf 14832803997) (lf 9298167919530025418806) (lf 14832803997) (lf 14832803997)) (node (lf 140204310323383) (lf 90170356072484) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 13221601413) (lf 17248952513) (lf 138001863344196) (lf 13221601413)) (node (lf 8707709976289488486564) (lf 918841538447507508) (lf 8781541999571487998020) (lf 8707709976289488486564)) (node (lf 57729796874311) (lf 138549069316126) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274535) (lf 139652339056726) (lf 7047274535) (lf 7047274535))) (node (node (lf 11879440525) (lf 3440955) (lf 1130537662861443182) (lf 11879440525)) (node (lf 16308936883) (lf 1135017070347386952) (lf 16308936883) (lf 16308936883)) (node (lf 16174948557) (lf 8855392013067104190508) (lf 16174948557) (lf 16174948557)) (node (lf 139104127393965) (lf 140754333728776) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5973155861) (lf 3457393) (lf 1098987168514752520) (lf 5973155861)) (node (lf 1581241) (lf 1144046259834699888) (lf 1581241) (lf 1581241)) (node (lf 6510288983) (lf 8855301945472603127860) (lf 6510288983) (lf 6510288983)) (node (lf 9445818464107210014896) (lf 1130512368053829652) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 30239724199943) (lf 900809546275553310) (lf 8781713111068560949270) (lf 30239724199943)) (node (lf 9371810785588483047582) (lf 138548935098396) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 14967038111) (lf 131954281152576) (lf 14967038111) (lf 14967038111)) (node (lf 135256306679992) (lf 1130511269750145062) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 11208351879) (lf 3326217) (lf 108862053744710) (lf 11208351879)) (node (lf 91277957943850287122169870) (lf 900827140072210486) (lf 936857580050448454) (lf 91277957943850287122169870)) (node (lf 128106595147973) (lf 6641611587432091074604) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 9298240000213807661152) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1220629) (lf 3293511) (lf 747680004065902600) (lf 1220629)) (node (lf 134702591025317) (lf 1135019269370642508) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972254741) (lf 9371756733043346669614) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203907735783) (lf 936833944040112140) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 85837127663780156267462668) (lf 3539325) (lf 1153051255569743880) (lf 85837127663780156267462668)) (node (lf 1466539) (lf 9371657643955939688476) (lf 1466539) (lf 1466539)) (node (lf 1827037) (lf 131953475846196) (lf 1827037) (lf 1827037)) (node (lf 68727329300533) (lf 747682760361295894) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12416508069) (lf 1144003926154002462) (lf 9076626843361478115376) (lf 12416508069)) (node (lf 1597507) (lf 8264916051025648255006) (lf 1597507) (lf 1597507)) (node (lf 140752589652176) (lf 9372081002112122585152) (lf 140752589652176) (lf 140752589652176)) (node (lf 114852675792889672121417788) (lf 1107976778201088038) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 548871) (lf 2105473) (lf 1130533260654116912) (lf 548871)) (node (lf 11611234443) (lf 1080971124496269356) (lf 1062946276331159600) (lf 11611234443)) (node (lf 117111478853765) (lf 9371756724247253647390) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990819) (lf 9372026963314640552008) (lf 1990819) (lf 1990819))) (node (node (lf 9887797121270128132100) (lf 3227943) (lf 1130534362313244752) (lf 9887797121270128132100)) (node (lf 1369129474381430828) (lf 13087801408) (lf 9445795929609149972560) (lf 1369129474381430828)) (node (lf 100344827885064449117683724) (lf 7379562415175108132908) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449960523) (lf 137999715434504) (lf 7449960523) (lf 7449960523))) (node (node (lf 3691241495) (lf 3359067) (lf 936845484885409800) (lf 3691241495)) (node (lf 93696104730989123407757334) (lf 963886881576763476) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269653250196) (lf 7896125293534955274286) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 62129856716849) (lf 792718756098211854) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 794655) (lf 864780749122306076) (lf 882786896731209748) (lf 794655)) (node (lf 16980123837) (lf 7379517370382741323804) (lf 16980123837) (lf 16980123837)) (node (lf 6241820749) (lf 112162400469046) (lf 6241820749) (lf 6241820749)) (node (lf 13798700558169410289718) (lf 747687708499165220) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1089541) (lf 17249067233) (lf 1130531062167699512) (lf 1089541)) (node (lf 97318390292621) (lf 1008901984982138926) (lf 891813887195267128) (lf 97318390292621)) (node (lf 118210990497927) (lf 109961766567966) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241445) (lf 9298167931624653324364) (lf 15638241445) (lf 15638241445))) (node (node (lf 7527046286980775231620) (lf 3473717) (lf 140754333728856) (lf 7527046286980775231620)) (node (lf 12953460909) (lf 1144021520621748288) (lf 12953460909) (lf 12953460909)) (node (lf 8707854107422429315212) (lf 7822338316140471222316) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057873101) (lf 16845045768) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5972877333) (lf 3211625) (lf 107758045659144) (lf 5972877333)) (node (lf 4362543159) (lf 1080987068958376032) (lf 4362543159) (lf 4362543159)) (node (lf 122609976533143) (lf 9298122879135705120814) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303419363561) (lf 1152999578522574862) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10773348923200854310916) (lf 1144003926019784732) (lf 9445525681745670045718) (lf 10773348923200854310916)) (node (lf 8523341871) (lf 8265042150715703230492) (lf 8523341871) (lf 8523341871)) (node (lf 9298167940976408625308) (lf 8265042170506912530496) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16577896681) (lf 1062939682415673380) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 882795696851353733) (lf 3162371) (lf 1130533261996294212) (lf 882795696851353733)) (node (lf 8707709976289488437388) (lf 963869282075697204) (lf 8560226106682844512324) (lf 8707709976289488437388)) (node (lf 57729259986953) (lf 8855392005370522796062) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798631) (lf 138554572243056) (lf 7986798631) (lf 7986798631))) (node (node (lf 11812323468) (lf 3350935) (lf 1153059509289091182) (lf 11812323468)) (node (lf 1482805) (lf 13690830915) (lf 1482805) (lf 1482805)) (node (lf 16175079633) (lf 8855446056262632734764) (lf 16175079633) (lf 16175079633)) (node (lf 9298240007368015970476) (lf 666609718919331852) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5973155849) (lf 3162487) (lf 1062963868517138440) (lf 5973155849)) (node (lf 516123) (lf 6346391615862070296604) (lf 516123) (lf 516123)) (node (lf 5973385289) (lf 7822320306140008218676) (lf 5973385289) (lf 5973385289)) (node (lf 9445818463007429755056) (lf 1044920335634071572) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10847144907794593103878) (lf 10940039198) (lf 936838888352776228) (lf 10847144907794593103878)) (node (lf 70922862534705) (lf 8265105201110486532124) (lf 70922862534705) (lf 70922862534705)) (node (lf 70925010280529) (lf 8265096213702441074752) (lf 70925010280529) (lf 70925010280529)) (node (lf 1024123) (lf 1130517866820010022) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13356032135) (lf 3162383) (lf 1062958374113345606) (lf 13356032135)) (node (lf 131403519221927) (lf 963870386754863158) (lf 1062958370959065158) (lf 131403519221927)) (node (lf 114362699792580) (lf 7895990184446622285868) (lf 114362699792580) (lf 114362699792580)) (node (lf 13282160193960349040712) (lf 107762542403652) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 5704687637) (lf 3391821) (lf 936831191234035720) (lf 5704687637)) (node (lf 6936804533563976614036) (lf 14228676692) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632900) (lf 7896026214343152943150) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140203773452463) (lf 1044920335097200652) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 990878240020267148) (lf 3441023) (lf 792710506137124876) (lf 990878240020267148)) (node (lf 2056363) (lf 7527046286976412385308) (lf 2056363) (lf 2056363)) (node (lf 1810587) (lf 9298167918430513791028) (lf 1810587) (lf 1810587)) (node (lf 112434676543674628493180980) (lf 1130500273559961622) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 15637880999) (lf 810742501865848876) (lf 882802289893998640) (lf 15637880999)) (node (lf 680003) (lf 6641611579735509680158) (lf 680003) (lf 680003)) (node (lf 942183) (lf 117661166649416) (lf 942183) (lf 942183)) (node (lf 9445872513900345131196) (lf 828759098861748272) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1204357) (lf 70927023743073) (lf 1098975076504469552) (lf 1204357)) (node (lf 8633859947400709554314) (lf 1144008871808360492) (lf 8781695110963702595632) (lf 8633859947400709554314)) (node (lf 8412670172896167502018) (lf 8264961087021922041886) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852597349) (lf 123158993305676) (lf 7852597349) (lf 7852597349))) (node (node (lf 95118293049483) (lf 3375405) (lf 127550328864795) (lf 95118293049483)) (node (lf 106114751783085) (lf 963877535526600768) (lf 1153049056546455640) (lf 106114751783085)) (node (lf 114912724082829) (lf 7896071249239915102252) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726059) (lf 138000520839176) (lf 15906726059) (lf 15906726059))) (node (node (lf 100615985488019) (lf 3318163) (lf 1071953475719790600) (lf 100615985488019)) (node (lf 101717107859607) (lf 1080980471888609364) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426915254295) (lf 9371864819434403758126) (lf 65426915254295) (lf 65426915254295)) (node (lf 62129722499121) (lf 891797947900542990) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 6510092317) (lf 900827138327379996) (lf 1071938082557329428) (lf 6510092317)) (node (lf 12684992669) (lf 7379562406379015110684) (lf 12684992669) (lf 12684992669)) (node (lf 6241755165) (lf 123157516910646) (lf 6241755165) (lf 6241755165)) (node (lf 17114783975) (lf 1130500274499485732) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 4630585349) (lf 141304358772929) (lf 1130538758749208632) (lf 4630585349)) (node (lf 97318390243469) (lf 1135014320159031342) (lf 1062950674377670712) (lf 97318390243469)) (node (lf 8486466154191170060422) (lf 8265060166213724373022) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547845) (lf 9372081008709192351820) (lf 16443547845) (lf 16443547845))) (node (node (lf 10671480971) (lf 3408183) (lf 1130534363923857512) (lf 10671480971)) (node (lf 16174817457) (lf 13423370312) (lf 16174817457) (lf 16174817457)) (node (lf 62127843418185) (lf 9298077842039919706156) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104396091621) (lf 138004547862536) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3825393673) (lf 3457387) (lf 1098986069003108360) (lf 3825393673)) (node (lf 12416639157) (lf 1144037461594194016) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553951382) (lf 9372026949020989390894) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 132507191877809) (lf 747682760227078164) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11611185285) (lf 878296495940796446) (lf 8707691947592964833302) (lf 11611185285)) (node (lf 12953575583) (lf 8265060165114212745244) (lf 12953575583) (lf 12953575583)) (node (lf 6510338079) (lf 7896125303430559924288) (lf 6510338079) (lf 6510338079)) (node (lf 16577798329) (lf 1098968479434702884) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 2617319431) (lf 3449251) (lf 1130537660042870852) (lf 2617319431)) (node (lf 61026184060967) (lf 1080971125033140276) (lf 1071964470836396100) (lf 61026184060967)) (node (lf 57730333745221) (lf 8855401012569777553438) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257863) (lf 8855401042256591503444) (lf 15638257863) (lf 15638257863))) (node (node (lf 13960085646) (lf 3522881) (lf 882782497342062600) (lf 13960085646)) (node (lf 31339638464533) (lf 963882483530252364) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309199059) (lf 9372026947921477763116) (lf 16309199059) (lf 16309199059)) (node (lf 69826572574827) (lf 747682759690207244) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 221203) (lf 3187075) (lf 134148203937800) (lf 221203)) (node (lf 1548467) (lf 7084261378811794538524) (lf 1548467) (lf 1548467)) (node (lf 761931) (lf 9298059832039456702516) (lf 761931) (lf 761931)) (node (lf 16443662547) (lf 1098963531162615828) (lf 16443662547) (lf 16443662547))) (node (node (lf 15503581351) (lf 954849988058832926) (lf 6789194543922755797030) (lf 15503581351)) (node (lf 141300197728441) (lf 9372080982320913285148) (lf 141300197728441) (lf 141300197728441)) (node (lf 106390194929471084095537232) (lf 8855401031261475225664) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2089211) (lf 1044926383417786406) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1006739467) (lf 3490077) (lf 1098987171132375110) (lf 1006739467)) (node (lf 131403384938639) (lf 1135007172595253302) (lf 8707908146763358076998) (lf 131403384938639)) (node (lf 127557309112516) (lf 7084360466799689891884) (lf 127557309112516) (lf 127557309112516)) (node (lf 16175145191) (lf 130852286586990) (lf 16175145191) (lf 16175145191))) (node (node (lf 117110136283283) (lf 3244369) (lf 1071939182068416520) (lf 117110136283283)) (node (lf 9002857884217955877012) (lf 15033172035) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400518164) (lf 7527136368864564609070) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1144046262788374702) (lf 1071941932861472780) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1302559) (lf 1597475) (lf 9445777877827245113356) (lf 1302559)) (node (lf 4362575925) (lf 8855211860285916020764) (lf 4362575925) (lf 4362575925)) (node (lf 1826971) (lf 7527136373262611120182) (lf 1826971) (lf 1826971)) (node (lf 16980549861) (lf 891797948437413910) (lf 16980549861) (lf 16980549861))) (node (node (lf 15637881009) (lf 878307491996762156) (lf 9445615768031868780592) (lf 15637881009)) (node (lf 1728707) (lf 95668115193886) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 139651399532616) (lf 1925349) (lf 1925349)) (node (lf 2089087) (lf 1130511270421233712) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1204359) (lf 70926889525313) (lf 882806692436803640) (lf 1204359)) (node (lf 33538393350181) (lf 864786790463569966) (lf 9003083061446384140336) (lf 33538393350181)) (node (lf 8412670172895966150788) (lf 7527136360068471586846) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693637) (lf 7896161338824648720460) (lf 7315693637) (lf 7315693637))) (node (node (lf 13758472325) (lf 3359023) (lf 138004547862616) (lf 13758472325)) (node (lf 1450159) (lf 1080969474624847936) (lf 1153052355081388120) (lf 1450159)) (node (lf 114912724033677) (lf 7527172396562072010796) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 138001863180296) (lf 1941613) (lf 1941613))) (node (node (lf 118209782210711) (lf 3473761) (lf 936849882931986440) (lf 118209782210711)) (node (lf 135801968320663) (lf 1144030866671910996) (lf 135801968320663) (lf 135801968320663)) (node (lf 103366625961301253300994070) (lf 131953073193006) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 111225898279995991999184976) (lf 137998239465486) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 319523) (lf 954852741669879836) (lf 7305658333195195957270) (lf 319523)) (node (lf 1564735) (lf 7896071240443822080028) (lf 1564735) (lf 1564735)) (node (lf 16980386013) (lf 8265096208204882935862) (lf 16980386013) (lf 16980386013)) (node (lf 16577781943) (lf 1130511269615927332) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630683653) (lf 141304224686305) (lf 936856485035114564) (lf 4630683653)) (node (lf 130304812884133) (lf 864790095440904244) (lf 7674737355146901635140) (lf 130304812884133)) (node (lf 48933166964805) (lf 116558836432926) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892455) (lf 139652204838996) (lf 1892455) (lf 1892455))) (node (node (lf 11745353871) (lf 3522871) (lf 1071986464089030764) (lf 11745353871)) (node (lf 3691421747) (lf 1008916278633300040) (lf 3691421747) (lf 3691421747)) (node (lf 1513271052884082760) (lf 131952938975276) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 139104396091565) (lf 138005084798984) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 466965) (lf 3162479) (lf 108857557303304) (lf 466965)) (node (lf 1515703) (lf 1135039055815114819) (lf 1515703) (lf 1515703)) (node (lf 53332287348821) (lf 7527136372163099492404) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303419347121) (lf 1130504671472320532) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 15369281669) (lf 819744752982736926) (lf 891795195497594902) (lf 15369281669)) (node (lf 17114325175) (lf 116558702215196) (lf 17114325175) (lf 17114325175)) (node (lf 15101321431) (lf 9371864829330008408128) (lf 15101321431) (lf 15101321431)) (node (lf 17248886969) (lf 792724797103849499) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 2617434119) (lf 3178761) (lf 1153059506470518852) (lf 2617434119)) (node (lf 34637770711055) (lf 1144013269854871604) (lf 8707908145663846449220) (lf 34637770711055)) (node (lf 48933703852041) (lf 9371954882630858309662) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911015) (lf 9298239993616737894484) (lf 16040911015) (lf 16040911015))) (node (node (lf 14161191059) (lf 3293509) (lf 891794094777597960) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 1080976071694614604) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8929188018558074372242) (lf 7822230230848925761582) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 110621361578709332567834670) (lf 1130504670935449612) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1269907) (lf 3416479) (lf 1071984262045827080) (lf 1269907)) (node (lf 1564851) (lf 7895918118056491204636) (lf 1564851) (lf 1564851)) (node (lf 778267) (lf 9298077846437966217268) (lf 778267) (lf 778267)) (node (lf 9224480056519836713138) (lf 1153006726691160084) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 100617059360903) (lf 1080953531370700830) (lf 7231952435987167510576) (lf 100617059360903)) (node (lf 1153027620231151800) (lf 7527046288075924013086) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 123709958095056) (lf 9298167925027583557696) (lf 123709958095056) (lf 123709958095056)) (node (lf 70926889558125) (lf 1071947981182058534) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 13624254603) (lf 3178789) (lf 1153030366660919366) (lf 13624254603)) (node (lf 8781505959783715651726) (lf 900825489529700416) (lf 9445795924111591833670) (lf 8781505959783715651726)) (node (lf 1053954476615417994) (lf 8264952087519248678956) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1908965) (lf 137998104625160) (lf 1908965) (lf 1908965))) (node (node (lf 117110136283269) (lf 3473749) (lf 90165859352584) (lf 117110136283269)) (node (lf 31339772698647) (lf 16107724912) (lf 31339772698647) (lf 31339772698647)) (node (lf 134705007206597) (lf 8265006131814288850990) (lf 134705007206597) (lf 134705007206597)) (node (lf 62129856946281) (lf 1107970729880502284) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 999886538786652302) (lf 774708756574732316) (lf 9445777878926756741134) (lf 999886538786652302)) (node (lf 4094074925) (lf 8264925057125391384604) (lf 4094074925) (lf 4094074925)) (node (lf 2056395) (lf 8855301946572114755638) (lf 2056395) (lf 2056395)) (node (lf 16443547829) (lf 137998776336406) (lf 16443547829) (lf 16443547829))) (node (node (lf 127555698213028) (lf 918841537910636588) (lf 8781541988576371720240) (lf 127555698213028)) (node (lf 97926681115943860034904130) (lf 9371729702649489375262) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925351) (lf 9371900862525073948744) (lf 1925351) (lf 1925351)) (node (lf 115457138711704186097745982) (lf 1130517867491098672) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))))) (node (node (node (node (node (lf 90117) (lf 9445881521099733975230) (lf 1130531061630828592) (lf 90117)) (node (lf 7181017131) (lf 1008913530458210348) (lf 8781587024572645507120) (lf 7181017131)) (node (lf 117111747322053) (lf 7896017198347805163550) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925315) (lf 9298167929425630068808) (lf 1925315) (lf 1925315))) (node (node (lf 42333143932939) (lf 3326245) (lf 1062963871671484496) (lf 42333143932939)) (node (lf 62125695688749) (lf 918841539252813888) (lf 8781695128555888640080) (lf 62125695688749)) (node (lf 59928551661581) (lf 100067101294636) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925227) (lf 85222217662472) (lf 1925227) (lf 1925227))) (node (node (lf 7822230220957683957892) (lf 3424599) (lf 828759092217905160) (lf 7822230220957683957892)) (node (lf 93694038668630720082395158) (lf 17046683715) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269653364884) (lf 9371846805035894243374) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 62129856913489) (lf 1130493675953225742) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 4362330141) (lf 810737553593761820) (lf 792714904183635988) (lf 4362330141)) (node (lf 12953559221) (lf 7527082315773431414812) (lf 12953559221) (lf 12953559221)) (node (lf 6510321741) (lf 8855337975369133785142) (lf 6510321741) (lf 6510321741)) (node (lf 69826975162423) (lf 1130537656955863062) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 1335443) (lf 141304359002337) (lf 101165472350264) (lf 1335443)) (node (lf 90673421238059478307651620) (lf 11678277678) (lf 8707746009480191049784) (lf 90673421238059478307651620)) (node (lf 12027736542807803314182) (lf 8855301933377975222302) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906709733) (lf 8265105227498765598796) (lf 15906709733) (lf 15906709733))) (node (node (lf 112710479093893) (lf 3375413) (lf 138005219033176) (lf 112710479093893)) (node (lf 12953460909) (lf 1135014321366990912) (lf 12953460909) (lf 12953460909)) (node (lf 8117504253868195217548) (lf 9298059827641410191404) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792233005) (lf 5905801224) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 963870386419851398) (lf 3309923) (lf 1153022668266995720) (lf 963870386419851398)) (node (lf 1515577) (lf 1080981571400237142) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 8855392014166615818286) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303419363565) (lf 1071941932995690510) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1351717) (lf 1008892084880957468) (lf 8781442895090918227990) (lf 1351717)) (node (lf 4228309039) (lf 7527172387765978988572) (lf 4228309039) (lf 4228309039)) (node (lf 16980353229) (lf 9371954895824997842998) (lf 16980353229) (lf 16980353229)) (node (lf 140204310192311) (lf 137999715860516) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 11074183301) (lf 17248821441) (lf 1044942876092203076) (lf 11074183301)) (node (lf 8707655931444491223180) (lf 12080930868) (lf 9002902928456405270596) (lf 8707655931444491223180)) (node (lf 44535120453641) (lf 139648580960286) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927751) (lf 131956428636256) (lf 7449927751) (lf 7449927751))) (node (node (lf 14026924173) (lf 3473723) (lf 1108016360619688046) (lf 14026924173)) (node (lf 12282388627) (lf 1144024264971190339) (lf 12282388627) (lf 12282388627)) (node (lf 132506252353737) (lf 8265105209906579554348) (lf 132506252353737) (lf 132506252353737)) (node (lf 9298240007368016167116) (lf 639588114712608780) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 466953) (lf 3482023) (lf 1153030364848504840) (lf 466953)) (node (lf 499763) (lf 1144052854756982908) (lf 499763) (lf 499763)) (node (lf 5973401673) (lf 9371810779537410097204) (lf 5973401673) (lf 5973401673)) (node (lf 8892402629997261095088) (lf 936833944576983060) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 56628540203047) (lf 900806791725080606) (lf 9445795897723312766998) (lf 56628540203047)) (node (lf 1581121) (lf 139648446742556) (lf 1581121) (lf 1581121)) (node (lf 17114587295) (lf 138551351017536) (lf 17114587295) (lf 17114587295)) (node (lf 140753999036600) (lf 891803996086911014) (lf 140753999036600) (lf 140753999036600)))) (node (node (node (lf 13355835527) (lf 3178765) (lf 138001997561926) (lf 13355835527)) (node (lf 97318524510375) (lf 918834384642531382) (lf 8560226107782356140102) (lf 97318524510375)) (node (lf 128107132035271) (lf 6715398563727063498796) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 9372026976508780085344) (lf 1908841) (lf 1908841))) (node (node (lf 1946329107) (lf 3342663) (lf 792716001010696200) (lf 1946329107)) (node (lf 134702591025301) (lf 1144026466477916236) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327403610133) (lf 7379517380278345973806) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192058031) (lf 1130517865075179532) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 121506572181645) (lf 3359103) (lf 1153052355081388040) (lf 121506572181645)) (node (lf 1466523) (lf 6420241642551826022428) (lf 1466523) (lf 1466523)) (node (lf 1810643) (lf 139650057355316) (lf 1810643) (lf 1810643)) (node (lf 68727329169461) (lf 1130494776001740822) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 15637733541) (lf 1144001175226966046) (lf 9445561724836340236336) (lf 15637733541)) (node (lf 565315) (lf 8855211861385427648542) (lf 565315) (lf 565315)) (node (lf 843877) (lf 112163608428616) (lf 843877) (lf 843877)) (node (lf 114852565098911132447113276) (lf 1130538757541249062) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70927023841393) (lf 1071953478740197424) (lf 77978150488493595035746308)) (node (lf 15772000427) (lf 1135001675037114412) (lf 1071953475720118320) (lf 15772000427)) (node (lf 125907571875973) (lf 7527091324072197799966) (lf 125907571875973) (lf 125907571875973)) (node (lf 8929278100447367282850) (lf 9372081006510169096264) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10537246859) (lf 3260711) (lf 1098992668690514000) (lf 10537246859)) (node (lf 1369155862660497452) (lf 954868679756505152) (lf 9445804936808404729936) (lf 1369155862660497452)) (node (lf 100344827939109294114947084) (lf 7527136367765052981292) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 109412288176133265261412394) (lf 91269867290632) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 5838725143) (lf 3391835) (lf 96762929217544) (lf 5838725143)) (node (lf 101717107957911) (lf 1008922875703066708) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 8265060175009817395246) (lf 1761367) (lf 1761367)) (node (lf 62129722695761) (lf 828747553117241358) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 6510092319) (lf 864776894858919964) (lf 891794095985967124) (lf 6510092319)) (node (lf 12685058221) (lf 7527091322972686172188) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 8265060179407863906358) (lf 8389369941) (lf 8389369941)) (node (lf 17114783987) (lf 1130494776941264932) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 872488965) (lf 17249067201) (lf 1130533261190987832) (lf 872488965)) (node (lf 130304007577771) (lf 1080959579020197934) (lf 8560181064089500958776) (lf 130304007577771)) (node (lf 1035945575462789314) (lf 112160789856286) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443613413) (lf 9371954907919625748556) (lf 16443613413) (lf 16443613413))) (node (node (lf 1171471) (lf 3506485) (lf 1062977065811017832) (lf 1171471)) (node (lf 132504104607917) (lf 918844286085726280) (lf 132504104607917) (lf 132504104607917)) (node (lf 8707854109071898083468) (lf 7896125292435443646508) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057873069) (lf 127553751547912) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 188425) (lf 3228009) (lf 1044942872669356040) (lf 188425)) (node (lf 4362543157) (lf 1135030262339436640) (lf 4362543157) (lf 4362543157)) (node (lf 135804116066455) (lf 9298167915131978907694) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507192074449) (lf 698140415546802196) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10773348927598900822020) (lf 1144000075715338268) (lf 7305739397988488773654) (lf 10773348927598900822020)) (node (lf 8523341855) (lf 9298059818845317169180) (lf 8523341855) (lf 8523341855)) (node (lf 1826911) (lf 9371846814931498893376) (lf 1826911) (lf 1826911)) (node (lf 16577896633) (lf 1130533259848810532) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 1105927) (lf 3187075) (lf 1071964473856475204) (lf 1105927)) (node (lf 1433647) (lf 1008905283517022260) (lf 8707800059272789360708) (lf 1433647)) (node (lf 48933703852101) (lf 9298113863140357341214) (lf 48933703852101) (lf 48933703852101)) (node (lf 6912794663) (lf 139654083887216) (lf 6912794663) (lf 6912794663))) (node (node (lf 13959807116) (lf 3375425) (lf 1108019659154571380) (lf 13959807116)) (node (lf 31339638579237) (lf 13691805772) (lf 31339638579237) (lf 31339638579237)) (node (lf 1080987069898653896) (lf 9298167914032467279916) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9298226494919463764140) (lf 698140415009931276) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1269787) (lf 3252619) (lf 127550328864776) (lf 1269787)) (node (lf 417835) (lf 6420178592157042720796) (lf 417835) (lf 417835)) (node (lf 6510288969) (lf 7896107282434980642868) (lf 6510288969) (lf 6510288969)) (node (lf 7986913395) (lf 1062934734143586324) (lf 7986913395) (lf 7986913395))) (node (node (lf 10847144912192639614982) (lf 10603749406) (lf 1044925280483475492) (lf 10847144912192639614982)) (node (lf 8657575993) (lf 9298167905236374257692) (lf 8657575993) (lf 8657575993)) (node (lf 6510288977) (lf 8855392024062220468288) (lf 6510288977) (lf 6510288977)) (node (lf 1040507) (lf 91265370996763) (lf 1040507) (lf 1040507)))) (node (node (node (lf 891803995751956615) (lf 3244303) (lf 1130533262130511942) (lf 891803995751956615)) (node (lf 96218744414351) (lf 1008906383028650038) (lf 1071965570348023878) (lf 96218744414351)) (node (lf 1044949476249747652) (lf 8264925065921484406828) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1621353597059760200) (lf 16845045787) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 46732801187861) (lf 3440973) (lf 82469277843464) (lf 46732801187861)) (node (lf 9002857885867424759972) (lf 14362001475) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762089264516544363790356) (lf 8264961095818015064110) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1144046262788374758) (lf 1130531059214909452) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 990895282651873428) (lf 3473791) (lf 882782498684698636) (lf 990895282651873428)) (node (lf 2056347) (lf 94568469331996) (lf 2056347) (lf 2056347)) (node (lf 1827027) (lf 9371954894725486215220) (lf 1827027) (lf 1827027)) (node (lf 16980549875) (lf 1130504671606538262) (lf 16980549875) (lf 16980549875))) (node (node (lf 12416589989) (lf 819749701120606252) (lf 8560172052492199690288) (lf 12416589989)) (node (lf 1614019) (lf 6715398556030482104350) (lf 1614019) (lf 1614019)) (node (lf 843843) (lf 123158724870216) (lf 843843) (lf 843843)) (node (lf 9445872513900345000124) (lf 828759096714264624) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1335429) (lf 70927023743041) (lf 1130537658700693552) (lf 1335429)) (node (lf 1417261) (lf 1144021519279570988) (lf 9445777897618454413360) (lf 1417261)) (node (lf 7822338331541218279556) (lf 9297978755151535980574) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258181) (lf 131955086458956) (lf 7047258181) (lf 7047258181))) (node (node (lf 112710479093899) (lf 3391789) (lf 127553751547992) (lf 112710479093899)) (node (lf 11879702701) (lf 1008911880586788928) (lf 1071986461069115480) (lf 11879702701)) (node (lf 112713566560397) (lf 8265006130714777223212) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 101165472088072) (lf 16040943819) (lf 16040943819))) (node (node (lf 118208171532435) (lf 3375457) (lf 1153018270220419080) (lf 118208171532435)) (node (lf 135802102669479) (lf 1135023662652096579) (lf 135802102669479) (lf 135802102669479)) (node (lf 65427317907527) (lf 116559910174766) (lf 65427317907527) (lf 65427317907527)) (node (lf 70926084153393) (lf 1130512367651176462) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 794689) (lf 918820090991370268) (lf 8781695095570539806740) (lf 794689)) (node (lf 16980091053) (lf 7527136358968959959068) (lf 16980091053) (lf 16980091053)) (node (lf 8389369885) (lf 131953610063926) (lf 8389369885) (lf 8389369885)) (node (lf 17114783959) (lf 828752501791981604) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 2483134469) (lf 17249050865) (lf 1153022670079524920) (lf 2483134469)) (node (lf 130304007577765) (lf 1144009973803499566) (lf 1107986671322464312) (lf 130304007577765)) (node (lf 1035945575395639430) (lf 8855355976573503766558) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547813) (lf 117661971955796) (lf 16443547813) (lf 16443547813))) (node (node (lf 11745222795) (lf 3424567) (lf 1099005862830047336) (lf 11745222795)) (node (lf 1974449) (lf 954873077803057219) (lf 1974449) (lf 1974449)) (node (lf 62128917192781) (lf 9371864818334892130348) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057823949) (lf 130852286480392) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5972877321) (lf 3195245) (lf 1107993268392067080) (lf 5972877321)) (node (lf 12416639157) (lf 1144037459110920259) (lf 12416639157) (lf 12416639157)) (node (lf 1108003719927611542) (lf 9372080992216517935150) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141303419347177) (lf 792718756500865044) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 15369347237) (lf 783715955963707422) (lf 8781478923887937257494) (lf 15369347237)) (node (lf 17114341567) (lf 8855355975473992138780) (lf 17114341567) (lf 17114341567)) (node (lf 8523604055) (lf 8265060184905422045248) (lf 8523604055) (lf 8523604055)) (node (lf 17248985321) (lf 1130537657895387172) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 4764803079) (lf 3482023) (lf 1130538759554515012) (lf 4764803079)) (node (lf 61026184060943) (lf 1135006073083625524) (lf 1098986069003272260) (lf 61026184060943)) (node (lf 48933166948361) (lf 9298122870339612098590) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257831) (lf 9371909876321398472788) (lf 15638257831) (lf 15638257831))) (node (node (lf 13960085644) (lf 3547567) (lf 675621309442588680) (lf 13960085644)) (node (lf 64325255864357) (lf 1008918477656555596) (lf 64325255864357) (lf 64325255864357)) (node (lf 14295916691) (lf 9372080991117006307372) (lf 14295916691) (lf 14295916691)) (node (lf 62129856929839) (lf 1130494775330652172) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 221195) (lf 3219847) (lf 135247849783304) (lf 221195)) (node (lf 1548459) (lf 7379409283991684235292) (lf 1548459) (lf 1548459)) (node (lf 761883) (lf 9371846808334429126708) (lf 761883) (lf 761883)) (node (lf 16443662515) (lf 1130537656821645332) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282290311) (lf 963857187447791646) (lf 828753596807315494) (lf 12282290311)) (node (lf 141300197695665) (lf 6420241643651337650206) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345490641) (lf 9298122889031309770816) (lf 141302345490641) (lf 141302345490641)) (node (lf 2056435) (lf 1130531060959739942) (lf 2056435) (lf 2056435)))) (node (node (node (lf 5033287691) (lf 3522845) (lf 1130537660177088582) (lf 5033287691)) (node (lf 7010555477762724118670) (lf 1135007169977540662) (lf 8781695123058330501190) (lf 7010555477762724118670)) (node (lf 12175328511995280900106) (lf 7379508371979579588652) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 132506789404873) (lf 138005084799003) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 99516339626117) (lf 3375445) (lf 882795691481792520) (lf 99516339626117)) (node (lf 9002857885867424645268) (lf 15033983072) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470319301) (lf 105564793733166) (lf 134704470319301) (lf 134704470319301)) (node (lf 1144046262788341934) (lf 1130534357749841932) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 2080563215) (lf 123156241842243) (lf 8781713105571002810380) (lf 2080563215)) (node (lf 4362575917) (lf 7527055294175667142684) (lf 4362575917) (lf 4362575917)) (node (lf 1728715) (lf 105565330604086) (lf 1728715) (lf 1728715)) (node (lf 16980549845) (lf 1130512368188047382) (lf 16980549845) (lf 16980549845))) (node (node (lf 101166882275492) (lf 900814494413422636) (lf 891809489148756016) (lf 101166882275492)) (node (lf 1613893) (lf 7895990176750040891422) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 8265096218100487585864) (lf 1990885) (lf 1990885)) (node (lf 70927023792239) (lf 891809493645049904) (lf 70927023792239) (lf 70927023792239))))) (node (node (node (node (lf 1335431) (lf 70926889394241) (lf 1130511270958104632) (lf 1335431)) (node (lf 26941055082509) (lf 878307492130979886) (lf 9445804919216218685488) (lf 26941055082509)) (node (lf 1630279) (lf 105563719991326) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 8265096220299510841420) (lf 7315693605) (lf 7315693605))) (node (node (lf 11611119757) (lf 3457327) (lf 130852286480472) (lf 11611119757)) (node (lf 16174686383) (lf 1080969471201927232) (lf 8781713156148537688168) (lf 16174686383)) (node (lf 130306155323533) (lf 109962706092076) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792478765) (lf 108862053597192) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 819742003734659206) (lf 3490145) (lf 101160975794184) (lf 819742003734659206)) (node (lf 7010591510958326464662) (lf 1008923975214694486) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151126) (lf 138550143057966) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 111225898279995991999184944) (lf 1044920335231418382) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1351843) (lf 954848888547205148) (lf 6789194535126662774806) (lf 1351843)) (node (lf 4362592311) (lf 8265006121918684200988) (lf 4362592311) (lf 4362592311)) (node (lf 15101304989) (lf 8265105215404137693238) (lf 15101304989) (lf 15101304989)) (node (lf 16577650871) (lf 891802896575283236) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4630814725) (lf 141304224686273) (lf 1130517868833275972) (lf 4630814725)) (node (lf 130303739076749) (lf 864790088998453300) (lf 891820484265033796) (lf 130303739076749)) (node (lf 57729259987013) (lf 117658348077086) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 123159664394326) (lf 7449944167) (lf 7449944167))) (node (node (lf 96217938911371) (lf 3277113) (lf 1130534364192292972) (lf 96217938911371)) (node (lf 7717969971) (lf 1080973869248479267) (lf 7717969971) (lf 7717969971)) (node (lf 12396716473473078755400) (lf 138550008840236) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507057627309) (lf 135250333057032) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 729109) (lf 3285391) (lf 1044943972181000200) (lf 729109)) (node (lf 12953526453) (lf 1135039060579942512) (lf 12953526453) (lf 12953526453)) (node (lf 48934106603593) (lf 105565196386356) (lf 48934106603593) (lf 48934106603593)) (node (lf 132507057660081) (lf 882790749048438804) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 125906229502117) (lf 819741998096760862) (lf 936831191771381782) (lf 125906229502117)) (node (lf 12819226783) (lf 117658213859356) (lf 12819226783) (lf 12819226783)) (node (lf 17114603743) (lf 116561118134336) (lf 17114603743) (lf 17114603743)) (node (lf 140753999134952) (lf 792724804284579878) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 4764917767) (lf 3211529) (lf 936857584546742342) (lf 4764917767)) (node (lf 61026049777679) (lf 1144021519816441908) (lf 8781695121958818873412) (lf 61026049777679)) (node (lf 57729796874249) (lf 9298239963929923944478) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781959) (lf 9371954913417183887446) (lf 16577781959) (lf 16577781959))) (node (node (lf 12013723795) (lf 3342661) (lf 81369766199304) (lf 12013723795)) (node (lf 99517816152213) (lf 1080976073842098252) (lf 99517816152213) (lf 99517816152213)) (node (lf 1744981) (lf 7896017207143898185774) (lf 1744981) (lf 1744981)) (node (lf 13503521126143666995246) (lf 882790748511567884) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1269899) (lf 3441021) (lf 1153049056546455560) (lf 1269899)) (node (lf 1564843) (lf 8264852999531353325596) (lf 1564843) (lf 1564843)) (node (lf 679963) (lf 9371864822732938641460) (lf 679963) (lf 679963)) (node (lf 2007157) (lf 1153059503249293332) (lf 2007157) (lf 2007157))) (node (node (lf 127005875364007) (lf 1080950779504255006) (lf 828759094365454384) (lf 127005875364007)) (node (lf 1153027620231151792) (lf 94568603549726) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 140752589668572) (lf 9371954901322555981888) (lf 140752589668572) (lf 140752589668572)) (node (lf 114852675792889672658419804) (lf 1130534359494672422) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 11476787339) (lf 3195173) (lf 1153059506604736582) (lf 11476787339)) (node (lf 8781505959783715618958) (lf 900825483422752832) (lf 9445804931310846591046) (lf 8781505959783715618958)) (node (lf 1679437) (lf 8855247897879028072492) (lf 1679437) (lf 1679437)) (node (lf 16175145161) (lf 85221680726024) (lf 16175145161) (lf 16175145161))) (node (node (lf 810733704834072708) (lf 3490133) (lf 1071946878649925640) (lf 810733704834072708)) (node (lf 65424767508519) (lf 16912769148) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510330671253) (lf 8855301942174068244526) (lf 121510330671253) (lf 121510330671253)) (node (lf 70926084202605) (lf 1130538755796418572) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 999903581552459926) (lf 774704902311346204) (lf 6493929535256949604372) (lf 999903581552459926)) (node (lf 8389107765) (lf 8855220867485170778140) (lf 8389107765) (lf 8389107765)) (node (lf 1663131) (lf 109963377180726) (lf 1663131) (lf 1663131)) (node (lf 16443416757) (lf 1044920335768289302) (lf 16443416757) (lf 16443416757))) (node (node (lf 127555698294950) (lf 11544059948) (lf 9445624775231123537968) (lf 127555698294950)) (node (lf 97926090784102505085681668) (lf 6715425577628246376478) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990887) (lf 8265105225299742343240) (lf 1990887) (lf 1990887)) (node (lf 115457101795695841518534718) (lf 96762929217563) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))))) (node (node (node (node (node (lf 286725) (lf 9445881521099197104318) (lf 1062946276330831899) (lf 286725)) (node (lf 7181033515) (lf 1080958479508570156) (lf 9445669811227397324848) (lf 7181033515)) (node (lf 125907840344261) (lf 8264952079822667284510) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925283) (lf 9371954905720602493000) (lf 1925283) (lf 1925283))) (node (node (lf 42334217805837) (lf 3162407) (lf 1130533262801600592) (lf 42334217805837)) (node (lf 62126769446959) (lf 12886237248) (lf 9445777915210640457808) (lf 62126769446959)) (node (lf 100344827939109294114947140) (lf 8264961094718503436332) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976939) (lf 137998775795720) (lf 7449976939) (lf 7449976939))) (node (node (lf 954862087519248516) (lf 3490135) (lf 882802288551657480) (lf 954862087519248516)) (node (lf 93696104730989123407855638) (lf 17047249022) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098995421161226388) (lf 112161863598126) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 62129856913457) (lf 747682759824424974) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 6509813789) (lf 810733699330375708) (lf 8707655917696434176020) (lf 6509813789)) (node (lf 12953559213) (lf 98966515908636) (lf 12953559213) (lf 12953559213)) (node (lf 8389402717) (lf 9298059833138968330294) (lf 8389402717) (lf 8389402717)) (node (lf 69826975031351) (lf 1130538756467507222) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1597587) (lf 141304359002305) (lf 138001058037816) (lf 1597587)) (node (lf 90673421238059478307651596) (lf 11677491246) (lf 9002893914660080746552) (lf 90673421238059478307651596)) (node (lf 98531217821732469624815622) (lf 9298023791147809767454) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443580645) (lf 8855401037858544992332) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552835717) (lf 3391797) (lf 140746079010843) (lf 112711552835717)) (node (lf 1450157) (lf 1144019869408149568) (lf 1450157) (lf 1450157)) (node (lf 8707800064226900869260) (lf 9371846803936382615596) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 110016382146554406048989228) (lf 10402594824) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 188437) (lf 3342691) (lf 891820483057057800) (lf 188437)) (node (lf 35737953558581) (lf 1135024766928781398) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116164759) (lf 9371900848231422787630) (lf 135804116164759) (lf 135804116164759)) (node (lf 132507192107217) (lf 1130534357884059662) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 29140078338053) (lf 1080949679992627228) (lf 9002803823975835500566) (lf 29140078338053)) (node (lf 4228309023) (lf 109961632350236) (lf 4228309023) (lf 4228309023)) (node (lf 14832738461) (lf 109964048269376) (lf 14832738461) (lf 14832738461)) (node (lf 9372058511608756486326) (lf 1044925283906158628) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 13221666949) (lf 141303419248833) (lf 1130531062973005892) (lf 13221666949)) (node (lf 8707709976289488486540) (lf 12080144436) (lf 9445624786226239815748) (lf 8707709976289488486540)) (node (lf 57730333745223) (lf 7896161313535881281566) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449927719) (lf 138553498501216) (lf 7449927719) (lf 7449927719))) (node (node (lf 14027202703) (lf 3506491) (lf 1130538762373087342) (lf 14027202703)) (node (lf 16308953267) (lf 1144024269602144328) (lf 16308953267) (lf 16308953267)) (node (lf 15101206729) (lf 8855401020266358947884) (lf 15101206729) (lf 15101206729)) (node (lf 9298240007368016167084) (lf 698136016963354636) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 729097) (lf 3277173) (lf 114355115524104) (lf 729097)) (node (lf 499755) (lf 1144052852273938499) (lf 499755) (lf 499755)) (node (lf 53332287332425) (lf 7527172400960118521908) (lf 53332287332425) (lf 53332287332425)) (node (lf 9445818464107209818288) (lf 85222083985428) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10846928735012479320070) (lf 918823944785068062) (lf 6789194542823244169252) (lf 10846928735012479320070)) (node (lf 8657575999) (lf 8265096193911231774748) (lf 8657575999) (lf 8657575999)) (node (lf 1144037465621446814) (lf 139650862661696) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 140753864818872) (lf 1130512369261789222) (lf 140753864818872) (lf 140753864818872)))) (node (node (node (lf 11208417415) (lf 3195149) (lf 1044943975603830854) (lf 11208417415)) (node (lf 97318524510351) (lf 12214362166) (lf 8707800060372300988486) (lf 97318524510351)) (node (lf 128107132035269) (lf 7527055302971760164908) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282160193960349040712) (lf 9372081019704308629600) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 3557007381) (lf 3293515) (lf 828744798566531080) (lf 3557007381)) (node (lf 103915996881045) (lf 1144026463994478659) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327672045637) (lf 7527091332868290822190) (lf 64327672045637) (lf 64327672045637)) (node (lf 140203907735727) (lf 85221547114508) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 121508719730829) (lf 3383707) (lf 6493929530858903093260) (lf 121508719730829)) (node (lf 2056371) (lf 6641602571436743295004) (lf 2056371) (lf 2056371)) (node (lf 1810635) (lf 8265096207105371308084) (lf 1810635) (lf 1810635)) (node (lf 13724936101522781798452) (lf 792718756635082774) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12416589991) (lf 783720904101576748) (lf 7305793455477668479024) (lf 12416589991)) (node (lf 581699) (lf 9297933719155262193694) (lf 581699) (lf 581699)) (node (lf 876645) (lf 7822338331533634011208) (lf 876645) (lf 876645)) (node (lf 141304224719085) (lf 1153012774474874918) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1106053) (lf 70927023841377) (lf 1130534360165761072) (lf 1106053)) (node (lf 11745452171) (lf 1135014320024813612) (lf 1153018270220746800) (lf 11745452171)) (node (lf 125908377247941) (lf 100066161770526) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 116561923440716) (lf 1876069) (lf 1876069))) (node (node (lf 11610988683) (lf 3309863) (lf 1130537660848177232) (lf 11610988683)) (node (lf 1369155863667154990) (lf 954870336271843392) (lf 1062977062656868440) (lf 1369155863667154990)) (node (lf 100344827939107644646129676) (lf 105564659515436) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040960235) (lf 137999849668616) (lf 16040960235) (lf 16040960235))) (node (node (lf 5838921751) (lf 3473755) (lf 1044931877552914440) (lf 5838921751)) (node (lf 135802102669491) (lf 1008922871206674499) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426915254343) (lf 8855355985369596788782) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129722695729) (lf 882790748645785614) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 532509) (lf 900809546141335580) (lf 936830092259754004) (lf 532509)) (node (lf 12685058205) (lf 100066027552796) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 8855355989767643299894) (lf 6241820701) (lf 6241820701)) (node (lf 16577880279) (lf 792723697592205339) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1409359877) (lf 141304358904033) (lf 1071957876786708536) (lf 1409359877)) (node (lf 130303739125925) (lf 1080971124630487086) (lf 8781541992974418231352) (lf 130303739125925)) (node (lf 963880284776317062) (lf 7822338308443889827870) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906676933) (lf 9298239989218691383372) (lf 15906676933) (lf 15906676933))) (node (node (lf 9961448981879698046982) (lf 3522869) (lf 1130533264412213352) (lf 9961448981879698046982)) (node (lf 16174686381) (lf 918844288233209928) (lf 16174686381) (lf 16174686381)) (node (lf 1712209) (lf 8265060173910305767468) (lf 1712209) (lf 1712209)) (node (lf 139104127639757) (lf 138004279394312) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 466967) (lf 3309929) (lf 1062957271447273480) (lf 466967)) (node (lf 1405158271937331252) (lf 1135030259721961539) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1108007568553951430) (lf 9371954891426951331886) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303419363537) (lf 738675560972320788) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 88255274414894044026257412) (lf 774708756708950046) (lf 7674674279463350894614) (lf 88255274414894044026257412)) (node (lf 12953575607) (lf 9371846795140289593372) (lf 12953575607) (lf 12953575607)) (node (lf 6510338135) (lf 112163071557696) (lf 6510338135) (lf 6510338135)) (node (lf 17249001705) (lf 1071946881670430756) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 1006706695) (lf 3293443) (lf 1130534361507938372) (lf 1006706695)) (node (lf 26941189349415) (lf 1008913530995081268) (lf 1044942872669519940) (lf 26941189349415)) (node (lf 57729796874309) (lf 9371900839435329765406) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 139654889193596) (lf 16040927463) (lf 16040927463))) (node (node (lf 114361021612172) (lf 3408193) (lf 1153055655428358260) (lf 114361021612172)) (node (lf 29140480991253) (lf 954875276826345539) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839167571) (lf 9371954890327439704108) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007367613317292) (lf 738675560435449868) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 237595) (lf 3277175) (lf 129749620555784) (lf 237595)) (node (lf 94905178124558540946620442) (lf 6641539521041959993372) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778333) (lf 8265042163909842763828) (lf 778333) (lf 778333)) (node (lf 7852679219) (lf 1071941933398343700) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282355879) (lf 13087522846) (lf 1062939679261392932) (lf 12282355879)) (node (lf 8657575985) (lf 9371954881531346681884) (lf 8657575985) (lf 8657575985)) (node (lf 8657838169) (lf 9371900858127027437632) (lf 8657838169) (lf 8657838169)) (node (lf 1007723) (lf 91269867700262) (lf 1007723) (lf 1007723)))) (node (node (node (lf 4899020805) (lf 3375389) (lf 1071965573368102982) (lf 4899020805)) (node (lf 131403384971407) (lf 1080963977066709046) (lf 1098987168514900038) (lf 131403384971407)) (node (lf 127556839325892) (lf 8855220876281263800364) (lf 127556839325892) (lf 127556839325892)) (node (lf 1621357445551800392) (lf 138004279394331) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 99516339626131) (lf 3457357) (lf 1044917583901540360) (lf 99516339626131)) (node (lf 9002857885867424759956) (lf 14362894422) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632852) (lf 8855256906177794457646) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9372026984762366017710) (lf 1062934733606715404) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 990895282651873420) (lf 3506559) (lf 936825694213242892) (lf 990895282651873420)) (node (lf 9224227824150015983770) (lf 7822194192156302082076) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827019) (lf 9298239976024551850036) (lf 1827019) (lf 1827019)) (node (lf 16443662549) (lf 882790749182656534) (lf 16443662549) (lf 16443662549))) (node (node (lf 15637815461) (lf 864785697394393132) (lf 8707746005082144538672) (lf 15637815461)) (node (lf 1630403) (lf 7084333437505344225310) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 131954818023496) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445872513899808129212) (lf 1130504673351368752) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1597573) (lf 70927023611969) (lf 1107982275759226928) (lf 1597573)) (node (lf 26941055131685) (lf 819750800632234030) (lf 8781713125362212110384) (lf 26941055131685)) (node (lf 8412634141899923931268) (lf 9371765731446508404766) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258149) (lf 138552156323916) (lf 7047258149) (lf 7047258149))) (node (node (lf 10537246853) (lf 3457325) (lf 138004279394392) (lf 10537246853)) (node (lf 132503030849709) (lf 1008911876090257472) (lf 1108015258624950360) (lf 132503030849709)) (node (lf 130305886871693) (lf 8855301941074556616748) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943787) (lf 138001057775624) (lf 16040943787) (lf 16040943787))) (node (node (lf 100615985488007) (lf 3408225) (lf 882806686598234120) (lf 100615985488007)) (node (lf 135802102669463) (lf 1144030864524427348) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426780905495) (lf 117659421818926) (lf 65426780905495) (lf 65426780905495)) (node (lf 62129454063665) (lf 936833944174329870) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1335331) (lf 10940022812) (lf 9445795896623801139220) (lf 1335331)) (node (lf 16980091037) (lf 105563585773596) (lf 16980091037) (lf 16980091037)) (node (lf 15101305045) (lf 138550679928886) (lf 15101305045) (lf 15101305045)) (node (lf 17114783927) (lf 1130504672546062372) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 4630618117) (lf 17249050849) (lf 891820488761327684) (lf 4630618117)) (node (lf 103915728511117) (lf 1144009971319988270) (lf 1153022668267257912) (lf 103915728511117)) (node (lf 1646665) (lf 9298077834343338311710) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 123159530176596) (lf 15369543845) (lf 15369543845))) (node (node (lf 10671480967) (lf 3473719) (lf 1130537662458789992) (lf 10671480967)) (node (lf 16174817457) (lf 954873085252239432) (lf 16174817457) (lf 16174817457)) (node (lf 62128917192777) (lf 117659287601196) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057823917) (lf 138004682096648) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5973155863) (lf 3244397) (lf 1153029265336860680) (lf 5973155863)) (node (lf 12953526455) (lf 1144037463741677664) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568553853078) (lf 7379517383576880857140) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 132507057856721) (lf 1130500273425743892) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12148056197) (lf 810737553727979550) (lf 9445561710542689075222) (lf 12148056197)) (node (lf 12819292335) (lf 9298077833243826683932) (lf 12819292335) (lf 12819292335)) (node (lf 6376054815) (lf 8855355995265201438784) (lf 6376054815) (lf 6376054815)) (node (lf 17248985273) (lf 1130538757407031332) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 2617368583) (lf 3514795) (lf 1153029265336860699) (lf 2617368583)) (node (lf 25841409253391) (lf 1135006070465912884) (lf 1107993268392230980) (lf 25841409253391)) (node (lf 57729259970569) (lf 9371909846634584522782) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 8855446078252865290324) (lf 16577847527) (lf 16577847527))) (node (node (lf 10134659219) (lf 3195205) (lf 792714901499052040) (lf 10134659219)) (node (lf 64325255864341) (lf 1008918473160097859) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309215443) (lf 7527082325669036064814) (lf 16309215443) (lf 16309215443)) (node (lf 69826572574767) (lf 792718755963994124) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1286299) (lf 3375485) (lf 140746079010824) (lf 1286299)) (node (lf 1548443) (lf 7526983236581629083676) (lf 1548443) (lf 1548443)) (node (lf 778323) (lf 8265060178308352278580) (lf 778323) (lf 778323)) (node (lf 16577880275) (lf 1107970730417373204) (lf 16577880275) (lf 16577880275))) (node (node (lf 15503646887) (lf 963877533244899358) (lf 882796792335859750) (lf 15503646887)) (node (lf 869299194305118384) (lf 6641602572536254922782) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 141302345474257) (lf 9371909865326282195008) (lf 141302345474257) (lf 141302345474257)) (node (lf 2056427) (lf 1062940781927301158) (lf 2056427) (lf 2056427)))) (node (node (node (lf 9597722763) (lf 3359007) (lf 1107994370387132486) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 1135014320695902262) (lf 9445777909713082318918) (lf 8781505959783715651750)) (node (lf 15772262603) (lf 7527082324569524437036) (lf 15772262603) (lf 15772262603)) (node (lf 1908967) (lf 138005219033115) (lf 1908967) (lf 1908967))) (node (node (lf 117108525670533) (lf 3391829) (lf 891802890870751240) (lf 117108525670533)) (node (lf 1499191) (lf 16107462768) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 7822284274044454305838) (lf 117112149942421) (lf 117112149942421)) (node (lf 1144045712696983726) (lf 1098963530625744908) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 86441664369572064459407374) (lf 734173611149213724) (lf 9445795892225754628108) (lf 86441664369572064459407374)) (node (lf 4362575901) (lf 95667980976156) (lf 4362575901) (lf 4362575901)) (node (lf 2056403) (lf 7896071254737473241142) (lf 2056403) (lf 2056403)) (node (lf 16980549813) (lf 936833944711200790) (lf 16980549813) (lf 16980549813))) (node (node (lf 1044936280432230564) (lf 900827139401121836) (lf 8560181059691454447664) (lf 1044936280432230564)) (node (lf 46734412161093) (lf 8264925058224903012382) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 8855392028460266979400) (lf 1876163) (lf 1876163)) (node (lf 115457138711704186634747966) (lf 1130512369932877872) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 1597575) (lf 70926084087873) (lf 891813891691561016) (lf 1597575)) (node (lf 59926672416805) (lf 900815593925050414) (lf 7305793459875714990136) (lf 59926672416805)) (node (lf 56630687899719) (lf 7822284265248361283614) (lf 56630687899719) (lf 56630687899719)) (node (lf 7852564549) (lf 8855392030659290234956) (lf 7852564549) (lf 7852564549))) (node (node (lf 13758603405) (lf 3178801) (lf 138004682096728) (lf 13758603405)) (node (lf 12953460911) (lf 1080971125838446656) (lf 9445795942803289505896) (lf 12953460911)) (node (lf 121509793800333) (lf 7896107278036934131756) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930637) (lf 138001997414408) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 963857191810515078) (lf 3514795) (lf 1044936275599491080) (lf 963857191810515078)) (node (lf 9076653869361651925158) (lf 1008923970718318659) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511405016791359471638) (lf 139649654702126) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 111225898279995991998988336) (lf 1130531059349127182) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1368227) (lf 963859940924637212) (lf 792716003695263766) (lf 1368227)) (node (lf 4362592303) (lf 8855301932278463594524) (lf 4362592303) (lf 4362592303)) (node (lf 14832804045) (lf 8855401025763917086774) (lf 14832804045) (lf 14832804045)) (node (lf 140204310421719) (lf 1130512369127571492) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 10000375941) (lf 141304224555201) (lf 107758045659163) (lf 10000375941)) (node (lf 130304812884109) (lf 878307492533633076) (lf 8560181070686570725444) (lf 130304812884109)) (node (lf 40136939708425) (lf 123155906297886) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986815079) (lf 131955757547606) (lf 7986815079) (lf 7986815079))) (node (node (lf 96217938911367) (lf 3359035) (lf 1130537662727225452) (lf 96217938911367)) (node (lf 12282405043) (lf 1080973869248479299) (lf 12282405043) (lf 12282405043)) (node (lf 14027432137) (lf 139649520484396) (lf 14027432137) (lf 14027432137)) (node (lf 139104127590605) (lf 138005219033096) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3825377289) (lf 3375473) (lf 1062958370958917640) (lf 3825377289)) (node (lf 12953526453) (lf 1144046257687216240) (lf 12953526453) (lf 12953526453)) (node (lf 5973401685) (lf 7896071253637961613364) (lf 5973401685) (lf 5973401685)) (node (lf 141303419314385) (lf 1130511268542185492) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 8412526040113556504708) (lf 864780749256523806) (lf 1062931982679998486) (lf 8412526040113556504708)) (node (lf 17114325167) (lf 123155772080156) (lf 17114325167) (lf 17114325167)) (node (lf 15101321375) (lf 117660629778496) (lf 15101321375) (lf 15101321375)) (node (lf 1153056760913526968) (lf 1130500274633703462) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 4765048839) (lf 3227913) (lf 1130517868967493702) (lf 4765048839)) (node (lf 91276186993368266130636814) (lf 864791194952532022) (lf 9445777908613570691140) (lf 91276186993368266130636814)) (node (lf 57730333745161) (lf 9372026940224896368670) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781927) (lf 9372026971011221946454) (lf 16577781927) (lf 16577781927))) (node (node (lf 14161207443) (lf 3162439) (lf 1044916484389896200) (lf 14161207443)) (node (lf 134702322573461) (lf 1135019267223158860) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135158341) (lf 8264952088618760306734) (lf 64327135158341) (lf 64327135158341)) (node (lf 140203907735787) (lf 891797947766325260) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1286173) (lf 3473789) (lf 1071986461069115400) (lf 1286173)) (node (lf 1564827) (lf 8855148809891132719132) (lf 1564827) (lf 1564827)) (node (lf 614427) (lf 117659824472116) (lf 614427) (lf 614427)) (node (lf 68727329415253) (lf 738675561106538518) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 8486322024707295297670) (lf 1134996726899245086) (lf 8707691961886615994416) (lf 8486322024707295297670)) (node (lf 1153027620231119024) (lf 7822194193255813709854) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1153045214564942032) (lf 9298239982621621616704) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 114852675792889672658419772) (lf 1098969578946330662) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13624270987) (lf 3227941) (lf 114359611883600) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 900827140743299136) (lf 1044949469739286608) (lf 8781505959233624260750)) (node (lf 59928820162629) (lf 9297969755648862617644) (lf 59928820162629) (lf 59928820162629)) (node (lf 1974505) (lf 137998238859272) (lf 1974505) (lf 1974505))) (node (node (lf 954848892909928580) (lf 3539285) (lf 891803990382395400) (lf 954848892909928580)) (node (lf 65424633258023) (lf 16912449603) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704470204565) (lf 9371810776238875213870) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856946257) (lf 1153006726154289164) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 999903581552459918) (lf 878296495806578716) (lf 6789077440436839301140) (lf 999903581552459918)) (node (lf 4094009373) (lf 9371729701549977747484) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956932425629850) (lf 7822320307239519846454) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9298262528114529304756) (lf 1130531059885998102) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 127555698294948) (lf 11543273516) (lf 936845485422542896) (lf 127555698294948)) (node (lf 97926681079912863791333380) (lf 7084360459103108497438) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 8855401035659521736776) (lf 1892547) (lf 1892547)) (node (lf 141304358953199) (lf 96767425839152) (lf 141304358953199) (lf 141304358953199)))))) (node (node (node (node (node (lf 90119) (lf 9408965512754617893054) (lf 1062946279485440048) (lf 90119)) (node (lf 11745468587) (lf 1080958476085649452) (lf 1044931877553242160) (lf 11745468587)) (node (lf 112713432342661) (lf 8855247890182446678046) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990851) (lf 9298239987019668127816) (lf 1990851) (lf 1990851))) (node (node (lf 9887652997285959254020) (lf 3211559) (lf 1071971070926241872) (lf 9887652997285959254020)) (node (lf 62126769446957) (lf 12885450816) (lf 8781713142954398154832) (lf 62126769446957)) (node (lf 100344237589254090412032012) (lf 8855256905078282829868) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315742795) (lf 90170355646472) (lf 7315742795) (lf 7315742795))) (node (node (lf 1237015) (lf 3539287) (lf 891809487940616200) (lf 1237015)) (node (lf 93696104703966975552176150) (lf 963886874261880899) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002017000365523092) (lf 7822338317239982850094) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 70926084202545) (lf 1130494775464869902) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 532511) (lf 819740898585133084) (lf 828743701202665492) (lf 532511)) (node (lf 12953559197) (lf 8264952078723155656732) (lf 12953559197) (lf 12953559197)) (node (lf 6510321693) (lf 9371846809433940754486) (lf 6510321693) (lf 6510321693)) (node (lf 65427854778423) (lf 1153059503383511062) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 7158066364012550996100) (lf 17249067249) (lf 1044936279022436408) (lf 7158066364012550996100)) (node (lf 90673421238057828838834188) (lf 13087653934) (lf 9445615772429915291704) (lf 90673421238057828838834188)) (node (lf 127008023060679) (lf 9371810767442782191646) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241477) (lf 8855446073854818779212) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552966797) (lf 3424565) (lf 140747891277912) (lf 112711552966797)) (node (lf 16174686381) (lf 1144019866924638272) (lf 16174686381) (lf 16174686381)) (node (lf 8707854109071898132620) (lf 112161729380396) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091627) (lf 8255111176) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1543675913) (lf 3178857) (lf 936856480001851400) (lf 1543675913)) (node (lf 3825655861) (lf 1080987066810892384) (lf 3825655861) (lf 3825655861)) (node (lf 135804653068487) (lf 8265105211006091182126) (lf 135804653068487) (lf 135804653068487)) (node (lf 132507192107185) (lf 1130538755930636302) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10773348927599370608674) (lf 1134992876326379548) (lf 9076590800270807924758) (lf 10773348927599370608674)) (node (lf 8523341879) (lf 7822320292945868685340) (lf 8523341879) (lf 8523341879)) (node (lf 16980353181) (lf 7822320312737077985344) (lf 16980353181) (lf 16980353181)) (node (lf 17249001717) (lf 1130531060825522212) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 13221798021) (lf 9482770506746634698944) (lf 1062957274601717828) (lf 13221798021)) (node (lf 8707709974640019669132) (lf 13087703092) (lf 936856480538820676) (lf 8707709974640019669132)) (node (lf 48933166964745) (lf 8265096195010743402526) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798663) (lf 139653010145376) (lf 7986798663) (lf 7986798663))) (node (node (lf 14027202701) (lf 3522875) (lf 1153052356893474926) (lf 14027202701)) (node (lf 8929043885775664726162) (lf 13691543628) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16174948553) (lf 9298122878036193493036) (lf 16174948553) (lf 16174948553)) (node (lf 8855504637150434525356) (lf 698139315498287116) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 729145) (lf 3342709) (lf 1044949469739221000) (lf 729145)) (node (lf 516147) (lf 1144052856904466556) (lf 516147) (lf 516147)) (node (lf 6510288981) (lf 109963242962996) (lf 6510288981) (lf 6510288981)) (node (lf 9445818464106941382832) (lf 137998642118676) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10847144912193109418018) (lf 918821190502998046) (lf 792723700276658212) (lf 10847144912193109418018)) (node (lf 4362543153) (lf 8855392004271011168284) (lf 4362543153) (lf 4362543153)) (node (lf 1843297) (lf 7896161332227578953792) (lf 1843297) (lf 1843297)) (node (lf 2056315) (lf 936839992360697894) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13355901063) (lf 3244301) (lf 1130531063107223622) (lf 13355901063)) (node (lf 97318524477583) (lf 954863182198366262) (lf 1044943972181147718) (lf 97318524477583)) (node (lf 1044949476249747652) (lf 95669054717996) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1621357445551800420) (lf 9372081028500401651824) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 5704491029) (lf 3375437) (lf 891795194289242120) (lf 5704491029)) (node (lf 134702322458773) (lf 14227767363) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135043605) (lf 100067235512366) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203773485231) (lf 137998105247756) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 846763051944411276) (lf 3408255) (lf 738667310608580620) (lf 846763051944411276)) (node (lf 1400987) (lf 7084324429206577840156) (lf 1400987) (lf 1400987)) (node (lf 2056413) (lf 8265105214304626065460) (lf 2056413) (lf 2056413)) (node (lf 13724904574675183108148) (lf 792716006044074006) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 15637815463) (lf 878297596391964716) (lf 7674728336952530599984) (lf 15637815463)) (node (lf 614467) (lf 9371720695450234617886) (lf 614467) (lf 614467)) (node (lf 942181) (lf 9371864833728054919240) (lf 942181) (lf 942181)) (node (lf 9445872513900345131228) (lf 828759092217905179) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1138821) (lf 70927023841345) (lf 1098975073886666779) (lf 1138821)) (node (lf 15772016811) (lf 1144008874291871788) (lf 8707908134668730171440) (lf 15772016811)) (node (lf 117111747289221) (lf 7822239229252087496734) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315726437) (lf 117661435084876) (lf 7315726437) (lf 7315726437))) (node (node (lf 13758472331) (lf 3326247) (lf 1130538760359821392) (lf 13758472331)) (node (lf 11879702701) (lf 963875879145463872) (lf 1071984262045827160) (lf 11879702701)) (node (lf 100344827939109294114897932) (lf 7822284272944942678060) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726091) (lf 96767425511432) (lf 15906726091) (lf 15906726091))) (node (node (lf 30238650327059) (lf 3490139) (lf 1062946276330831880) (lf 30238650327059)) (node (lf 135802505339063) (lf 1008922877850550356) (lf 135802505339063) (lf 135802505339063)) (node (lf 48934106488855) (lf 9298077843139431333934) (lf 48934106488855) (lf 48934106488855)) (node (lf 70926084186161) (lf 1130511268139532302) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 794653) (lf 900805692213452828) (lf 1044916484390453268) (lf 794653)) (node (lf 16980091061) (lf 8264961085922410414108) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 9371864823832450269238) (lf 8389369933) (lf 8389369933)) (node (lf 16577880247) (lf 792723704772952100) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2483101701) (lf 141304358904001) (lf 1130537659237564472) (lf 2483101701)) (node (lf 130303739125901) (lf 1135002774548742190) (lf 936849883469054008) (lf 130303739125901)) (node (lf 1035937878814244998) (lf 7896125284738862252062) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676901) (lf 9372026965513663807564) (lf 15906676901) (lf 15906676901))) (node (node (lf 1215997189164187654) (lf 3359031) (lf 1071984265065775208) (lf 1215997189164187654)) (node (lf 1581233) (lf 13422362691) (lf 1581233) (lf 1581233)) (node (lf 53331750395977) (lf 8855355984270085161004) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127639725) (lf 129752774836232) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 729111) (lf 3342697) (lf 1071964470836232200) (lf 729111)) (node (lf 106115288719541) (lf 1135030264486920288) (lf 106115288719541) (lf 106115288719541)) (node (lf 999917328870719638) (lf 9298239972726016966702) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141303419363505) (lf 1130493676355878932) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12148121765) (lf 774706001822973982) (lf 828744800714293270) (lf 12148121765)) (node (lf 12953575599) (lf 112160655638556) (lf 12953575599) (lf 12953575599)) (node (lf 8523620447) (lf 7822338327135587500096) (lf 8523620447) (lf 8523620447)) (node (lf 17249001657) (lf 1130534359360454692) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 1543577607) (lf 3350935) (lf 1098986071620747332) (lf 1543577607)) (node (lf 26941189316623) (lf 1080962877555081268) (lf 1062957271447437380) (lf 26941189316623)) (node (lf 44535120437257) (lf 8265105202209998159902) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 8265105231896812109908) (lf 16577798375) (lf 16577798375))) (node (node (lf 114361021612172) (lf 3473729) (lf 1153056754939986038) (lf 114361021612172)) (node (lf 64324987412517) (lf 963882476215304259) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430150867) (lf 9298239971626505338924) (lf 14430150867) (lf 14430150867)) (node (lf 1957999) (lf 1130493675819008012) (lf 1957999) (lf 1957999))) (node (node (lf 253979) (lf 3449251) (lf 130849266401288) (lf 253979)) (node (lf 1564861) (lf 6715326497336932417564) (lf 1564861) (lf 1564861)) (node (lf 761939) (lf 8855337974269622157364) (lf 761939) (lf 761939)) (node (lf 16577896691) (lf 1130534358286712852) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745419399) (lf 954852741804097566) (lf 8707908128071660404772) (lf 11745419399)) (node (lf 96718788228421268288241712) (lf 9298239962830412316700) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8657838161) (lf 8265105220901695832128) (lf 8657838161) (lf 8657838161)) (node (lf 2072827) (lf 137999850078246) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1188989884648439812) (lf 3473693) (lf 1130534361642156102) (lf 1188989884648439812)) (node (lf 105015105872015) (lf 1080971125167358006) (lf 1153030364848652358) (lf 105015105872015)) (node (lf 127557309112518) (lf 9371729710346070769708) (lf 127557309112518) (lf 127557309112518)) (node (lf 1621357445551784008) (lf 138004682096667) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 117108525670547) (lf 3490125) (lf 1062931982679457800) (lf 117108525670547)) (node (lf 9002839869819446395028) (lf 15033720928) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974708232082422267924) (lf 9371765740242601426990) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1080995317913796782) (lf 1130533258238197772) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 8117414155484147122316) (lf 3539327) (lf 1062926485121859596) (lf 8117414155484147122316)) (node (lf 1548349) (lf 8264916049926136627228) (lf 1548349) (lf 1548349)) (node (lf 2056415) (lf 7379562420672666271798) (lf 2056415) (lf 2056415)) (node (lf 16443662517) (lf 1130511268676403222) (lf 16443662517) (lf 16443662517))) (node (node (lf 15637880997) (lf 864785690951942188) (lf 8781532981377116962864) (lf 15637880997)) (node (lf 1663171) (lf 7527055295275178770462) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 138551887888456) (lf 1892581) (lf 1892581)) (node (lf 9335178535360133824700) (lf 882802294390292528) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1138823) (lf 70926889525345) (lf 1130538758212337712) (lf 1138823)) (node (lf 59926403964965) (lf 864786796906020910) (lf 9445795912016963928112) (lf 59926403964965)) (node (lf 8412670170696942895236) (lf 7379562407478526738462) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852630117) (lf 139651667968076) (lf 7852630117) (lf 7852630117))) (node (node (lf 11610988677) (lf 3506477) (lf 129752774836312) (lf 11610988677)) (node (lf 12953460911) (lf 1008913531800387648) (lf 1153051255569743960) (lf 12953460911)) (node (lf 130306155323589) (lf 9371810775139363586092) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023324234301610) (lf 107762541953032) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 118208171532423) (lf 3440993) (lf 891813885987192840) (lf 118208171532423)) (node (lf 135801968418967) (lf 1144030862041055299) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038939215151174) (lf 123156980039726) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 70926083956785) (lf 85221681332238) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 303139) (lf 10469531676) (lf 9445804903823055896596) (lf 303139)) (node (lf 9298023808193998979228) (lf 7822284264148849655836) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101305037) (lf 139650191573046) (lf 15101305037) (lf 15101305037)) (node (lf 16577781975) (lf 882795697320525860) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 2483200005) (lf 17249050817) (lf 1130512371275055172) (lf 2483200005)) (node (lf 103915460010125) (lf 819754099167117364) (lf 8781713129760258621496) (lf 103915460010125)) (node (lf 44535120453701) (lf 9371864810638310735902) (lf 44535120453701) (lf 44535120453701)) (node (lf 9003074085041038983332) (lf 131955623329876) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11745222791) (lf 3506487) (lf 1108013062084804712) (lf 11745222791)) (node (lf 1466419) (lf 963880284506996808) (lf 1466419) (lf 1466419)) (node (lf 12396716473473078755400) (lf 123156845821996) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 139104396091597) (lf 134150821412872) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 172041) (lf 3309933) (lf 936857579513495560) (lf 172041)) (node (lf 12953526455) (lf 1135039058432458864) (lf 12953526455) (lf 12953526455)) (node (lf 9076798001593970114710) (lf 8264961099116549947444) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303419347153) (lf 828747553519894548) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 15369412773) (lf 810734798842003486) (lf 882787996242837526) (lf 15369412773)) (node (lf 12819292319) (lf 9371864809538799108124) (lf 12819292319) (lf 12819292319)) (node (lf 8523603999) (lf 9298077853035035983936) (lf 8523603999) (lf 8523603999)) (node (lf 16443580601) (lf 1153011674963247140) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 1153029267149291588) (lf 4764852231)) (node (lf 61026049810471) (lf 1144013272338382900) (lf 1153029265337024580) (lf 61026049810471)) (node (lf 57730333810761) (lf 9298167906335885885470) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911047) (lf 9371954912317672259668) (lf 16040911047) (lf 16040911047))) (node (node (lf 12013707411) (lf 3227973) (lf 828743699054886920) (lf 12013707411)) (node (lf 64324987297813) (lf 1008918479804039244) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134419) (lf 98967723868206) (lf 14430134419) (lf 14430134419)) (node (lf 69826438324271) (lf 828747552983023628) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1302683) (lf 3391869) (lf 1062977062656868360) (lf 1302683)) (node (lf 2056381) (lf 86871887822876) (lf 2056381) (lf 2056381)) (node (lf 778315) (lf 8855355988668131672116) (lf 778315) (lf 778315)) (node (lf 16577880243) (lf 1130538756333289492) (lf 16577880243) (lf 16577880243))) (node (node (lf 15503515783) (lf 1008895937332641822) (lf 8781541983078813581350) (lf 15503515783)) (node (lf 9445602264933595545776) (lf 7084324430306089467934) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1153045214564942032) (lf 8855446067257749012544) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 2072701) (lf 1130533259983028262) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11476770955) (lf 3490079) (lf 1130538759688732742) (lf 11476770955)) (node (lf 8781442908838841073806) (lf 1144014371850010678) (lf 8781713137456840015942) (lf 8781442908838841073806)) (node (lf 13758980235) (lf 7822230229749414133804) (lf 13758980235) (lf 13758980235)) (node (lf 16175145189) (lf 85221546491912) (lf 16175145189) (lf 16175145189))) (node (node (lf 117110136348821) (lf 3424597) (lf 936838887815544840) (lf 117110136348821)) (node (lf 65424767508531) (lf 16107044931) (lf 65424767508531) (lf 65424767508531)) (node (lf 134704470319253) (lf 7896071250339426730030) (lf 134704470319253) (lf 134704470319253)) (node (lf 1974385) (lf 1130537656284774412) (lf 1974385) (lf 1974385))) (node (node (lf 855771350710796430) (lf 711654507528044572) (lf 1044913185855569934) (lf 855771350710796430)) (node (lf 8389140541) (lf 7895990175650529263644) (lf 8389140541) (lf 8389140541)) (node (lf 1728667) (lf 8265006136212335362102) (lf 1728667) (lf 1728667)) (node (lf 16443547861) (lf 85222218203158) (lf 16443547861) (lf 16443547861))) (node (node (lf 127555161342116) (lf 918828892922937388) (lf 8707755012281399296048) (lf 127555161342116)) (node (lf 46734143692805) (lf 8855220868584682405918) (lf 46734143692805) (lf 46734143692805)) (node (lf 1876131) (lf 9298113886230101524552) (lf 1876131) (lf 1876131)) (node (lf 115457138711704186634616894) (lf 936845489918836784) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1204363) (lf 17249067261) (lf 1130512370469748792) (lf 1204363)) (node (lf 59926672416781) (lf 900827139535339566) (lf 882806687940509752) (lf 59926672416781)) (node (lf 47833655336967) (lf 7896071241543333707806) (lf 47833655336967) (lf 47833655336967)) (node (lf 7852564517) (lf 9298113888429124780108) (lf 7852564517) (lf 7852564517))) (node (node (lf 13758734477) (lf 3211569) (lf 134150821412952) (lf 13758734477)) (node (lf 132504104607919) (lf 1135012670153392192) (lf 9445804950002544263272) (lf 132504104607919)) (node (lf 130305886822541) (lf 8265042159511796252716) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930605) (lf 114359611817992) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 963870386419851410) (lf 3162467) (lf 1062950674377408520) (lf 963870386419851410)) (node (lf 9076653869361651925142) (lf 1008923977362178134) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038389123694614) (lf 7896161322331974303790) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 111225898279994892218925104) (lf 1062927584632987662) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1400995) (lf 963856087936163868) (lf 8560081966206000955414) (lf 1400995)) (node (lf 4362592287) (lf 9298023790048298139676) (lf 4362592287) (lf 4362592287)) (node (lf 16980353237) (lf 9371909859828724056118) (lf 16980353237) (lf 16980353237)) (node (lf 140204310421687) (lf 90165859352603) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 11074117765) (lf 17248952545) (lf 107762542116932) (lf 11074117765)) (node (lf 6936768500368374268044) (lf 900827139937992756) (lf 8707755023276515573828) (lf 6936768500368374268044)) (node (lf 48933703852103) (lf 131951999451166) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047274567) (lf 138552827412566) (lf 7047274567) (lf 7047274567))) (node (node (lf 783713206178758790) (lf 3391803) (lf 1099009161364930670) (lf 783713206178758790)) (node (lf 12148170899) (lf 1080973874818842696) (lf 12148170899) (lf 12148170899)) (node (lf 15101206733) (lf 8265096202707324796972) (lf 15101206733) (lf 15101206733)) (node (lf 139104127590573) (lf 140747891277832) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5972860937) (lf 3408241) (lf 1071965570347876360) (lf 5972860937)) (node (lf 1515701) (lf 1144046255204073539) (lf 1515701) (lf 1515701)) (node (lf 53332287348809) (lf 8265006135112823734324) (lf 53332287348809) (lf 53332287348809)) (node (lf 141303419117745) (lf 891797948303196180) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1368103) (lf 864777994370547742) (lf 1071939182068957206) (lf 1368103)) (node (lf 17114325151) (lf 131951865233436) (lf 17114325151) (lf 17114325151)) (node (lf 17114587351) (lf 123158187999296) (lf 17114587351) (lf 17114587351)) (node (lf 140753999134904) (lf 882796796832153638) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 10134610055) (lf 3293449) (lf 108857557303323) (lf 10134610055)) (node (lf 91277957943850287122169894) (lf 864791188510081078) (lf 9445804930211334963268) (lf 91277957943850287122169894)) (node (lf 114912455614661) (lf 9372080983420424912926) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 9372081014206750490710) (lf 15503777959) (lf 15503777959))) (node (node (lf 7748434236364146507923) (lf 3227975) (lf 1071938082556772360) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 1135019264605519939) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327403610181) (lf 8855247898978539700270) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192090799) (lf 1130512367516958732) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1946329101) (lf 3506557) (lf 1108015258624950280) (lf 1946329101)) (node (lf 2056383) (lf 9297870667660967264284) (lf 2056383) (lf 2056383)) (node (lf 104576584825608356753915930) (lf 123157382692916) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 68727329415221) (lf 1130493676490096662) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 11879637157) (lf 1134993975838007326) (lf 9002839867066505691184) (lf 11879637157)) (node (lf 1153027620096901296) (lf 7895981169550786134046) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 140752589668560) (lf 9372026958916594040896) (lf 140752589668560) (lf 140752589668560)) (node (lf 114852675792889672658288700) (lf 1130537658029604902) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 7453250302387237781643) (lf 3260709) (lf 138002668650576) (lf 7453250302387237781643)) (node (lf 1450033) (lf 918839888039215168) (lf 1062963868517204048) (lf 1450033)) (node (lf 44535388872717) (lf 7084369473998944649260) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145161) (lf 85222083428360) (lf 16175145161) (lf 16175145161))) (node (node (lf 954862087519248530) (lf 3359063) (lf 91265370996744) (lf 954862087519248530)) (node (lf 65425170161703) (lf 16913031292) (lf 65425170161703) (lf 65425170161703)) (node (lf 1098999269653364932) (lf 109962840309806) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 62129856946225) (lf 698139315632504846) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 8191210140077751713934) (lf 783715955829489692) (lf 675621313871790100) (lf 8191210140077751713934)) (node (lf 8389107757) (lf 7084360458003596869660) (lf 8389107757) (lf 8389107757)) (node (lf 1810525) (lf 7896107283534492270646) (lf 1810525) (lf 1810525)) (node (lf 2023543) (lf 1130533258909286422) (lf 2023543) (lf 2023543))) (node (node (lf 1400875) (lf 13087637548) (lf 8560226095687728234544) (lf 1400875)) (node (lf 97926681115941660810297348) (lf 7527082316872943042590) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 9298122893429356281928) (lf 1892515) (lf 1892515)) (node (lf 9445881521099734106334) (lf 138000521166896) (lf 9445881521099734106334) (lf 9445881521099734106334)))))))
set_option maxRecDepth 524288 in
private def p34055 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x232447193a0a7f319ac9fbd371124d4fd612881c88a6b0f8c30e84df07fd14ce299856b0a694fce0349312a7e3133c29853ef8e9e18c430553ed89c20ffa95dc3eb25754f7618093dc925f23244978666a7d7191c28a842490bf244442f5365832e4d929eec19927b94fa60cc82fb03964e3433653e78dde1bd44138802a7cb066412781c9015a4f8e444886b929621aa9f0c011001a046a9efc00d02394f763208059039510ae1f6842a885f018c21742f38f261e5408f42ef85e60d4417753db8b2a4f662dc85d882470ddc1b8837318f9047e0918019023d4f5e3ca9342a7ab035407d53d389864f12960c5950bb11b3600f809325811b2636685f10d914f4611293cf92ba22564a18894a79b18fc33553cb8f4e140a9e4c20104c14f1e31a81bc861f13d42be417d86aa0d3c2de817c861b0c3c186836c83bb0edc1dd81dca78b20fc2ef53c381aa0472211c3e508454ade13087cb256d4ef6464892e91274ef44494423884619ba9e0c64100ba4efe3359203924e254446e93a08353065c01982210351480606a8100a3ff480490186f923fd4dee1a6937b12a94ef64ac8966a5a3055c968857ca75f03bc9d753bb833a4ee632e81dca76f210c2ef448f875e123a9dac34107b9178615183da8bbf17842b085dea76725bc463c34d11a6231a9d8c30512d222ce4a788b2a75f16840b54423924e4dc4211416d82aa05b29d6c34107a94eae2de85d889a313443ac53a98ffa1baa104c19f0412009a9c5c05327154e9e17d81caa74b0ebc1ea53a38c964e861f284228ed30f9402e8424835b187c0d68769273f21fc4a2c93b12894e761aa8367047d4e6e0ce86590c154e663798858a72f01bc43dc87b272b254c42d5393925622864a588a0a72319a49c7c1c9271b1bcc493489d92a222729c5c3e508464e2603788dd12a221629c3c45b08823a729c2c20704e53d4e81782d11ea54e0e274938192b623de4a788f6a6ff182c3e987550af94df61a688cb26f7259445e5379873a0f3a9bbc3770fb94dd62c287da87fb0f8c1fe537387ca10829b8c95111b94dbe0cb81a896a72e440c38b528fbb1f243ee536d84e61bba3edc7c90fb54dae3e4837b0fb91d463e98750a6d30f8c309844d07f94d9e377820706d91d463a8857ca6cb0b4430a803703554d8e30984510cd54d8606a80fca6bf170c1df8804a6bb167420184a2a6b70dfc35187e082f7055c0bd47ed8fa20ecc2dd8831100619541c485990fda1a3408253558b764d52247c207052209e2244c4890aa2123a9acc5810a8a17429abc7cf0b3e1dcc3f752af8b1e1a7495753558fa220c4731c3b31009375e7318ddb1bae202c6ec4e63a6aa398c4078e60a6ab204c40c8e6487bf168c3f641058f9e1fac3f6874f0c56182a07fc0ff002204121eec3df069e0f729a9c04508254d4634984788867019c219534f8fa21e2c401856b0eb14d369558912a5c30a44970443387da14ac32d8432a6970ef440353498c4e10429a3c7050c7619b29a2c61503514d0e1dc880089f31cc437844f389e613e42be53418c761c04336532580120004992533f87da118c3288430a67b0af418e533b808a040299cc01f02394cde4a88926a66b035409048078fa2201a45dc93b11754cce1f5819b008e009a998c4cf0af924e64a88938a65f3c94791857ca65b18d4023841491b3244446c532b92a621ea994c463264f1944991488381ae0db2427c84f110501fe0ad807ea64b184c33592f107fd10b61f6842ca6470fb421753218cae4c7e32f8274a6270fb4989531d8362009a98dc62f0d8d4c6600f811aa62f1a3437553158fa2077432c865d100d4c4e32f842ea62306740ee530f81b6046a986c0d502354c2e07a80ef004d4c261f68432a60f0e1415183d4a60b0fb432f8432a5ef055497b5303833a197c0ee5301870e0f6a97fc8d710cf252c43352f587120f6a456c15525e9215e42b88aca5fb1f3c3f652fb92a6235249ac0090002186435283fd126a252c46b48ff92ca23fa482c9591125240e48e890490a3214448152f9920a247445b52ef82aa4bba97bc5a525eb0e1c0b652f391b2244444040a78b4a029a977c5a725dd20063e88800a5e323544a98928a5df0e540b652ed92c64bae34686c49283250438e52e9914e253c4ad52e7840e09d2972c5fb0c021baa4b1c5ef0be21baa4a0c96312ca24f2429c85312814b261be92c8a5c74aac4aa52e1870a0f521a1c3430609028e051816ca5bf067c0d0836ca5bb081c12252db8f9e0e4c36087eea57b0e6c95e52d9a5860f3a96bc38b040e0a3c0d792d50936090296ac1af071608fa969c37706e6328a968c0dd02f522964ac88a4a59f0fbc1f8857ca55b133428d471fa55a1c7a966c3ed0cae019c21752cb8d3e0892964c5930d3e1f82963c2bd25890dd61bb837517554b16103838b06d94b0e4ab88cca58305b40b4838d02014afe130834b06094af615c8304a57718c420b52b990f21bce4a888848de31bc42fc86f2923f25bc1e788d190ae2342425c84b123e17b295bc7f912d6226e4a1889a9133259444c52b581aa009a959c15702f94ac62678502a55f1c743f092ad927e255e4ac895690eb259443a4877923a21da955c96512c54aa619d92a787060f52952c38b04814a8e2f6892712a2247a053c155014e0e440b6485590aa21c20b5c15502d5) (ReplayFast.packedGroup 6 0x4bec494936281e303c406f549d8c2219aaa38c03528e1526e38a866ca93318741ff548f897219a423d948ea92f184c87b54958c4e10529adc24f26b5524e1c3816aa9230ec40bb548f8c1a10529ffc2f927fd523615f80dea8f71384a3d548b8586037aa44c5e307f9521e2b685d88cdf249c336c66f0bc619b2a42c5bd02f14aee27e92ba82ff170c0bf548388ee01faa40cf9b1f3a15f2a3fc47f07f951f69789476a8f751dc309803912524bec1ff544d80aa5132a3cc641039151de3098668a7ff4e8c9ff940ca8e311fc9b4535580ae4d529a2d3452745517e3168414a39f1c5438891cea89f0ed418e542390820f72a03c08b004d4fbe6d281931bd54fb62de92b2a7d7210c1ee53e99b4a06340c9832b174a37ac6a393e58b360e340b653e39052177a9c8c59b02d14d6e05793e303914d569d1864b049e4d16471888f03914c563d983dc8863197c21853058ca210c2965d2cf26094b2602a93e4a57b19049f441ad832e06b2957c7c9255d43de320939092cb1904a2749598c82517a4a9c643280d25460ce9314929f0dfc965494d87d651c24a5c4452889250e026944c8d4b1bfc352493b80a2502a498c3eb27dd249602e942292470f949f5491d80ba43da48dc197268924463e4935a8fdb1fb49aa40a38b4a028a3f1c7c90fc5069e0cb81a68357065c0d54161829a05821fcc3e307f10fee1f183fa88030f8c200490d864a4af20bac14f02e907160cc81c4884b0f9421241c9833207220e3c199038d1fd63e587f48ff71f2c3fd47f78f961fda485c7c925911f7e3e487de8fc31f243f047f98f961fe2469c45127d922e646988b890e7234c43948fb923a246a477c91d11f5232648e88ee90c323244304473922211ca426c9111099238648888e08d17250c34548ed928623b2453c94f114d230e4ac88c29093256442448e992b223a2462c965118922be4b288ae921324ec4a648f1929623c2432c95310c9002e4a8800a8d1724c434545ed924a17b2472c9230bd9157e486855e918b24242af48c39216157a239c8e508e50d36462834c918323041a648bf91860d32424c8bf0699002e424800a909b2134005542f82aa50baa3ac6570855099602b8264a8e7166c9d5540d80ba5032a0cc447283110be1f6842e83bb06740ee53c783364f1a268c7d309a106a630d81a8a74701749d1535187de4d421efc7cf07bd4d4e1f59352a5c30ebc9704e638fa2398a9a4c3eb2691037e0ac80de8eb31f4c3ac4211833e08423ffc7d10ffd200e3e88802900b1f44402447987de11e20b3c15502cd05a60aa816882df05540b741bd833606f2209c3eb082510661f584188d2f1f5434b47eb8f9e1faa3f4c7cf0fd11f9e3e787e688630fb421842c783420b1a26cc3f109b105e60ab817882ff055c0bf417782ae05da3f7c7cf0fdd10561f5841488230fac208543b8cb650ea115c19f04554d7e3e8935ea60701a4981532d87d64cb296dc5a325b551c624c8414a7f30d841ad831c884318fc1f293f9084151be267852ca8db02c4013546188a25182a2ec74f0f49092630981cb8c820664a2e81ca8487090c1a98248a8cf1be4332490f8abe0d34a33890ea8d701c405753ed80724fb2a34c65726454cde34686c2910b18fc442933727991276316849ca58f0ed4963487190e20d34a33c91d1189519632c87230dd5223e464888e91bb158c296488583320f9444288dd0396109417a850b02414e3e0cc934704a24e3a9c8c19904a21c149c85463a71a19a29a5c5bf2695518601c936325e24fb2a2fc64928bb4e34335545b8c2618fc9df46cd8b4a1b3247ac95911e94fb61f1861327d951660ce81f8a8a30f94a2853058ea215f406e84d889f701a4982430f89f60c3a1ffc3e307fd515e0cc81caa8530664320942884571a4411554558c7e4e82a03c19904ca096ca0354538caa50429dcc065033a0c649dc54518a1e1092a27c7130cd94fd60cc93f4a89b1904a05544b80f215f2a24c0632611511e309863b0e0a19a2a22c6112799510e34693a8a8831a3c2be543f8d1a1f9436153bd90c24ef4334541fa77a2182293c527283d50f63288435264550ee1f680670a5610c2a1cc59d0a0524ce4a9893290d3254443446a5843e186424186a4913b2274145428d83320a32a1bc82d0b76177245ec965117a0d32a1ac6790c1550ce1d9882f07b5502e0cc940aa863188c34687210d8d472630086eea1ef0be4a064509a39243da282c5050ac61422a13c05d284d105e1f5841690d702bc43588dea85f16840b4542d8be21bbaa15c5730ada14b2146c1c9051a227644e8884a8530be40e5449d87d6010424e5427a80a4ffc324c1990c911a9634286a4a84b0c2c1b6542387ca0c049f5940d27ff4ffc470542187da188c0208461093b127c20a4493893a124c2be541f8a4215f2132c643274108ae132822b00f60842a0ec6eb28371e2c305541980a65012a0bc721282124864a989210bd925264a88948a74f066402886498c924e9aa0ac68d0d8d504e1f1803107fd504634686eea72b1c8437748d5a72a2352a07c0310a6950360cc864b0395502e12781c8a813092c05f51c9828a4722a03c8e127fe07229b0c03d26c150161f286470a1a1092a01c3bf2803170c0bd492f925a19aa11ac92f111d08a611a822906d94ffe488888ca7fb183c33553fb90c2)) (q (ReplayFast.packedGroup 6 0x2502aacc5f32ab122d644d88b4ab1f1ae497e558b90820f6aab5c95f11f617425a9c18703122d4c6f582a92ad5305e40493b496a72d4c60b859b1b5156261d9882b07b5560e033930c928325043fc5581875a0cdc1ea4c17982e55845a94c17870a0e445a9cb53031a060460b5577875a0cdc1ec53eb8712559a92ac3bb2aed229e32d842a869b4fac6c992551c6e0d341c288a72b06210cab78e48a4ab0d341c282a92b16392c4539255107a392292ac34d2b06229c15484bf098a0f741c28ded1c921fac97e86bf09b6104470983f52ae21eac71e95810f0a4952ac1c8a70b323922453c34d070a0aa49f595830afe17542ca859b07ba0f6c1ad95891b260c8c1c28d6105722efc71b837b0ec603ac16c88ab114e21544ad81610fc6020434c8244ab07210c1a683852ac2560c61f8181177d4ba697482d8ab1b0d84120558b876620c41ed5589869a0aa4ac3c8432ae50d36421834cab0b03dc0b5558387620f6c06293ecab0337b42a48e36aaff1a8c5e75573867a0f721a6c34d067a55caabec6a3197155ee97187de8fdb1dd43f5434da7d6364c25f834d0b3220f41c487eb25fa18ac36386030c0a1fb4725834d107a0e2426284bf27d616643f592fd0c561b1c30086030c0a1fb470985f92af61044ab887a51c7a1e146f68e3707ea14ec92a557b869a0e2441e85992adf1dcc3f55567853a0ebc1ed434d897e0d3470951998b36524a460c7850fed22fe421957490ef0ae445e434d997212fc26284ad1bda358472483790b1e1a8c1a68e3707ea1d8c3f1895d11da1224040955523310d369f58d932ace392c1d38cb91c921a8c3e48d6106f20ae425f86c9095a1654ab7838702da0204063832710860f6c1d783b11a3230fc100814f0b6e0424460834d117e22cc43b8895060605d41278224aadf35841bc8d9305722efc8cc88430b2a55bcab8c5b90bb555be0a685951b26392c1d386a30b1e1f2471e878522be55d42b5956f0eb61eac3f183dd12aa0a7445e82011a3155be27f850307e60384ab78488aacf32e425f84c5095a16ec41895711bda384c5df91991ac2392435195672aea38daab3c3f52af2559c244455f8abe1212abcc3790b1202140758160aaef02e49f655758b2a176aab9c2af07b955c641883b30b360e1c0b680c707b555beab38160aadb0abcab5c843276955a605c8278aacf23b44375565920625b2ab1c8c912bd558604d816caabf08fcaaec20b0d85556e022945eaa8b010caa255598c021b0a953c3ad065e4a9a9f5c2af066e4faaaabc1cd04e555562cd88aca33332e47098085177d43f62cd816ca1c3019c216405ba33243f402e805b21c143f68cc90fd00b2439a8ccc04f00a2014c8cc55538c42537aaa8c03b29e64bcc29a44f78ac613dc9654163807a040c0aa81630af94ad602f92b4aa9f0354999554d8c960722aa5d39729bd552606b82c6aa8f0184a36554581b203eaaa1c02f272e548aaa0c5c102f554fea368271023202faa9ec05100dd54eea82888caa731904028947928ae0ae41d18261113622faa9bc5bb100554d60319468a933139ca4c55338c8219aa12cc64126c5095630a802f0c82013442d885926561bcc48d81ab128651e4a2b82b906f2095412c9531917a224411251c98bf64722a97c02d08a65342a84c6352a1154b62e092b28ea71d4c163552b9202145aa94c0410825549e2949308aa4b00aca8e55238c2a537aa90c635008e1062a8fc07926a1547603794d990be5362a8dc63f089200bca8cc6152a05545e108836caa2b1a541085513805e01baa88c4492799543e30a863b0e0a1994a6f550d80560134037550b81aa0b7c0805509808e105aa83c92d2a0b217c0375503a77a01ba94ac47b07f924be42f892ea2bf4a548af550184b651e2a7fc45f1299108e31d8703084553f6313846512994aee02292ba929b01044a6455f91da157a9fac64527e953ee322893aa9e70b4ca7954f980ce4c9aa7bc47b29eb18841fe54e78ca2539aa75c645005653aaa79c61f035551fe310947ea9e3190ca77c02b271553b623a8696a52b051494a54eb84b653a603793990391539e231842ea9cb1c542208668a9c723c425c54e1a9720ff29adc05526b5537e019821b26dd4d6e038935aa77f0174320861308764efaa6dc03b0876536c0d5539385164e4c33654dd8ac214c2332d32b0cc9536e995892927995366496866ca9af15ac2ec54d580761884a6882d129a7236c42781aaa9a313841ff54cf80aa093c320828ca99b143c21f8424a99718849b792f307fd53261c283d5291f0d6c122424985f20922a3ec5a502d512ae4588304894b12942b284aaa68b192c02e82512689237e31f84412742237c9b888f1124e523aa36c2710cb24c429e1c0d528da4f0aa38d47d28e1531e31f9202a8a3016ca2854c58ed6182a117c22f00ef1a4403b54c3875a0f5a435c05704ca094c43554c1841e182aa5fd2f10cd919964948664a97b13f420c54bb8bf21b0a03bc077042152e69788664a96f0ec41ed54b58c9a504297fc61900e200d410f808925fe0ff2a59c869015952c623e9368a95f16643f354ad86a605b2185c30b024150a602c9428a9570b8c27f54a98cae4c22a53d4a70cd919bea2687150cdd529e4939371274519be379866ea94b0efca51c5c325655286307870b0cd124c63468930a93f) (q (ReplayFast.packedGroup 6 0x9c0ce82751f76279c12d80bf1e1128c61aa8367048a15ec0ac856902b628c48038ed510c23e3c11096672ce212a2b33cf8f044205640ad96790902120c7fb8fef07d6009c0ce85f7082a11940fb48619daa401c0ac815b03364ccc0138fef07da120c30c80351fe6599c1fe88db1d1e2184b355667887a3a3aa04ced11d8a3b34127821d13cd28c6a04835506ce0914b33857b02b215a40ad9675043a087c766819b2666009c2548a312cee2b2a518c21f07da3b740ad8159043a3b349998edb0ad215ec2548ed106ce0d74b3d82731d8a28c412786a3144159ee02e864b1cee00c421e94e89463180c2fe8ed106ce0d541ae856904e63b14377824f0e5a4bf451854e982b6055c05f824b29d159d61aa8367048a59d2b3cc15902b627dc4fc8026acef59dc240847d1db559de7708483207159d60ac815b13f659ce4ff8026ace30fac4fd8026a8130d541b3824502b2056c7769409004e066c7d4821b13f559be3d98802a8130d541b382452cce3bb47ea83ed20d2017432583eb208e00d40ad81571d5e10f403788590de6502c0e494091e41599e0ac815b033a009c1f583ed2cce3bb48239069006a59a47d481e31d5e42ac22a892f80a618fc309892f00dd59a61f590470c4200d41f690691d5e10f4b34566b80a601bab33c5690af60fac25483ed13ea087430d89f92cce3b6c76e803b2cd63ba4386863f087659b6332891aacd715a42bd83eb095208744fc96671db611f477083550e562824387869d2cd63bf2b33c21d07d60d542b480330906120481c966720861cac504870f0d3a415cb35ca0d0f661fbab34c0532a95599e10e83ed07d640d430d870d0c7e599648d9663a65624a433349f587da0facb31821f13f2120c24090391f2e40d40f18e972086112438689f5098e2822b31c15902aa3b6c76e8ecd0c3207840f18ed71cee3ba401884550e1a18fc334892925f60ffc26d813d01fa3b1aa82c35506ce091477686631daa3bc43a195052cbf3bc4776860f06aa0d9c1228ed502b20d740ad8ed104ea09444f3821d1d9a066c99980271db60fb476e805d087643da4f3c15902b6279c4f28026aa0b183c37b815902b6067401383eb1db65414b2f9661843a3b32a82c15b02b24ccc76d863b033a598401383ed1dba10ec3348e77125a00c40299504acc3010c73b8ec7027a078476b565f87da3b7421d84c713e91aa635486b30c1559761f883ed0a5d596e316862b09fd596641983950b4e58d497e876b2c91595e3ea86930af959560cf819d04e5594e2d0807d00ea15f41ab816caca34bbc01e9610ac9f044c08b8026ac9b133c280562585ce5892b25c20d04f1592635886a70c15591e1db85c1023205eab22c5ad0b5e3752b21c47108d219449845641876e04540bb563f8ce6119e2138466ac7b15cc2b68530ac7749248a3843d24c5505639294149853168441a87732c692d4e614818716a558e62c587630fc64e04b1952a3a54619a2b1bc68f08f158d61ca87eaac67133429e84ecac630a0cb17c6d524292d4e5a98da4abb3169caec56118b4e5842b0fc3730502587ab16c5a7072a20cc3f5562b8566034ab14c6630f81589e2d3839510664bf2b12c6330379588e33e87c2ac430ef413dc7930b7e200a13bc27b06b609da488c5832ad62442b0fc201044958763729614ac3707349fc8274ac3318a40de56178b7620a4b0ac3bd1009584e04e92eeac230e540b5560f872a4bbc24d83deac1b02740b4560b8532030c13c5609901e56dab03c303115e228a701c5991c0558161d78274ab4320c41c485992b421faab01c38925f9580614182010d42021411255cbab96256aaffc6d52bfb0eac2db87f8abf716ec2ed55f9876620941ec5591875e0a741ea49418d3a12cc4a0487386fa55e43b1887312c2576a701c83d25f938061d683d49a03163c3f04c9f850656425d4c7572a912d4e6148b532be22ea4afa8809106e210c4158c9f0312380264fc3870312327c7018e0506fe1a7c1d585b706820abc1ea83af1a021b543fc8967120a255caee87e1010215fc0b655f7867a0f625d4cc292ada2ea2afac2af27692ea60c08189175157ce3ca8802abe32104af7c2b5276957b61c39576abd72104abb42cd859a0582af4c5952ae1579e24585570ba1579644b885502c1578e41d95e185620f72aefc6330c5e1fba97bc09d25ed0a7e1d7829f07b5156e16c88a3115622f4477855b09d9577610082830449576e351858f0fc557661ca92fcabaf16ec41485daabab163c48855d38ec656aaae8c5b90bb9573e41a87ecab9b18aca0a55cb91ee13b2426c84d11c957261d087f6aae72104ab955c786f61d8c3ef4b5396a630a228dd5650a35571641b83dcab8712fc2cb85d8811b025c04655c18daa1fe2046c08d004d56fe15281af03e556f63b995b2ab7715b4253485790ae23f20e9c1d3063556e634e95b7879e4b0c3f055b5a5f20c12ad9c393106a56c62cc87eaab5f558c24255a5907e5692416c82d2b4956b62dd88230bb556ae1bd92e90fbd56a637283bd04ea018413c55a38722568aad3c5bb0bb1037e26980de907320e4ad2c4c90bbd568e2cd9560ab430ecc2dd83d90f56200a38fc71f0fb5567e0d782eaab3b133c297559b81364bbaaccc09b02cd565e2ef834d89920d32acac5992ae1521ea4384a6ab27018401355918daa) (ReplayFast.packedGroup 6 0x55c5ec815516d2131451040e39d2e011473f821f02aa057c5b5408392662184014808305e23b7432b84611dd21c3430784bb01c64cac9918929086a19b225dc0431d8e04fc77244619266020c1788edd0cae2184014857b02b215a40ad9329094e3b8438884612666010c76d96771d8e186422783fd11ae23c425d93092c9a3b942e484e11dfa1ca470e446181063b84388886100525984766861b08c2038a178c08310c20bc42238ee485e300a4029806f10b64bec99582f11d9a186c07142f182b2056c99980431419038eb30936f1d99020e499886100520d541b382450106034c178805301c6138c78d966b049609c47e8864b039253a4443843d2656410c0d480471f49138e029870d0c1e112431f950281c7014c1f2821f005201c4271889f2086011c0228fa51e92065c0d4887910fa002c43380e3010d227e21e893689c71c3430784490c7e4ef4a8642f180520bc410f90650e1a138c443889f0516092c50480451e7e59ac788944d1f86049c09e865926223dc45b2c311203928262bd8569095240d42418455195e131c64c44e38c1e15ec0ac85710ad215dc0ad92fb265606a4a409333206a120c22a83fc85e3087c2bd81550ad2056c0ab8657264610d422f84a909c6282405f8271098a0bc42418b6917b228860c28cac85e3410c1788fbe9413087c7868f1b09061c342638cae89c724dc821870d29b25432230c87d11420a2c125966b01990bc6028864129d1020e10f893310c200a41aa8367048a15ec0aa856906c628840d181970c36537c43c8f0b1412129c23083e500a6552c21e84432072422c02282f11e860b5c5b28c750106038c00544619e1600a42308435019a54d427144618c36537c440885f10fa219c10f954b2a1a001c04484812cee3c5482d84612a692826510861b29be220442f893310c200a40ad8157265231dcaa5950d00a601447888a091f8531de395856906aa3c2c3f7821f06ce0914271843d088e40fc84f804518ee3d14853813d0f72408a63bc70f0fb2333a271c355043e0d9c122907103460d542b483630aee41842299035008a0bc479f850305ae138c63b4f0b8c36537c43e8867043e00a41aa8367048a0d747db8089000e01c4aa5843520ae1cac3d987b707ae4d5c2238149203a54d47855357a04650248535057886a0334a9a9033a066416c22c9060a067110c223907c9f6f186c014835506ce09142409057008a3edc21a846508c2552c029905a9f6f120410f8f591e8604fc83e4f5988f64d241aa857106ba1cac3d987b70ef61ea49ab83d710063edc7ac90330e1e333c64a880f19a13d66a0482d11eb1415e241821f06aa0d74b3b872b0f661edc1eb9057203250263878cb187923252510c21f10c20d541b382450af605642b4815b144232c49998043036a07bc25494090906406409e8f3aaa0b15a42bb9504a81305545b48c750ad215dca04950581d6140465454099e761a0464c84531e893d463b180eb1ea13ede63d869d18f932c610f835506ce09142b4857703e61edc3f78fb1196211ec2418f970d0201142819348996315ec2b48cb109520114796813f1f4132c665887d90f723eda97fc8d500dd288649980c91427056c0ab8a0984e202fa49bc48325fd24d649b88d907f924ce4c0824b10c224d47598e770dfe087c145889f12664cac35281a913eb3a5c0238e86926b0d9c1ae898104ea09e41258861005224d4b3089f50c364dbc43e88a105161c3437f8711215e3bc484394e720da014caa58447213524d61b3835d130209d413c88610086056c0ac9333049600a40ab893514121bfc5108a13043e0a2c44f89330d4a3cec093813d1f273db480c8a3186224f82509cedb087a284a510c6ff02b60564999806f10b6217497d88a1144128261258ef12096087c0f190af0e1a11549c9493582b605649998a0912692886145821f141b3b6c76386192a5e3b9249ac15b02b24ccc50681e1126a04f40a48f44926b1bfc3428ed72032087c2418934941b3d3409e81e120592826029843514262834504906c942710d45048edc941b1bfc10f828b113e24cc35290351413197c21749f5acc23b347d686ff0516227c49986a51f2e011479689b182b2055c09e81271f263d74188811a9303056c0ab80bf019125f605f932e90c30d541b382450af605641ae856902b628c44be819b03464ccc430802709520fb4b3a8981043e27d47788edb1dba3b44b2f82750dfe09447748a2d0cfe39dc21e8a1e93030fb42b4857b09520d9c0aa835d1dda42e48239069136209d47ea8251144202144c049b18c8600d40f18eaf215610f4029806f0e0a507ca3b497d94620d541b3824502b215c41ae856902b6599ca0496612cf259cc13a819d004e0facb34967712fa3bc437f8a092a0a3ba439e8efd100a4bf45098a0d0fe61f6477c87a91de925f60aa897d02ae26c4241967b0992061450156699dda59a47d45673acc2279c0ad8157017e05640ad9671033a59cab3dc3eb14121bfc8255661acf659847765409acce28c41aa8367048a15ec0ac835d0ad2056c25483eb004e067413a966b2ce2279cb3d94091dd959ee10d821f1f5159c6b388253049e3f62b38c57b0ae215a42bb8f0504a24cbab35c15b02ae02fab33ca3106aa0d9c122857b02b20d742b4815b02ae401c76a900b1f1e599c11084a907d6)))) (q (q (ReplayFast.packedGroup 6 0x1e7632a83ed2612182c3ce86ea9583424c0ad8159033642dc55a906507da4c7255ac0532712506251fc7252821264632680490d1a1c941aa8367047e41e42b8835d147e3bf42bb864d02b605641aa8367047e4ccc024862f03361c94346856906c61ecc27f87590c161bac00a87b306ce207c96a8990947f0124346872506aa0d9c11f862f20f2056c0ac9333033615a41b185770f5a1ec43d484ff0fd6422c013899118ee0bb24c8c15902aa040c3408ab5158228fc7a88990a11719340cd80152839420e3a7835506ce08fc83c8eab0d02057a83cc15b02b24ccc21a946916ca3a6c74b8f2188723a925b2cb65087a114c8304b65a06a111c81f474f80920d9c0ac835502b61d3c5b28f2120f24ccc11f8eeca0f310d4a348aad1d3610ec74b4f218e9e3c8474f84571d493c86790874e9f533ea422a845b20713ea674f844d1d2d3c8622e845b20f92d963a7843505e22d94790845d08923b9478b866320e13c5e2bd85710ad215dca408f1720d93c865b282f11cee3acc7438f178e0a18ec30a96632a452d963a7815902b64ccc5b28e9708a23a925b2c15b02b24ccc556c45d08aa40fa497c36706ba056c0ab80bf263e10ba3a7c2f10e9e3ea478b8ee5005624bc5b2905715592d967d4874f1e2e056c0ac819b07da009c02181371e892ab6015815b02b24ccc0ab906d206a511c3098929125a4bec42f83ff00de136c028804f18ee3f0c7b88f3f023604f45b2492f80921d3c7d48aad1e2e24bc83c815b02b24ccc0cd866320c20fb4a3480271e42010c811813d1e8941e6346862f033615c41ae906107da195c30593090dd61e74401492f8e9e3c5c0ad8159266640fc7d4874f1dca00ac4974eed8c5a3bb278bc2f11f521d3c7728f171f4141c698981f6a08f11ac5a94fb78056415a556c2f11f521d3c37b8fb71dca00ac8238aad20ae198c2bd85710ad215dca4095432a1e0144026804f20da3f0c7888f7128da0c440fe5069a06a3f547cb4aad8056198c2bd81590ad2056c99984a308d62ab481a90578c7e4e2a556c02b155a416c31f8053200d2ab60cd815902aa056c23f9471155a2e8c31f8027036a010c6a280e51e7d411e7d482f10e9e3edc77286630af605640aa85690aee056c1f6907d1e2e3e840cd9333004e40fc2518471008611fc2808f451746039c6f24f17aa86543c028804d21363f345098f16a00f541ca3b4fd580a6546a7dbc157098e2d4a7d4c74f1d493d6602e90f69e9701c44354efd90061baa3a7c2f102b2056c3a781451cee3a5c9998e872a46543c9958eb31252056c0ac93331d0e185433693cd0e2a3a6c77e8e9e9e430124317819b0d1a0d8c2bb8a0d08da195c30594430f6a1d62785c04527a93bf622f94689ddb125ca0a474f85e21d3c0244ec79d8e196432a8fe09d8f430c32e8fd8999f014c212474f828a1d3a63bc15902aa010c07e474f98ee39dc7498ccf0c7218f43208ebb1d160c4c98881e104963a1c10d95232726220446c874e999f00d4309815902aa19aca3089291cfe4bec99583ff0a6a554c26d8eb71d0e0b8c021810298ef184c0ac815518ee19aca30892925f64cac0a48e771cfe00d4aa983ff0a6a3a1c26d8eb700860b9c0814c778c7218ec31e8ccf125231dc0a4866d0d1a3aec37b871327523afa667c6410c7e05640ad92fb2656234c0a48e771d363a2c73f9553033a3a1c02183ed004d31de0a48eb28e9f190431f863d0c7618e430986f70e2631dc3a78eb31d76510c75f474f8062503c1fe847b0e9e42fc865944321991d3e315874f218650fc867474f8c561d3c3d390c71fca32a6346939a98ef0fb474d907520f2503c3d390709443066c0ce81f4941b0fac1f6846c941305640aa85690aee03f4a5580fa93eb3fbc7fb889f8c5a227a49bc6130c2a3fbc0238f8e926718f4335489f892e1052430c9d703062a4a394c45310b6216497d9371281e506480887a9202919963c5966f0eb112ee2fc86ca85e33a3c0a28ffc81c704fc79940838d921dcc281404990c2020c02480e31fdd03e637c866681c73a3c02280e28093020c76a900710c201241108f8f00863a3c071cf33027e3ff2024c5690af60fcc25480831daa401c241886106aa0d9c12280490086038c0da8c7481c73ccc0aa8b6907e65412024c5690af60fcc25480831daa401c241886100520d541b382451f1e012417880e301f20b8c654901109be3ff2178ce8f1f1e120c30c81a9110207f446c83fd086a10f49938ff281c7120c30c815501fe136c20088db109e06a2041c08301c63aba0afc15716a5038e041886102be411c0148eed05e23ea402180e285e3554c440885f097642ac178906900a610f403744bbaaa6220442f84552a1a01bca878f2100a242e4b3582711fa90bc6aa9888111b2217ca1e950d28fe3c84a73908282bf011475780e39e9604fc84b408386aa0d9c12288611266020c73b821f1d4a034c0af94691d36038c24189f51d2e186c02281a9265624a41788eab0e1a18fc222866885e311ec2b4857726923d6428140e3810624cc430835506ce091473b815f28d23a6c752821f05e2038a230c07101110bc62bd856907e610e42548c9882bf21840418e7701a615ec2b482f107e6120c254815e85e310d44fa8e970c36119422f8eab1d361c3431f86650351057e041835506ce091473b80d3043e) (ReplayFast.packedGroup 6 0x40d47768f16a8ff11242239092a8ef3c041328faca8e3422c7f99001201618ec9c54aad809201a455681f6a8db117c44f4f75a00211547f74aad86ba0124031836700d209cc033804b1d5e3dd4a04943d155a402c7f78fbb1e12400476a845529d52ab6556946d1e463c6c78294971e1951b69cb885910be1bcc496943f128653ec857543f9fa23f64a238fbea87b117c9de54098d1a195c39286ee955b3abc21a93bd155a0bc617890429eeb0124770c0630199002e78a8f751dc23f1c9cb802b00e2093c0055397aa1a4e5a9dec49726594ea63468721283906b60d68fba9ebb0fac7d0819d02b2056c022802700ca04cc7ae5399831206045de539782563b2a9c4c65928214d6e1aa85690d921b1c31587eaa6af05640ad86030c0a009a98fc6550ddd4c7621a806ea12f092c98e4eafa12e0514757531d8de60722005c00b10b14c4e0ac815b033a01a401345eb8c4200ec0e2d39726dd043e2269470815b020425680ca8017066443486f30392071405685eb021e002a867c18d0302306a866c0632cd5432e00680bea187183c33450079f52401c81c50b99fee421c9fa8fc6a157164c1c087e0a11740042248ff29cef2724542818b15dd321e0c089bc98c722544674321888653c2146d0ab0cfa01248458e7b00c23a2c02f8e8321560c840f78e9305f239dc747828d1d5e087c1aa8367048a0d8c1ae831b016e318c643828507aa31fa190c049211639ec03090ab051a3abc73b80631d363a2c02f8e831d0e07cc0d488790de6503418087b11d750a368558049211639ec03180611d16017c747836706ba0a3485c8eb304ea094438383210f5a3afa85cd0ab0092422c85c8e7aa17f510c082428da15601248458e7b00c63a6c0308e8b0c96017c7418e771d1e012c2b8835d06c615dc85f821b1d0e07bc749831b05f20a343908ea50a5e143c6ce428d9d163a3c1b3835d1d6609d4128828d19da0f243998ebea17f42ac024908b1cf601847458e8f0096227475990b98c9a1a3405b9394913b094444e93f4a157034c024908b1cf601847458e8f1cee42fc1288eb304963aac02f8e8300c63a6c1b3835502ae42e41228eaf043e1c3486190ab16a5431e99681f6a18705540ab84c7098a2f8c5b88185199142e674d90b90d1a1c9449286ef0caa3aea85fce7b00c23a2c75580631d36192c02f8e830096072444688e12172514475250b99d3642ae2228ea486433a0c7458e9b0ae20d741b185771d760c8429b8515060233a284fd32d092e0912845c0ab0191420e3c9852c9ea300ec3108f512aa541f61e48a7ca0f320dc1ed4f51a5e60ff2790c0e92c713b6e2bd85710ad215dc76e821b290133667c4824f1e0132c67c4944d1f49318640f87ea97a7192c9c5486786aa15a443381f296c701bc42d92fb16c5012602480d292fb15ec1b3857106ba15a42bb815b02ae09d44be44b98e1212e25b1cac107f92356015806e87f723541fd4ac18bc64e2a516c76b0fd5279e3b587589303260481f844f20f92606229845920711e7680c8149207d1d767a281491e6d1d3e037939927e9141e09f8fcc80931d3c0248eab028a424a178c453212506b67688fd91f863d2c782404980920322041c02b00623b6a024c35506ce012411f879d02b60d9c1ae8157017e078c13a40498f3a012404181ad0d020d9c1ae898105e209e2230cc9316ce06145eb44018c864e2a178c15729ce2d945a940838e6a188c2b48577092e1194aad8083082106b63ce8eb31cee0bc41b3835d035a3a2c13a86452cd64d6c73d41ad85e21e7402486230e6a39dc0d686c90d8a1a0c0ad81590c0a180c01384011d6607a473b82f103c63a1c10d87b316c5100674b8eb306ce0d7423084011cf609e41298506880311eca738e9b0c8607a40f18e931d6e187401a83e306aa0d8c74382eb032e086c16994df18fa21e4440884b11b21d7420045079d6e0d541b181e303d23a1c74982eb04360b4c63044619d2e3adc30e8eb306ce0d541ae856906c615dc745827504a259ac73d805508c2010c0f78e7f0a0e0bb44f38e9288c33a2c74394df25724fd20d6ce971d660d9c1ae81ad03c609d40f7873503c63a2c1288a1b0fca118250dce9306aa0d7475f83d70e0e0f2467d44619d26066c74b83550ad215dc75b87eb08c2010c0da8e7f0a0e279e273887d85aa3362230c73502b2056c01389e7145a0a1c41b8a1a835b3acc43e87350c463a1c230847b0d8e1a0c310821b032e1f5c01a83e306aa0d8caa9887903d23a4c5b187e515823adc175884b05a6190c0d68e9b07ea118c6394b639d260d541ae8ebf07ae1c1c6584ac18fca3adc3a587ad1d7521f6743821b1d660d9c0aa835d02ae3a2c13a82512aa62f4c5b1887d1142060c14444618c421184a6f48678f721edc3f544618c42086c01a887d1102219c46c846107fa39eca738f211d351e76024868d0e4a1e747a88ac09d9b00bc0158ecc9ea3188c362864d06aa15c41ae85690dd6207c3f587a910052b06024879d1dda1d3c1788ee91d56410c0158ac11f4a554c310888110be3d44aa5950d00a23c6c5098fd09ea310d421e946920c92b0683c862f1582505277ec0432c492b060ab84bd16a52646379893b1e351e76024874f06ce0d5411f908313223ba434687250c5e41e40ad8159266600ac0cd815715821e7463bc46d16a5)) (q (ReplayFast.packedGroup 6 0x56c1f9875d10f60034025806304e6250c24d94090152084c11d806f0bd63e3c66c8cb092873fdc4a18fc690f71d743378003015e3abc43d8ec59d963f1c0288ec49d970d9c1ae9409018609ca762cecb0c823b14a7489439e2a54ec4a14ec59d5e0d9c1ae8ec49d973abc1b3835d1f763fdc02886411d8b5024a74827290f71d7430983f30cde000c1f680af10f63eec7fb80511d8a00fc0fb4ec59d5e126c0ac815502b6009c054819b042617ac7c7487b936259c443d804d00de32c642c885f0de624b4a3c943e90f73c1443d8a1380a243da4d8c0ab10f6030c31d87051f8e0144803475d815e000c1f69313007e00f432f80690c2619bc757875d026e3ccc7968f43288e126c7a6868d14261c9477f804d126617ac7aa821328864d6a43dc57b0ae215a42bb932f0186421a3aec00d02ae24a449692fb2656217c1ff806f009e21ec7958a310eb921ee43d89b0955b055c7cb8f3b0c2a412c31d866912524cac9b281271f2521ee07481aa8cdf19bc0578041095a055c2388b528cdf19bc00183ed015e3abc0ac815b262621ec23d849f155a32c4037885b10b24bec3798ecb26d23e5c7df819b1286009c0318ed0996305640ad804b00a2009c0cd8f88955b000c1f6931311a7068c0fb487b80060fb498980af1d5e05540ad80a9047607da337c00307da02bc757815502b600a4018802f005a1d3c989871510d2127c054821304763e2433793931da2092c86648699f2e3cec317823b037a0b7c0fd4003815e3abc0ab800310d221ec0148031005e00b476288d3095a2ab40aa815b015208ec77c8f9691a73abc0aa815b10d63ba4054823b1f2e3cb4316841909fa3e847ae8fb119624e344a5487b9dea234c82b8eaf02aa056c82d849b018602a47888213047601347cd806f10f6246a77acef5095a3abc77cc46f09393bd62568157208d234e757868d012e026446949378e2a3f52469c03f007a01040ab88d310b601bc0298051009e3cfc7e18f71027a28c480e48d39d5e4cac4698f3b20d23e5c37b861503561b1c16b862b209d234e97d90571e7e234c83048699d5e05540ad8ff300a61d3c037885b10be4bec995892d10d23b2c054893727993b2e23d849b093e3fdc9b48fee90d33abc109823b12363e3a3a7c15502b621a2001c0af02b205540ab874f033a3b2c001905720da18ec3828ef5288e184c494892d25f6217c1ff806f09b6012c0278f7102360c4480e813d26c23cfa77aceaf02b2056c81a83eb0082009c762804b2a313bb610980a89dd321ac0aa815b1da202a40618edb84761422435c49b093e40e2001c19d1d5e05640aa815b000200a40018031005e00b476d87051d8a21ac7688061004e0fac8348f3b04765894054904f0936184421190389d8b15ec0aa85710ad215dc0ad94811d8a40d276dc15502b6412c7628fac9da305540ad8f0d1d8a3c02765c0af1d5e05540ad947110d300a4765474f815e3abc0aa815b0e9e014432088691fe6402c4a98f0912fa4e2c765c031005e3fbc7c78ec5893e39c611d80a892fb0144006802929d121a63a78051015e02040a588691ce23b140068029007e01bc7d6825512f93b164348e7100a20204757814b02aa056c762849b0152030c11d8f231f5a00bc12a806e9d8b21a48368eaf02aa056c0ab90870e2a3f547d6823b01522ab65a9849f08d521a63208051271d1d3e0578eaf02aa056c7dd8fc31fb2014c3828fd51f1218bc11d803f03f606f405482e109363f747e38611084502be757804900962ab4057806100be21a476d874f1d8a3b447e18f61005618fc037885926e251447e64ec5809202bc03088691d5e2ab476d874f00be3ba40158ed51dba3b2c7628ef11eb204c43088ed70f563bd2774c6410092012c03788590de651e4774825127163fca774c641271641b23a7c049009640047748fd1215e00ac3a74869955a3abc4348edb9dda51fc76d906490d302bc4348eaf0d1a012402f8061155a012c77c8fb71dba3f0c7b8802b00de2164379947927ba092c98f90749f6f01240258aad015e018402f8eaf0d1a21a477c8fb71d8a02dc98f4ef9a0ca3ba47e88f7b0056192c492806f216e216484b931e9d8b3ba47658ed11df2112449248699d5e1c9406941d78056116ca8e40af955a01240258eaf03ae3b148328ff31e223b740388edb2a1a216442f86f310d224b4a268fc3015e092c129906d0cb250443929354a7f74e5c8458104a72f15c41ae83630aee1d643f28802a6ab3fcca4d905a9db7116c82d843508aa4ef481a4ec58092012c76d84490c7e4d5403294ef0c7e112476293fb272d4d56224946b00563b5476293551da151ae22490569e97184c1fe4edb8092012c8008ee91e3600aca3f806f10b21bcc76d8f7b00ca3f44325893a9db73abc8008f1b1dd20124a3f8f4b215e1a34025802b00de21649b881d70c5e2ab400e8107124601ac85b865927363b6c125878b0de9422e34687fd0e461bb276dd47f009600ac037885910d251aa0ebcaad0092012c7578ecd1dda01bc42d932b03ae3b6a78bc1cf04e53b6e8328ff31db6246c7cd41d79d9a3abc5568eed20ae01240fb81d700ca012c7668eaf155a3bb4037885926e2216c995801b20023e947748f1b1ef6554caa58f4b1246410c30f90af216e24c649890b29ddb4e74845947f20ca3b7422d845520b6) (q (ReplayFast.packedGroup 6 0x5540ad81ad05e20954232849b018602a4109823b00de21649b894770bd63c34132904a84ab0bc40d68053014a000c12a81e30e5201bc42c937128ee014c037885b25f63abc0aa815b271621ac3218213015211ec24f94f520951ca60ce841b02b2056c030802707d611a455842f1835a3abc00186230d1a1c8417886c30d8a11ec24f821304761d3c0298b631f2d0bc6001864d1d5e1c8434681ad00a6106c311836706ba0bc4037885b10b2217499586f311421bbc125954d0e5209cc9cd868115611d3e029806f10b64cac560936e8e53092c75780a501c6030c1388729042608ec1448f89079a4dbc7f2861f0fca3f72394c15716a605540ad80a9093e11a2178c64d0e421a34303860905e1199634683550ad24e5c3fe8104835b01247578003035a199402f80610036188c326801d0d1a182c390805300de21649b886f30dde1bac125954d1ec2248c3c58fe08ccb1934346872106ce0d749b680490036188c326801d0d1a182c39083630aee19943ac876b03c64e7436246658036188c326801d275106b6029806f10b24dc437980e3000619940d6938b0bc6190c778954b03c651da332c04900c209520d6c41b035a59c4aa6425597a609520afc01b003a188c34687210c9a182c375857106ba0d8c2bb866481c73abc071815e8cdf0ff4979936e81c71ca475780a501c63fcc33780030c463ff423483eb0e9e012476a801b005653c455a900b202a1a34390864d28391d3e75780a501c63fcc3378053000605540ad874f093e02a4109823b1f1e01bc55a885b202a4cac9b7861f0f524042394ceaf014a038c7f9866f000611947f78ffd00623fcc029872900dd057e05280e31fe619bc0af446588ca227a337c435087a110c4fa40e39ffa038c033866e81c70fb4052931300063abc0ac815b0092009ca1080e28cdf04cc7b2450788f63bb2071c19b03e63ff450480e2814b00340248041014a3fbc28384531ff9141e0068049007a0294799803f1f1e01047f780030a0e07a47f494d51ff9141e052800d009201047f7803f1f1e188401e8f3300523eec028806f10b64beca978ffc82971944006804900260054311868d0e4219ba052c00d009200f4014800302960294283875d03d2234c498813d001a012401e802908023d32498c4012059234e79f813d203921ae42d885926564dc49d085e30c864dbc7d6486988d22d4a3aec00d009201045b2450780060294329800d0092005475786230d1a1c84283939a814b02940a5800d0092004c00a8eaf0006188c3ae800d009201047df8fc3087a00a412ac4011fb1029600680490082052c5b281bf007e3abc001862304aa1a34390886701491d7634687210c9a19be3058507814a1a34009801505e30d542b486eb217e4e5a12ac02900a201bc42c86f326e24fd49d1906c829700340248003029606fc05780510ca200fc01e804100523abc4c0894304aa3cb403785eb10b6216410992fb0de653d49fa847b28623d3212ac0411302014401f80291d5e01bc42d885925f61bcc9fa82552a5e0ff47d0909b08f617ac109943084ab00fc75785e30c4207247d6824b0026005431183550ad21a34390860b0dda4fec052c6c3014a1b120a5c003029609540f4813f027a408a12ac003001a01240a5803d1e8a05240f48f3682970034024803d0a0e3cc2057c00d009200fc0ac85710aee055c99f81f30f620ce408d853080073abc0578003086a12747ba814b0892116c22a8fa910d640d412a800d007e41c212ac3ed1d5e05540ad931301523efc0618213047619047868f97127600bc95c891a8297000c0578eaf086a12741784003815e000c800814b208600c43378fd10eba419412a864b00a201bc4be899110b10956001866f1fa2014405790010296410c0188eaf04aa01bc7d2885b0c5e08ec0de92fb03f60b7c1708f49293242ca3aec0030cde3f4402880af2002052c82180311d5e05540ad875d001a018c12a8f1b00de3e9442d885904764bec37980a9281611eca44475d87da000c057815902b61d747d2819b007e009a3aec8d30cdf000c057900102ae1d741f69313007a3d2409e866f204e013c5188f7a8cdf000c05790010296410c3ae83ed262600fc7d28621007a19bc7a4475d82963abc0aa815b02ae41943ae8fa5047600fc054849b208d1d76029814b2086095401e8f490c42014c337c03100de216c97d94d1212509560a590430c4200c40aa815b00de17ac42d821325f64a54054414b9d5e05640aa815b07d6010424f849d0152084c11d8fa5005e052c7e8819d2626009c832804b00c201940378f1b1ef6216c42c932b26e24dbc13289230c3e42bc85b8ec71261052e017805100de216c42c932b0de64dbc2f1893b03923c6c12580c3219a11ba001c0af1d5e05540ad800307da19bc0a58029006200bc016931310d621a4054887b1db5052e3378003015e3abc3ae814b04aa3b141f69313008200f44a1cf3b027e40fa12ac0af00061d741f682552626010401e803f1fde412c3828aac84ab02bc001866f0eba052c757815902b60954999887b0a12421c7fb8fc70c2a284a12acfef1f7e26c4028825500dd21ee31694fe84ab3fbcb388cb082973abc4358081029605540ad800d009601a403180a9128608eca368f9700de39a47df82551e191d763378003015e3abc1b3815506ba) (ReplayFast.packedGroup 6 0x4acc5a945e584ea09e403a95928b930e2c2e445e387160cfc0d785c9ab1a567a2bdc0612775141e2d2816c89c31b041ef4469877a1b9440044638f22506a1b1c3bf0b864d7c40186e1283505fe1df817e861300fc11d81bc860f18fc30993cd006224a449392fb26e20ffc29e8cce85e30c241a38306851b1a1436c41dd83ba05ea145c0d70ea50a26028947884ab184ca5c940e849f0114a5e41ad8c1e519a0b9c6570dd5057e16b81aa82b7125c364414ba8c60722071c2f9039502be24b86c28107017c05f400381c6000c068404b84260a2a001c0e300060a34757836706ba012c057827304f21c940a58eab02b63a6c1f6931310f651a40418e9682b7000c0a58eab01c60d74057965500963a941468157083611140ad804118ed056e0ac815b02ae009c5068b5282973abc071836706ba02bc13c87250d1a09cc0258003051a126c752836b0af605642b885770c46078ca7e932928621b0c7438e971d36084c01d84392996136c26f84e11d6e39fc3ba8162815f012c07180031d5e02bc0a587350ca6078ca0881e91d260a34a7e8e971d0e067473d8ea51d1e05640ad8eb304a6286c0af8e9b0872289ca6a8027007a39fa0afce9329fa3a5c75283550ad20d8c2bb83ed262600f43d98e7f0a020ba475b84e110f9052e057819d0096000c0718e7b1d4a3a3c1468eaf1d56052c75982530e0a18ec0af8e9b07da4c4c43d803d1d2e39fc228947a82bf05640ad841b088a289c67f8027008211b20a5c0af1d5e196451f40af8096000c0718e7b1d4a3a3c7578e8b049e01540578e9b2a9a2234470814b1d5611144a994051d663aec39294528297000c7578ea50096038c73d8e8b00aa02bc74d828d0e6a53f474b843912a652d475940af9d160a3424d8e8f10f63b2c74b8eb3029602bc755414b8c26114487b40af87da05640ad86230e6a02bc9ab80270d86066c433404b80060a34757849b01c63a94747836702aa0d740ad801d001a012c054821304763a1c0a58435093a3a5c21c845100163a6c755887926261bcc745827327ea0954759414b80060a34757800d02b6126c0aa80a9047600740ab8b53098e052c74d931308c607da0a5c0e306ce0d7478b8eaf00063a3c0718e7b0296012c752815f00ca3a2c4a9954d1d66223434688e1263e501475d415f88363a942b8857702ae3a0c297850f02e62fca0a5c24b04a6093c75993891d15038e001828d0186000c07180631d363a9402f8e830a1e0184745864b0ae215dc297804b1d1e3abc2b48e9f087e4d14a6689251d66238c4708ebb111e24b432a954d123a092c749908b0f56175c75f8eb70b92252c6fd86811d55038e0018ea5051a3abc2b8856902ae030c74f85d90b96057c74b844b16a611a423883ed02ae3a9474b844b16a6172c0ac815502b619fc0718e971d4a3a3c14685690aee00f40a58e7f0a023acc27087091ca9057e0ac815502b6055c1f5804101c7009c4d0818113ad029631080a4819b027c36140a5807619ba041c003051a030c73d86131d5e126c747843506ce0d74014803d007e025c73f8e870d92020c75b862b0fca505475f8eb304f21c4c1298d188107526416b94d2801700ec310936e80073abc00180a50016020c5b284652065020e041804900c60334001800b014a020c02480671d5e119432884350ae215dc07187b10a6210aa071c0e308a61e72071cf770262408a041c00b086a000c041804b264d020e00584351d5e1274001808329ce2602041ceaf07da0294989800306ce0d741398255001610d400194f9001610d4757849d1302002c21a8eaf093a0fb405293130006038c0aa815b093602a4109823b03e61ee40af84531f9a426c041889c82bf04ac7b64083a1361c1c853400b8006055c005808308c62d4a005c00b0107020c0a290608017002c07180a500063abc1f6931328420bc40af8507035a051481f41ad87da4c4c0ad8159004e066c0d681550ae215a40ab803100de216c42e92fb114253a486685e3049617641fe847b0152084c14483c31ced06b60d68fbe8a0f01440a28fcc82bf0fb4052931302be01440268f0482bf0d741f680a526260d9c13980e302b60564178802703364d5c00580031d5e5084328939502bd06b60aa815b1f1206b428385ea85e3002c0018eaf28420fb4052931301c60d9c0aa835d02b6012c033806304e60954b38815f047607bc054847b0cca00c4037885b10b24bec379893907fa42e417885e30f6607247f28fd90bca1c5c36d46659eda04c480c42f180620ff42f1861d03923f7212ac651282d057e12a815f207242e4018953a84ab05540ad8fad209600bc2f5806f0426216c05492fb29ed057e0aa815b0e12057c10980a908f606b49fa94e3111106b67c48fbf005e4bfca7a415f913a3e242f58fbe8017012477080a501c6020c024800b02be012c00d801d1d5e000c3118edd005601bc42c86f3019a01847e193f520da1a34390864d04a9002e025801d20b64c4c03380630015057e23d80491dc20124025808301c6000c7578edd02be00ac037885d11e212e48364083800606b401580831d9a07bc77281491dad020e0d6802f010605147d042558dd61b0c332860a81073abc00180a5035a020c20d815502b6055c11d80a9093e21a2041c02f006205540ad846501063e5c24d8e70835b014c05280031d5e))))) (q (q (q (ReplayFast.packedGroup 6 0x1da85fc9570fba088e4828849059e088a823c5530fc13abe975868d208d39864b193369c4f0d041ec4cc9999238a466586a11cc13326664869d1d5d33267138cc889c30e4c2704a2d872628b285cc1b3047d42de1c9836ca16706cc12150af8cfa07ea853c79327e1426e3ca8806a12f0c9c182508b870a0a8cac44877874621da843c2c5063941d63e1945d0f8941c62ff86050dd541b63b1858b01d256aa834c3412b891fee2d987fa9c030ce41c282a31c0141960748bc4a0b70dec50d50578ebe24827d6cfad1655408e41b9022a09f167cab74ff386960adc7f9504b9c8e345c36a8e42a08f17bc3765043870a4eb281fc10d1fdd40e6161831ea06b0e6c1d08da2a0670ce418e46bd8b461af2816c2b128651af635e87710fcd1e8e1dc87a287bf168c1ef87eb0d5a1af4a625027875a408e19a83d6a03b194430550198ee61f9a80ac81f1e2d40461588728982f0ac460b500b8d0207ea803c82b10053fde1588335284509b64138f1680f709b403d4ff3863a06fc12f4fef874e1e149d887e49fd30a5c1ee426384c64fe27f2c59301d6574a7f0c7770c153f761f883eb09fd1fb61c787ec9fb30e3c17183d89fa30dcc1114bd38dce2f4a08ac11502fd3f3632c86ea9f8f003407e44898912558caea4fc387065642713c6a31c4d109e213846e8127083404994829f7f203c6664fbb821a04246274fb78c561b127d8c06504ed3eb6549880f16613ea60cf819d04e93e969e782269f4318bc36241d183a209da3fdc7850ff53e6e2fc86c49f2f4aacafe4f93822a04440134e038fa6380a630c38f0eea31827c7c59d26610b8e171886880f701eca8a4ef98b4e0554aec8ef90d1a4d7a7c4c775103e21a277ac4d70af93a0e1c680f31de9028e43e838d02aa169405186cd1d06284a08cc3b702313dee5698ad7004d3dd63bd85a11ee93dde1dc95f283a70edc0e94ab5857a2ad27bac0f725613d862c7869d0fc501de03b836c89170894a9888970aba23242454ed58c5e4baa426cf610fc1070e1d488991da907060e181c110993dc602f811a9edb20ac78b426187521b541304f6587624aca7b0c54d0ff13d7633e87489eb305344384f558dc22002796c64d1e590b8e17196109d17081c74546738ce61d0a77cc7cf0d824d7c2e186551df13d361d883d89e9319643764f458eb60baa7a1c4d50f1a1dbc1604f3f8cba1f0a79dc43b226d3cde0bd805f25653cce1c580f30142059a798c95525561f92796c64f100d0b6e16d836c9e570af43ca831c85e322cc17841bb83761722791c2a325513c8690592070df2482278dc4350cd5074e08a81d29e2f1e543604edb8b66250a14ac6b505291e6e29e92ac82331e6c08c831e8f071e043c192a283b70af476d92c70fa6076a78ac11702f13c462b888029e1b4e7c3b340618b860efc0304f098b864d7c360817b25661b3c3bf810701564afa3d1c7a3100d3c163ba962c9e030e3c4198ef09dff1ae4419866e83b70af496383b50faa076a1b1d35f0dba0d8a77cd2cf02093bd60da82e884bb02ac12e4ef18d6e0f7a776c6810f893ba60d08ac09dcb1b949af4ee18ac256ea76ec7d504160db276dc38b03761de41754ed79192122276ac55904bd3b4634f8201044507d633e82a7017b06bc0fa40bb817a02ea2d4c5a90af93b3607680f3004d3b2e1ce839f17e93b1eb27817a92a30e2c1b082db047d01864a8806129453b162f7942c9d7f0d841a982ea817702ec0134ebb82f64b440904eb79b36042c60842c185821d62759c1cd06392ca65938b290c153abe34f8cac9d3f163c2c98bb09d271e4c9a54e8b851e0902560c2bf004d289e2ce8403144e13fa3d0c7a115813a1e0e780bd04ed3a0e07680269cff01042384e7ba5be53041b64e71873e0e6c6084e55873a3952734c1af03ed39561cd8cea9c070b041b64d018082106266cc01f024132c6360931f26bd327e2e183bf100d31de2c5869f0fc12f4e374860a96c720647214ac18f3e182a42cc5a110b12ad61db836c955b07540fa4a3f912a587a518c3bb04f921f61c6887c944f15cc2504a1b8d3a34020edc60b0f1e076c18e47998d3e485a3c7c78f0f32182a509c38d02d528360d781fc852b0e2c14a81bb040e090236fc6df0dc6182a504c3a9193d13de2b984f6860f10ec183425588ba09524fac641218524be062892e93630554b29499180ca54fa211c4410845260631094da92fb18fca7249538876516a366c00f0d99250e1d495c08bc30ec42f047178b5a1c5a0d6c63b035924ee308893282bf187c0af493186f63c82491c38b2b3d247602895008f9b00eca65430b81b60c2a345c7cd0d1511ce1f384728fcb0e9c3f2466f871e19ba471c03b29e9238602e954c91a7162cae348c1871257e244fc453281d00e601c9498913b195ca93488f86fe576a444c3912ac121f62d095848db71664ad6464387624fb2184d2d926d5094e37f864304a61a1436d40a382aa028a16ec62f06110a2e16e828a849f18c4127487b87da4c4a435c3891c0521a62d39634886301a42184867808e4f1a42ec5bd0bb521660b5816d00ea4c2a3fec0f502dd1f962d988c08f3b16ec1dc88028ebb209c9af4559a5561fe43fa85590ea70bf445e474f86b60d3c15282408e5320ec97a47178a724ab236cc3b52aad1b062e183bf100519be3ba87e88ccb) (ReplayFast.packedGroup 6 0x3dcc22494c719d13e1e0a48f7899c715bc2ba852f0c72515c37989270bde07b43ea87cf1f0e33a4671828f05361b140988ead1d6a3ac407cc60f01f13e1e31c906720de3e1c9a0949d20f61e9c8394f879d3a367622e906299c718e4a2b86f3124e07b46748ce30dee36740988d9f9d5a11145624d9d8cda04c47564ce99d0a3df47c08449268252747c387a71f05338e671843527fd338e2b7835f19c633a475a90b1089252e2674c7d119d2367ca7b8d8699d31b546c194f71b39338e6718ce929ef143c562d09508923aa255bc1fb0cea066c1b2835f063607ec31494f70faa1f4c30b860b07da53ec340856f0aea0fb429b836506be0c6c3e88a61156e2b143c290311fc60be47c254fba9f63aa4831843d208153eea7d8e99088e40daa7dc43908a63a72a7bc7d50fa615bc3e8864f0f4a597430554f5a9ea4104226907ea9eb114422b903aa9e34d2c610cc21030e06045cd4c21984206345ad50c98e261c14864452b8cb614ac3d254ef831a2eb23edc75b0d321f6aa75c6570de953a680687031ff153963818ff50cae4032a71c6550de9185e3ea87d303360fac31a860a87f3185c26f847d07f1537e31f86411f89536e33686f70de153567e78fff289a3c62828c6130c224142a2dc38928b5534e10e936ea8bb517428154d1802e11e2a66c05728a9459e10e9166a9970ce4aa341dd86220772a62c61308764f32a60c38702cd4e86326865903ed0ff621b847d0c324e8400083fc829719040a554bd870a0aac1ed54b982f62d4aa5bc38f0b32573a803c3b3200d52ae2de83b102f54b161c592c51dba1bba891d1232956450aa5ac7ad0ed2050c0a39154a9574914229926ea247448c8aa843d24ad448e21c8447226924d604e84a48ed31ec43d691230f621eb40a292348c97192c3b446a5890600d449a86a4a9472064a4cc80b1b89439688d812f21c9525e89e86fb227d5226914921d08a6445a913c3bf02f5489691292270fb2488aa41c59509fd51fe8828439220d51ee88a8439222d43d6879843921e951e61c392fea8ef15cc2b284fe998333043518e1ca8e315ac2eb4fc780323f1aa35d25324ae1f649275467a29a45543ec9150a8c7165427f945d8ad6176a763c3b11d8d0c261b882870d3e0c22a2dc83d0fd551662ca92b0a883596c36187d5288140fe15c903ea8a70e2441e83daa88720dcb0153c78eea4f1aa1fc287079d50ee35b942ca57f20dc95f5433877a2002a18c651085550b64198fd08d5b1ab4a7653b38f9608049d98942a847234c3b195ca82eb0eac0ba522ba456115422491e49e570ccc79541f5867e07d2497d535125d1b360aa86cc8d7f0e4c35f4e9f8b0a3a7a0afc03702bd17861c285e0913b019c44e4fa986ce000c34c83550489221602e88848bcb3ea42f24559874e15629e1c05f278518960c78b60837718940dd5421a25211348a5536b86fe1f7a18fc34f063d4da69b4936aa83b005c00680a8961314fc2a28b08a83716bc2d885ad18a9505e1278ebea81f197c3054d01893e3402a05d1150876445a915d1eb087a47d2910d221087a48aaa04c8cd079d4fee9cb939da2524e748a553f9a21a441421d9106a79f15cc2b28502a78f0e3c3f753bb86b20d3c17553a383364e8a9d2c5a70fdd134e1c193a481e3134c07853b188aa491a55ac15715694ea6766816aa72f4e5c926843d24cd4e8e0cf8240a73f4e5c894939d887644e29cbc44908aa48ea9cac5830b0236ba9c9c69900053b9e996841126a618c417744e3a0c63b9c754909909c642529c6d38d08254e3e3138416a467151c2a08dc6a3a746bc919830123a54e361c680f30082059a9c5c38d1dd20bb4175819b1d994e260cd9458a6b7066c9ad42bf8132009a078c2bf01e112ee2f784baa6ff596c365536d993e0efca1d817aa6d726f40c28988a6d3062c0c88974a6c30d3c403535b833a07ca9abc0a901a54d56930927d089245129a5c1890326063c5a851c78c5a1042680c62d1a01421e1dc879f210d460e2c285831b6d45a61c6815515834b7c560836c8a0f02742835019a2d208848e344e38056138a70fc5850b06160470f4127a33a442c093918299b3005c66c4fe18b4222223b6c76d1fc1224eaee889312853f462cf901885970e742db88130f960a1c1b882011286259c4b7890521ee23447e882cb079d4d1643495cd2bb14cfe0c08be0845308a486652e392864b8c50d533198b206045e6532fa5c61f8298fc2b921ed3eee311862b0f793ade7dd8eb6a627188c97552ff8b4205b236cc339039a4fe436c4f4d80ca4c4218bc31706d9389e1c383b31c4d3be61df81550fa20e5496f8ef88eaf0efc78b827b02410c5e18b875684531b041c38f4d077e170c0bd83151e6e52949af81550fa21d5c1b6807b0452059c13d93348d7f1afc97ac7710fd11d5e06d8757058d4bce0a6814f16b54ba62cf84fe923f247c3f252c3a5864de2963cf3112153b1e2e08ec68ffb16841c880a10ff91fee1d387faa0cb0394832502387120eb481152bf8712413a38dc37105b1191632086450e354ae61bb87e08fc74ba43f152ada21644342229106a547196c9bf529581d258ca87bc20106f22122866c387296d1f8e1bd87e2a18718bc0fe45c58b8a15f2151d6112ca2040203bd5d910d20e543e7815507623d34977961107b60cd414582970546)) (q (ReplayFast.packedGroup 6 0x24b442f885b005b014402d81eb046a0be401c892d10be249c9b893f5289a1904a2b82f50512092c8268f0f124a4f747b7805f129240dc325850b266a01bc0168f3c92931f543e894ea924b41343ea87d129c6414a42dc0312a791e268289532807319047f880310c260dac809866b0c2624a497d94130072136c79a804305be040406a812b1ed10dae30987d30f9e0b84319877d09b60ffc978953285f3016c0f582f906d5138e31a87d30f9e0b843be84fd1e6a04fc7ff436b828a3ffa17cc051046a190402d81ef27ea0be427190890e2a0dac17082df21823d3c308802d0e7719a4a0f953c86d701449fa944d1e4a18d41f5864128ae1f542bc836b0ade159c0cd8789218a4a8c83794d911aa3bcc16e90bb13ea249c9b8864b021a3e0402f873a8f1301449fa944d1e4a185c3bf93dd0cc23e04031873b2a4a3bca39dc05105ba01d485d933313ea03544968f4f10be00b403744e385f208d4a2686170512092c320805128ae016c32a84e30e7623543c4885b0c5224ec484892505ba526c7714925a9364212484c6350faa1f3c17081af217a3bdc24f86ca90b708d402d864100a2515ca2682f90c2e1954271828904961cec3c493dd05ea249c9b8864b10b6142c11a805b03d63de4a6a805f266a01bc0168f468f13014446a82f51e4e423c77d871500de00b47ab82df05ba457c4fa892726e2192c285810d0f123e1239dc7d110be24b4a6d44e38c2e195432b944d1e2641dc82e93dd0e2a3dcca6c805f00a223540378edf005a01d4aa78f4085f301449fa8235289a185c17c892d10be235439d865709c63c4c0618ede89c7185c11a8641289a01449fa82f9124e24b442f88d50e76195432b937128ae0bd4144824b00b607bc3e886f10e4a216ca2684e301863c6242dc64b0a161904a28813f28323e147ab8f270f13017c99a473b9e4a030c77942f980a24fd430b863507d608d402d81ef0faa15e41b5856f0ace066c17c8655254641bc84e894b0f56430217cc62900a24fd430b873b0cae0be239dc6170cc250f485d46298e1a27d217cc6170512092c3e894db0cc10b9e16f886684b3195c83342498faa0da41af87d10cae54d413986f4846b016c0f782319d5a075e0a2909480b708cc02d40e38292425202dc05b0492066c75681ed0c5219d430b8e9907e6075c3ea87d30c16038c75e94fb1d220d5c1af87ad0d020f5c83e8ec081c73a4474687d506be1f441b2877f05f60c741188a61121219fc071423187e653ea0ebc7d50fa60fb480e405b8492016c33181fb03ae08cc7468e990c82184c9df8e9d046a000402a8e7d08663af417d82312a66199c21a885b2a6a3ad2118cebd0c2619043e987cf1252249c97d894904b2142c3c48ea90e961144a308eb907fe3a04319823084b3019c98486571d6a216c12c80c51d41096608780c11cf108d69df8e9d0c821f4c3e88235124e1bcc32494571d7a0bd4295423584b23aa2119c143049108c626d82e70ef9075e12481d7046608d402d813d01aa2adc11882f90c22052485042f9889254cc496814910be2214a86805f1e3108d609e84fd046908c633181fb05f2185c3e7860f0c223bdc85e8231093e12ea17cc24903ae08cc55b8449278108d620d8635008e198c20c9509097a11ba09ec149027a3d1a119c1d70cc607ec1248e8d0c2e3aa422294271d7a195475a885b294d075e30b863507d6198c0fd82490faa15e41b5856f06be159c1b2819b03ae3a3474e92a30cae0c7475e8eb505f6216c75496291b260a9c77e81411d01075e30b866303f609243e78925046a287c7e2906b00a208cc17c84bb0e76127c82e81d71dbd287e11a82490cc607ec492863507d61f542bc836b0ade159c0cd92a3143e0be439c87c2943f3f5c8af909900a2117495e42358492198c0fd892512b2185c2b7863503360fac2b387d50af20dac951860f0c72287c11a8ab782923f3a50fc14921452566124814920c508d611a93a6924b185c1f986f705f224947e2906b00a2183c37c906f0caa256483b49258c2e18d41f587d50af20dac2b7856703364a8c32b8925218a1be48af49258c2e195c1f9892521763f6c307805112b3256422e8510924b1be40a4909892130da41af86cf04a209d43408a1e84933a540a2902480b7016c74a8f6b0266409202dcab700b609240988f8685f31f543e782f882e71f543e881728a23418c820909d0cae185a124c1ed1d5a3a3474282490a22216c75a86571d3a24942f3c4451d5114469ee86f3124e222c48482fb0c82199c2f387890a223aa242dc7d50f9e1bdc37c8eb105f308cc7d04249a7ba1bcc49386410faa1f4c3e8819b0c2e3a6430994c50cce3a7437b83ed0c1618bc75886f901c71bac75a405b956e07b402d80e31d5a3a347428ebd0c8250a432d86f30c2e249c74c93631d51038e67480e30cb6338a071c3ed0faa1f4c0cd86170c161834319824910b6190402880e30cd63dbc7c18f7905f224a242dc1311ef90c6e42d909505f34bec44f42498492411422990948493117422a904080b72adc0f6836506be0c6c17c861729f6016c7b193411d5a3a341248e98a68304c47b1c7d30fa23df47c28f731ede537c3d2850b084a4fdca6242f985f23a34674c1311ec50be617c86551d7a338e0988f8485f318e402d8ab703da0d941af831b0cc2338c17c8e851efa) (q (ReplayFast.packedGroup 6 0x7ae32087150e7506b60d6906e838f0fe497d8929294100b69f9802c8373527c29a4173802200341888120827b1f543e882691e9101766f886d51bd9016e9c38ea108924172016c7d50fa2195c12487310dd500160168005086a4fcc002805d005a078c74e8d9d20cd001602e802d03c200144ac802d000a07840ef805b02863fb202dc19b005a00d40db81b90c6618bc32f805b02e600140f081e30faa1f4409e81eb03de071a0f5c02d03c60784002819b006a18bc319817300b6197c0dc81b7027a00c485a8f7d009e0c6c03741c782863dac02781c70cd904f63ea85670fa215d427f813d03d607be37b870d0e0a1bac85d413d827a40a20f5c031027a40bc81294bf0a6904f6900813c80b705cc002802d03c2016c80d4173800a017401681e1033618d44ac80358faa1f4c1f6940e800b017401681e103be078c3ea87d303363ab474e83ed0cbe185c305860d0c5e18cc7588e951d723a44386866d12524bec74c83e300d2197c75483f90a6a3a8400280351cf207ac75a863b02e507ae3ea87d128d21bac3968eec82e73a84367868512421d2c75e8173277204d4742417386d20d7cb05405d805a077c0f1805d1d5a3a4431f81ef1d5205cc493937103d63a6430b865d1d7a14349b941eb846a00b402e8ea903de078c756863f03be3a440f08e9502e6249c9b894511d0a019420d85670aea066c1f981eb28c211b47408043051a18bc3198eb11d7213fc26f8df504ca1f12146c05d005a078c756863f1d52078474a94611d02010c0f58ea108360fcc2368613046a07bc0ef8e9102e6249c9b894511d0a019449492fb07ca1f543e987d103360b9c1468eb104ca2afc7048abb2736182c75a81d50cba1a146c187831d7909967548ead0c7e3a440b9892726e2514474294611d020354750841b07e611b4309835706be1cb475a82650d4a39f473c8075004e562c1e38a7c851b1cdc14642e79d2a3a443ea87d306ae0d7c1eb8ec1079229f479f860a851b1f543e78fa10d8608ec23d8e79006a3d2a11ac05d005a078c75681df1d221f543e886f70e0a3f3475a4173a79a5314336860d02e63a620f5c02d03c60174756861303de18fc0ef8e910e2a25f40878929124e39e497d937107fa07ac3178eb083d718fc3ea87cf28aa0ff40008eb11e9608ec0f541ef805a078c6cf805d805a078c02e81e101c7038c81441eb88f61b2a02ec02d03be1f543e9863f089201741f58635273607ac3ea87cf27fa19b437b81ef046a4d1c84480af217508d63ea87cf201202bc7fc41ef8e2a1c0c80641eb889218fc029920280bb1124029802d03c2017480d94c5038f00c4a83405d80a6254c02dc149208101663e987d10cba0c643d2404b8086542a016c02d00733a340a28fce805b08d4016804b1d3a179c0168039124e1bcc02d81eb1d22012c74e805d27ea3ad4470824b00b2195475e9371038d072616e80d2838f501475440598faa1f4437a404b805a08d401c89270de619043ea87d303360fb41738ea90096195c4a486170c16092c74c863303924c9426f8eb8809708d4320802d00b607ac7488039124e1bcc0e382f50fa61f4475a93f500b23a14025852b1d79012e0168eb500963b0402d81eb1d2200e449386f327ea000412882350e0a0da41af827505ce24e432081ef0fa21dfc3f987bb051a34c41b58eb10e8e50f474c404b80b607ac0168e910072249c37993f50002094411a8705067e0b9c754892b114224a497d87b51d7214d474c804b10cd0b9e016805b03d608d419f8ea9086a0da41ab845108ae3a64750863529fe427c43341c7838e503412582511d3a252475a41738faa1f3c37b87150e1a3a840578eb0807300b401c8e990c6a016c0f58e91046a19043ea87cf02e64ff43368eb10dee1c5436184971d4105ce01680391d32016c0f58e91046a190421a81730cce183c75893bd05c33a8422b8ea882e71c543868ea1277a3ac201cc05b03d600b474882350c82184ca62866b0cce3a7421a870504923ad2016c23500b607ac01688870de64bec493817305ce08d40b99051046a00b437989272a2200e20b9c2350072112401686f3124e016c0f5817305c2511480942e180b607ac11a802d111a217c3798927007211240b9805111aa18a4170894b1dee242416e90bc85c308d49e68611214105ce31a87d30f9e0b843be84e309fa1ed44b282f9215100e601686f3124e221c97d82350c82016c0f587d30f9e05cc32583f30c6a00e4170877d09c613f43da82f920fe144422d934685f3117409f89651eb500e630b80390c220be4809845b293505ce0b9864b85ce192c7f88fff113e404a325d0510c8254cc333845d08aa1c1428842e78fa61f3c17086330efa136c3da864b05ce3fc2325c61308aa504a173d04120b211744b24173895a0b9c30782f909c61ed40b9866d086a11749de909885cf190417384e30f6a05cc33342e78c821e24173864b08be3fd23c4cf1b2779192e173843508be18a483542e78c6a0da41ab85670aea54244a68503048a0b9a01cc03908b619a438a94e480733fe482e865721121c14333402d80a208d402d81eb005a117422a8449007105ce37b8713219205cc83d42f98c1e184485e908d287a41ca01ccfff27ea1442016c23500b607ac17c80390c961ed43c4802d12ca41623c4c03106d5192e11a82f90f12) (ReplayFast.packedGroup 6 0xb4486d961302050cb603981f104420fac1f694fb07de0fc421c8451111a44ec3d99123065a0ffc3b985a3121215f42df85450e610ffe1f683eb00e607c421c845122761ecc89187a90442150c2e683e18c0617f42fa83ed0c0e0fc45948b1f165e14b440585bf16690cb621a83e107fd01ce0f882210c0617f42fa83ed0c0e01cc285832d087214fc4848b290c2e0f2456b86c3165e1a7489e432d865a18a421a88a107c3088426543c987d60fc4974432d886a228411084cb08e645440f884e721b6136c1f583ed273e452c039850b0442009400a832d224604042fe8607067e446c3df87a5057a0f840f682e52216409c1e48a9d152e0fde4088aa887c3009400a82eb071a03f2196c47322a207c427390db09ca13741fb84db0bfa0fac1f6939f229618740399139083e107445084ad1d463a9c110860307c220243dc87ad0d4a454c3a5851315e64d6448988c50bc60b2419690f9032e53cc343887925ae212c3768689229d0cb60f681e3221643fc17d8649111622ec1e3832c8d0f17d41f0819729e621e443f884b128a1a243438765229e45343eb92ea8bc7009400a810088e7088457981f122a2139c1fa85f507d60fb49cf914b00e6228425686030b5a11cc89193590f72207c48a89570da22b6c3618ae10ec60be452089f9054a178a368d0db22a22be457f876305f2291c4ff82a5013e216a239d15103e2139c86d84db086a2284110880908e618ce57c881715fd11ce012801510d2040c63085a3099501ce0398aec82eb0e2415783b320f101ce31985fd0fb20fb445084ad22a244e47518ea703e2088430183f10fe611ec49191530a5a14cc2d585bf0b82041c375914f15e62ba43a586470c3a13742728af9160a0f8440886d126b225c44e688e5122621d4462817500e611ca491c2210fb222841f583ed273e452c3f987ad296a1e4c57989251682205440684fd12462cea492c81d1022205c27e8b4712470e242d187ea8fe710d4265473196222c3c4088b188c6717d43ec83eb07da4e7c8a582210c060fc430b84ff0ac2167c361914d0e6214b431987ad296a519c49147d983e2088430185f507da0fac1f884390fb2242430b84ff0b3e1b0c398913c8fb317d41f681f10872114489d91410442180c1f583f10fe6185c27f85610b3e14b431986c3296a44f43ec892396762cbc4088b468fe707c426f82210a962c3a0f8c3eb03e21fcc157910492132c2458f853b161d1fce0f883eb22520fb489284452256088448487b30f52448c899850d0fe62c7c5848b23257e205c59247f387d644cc30185fd07da0fc429685bf0dd644bc38387f3168124261f59129044224242a2c54515e5242613f85f507d644a41f69125088a44ac0f883410c060fc41ee87ad106e44cc574861709fe1b0c2b0912d0a5a1434398cad116461a7459241f1886a0fac89483ed224a111489583ff044207c48828731224652d43d991330a1a152c30185fd0bea0fb430383f116522a5c58f82870a5a280c2df884725b6132a398c3eb03e2441421a85f50bfa44a41ff82210c06181c404873116522a5c40c8287165e280c27084ca8e630fac2a5912889fb2a7454888111552138e2df863283e30fac89483ed224a111489581f1028e4452110c3eb07da53ec30185f509c60ffc27e8439088a111c74b912b0e62448c4848923097e249488281f103da0a94063911521ea1b1c86883cb225a08844f8492589c60ffc49184fd0872111c1f583ed29f63a5c3989123079a2a22491c4e309fa10e422383eb07da53ec1ff8e970e6257d2484c4e309920ffa470d12511ab114489d488d87da0fac5b28e9a89fb138c1ff84c907da22341f594fb09c60ffc74d87312246238488385f5224a235430184bf2bea2a0c54e83f50e1e2a3489e84fd0ee61b0a470c3ed07fe3a6c2fa85fd11aa1cc430184bf2bea0a9414c86ef153a1b1ca4b48d587da0fac892845122760f2c1e6947b03e2441a446c14509c70fac1f694fb0c0617d444688a10e62448c46a939709c648ec25f84c92bea23845418a9d07ea2a3427e87730d862a8c34e926891c30f2c1e6922903e247ca271c3eb07da4e5c398843d09c6165c2cc86030bea0fac26486c32bea493c4708b3b153a51ac1e587b7243d238630185fd07d61bec387925123d20a6437744e38e62138c26495f515f22c144098a8891ab0fb41f5912929f622344508731224612fc26495f511aa0fd456548d595d22a2457c84fd0ee6206457f48a187da0fac4509129227210dc8a248a187da0fac4508443089e48ea450c3ed07d6491c21e9260911b0fb41f58b651d49216e4a889228f131e9c296478387764aca398c3ef07e2174c2ea857c87ff0ffc1f683eb0e611cee22a8f3a8e631cc4892843f224d1cc62258439226d0ffe22983fe8d4b0fb41f5947b223519b641387568cd3164cad790aa8cab214c38c464b854a06bc121463387da0fc4841462995d2185e2ce8fdc8a570fb41f5868108d91446476848489fb0fac1f8948289c71f442dd92ce87ff0fb41f58459088e48e21fec68d0d2209e21fcc5ef0bf21b1a1ebc04d08b601ba0e2c053005e07121b5c6150cd10a7e1c3829e863748ac9fc43199a02093c0b742f986fe1a7c2c287e085cf0e1c42c428d88fe3d42134c61b29a5099601d83fe84931664a2d42358cba1f020f7c5d9108d)))) (q (q (ReplayFast.packedGroup 6 0x236c3e68de51bee37e44278215043257540d58955059e22f41d383391af901be84a87d50ace1f3c2ba86c51f6e596c85a84df1be9013684a800504fe1f543e787d10e463abc3648fb708f642d426f8ead03ee0fec138804d1e3900c60e38a51000a1f543e780310a1240ec01d806f211218ec38280a529ea1fcc23d86cb0c5642340dc907e814b0014284903b0076084c48d932b125253d4a23406fa076001428487d50f9e1c8c750845500de084c3648fb708f6423447192fb125224ec3d7908e80df115439180050a1200ec3ea87cf014a246c23d88810d862364315908d113e41fa027c7cf14b637ba018ca51038e096422686130e2a09fc00283690af20d5c2b387cf009e128c11f86c90e4601bc01881eb051a18ec200810f1dbe4fcc769428d800a3ebc1468ef280df01bc75a404f94a229f40e38259089a1c543ea87d10c32013c03794651d6901be0028e8900761f543e7863b288e1fcc494847b2656002c10986cb0c563ae40dc8ea8809f294453e81c704b218640ce844d0c2600142bc856f0ace15d4018804f00de1c8c7d79447080224a4a4092fb006a504c31588e080df113400287d50ade1f445a987831e9201747d7404f94a229f430c844d0e2a37b400a87151faa00c40ce844d0c261c8c31b9447125224b497d932b10be09940d583d700de03a402793f31e263dcc7a08075007a4ad231bd3f320dd186613f84a1800a07da12cc0051f32185438a8e9908b600bc0f58fd514ea3f020e3ca7d14a200140e382590f6a18da12cd04529ea005482280051f32412410e903b0e2a0da413f835704821f543e98ca113e61d0c9d0860a838f159c2bc84a104fe29f452880051506186454686371522096438681c70a1222ec01d9664838f0964002844d15123ecc0e38fa284b30054002836904fe0d5c12087d50fa63e9c840821d08fa1c4464c8caf13ee10dc3a182590c152a4600a85670af21284002836904fe0d5c12087d50fa618e43058a911f4e420410e847d13ed2a460ce864129ea3f2423e8aaa951b1ed45284a898e1a186401d821d2cd92a0e84290ad089a1ed400a90ad000a1f543e98637217a2a0c31c86410c1606747eb4a83800a3eac01d81b9213129f63dc8a5094eb4fcc81b4a6f843e3b3a530ce411a2a1b5471e405d80ba33fa52dc03b25f64cac132876303551086286842094a342a40a28ec0949b00140fc4a47925254ca50fc0d925a20d3c0b54461943e11845b7818317c12906364862d09450afe00a808f057d28f600a8095280d18be9198a3c890700543178ca887f700c41fd806e890300449ef447f88fe12048b6847d22d512062408483248d11fe93f916f08fe493a51ecdc90a7a373a50fca1f030a062c5b34a1f969206445eb4a038312063c5a449ff840e27524fcc8f711d527d605c83bb13e3081c149827893ab0eecab443f1896a0fc44a149cd8b821e0a4b8c5bb0ffd25462e1895092cb16bc4a14959876252f24a9c09b047d2426263890892a32094731494b901a575214bc2970e61252619e8fc286170c2c1b6492587524eca491c69f141124661d98800921319ec3a348e5907657ba470c0051f463e6426f8fb291770014284821d1ff11efe1b487be9143110422d9124911b162c26680e92845222e05f80d0853f210414f48759e0a0a8a42dc8092be90cbe1c1832e8fe7184c01d94e08f0702e43c147d9a65e57f23dfc00504810f8614883e08ecb20dcabb4731870e0f52368c0b929491a9641595f48d131124893468791da2462324c5c30c671d5c91344fd877a13f2314c3bf04f518761c490788c2f1edc28246078d6e5762301c383205917f63ba883710d1139e283959b09cd17d635c96268bc71adcb1345458726563a239c47324424472295cfe10202059a289c2b52ae513f6372827889cf1b1caec44e5872a05ba271d109220a11f4887432f865e530a20fc383083d13762d2960c88e7502c2248455243910d61bd92d911a5107e15e832f05d910761d895f687ff19ec3a44015802a14ac55843f787723caa1f8d34d0ba10fbe42e8b5287db16e429643eb876254b21f0c3af270907c61e581f0879316f4110c59b0bb507c61e691d8803b086c8b7401587d60fb400a80730cfa0072012d1e9087a47ca00ec01d002a050c1e4401d84420fac1f6801500e61ee41a09123003a009454e88151681009640e83f6803b0fb41f5801500e61ee4891833906821edc3d88221004a007427186c102424d2c43481f107c229d440b8a6e87c3042408689d483e307c400a83ed07d646e421e91b6879307c400a83ed07d648a421e921e8443088457941f1802a0fac1f6844703e20524a4441f187d60fb400a8073079208843dc87b10682448c1f783f10a8615241f081f1161d0fc640e853f09f90fbe30185fd0bea181c2a58b2887930fac1f680150cfa01ce9cb844708ba114c91e4015802a01cc00a867d07da0fac470832d8872111489541f18ee60f22039c67d07da0fac9ce401584420fb41f58073065a4e7c8a587b3224600543198af2802b0cb4450843504420fac1f6939f229601cc3d991230f6e446c3b9877503e2132c2fa8025002a13840de90f90202436c1688a511022207452d8175147907c603985f5065a0fac1f6939f22961dd43b987b722361ecc0f88221004a00545878a4d07ea2b5c27081bd21f2) (ReplayFast.packedGroup 6 0x1e9c83b40e3800a3e540a18e88815f4fcc02d40a5806a016c05293f30cc62b1483140a588ba11149f98e9c80b700d433180091499015624b955a80a7409416990a080a341cc169901e809b01340288c750d3a31ea028c6a30d3e355a026cd5918fa1a846b64035806a2944028800900a6079c02687b31d71013674680051d123a543ea87d306ae0d7c1b2875b05a60bac02687ad1d79013600a877f05f60c7451b804c80a700241194051806a1f4c00487d5002a4d6c026404f800a013c7ca8fb305aa3cba027cf5305a60b5c79c404d8cea50d201cc0051f6a0b447ab40358012038c7564031804e01d4332400994fa0024118402d94064cfc5b74009801200b453e8618805b294400287af27e600b47448ebd1d3a185431e8031279a3aa4493850d26e24dca016d3f3005a29443d7856f06be52e4032831106be15bca5c85750a5a4cd40a281371e8d00c62f38e9c805b11742249062801329f45288009005a3ef474887af0062405c7ff845d1266249c9b8941927e63fd2016c005037e07da004ca51001200d4018873f0f6a00e4026804f0c821174224802f08aa418c820802d213a014448e80c51e3101463e788870de64cac493936f01f2084c0ad9098809f1904528873f0faa1f3c75c8ea9088a114474e8e99005a3ad4027932b125203e4758862d015d013e0af8e81008a51b475881a9018e39e2026c0150c8215bc1af87d10cd624a4496932b10be013433294b916a6017c75c815f1d0203544428e9d005a10bc75a85ff009e017474c80450175013602895128073079401c4035800a3e447d18035000a117474440358ade0d7c062866480132944052800900631ed4029400980aa2944018803514fa016c02680a5021e002419180050f8e052ca998929124e4cac379828907461ebc7da8e75005e06ac48d82b921ee22c418281332145052e0528a51006200d453e805b009a01540048a47038e07140528a51006200d453e805b009a0154004864103324cac0a58920838f013455741c594a200c401a8a7d00b601340528055021e002417e82ff0c820c8c3e387cf0fa21d2c3c0866b1c16249c3da83410de639cc8608dab0512095c1bb937d079d052e5288031006a29f402d804d014a0154087800905fa0bfc19180050f8e1f3c3e8814b1c1607dc1e98dab06ee0f3c46588cd12ae06e4652828f054e340c70482050da639bc45e41b984061a6c82388bc8297190400287c70cd6249c49686f310be0a2436b820521123ebc737802f0356246c1eb83792a71002600287cf0fa23e2c7e48fdb1f7a065c30a802f0e06071431d83d306d60024494892b265623c43d7891b1fc6084c0a589210d0a3f5c39c86c9108e11ec2e384b682971d2c3da8fde821f0154052804d14a229f401a805b000a043c7d78fdb0c2a01440e5410f80aa02940268a51000a043c02881b902961ebc7da410f814a18ec02a804d006a00c452880050faa15e42b387cf1f163f247de802f0e060dac494892d2656217c48d83d70426071c76981a9021e3f5a0e3c0351e0e00c40608fbc838b00147c5802f0c761c0ca8c41b98c76001402894570de6249c49d814b0f6a3eca0a5c61503950156052804d14a229f4018803500b600147488ea11d1a3ad474486410e0618541b589292656015473e80c1000a3a243ea85790ace1f3c73c80330352246c7588213021f1ce452086c480ab096c02a814a814b29f47568a7d03ad013653e804d2102425422c8eac80b712842b785670f9e1f441e9872f03dd014e00286150c223eca026c2e108b6117483f4035806229f45288035009a1cbc09e404d8ade0d7c8018ff9009a199422d8e90809b15bc1af95352a8e013418894b8806b00c453e803500a653a48014053806a1bdc02d8a50806b29f401881e520063fe480680351fea00147c886150846014c7484035800a3e440cb900d200618ec30a8ff9014a06743e7803506d63a44494932b021e00bc0d58ff10c6218b480990090e861a147038abd20ad043e0028f910c2a00eca70847d201218ac80982551ffd02960f293f30099016e2b785670f9e1f441e981ee809b400c7fc84411fe900c613f8031009a29f45288005021e02940dc805b0a12473c7d38fab1d123e7422d8ca10c1e25f43a1892703ee4dc4a6681eb1e05016e0e2805b038e24a4493932b26e2246c000802f28aa3a720e3d49b210a4174386863f06d5071684090ad1d5a419c30d8443038906e6052827f009a1f543e7862d093a1b1439181b921023ab47759067064242c20dcc05b1935029613f804d000a1f543e780a50c5a127436286f70e4606e42848e891f3a3b3c1908fae8373086c7758e791faa3b7a052c27f000a06e40e380a51f5642b449b906a814b071c0528041000a08743888fa71f3a014c46f41eb8faa1f4432c82710de9071e0028e89043a3ac2087ca7d021d06e645d9084821f4fcc30c40a5800a02945378faa814b087410d8eee809b00141b48357047e12743df403194fa00140188fa721024114310804d04263ab422785eb038a014483393f31fa5013653e8031208a4204026844b212901be3918eae809b29f40189045000a3e9c84081c714a21f543e7804d21621c2403780a50d9611ec47188d711e212e2052ca7d212a00147d38621007639b43e385670f9e1f442ba862b0d66596c85a853509be)) (q (ReplayFast.packedGroup 6 0x26cc4ba9579057208047ac46658c6e0ec44d6818512f1190619d8a208c7718ec5058a050d3a27da31fca0b1402205c502463b8c762cdc3508adc8c771a8c34f8ad88c7329c434f8a6c8c6f4ed49d683d126b518ce05c82728c432cac34f8a008c37067c0d0838527464e4c1b64619a6d221844d046158c2a064c0c789888c2b26840c68a928c27184c09d8145028e435a309c613223604e486d4613828604dc8c3460f8c1e184c095813722fd184e30790db024a43aa307c13b028a04bc869460d828604ac8d7460b898a4eda2f5d56d0ad3179c54281870b3612dcaeb856914a626d4ad195a506ee51cc4f485eb149d15a62cd95d706e2182c2b48afa8c17569457a4569ab4627ec2b485eb895a0a1c40c84bf158e2c044e492af24aa1b545114579905215e22f3c995031a2a122f2c7b50f664e222bcc01b004616f431944b98af212e457d4579953e2a644058aa48ad351cc4e445358b2e521a287c6050bee029c1c886c3274514360ce81a1289d142636886ef26bd140e2ca95d689e720a431444c38f0a108a25cc80f10322cf225bc8350b3212dc1ca95d90bbe05b424d88352bb218142fb959b2b4a1b1a25bc4b70302008c00980fb097212dc0b88a43106a166400d899901d2130cab8899d023a042c8bf44b9906a16643b98503097251c2261c5490a7a26344ce84c52ba112e641a84f3106a16642fb80130ee6140c25c85050ad6105426185d689e73f443b984970a09137e33e8a20897318142fb904f1fa20e4c36344b7906a166442e89c8894320d4aca44838b7e429a23ec327065228e2174c013004606840cd82eb05d21dec07e446382aa1f3c1ca92de884b294c34f8a4e88470ae484b44218d4e108440285610ada4bf41a9869688430d3c1ad92fd0aca1a5a0a0c14126850f6613c80f904e50da61969124821f00141b487bf047e1c8c087422b876216f479b94ab0c86055c3e7838910d620f4a2983d904560c2a200c7c90b16230a1fdc5bd04290f7e10786ac87af0eec05c817687a71e44374943286d70a049bc4365905208e21b1c5b9064320d42ed431d8162005217ec3870b3643f417e816a860f4acc79b813c852f0d0414b430589ae044c29842ff803e00640ed42fda9560a3432142fb840e09cc96e8483047d0b9e2dd88310766200a170c5031e1613fa16ac5bf0ffd0b4634c94428473166cafd422d845a08e41b642cf8b761bc2147c7eb0ac215a440192df02090a3603a803d00290a269598265869e05b212dc5990b7a0e540b590fd2ca24fb40bd8075002909661c98a2d0d7e4bf4357803684af1e543ce425580c610b211ac68d0cae00da119c75109e61df2118c4cd0b5a146210cc5b928dd08562cb84bf0bb908260208d010832081631887ee84071a3c03c8478802b005495a41ef802a0b9a0f5c0151d8d079e00a93a883b700549c541d7802a3ba20eac0151581072e00a9168838f005476641c5802a1db20d6c0151f2506a600a83de833300545e940a3802a028a05dc0150175057e00a8e7a82b700541b1414b802a076a0a0c0150f4104f600a8858821f00542f24105802a118a07cc0151951038e00a86de815f00543c740a5802a593a046c0152cb1016e00a964880b300543544053802a4c2a028c0150119013e00a93c2807700541044039802a041201bc0150c15009e00a8026806b4c8c2fc8478806316fc3c987fe805f0a8413b400b899a162ca1140098a0e53c2000c05b27e60054017800b014a016c0ce80350cc6002400287d50af21f4c2b785670aea0004a40863f006200dc32e860b0c1a4f344939371199e3a2201bc0051f2a1f0495d81411e5d00c6002850b0a1a143c7da80591ebd000600a8009006a016c00580a5033a00143ea87d306ae15bc3e883650aea185400086312576182c17486390cba19ac2968929265600c46a98d4b0356075401b8d350f0a3d5a018c015006a1854004805b014a1f4c3ea819d00160004318860b2576197401780310842407c1688f40806300e48184001802a00d4004805b0016067433187d50fa6000431682350c15000600480350c2a016c01780a50cc600c4815906b217a18fc9e682d31252249c99593710f8206aca2880011efe109428580588063005400480350c2a016c017800b014a06742b7835f00760144027863f279a0114494892726564dc40d4945100a63b647b5806501aa00c2029c2d302923ae201dc015000a0d941ab800905d600d430a805b014a067433187d50fa61f0432e860b0076069c639932b0f7e0a9c494813d279a06b201dc0a50f9e3544017800b14a21a8c34f8d451a9e103441f8d490a8e3532017c00b014a00d400480051f46409430a80af20c64f34494932b26ca3d1c95d90a129e600bc754400b814a016c01a800914a2038c82093f3000a3e8c01d86150fa61f3c8318981279a0b24029892925f64cac13288e30016136c3be862b21320874a5886a10d463ffc0a5907e81c7029401a800914a202bc07180f92036052474c40f981f2407c1838e9481f31854aa8810f060e41cc07c803b0c2a1f4c3e792fb26560994471800b0356136c164877d0c5641ac10e94b10d421a8c7fa905d02971cfc703410f8c2a1f4c2b787cf0aea3a7475c8981279a0b2449492fb26560994471800b09b61df431587a71d6214b475e86a30a1a37fa07cc9291266) (q (ReplayFast.packedGroup 6 0x1c6e2e1936c8deb21f49c641bb8c4606ea379c2b12b15056e413815a8dd70eb43944637903e413a18ec3b3105609ea148d401063a529213ac63704e9043e00980230dd6559c1d7810f05211bae4bf818f030228a44d988450bc109d61c982750dd518de1c986368dd7067c0d084e70f9e42da36fc39112a5033630285f7033e066c11f80cd27451b5e19f85ea8d5f13149d544e78c7e139c34dc5690c29139e273834f0c0a17dc2d3959b0a0e1b1c0ca87ee8ccb19940c6869a89cf0d3c2b484e70c7e185234dc18712e9199664389888c7f20dcafa461b8c360c0230cc6650b8e202434d85090d5e18fc1ca86188c7f202433285c70a1218fc357c7cf0c0a17dc0cf81a1071223041d9828f06da1eac788469b8cca2024afa86208ccb199440485692bea2a4a332c66515e9142630285ff0a11199640486050bfe20744098569166214241e1866508c61862332c3c3069e18fe30c84e78c0a17dc2734639864a0ae438d46378d724e8a148c3af0522186a310c6210cca2a62310c81d10222a922b4d4b70bd514d630285f72b36029c361450d8f2a1bca177c18d132909d69c993a2842f06740cf827f096e41c413a41db897e14d20dcc4c9286d06962de95c282a3013418081510ad218520cac7b30f6a28820a8c04d067e288433e81a50c0a17dc174838f0d8a0dbc1a782c9033a004c011819b032a1ecc3d682ef267a03f40a884db0372477c8ee83cf1fce47148e88feb23c2187c465874b0ece251c42781a70c72085c3a941b98c0a17dc3628301037207060a39208837318fc1948638834b1814174834f060217fc0ce819f096e1aa413a86eb29e20f1c41485bb0ed2200a026c3010026006c0118021009a0cfc51081db0cfa1ecc3d48195096e1434354811b078e48d409791b4832b48340a391e282a30e6c1ce86af0d522852026c04d0b421b7c18085690d3606540d281510326292a0d2c1931655065630285f710d20e5441987ef0a0e1b1a0a8c7d702a2288433e86050bee1b140c9832b14022c9c143862123b905463e4819d032a066c19183390326061c500897314d6275c1cd82b90d521b5c51483cf0402232c46688bd12ae05440a9900f1f723e340dc87610ebe06940e0404d860215a401182a3009a0c8c19c819314962cac5858a6b08fb0ae4836404d80460a8c00981010dbe0c042b486050bee006c0108a210cfa1a0426e86c5082e01340c98a4b15722cac7bd8b0b06560fd4912404d8c0a17dc510867d0d8a1a0418085690bfe006c011819b0f5a211c379847d009a12dc368811b16a64c8c2998636809b47748ef9181238a0b5c02646f3833a06841dc90328dbf4d6c3db819d033607da36bca01050228a2359c1070a311abe1cf839b13711aa60ce819f077618ca34dc37106e627a2342c5af0ff119ae3e582010daa070a332c8151679190640d8815168513962d384e48c6f067431b91d3235e26e40858a688c6f152c2a18b1a88fb11f431b463f93da0ca44f54637946e0cac52e44b7884a279450b82871455109621289ed050a2812212c28105062a62180c1a1033618dc1a78301067a0bac98a864086030c043eb8637075e0eb41d986050bfe17dc21289eb14ee285435686ed14da18e43629630884b1ab421284b7029e0c043eb86650c6e0ebc1d683b3073217ac33585b70d0a1a6c4f4863f140228141bd89430b0a55ea34dc69b0506293a342c637075e06245144425896e053c18086650c6e0ebc1d683b3073218142ff85eb06821ab43768a210cc61a04335842513ca28a45158a1d0b0a2034342466b96622cf452b8a0f102e19aa212c6050bee1f5c36285eb029e16dc354869b149e1094b17469b85721a6a354ca21140a18fc36a921b0f66486234dc37b0f9218142ff85f70c12080487b88c712ce258434d86a916511ab61a084de8d53202c4a1469b8b0a20349b544b78602199431b83af07660ec44d689e1136612dc2f5834113ae28842c2880d0cc619f434089d913821a1625a869f0e3d12de14195f113b10c061a08637076212dc4ee83af136626b433289b5075a008c00d811b06020a0caf189d886030ec41d689b9064e06741a091d11442466c8ef83010f52478225bc637076612dc5a1863707660ebc5198a0f0402295c1bc86650d0a0ecc1d78a33141e0a0c59e818910722cc2342c3b3075a29dc19381090046006c1d8811b0572053c1cc8f67117a228c16c818101c258444d444b78c6e0ebc3428a2f075e062425b8a288d0b1a143e58637075a0e642f586ad029e1a6c98f86a88d5b17ac0c48a4a8d0b16dc2f586850c0a17fc2fb860903122cac4728b288d530624500469b831229aa342c96710b6250a332c68503121992342c63707622722335c37f0f9229dc59e8a3305720be4100937a8ccb19942f58637075e0eb41d983b10c0a17fc2fb860914022cc44eb8a6b1452292c595814f0b6e0ae41bd95f5101221044928b288ccb17ac3ad8637075e0eb41d983b107320d3c41b92bf0fd621a42d1866514022cc45358a29149626849798b0b15a61f2c15c820106f221c4abc46658eb620dc4348013004218dc1a787eb0b4602a401192bf02060ebc1d683b307620e64332866b14ae29dc4f08a3315c626a458a83790572053c1009579010a03ac4368ec9117919ae33589b5030a260a335c7cb06f206244e289cf1372) (ReplayFast.packedGroup 6 0x4d7a320c57907c60f9c34e88190b1e0ddc50d895d11da12142588aae8a1b0f8c1f3850c8bcf1a84aee45798bce15e4357859b0c7706344cb463786ee163c34e88190c6d0f2641a83c88c6f56bc50d45e78bce272a310c5930b1a2c4a30dc4d11202146230cc95d11da123230ac4c527c518263ad87e10d32289a302c90111ea13aa2eec5bd0b3617722ffc83d0b3221722fbc3e307ce2bf45818ac915ee272c405869d033e19a44cb45e7898a179a2f5c239132d179e2f585de880316d40a783e907ce14f420085e68a3f0fa41f287850a3d17ae4218187150d179e48084ee8b93166c2ec45798c162a1a2b4ca87063a2baa2a7c5b71605143e2c9858f1325143634e86688a132a04b09898a89e316d40c388f5029e0f8c1f484d10f922c4c55084eb030203848cc89a689df0fa41f2810b0a31139e3ad824889bf1704ace4263839a0ce41da86d904c609f2198c4ef0a9e13c20e9c2bd06623a0c0e9802289a30f9c1f488c289730ed4b0d44b780c64c1224bc19d295a01fa231c5bd041704f40bd41bb8cea06bc95281bb0b92082c3b78026884b125c8e3430786e650fa17ec155143e15f2177c69910125762048c02301f6040404892fe85d30e440b642bfab36584c1fc95d8852302e413b428d8caa257213ac82912e1096649e893f2556255c4264247848e03940748ba6848f2e040738d48846b3c340d542178c561a3c013401380261eaa0f7c0130f3907ae00984d083cf004c3b041c780260a420e2c0130519050600981408373004c11a41ad802609620d4c013060d067e00982fc833b004c51e419b80260afa00ac0130029066600981ee82b7004c0f541518026079a0a5c013038d04fe00981c4827b004c0d64129802606a2087c0130331028e00980a28177004c05d41058026056a071c01302950336009813c815f004c08240a58026038a046c013015d016e00980a480b3004c04640538026016a028c01300b1013e0098052809b004c02840398026013a01bc0130071009e00980368047004c01340218ac205ea00dc129027e438a009c0cd0026006c13a8247033e066c36f86a9096e0674011401b848e067c066819b0dbe0134010801304ea006c08785090cda500a087c5c7048e18142fb864102a22a7c4f6810f0d8a1e6454c410f848e043c53c854b2419006e123819b0b8e09d40ce801b108e008e33e81f68037091c35486050bfe006c01194030a1a209c09086ef03431e4c64f419587524ada087c247033a066c33f81f6809b008400980cd009a091c0ce819b0dae07ca026c2750036008c549804d10121924320404d848e067c0cd86df0099008601080cc80270334009802185d20bba009c021048e067c066819b021e1b7c30285ff0bee004c00d81950b3606e436281a1098a12fc20a863b264647b48fb8b53087248220d0c0cd021e06542cd95a6832b033413a8e768043033408782751cee091c0cf819b0dbe1f4413a8013003600842cd81b90ad212da087c0cd032a09d4123810f1ced06560668275048e06840cd82ef042e21641c6833f032a0baa10bc5f70c0a091c066850f05de1b1413a84b90036008c0a889bd13da2a6454f869f242e12dc10b83b50236297408491c2860312f406942ef848e139c23142e980460ac63bd887484eb091c18082b10a1d043e36b84de819b091c066827506021a6a066c2e90cca091c1808385019a043c125819b033e0904174819d003600840fb873511150ba6123819d03360ba418083b10c360e142f08751019a1ccc0fb42e9848e1aa41778a170c2a15e42f581a50dae0ba426f838b0972109441c87f2848f0acc12345e5871a141a123c2af048d15a61de87be848f2bd41238a848a6b0e5431b424783262bbc123836505dd091e8388b01150a14d42f382470c1218142fb89fb03262bbc2b48afb0d8a1a7c2f292a08a6b1b5451181870c322722123c535048d18660ce819f017228c2130c20104c1182630c82af0c1215a425c46198c3218822b8c35d0ae22012310c2af10121fbc11c85e68c1318142ff85f70c1218845498b3110262ca23f7c6050bfe17dc30487ef15262cac40c8b28848f067c0cd809b048d17960d0819b10b20e3419f85e505d521662f58846907327b44c4808514fd1fce50b89ed153e29fc100837f0d464f44aea47ef8fde2a6440b8a9e8fdf206c40e8b368c8319047d642e985d217aa336c01b004619b23e3c5852ad6234a3e0c2b910911efe0e585ea848f0e4412346418c822a944068a9e8f5707143ce47a1808614123cec5a100a64ac23c7c7470d1a1d223c0c835295d167e33e829b03f513462cf8773106650b435886a70fd61eec1a8867109a200da244c6a309111dee3b9962c8edb0e549d2426582f205dc2b082648ed3004400681208ec305640288fa88e77130449a450f84ea143a118c539046108b6002822c852f0ebc14b441d87061072196c44706591136226873a8ebf0c9c81f4577850615da27bc56b09ed1ab6408896485630ac43564421904210823a9c72126250c162e0830484b7118c12d42ff80220bfa24ac063125d095e414825684071254101475186ae1efa17cc81705f11cfe1d18f0884470de4111472f9e6e3aea1a3c3471fe5070e3e581c28597053c16545598f9615620f3c38d03cd1c7e31190c28aef0dfc768414b8666052a27bc57709ed)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6244e583b1083e14244068b130c7621f41188a548a130e1c5a288170de62cfa20fc80904510b4609282e7069206241f283e90b5a1464428891712d224044ab88e907c60f9c0c9850f25de020416885090b06121c259841f09190b4697b83e507d216b428c885112d20b4456689c725de5844045804f055602d4b20850c85a34bbc04085a707ca0fa42d68519120223a41f183e70b060b44246450f87c60f9c28789d113be26fc2d0858525ee3f8445689c7135e0204351848c8a1f16b42878a8b154221f42c28fe1147617444f7837b095a57543f08a810d32141c04e822b069e3b84959450f8b5a145c2e8850f15cd145e2c185850abd143e0d485c30b4222b41c393af095a3f8497b819d016a590428684b30e360ad4068450d95ca1f9453143ab845652921a4c18913360d240c9898a869325dc286850f1356170c1f283e90b5a146448388b910564afc7b69007134e261c3bf87c907560d24211841d1309143e39987608a1b161495f89a689a3013ca1742318b660e9c3c2810d0a3e0c9c15c95b4845702d432041a9870e0ec40d44209872a169c10484e5008a093c20c862d0ed90496173822b024a3a8c2c083e307d20f9409581370c0a08c2092c5810b661f2c1f183e909a2186c479812489cf210420e441f8d322a6c04d962713de1a8c550422b8456272c20f8b0309ce13c617384ef83262a1a273c99704531074114441f85ce107c5814125824a13aa20fc19310562a1a200c38707621bca1f7c2b526010b9e0758af08557500c9779611038a5292115c1870b6a13bc200890111ea08ac07583e303122ccc4d18a95165a584441280e110d21d6c198422b8802042c0a780eb0ec206242c489a3165a584c56a40eb81d608ac581424987c60fa41f385f6845708ac37785ea8457143407582490b6a0aac173810b045616340a6850f07c60fa41f285190c3624043e488f5168a139c27442e78b6a08ac2c6850f09b60fa41f295a105ce1dfc28b84f112010aae0b8822b0af21952124c22b0af20aac4e1853d04910aae115853b139609260758b030a1e08ac1f294ab020e16341f183e905ce1dfc28e890111ea039c27540eb8a1e08ac1f183e90f9614342d98249029a163426888f305560fbc29d8761075613ac27481070f0a0384075875b295626ec20f89b687df143c1158579138652ac083853d0ec10aae0c08249932e092497b850e84931a6c28686210a1e08ac12483ef0556264c0cf8401138d0aae34d850d0b66143c115857907c60fa4155814f0a9e239c47588ff11ee1acc2cd819f2926270c070853b09d51ace287822b0af20fa41f2898f12ee14ec35994aa8a9f1bbc310850f07c60f9c24284870d3a1a8c0409555134a25ec4ac897685571a6c28685b30f961bbc310850f07c60f9c268854f11ce121424386990d460204aaa89a512f60e14155948f29790fbe28783e307ce2b7c4d39555033e02044ef8487029e134447342498a1a1bbc310822b0af21664124853b07dd092628782490eb621ac34c85b304560f8c1f483e507ce13a447988f911fe13444768519029e121408394ab138d1a6e115858b0b121bbc2878afd1592265cb0793b68c77269caf68a728c43143c42184ad0bbd13461f483e70f9616cc462422b89a218ec1158aa70a062a2a268c22b15ce2c0c2dd88be87570fa41f284d08457143c1158843075616f40cf957513350eae286822b0c42210c2bc83e907ca0eac4e189d112ee21f41c389b72aee26ec2a1810d074e130c97c851887570eac286822b0c42210c2bc83e907ca2b9c4cb8aaf02160e1c2a1851910fa55dc4838a4514ca22e4261450d8a1a2baa310c50d0b6616dc4cf819f13a508ae287814d0f9614342bc8799160e2acc34d85b303022744a55822b020e188430d4799908655d42de818113951d863e585b30c351c6e59c95d5140d17de2c4848713f213aa2afd2f715bd153e1f183e907ce163c2af450f8c762a1a286c5b90a1a166c2ed88430b7214342cd85d9095a176c404871b0c762a04ad184c913de2a6c350850f106a2a82287c3e307ce163cad795d48a1b18ec54385b90e3617dc3b0850f063a2b944d5850d0f322d12286c14d0af22b0c25883e307d20f9c3e4869d0a1a0e04242880911ce23b4af488c512ba2c5c2a78f6113c61d8c20e8a588ec31d84acb884510622cfa3b0c63b153620b455345f78c7617dc3b095a515351d862fb88432b2d17de2dc871b0a1e18ec3998a870dee1fc43e5871b0b7215e41f183e907ce2b2455784b10ec2121447388c50b6e17dc3ccc599107a176a3b0c6990d3a21ac57e455f8d3a157a399c14d132d143e2bf85db0c76143c41e898b0b222a02287c50f134e164456f471b8b72165c2ed86ef8c76210c543461b87d20f9430d46d9a94a54d438d46418162013c26e463b8c761904a39818713951b5e2838665071a2922320c641097e2b22362c0010af91abe215842d0bde003420a46a980ce4c8a34dc5490a862c1a336c65b085d19a62cc83208ccb0f8c1f488d30ec64e0a320c6412b4a2bda32ac53b16a51346268952a8c83061c320463787c60f9c31b4641831a265c32092ef0102272c12d83bb076e0efc2bc95a307c619545618a35142212c435083732bba3b5c44b46559026289453289fd050a080436a86a106e657740e188908c83190457e46499052) (ReplayFast.packedGroup 6 0x1c6e38d880d1022377238dcddf102e3782379c4cf0a5a019c9f842d58f26209c3dd867b05a9120e1d0839b18290b5626785bf0f26120c41382d5259a14b2377d50904851b5e41386288d7f1df43dd46b3a50a1be4944469b82b23bd2122c5ef083100ee1228243008600ea349c5ef0be617c416393668d131a4c343c07d08f119962b194dc8a6f102429b42ed8f4e1ebc17642db800a0b6a32dd63b089a1a2491c46378c6e358a32ac6d51c2519062b2807e8c774fcca9a92e6814302840d8824285d30e442b184d705d205ac05081008c6f365c71c847d1c9902ee2e083bb256605ec08980ba8c431b94749423f847e090c311955c88fb0c9c23e461b901a370a03bc84f00ed171610185c48c33006400681008c1339444088e5281af007c06b95168c0b0e4c8274429885209ca2fbc6bf015d17b605794328b1b16346e888111ba906b640f86bf035a28b40878791286517ae3aa80dd09b116d640e8e3c8b1b207440a8e5c85e30bc44b445798b2e575a0e1c6d50402070c4aa456985723f922afc58b0b1e3862203c4070949153e6018763188914ee36a81948a3f1a7434f8caa8a3b1a4c39745178cfa1ef203bc0770bd9144603b884a8a130ebc1c28207284a4b82280c37f18ed13c6a9493532721118e1c684628447255c3e492b926ee154c11144e98c121f7a270c80d1036375217dc3b3105657da162d2dd047e0bec162822c89bf16bc40b8940845320ac11440938126008a251c599106a2172231c59b21fa05ac01e83b708c601d49f642e3875a0cd4398422785c60f720d1c69905d6068c113442981b610a2246c8211df110a6032812082ff196c0bf42c18582009a173c39309c210448e386310fd101de03b818f05cd10861d8901082ff4c24219806302fd0a3e3e78c610cde0e3c3ba85630ac21ac4353828f015e0d643ac87ff0dc2014a20fc67d0f8907ae0f586b10d4e10263cb878d004d0fa61dc879f100d0b0626a82c085a31b74210416f90ae18e20adc391013605ba075c13d02ed01de0758af1132e056c168807687cf0674977415b82b601dc57e92bf072a16842a08193031259449d78a8f043626fa1f1c403097a51dc25141c7877e071a0adc07702b60f8a1f2c4c701a50f8e2a08aea82b701dc2a5854702b62b9a168c54715cd056e0c4815b09d2272a0adc7d702b608cc0c98a7a8467170443e84cf0b42055416892b102d614040b48777069e0d5c204823302f601e402d42d18b82133c07780f5049226c402d80230852137a124c5c1099e16840aa817925660a2402d835f2895056e0c989be814708040ca407780ee265c05182e702b60922127c3912b31086e2e0848702f21444144415b95d6086c0c4858507c60f9c97b824f2982020404d809502b5093e97b858507c60f9c1278081007a026c0adc08b02b6271c4d786a30c32252a127c8ad139616842b0880d07620fac79b80b10296145a10dc80d03122bac3f8821b083e064c4df8a3b0b820e3418c85071502093c0b681670aca03cc28e424f8b0a020404d850913dd086e10d81931515086e3e58585101a062457587d70b5e1fc40aa80eb07c60fa41f283e70b42133c0c9887d137e28ec2e09647139a3f841bd8a5f143227bc1d38327057208044878e6b214a40f482f90210afa211c43393030f5e1ee43da93cf2c7a1bdc7cf8fcb05660c1484880f5022e3fec243819d299e086c761424980ee2bac05182e7132e13c457e851903124bbc04085af0f960f8c1f392f7138e160c124824f1076276c25982d0849f4bbc040961107c60fa41f388692bb2093c34c90550919092697780812c22038440485cf10d209243b989d08a3b121c13292b300b60d6c03f45198b820fac1d892ef2c2207140bd45118116016a0dcc3b3105e0fba051c99700ee06e4581856915fa03ac578818b01461444575879313961b044138af68a2312cc31b40a38316206c2c2851113962b2440d94030756045c0518517948a107c5734511959e274c1d586d7160d13beaea8281258513a62e081a88633135c08980ed291906e60dc881f160506e618c81b92c262b920dcc0eb1df213a428c88692bb20e5482781b91a024bba274c31909d20c7454344e9951e4bdc5674319872a169c07583e307d20f9c23d85170a3a147caec8869209e1a643ad831909de14440dc8b1d160e13a4590451f906e207c553451d81d6147440f81931665147628b847b072a169c07595d910d2413c34c875b0632144477c81b90a33274c0c58b1c8a2311ec27780eb07c60fa41f38b33162e2cfc274c4e90966144447c41b98ed618ac1f183e5006206e491d451788f603ac1f183e907ce589c3bd962d00b220cc34c820909de1d6c28c84e911f223b42428517163a143c5994519960e143c58b4517895a12bc575850f2c7e2b0a287c6e10061123646288e7091913be07584ef161a162456a4265890e0992286c4e92702223a284c3e307ce1a8c24688ed12ba57544a5881b154d13be2c085831599121e05a80b10045107e2c58664846304941db85a102ee4acc088856d033a125c2684125816a590203bc99705ce01dc09284ef021608c44e542d185a21742118c107070e04341d8949102f608c42b08199115a299c1a4c0c12b010b4634384868463018c09583e5227101de173812503120d24168880909e2272c03b83491012)) (q (ReplayFast.packedGroup 6 0x227e17c8ca69137205472547cd901218a42ba47998d42377236fc1b503f90f6e2d78dc483530f6c2e087830351135626a89e685370fac40d8bd083a30a6c37181d085272f8c3518c5a81c70e4404d829325ba1b0c1c88207013642e2048c3b502aa0e44103809b0526038c36f82c502ce001402180b702b202421edc19303120f6a32ac0f501de18de05980b700450b161da81550722081c04d8293058a27c228cc33905320734805447f902a207472543eb973e20345d043db983606a414b831886870d447594319831e06245ab41eb896630fa0d4c1eb063a06a2132c18f03122d520f7c4b31166225caee41a983d607bc18c8265031e06245b98bef0a32016c20085c12c8e343c66a88db0352339423e8d06863307bc0f5818f03122edc61b851900b610042e096471c62356c45d81a91b1e11f4710426584ca07bc0f5818f0632203440883430a3210845d94343976a10047164319831e09940f583b10b8205ec0898f37075216bc0f78baf113e10040d4819d0caa1fe44b688fb055e034c25685d10a8e3832132c1ef031230aa0f7c1eb11ca07bc1328d31031e06245be8bf90a32016c2e096471a6633840d48cef102e11f4692426583de23940f582650686170440884b30b5e063c5ba81a900b6146468d8d130632335a1a1c18903de2fc2132c18f03122dec5fb85c10a32591c0d4805b11b634bc6768d2308fa337a0f7c1eb04ca0e1c47283430762170428c8f3702f606a408981ef101217342f083db083a067436494c1267611fa0f7c1eb11ca09941a181ef0b8206a4b23851900b618da0f7c51911620fac05585af076217040bd81130352591c79b85190b06016c0ce84870de207bca608043008a12cc35686d512d625b444d88fb04c217440a2854b0a8e44bc3e690fa86870d0c3cc48b38b0623ec46495e68f33062462144df870e0aa404d8fe12b02238419e873106b64b521a1c1eb10b60d0c2d7818904ca160c0f5959b09be12cc35686d512d625b442988fb0afa17442a392bf17b90d0e2d7818904ca160c0f584df09661ab436a896912d625b4459885311f615f42e88547025e051c1a18be517ba1e847ba837b17a90d0e1d483870552222404d8fe12b021584a608c4b181e1e643d0877f0685137e0c488e5187d099647281eb0c7e137c0c788e71786238c5df8bc116d612cc36a826491cf0ec41c282a907aa0cf45e185af177e2f045c2837b0f41137e0c4818f0b8e2d745b08b5f09661a7440885af07521ab436a87a109be09944b3836f110209fc0168957255206bc19d937506b23d12472d5f103d5238e4068bc091c3317c6268c0908fa305246fc8db1a66205c69848db901a204469748d98d4255fa46bc6a31ccd23161c395ea918712cc5df48bb9c5e205c71848b190222034724489f8b8214640d48e1e911f0aa4ac0488d8d320ffa445c1b916ad221e9008166910b317caea8be691070ec41a0873091030e041bd8b4c90eb507406448718d3a1a845f2486b855e4aa2297c52f0a5921760c48bf887b70f6c06283ea8f57207440d8e2c8f43202c97143e38b3a0f8a0ddc33f03751d8640c87a08e7f1c443d542e590421d8216dc2e505b517de40f85f684c30a0c130471b8a7a2232257c3a7095d15d638d8dd689070e7c241428f903e0a3a287c8270a1d0bee1c182fa89ef15d427b44c3877e1cfa184c819061112be08684c288cf1654a2e41ef9b2639246b0847d1c6d07ae0c981ef03d636b4119c4af1b4907ae3b681eb03de173c0c79647172a016c11987c6827f209c09f803083d736b40f784af10ba12b46d2885903d619ec02c820908cd21860c78b9090bb07bc42bcdc1096636b209fc50f0dba04fa3d0c69d25711e2699687a08afb1a8442b41eb83d650b21ffc4c707fd07be0c981ee86d70dcc1b544ef8b82133c12489b1016a030c26844d786ee13ba132c37f05064aba0f7c76d10b2135c132880903de591c02d87c683df20242e08155099e168411980010afa092405880b5006a1e240f742498b421704124809505111f1e6e18dbb1ae611f469d42659b5a135c42c862904ca18a46e285af0f8e3f8411985c71b8632349f7854b12211f1e02d85af0f4f370c6dd8d3b0633151c3e3426589ae186a02dc5c10632099404a808b090e016c0bc46418f921d8c19382b901d2156a132c5c1063203cc132805b090e190226bc4d70edb062460d44d78f9e170442c85a725de5944427808b0436016c17e84d704061db43d3853090b3063c5ca40f3871a03cc0b3485785061c72427c5c10f9e57642d392ef2ca2080c17e821a909b062460c484b9b6a20446dc484599a21a7466947798daa3702320d2b306b6190414444e59e861de4013403f837a010c01f84e4907b1ebca1546ed8f5e14c2346c68d0c9a1c843764839826246ea3d1c5bf0f4520c60c48c36905b5484a0b452fa77214ba403c65103f51ffe0fb93a126211fce0c48c06836706cc0fb47ef901a38b23e2d4f90a591efe2f794ba8f7b47fc3d592810e0a4a1a3d5c6ff0e1a4a0a0acc15911051e7eaaf82428f3b3afc96a47998ac61994ac1852c85d3133c1744797a6061eb43298f4d0a651df66db880d1b71186e30d8dc48eef117422891268ec3143c168802685ab206c40a8e4c827f04fc16a471b8e36207440a881b1ccd1d6640d8e488eab3704399c8111b89) (q (ReplayFast.packedGroup 6 0x8c2173c10d0f0a1e6a118c23105ce153c337840102aa05d40d4861b0f9e0e5402c962d0ef65844b2882b10bf21d6c91980e111920f5c06b83991a7637143e585830cf6107c1bc8d731b76156c679441f883e4be4302467b992235d46e38cf706f2156e193855a84630b9c2a7866f0cf6037e02c85f9072a1f3c1db815501be584406b82b081bf02e415088e4819b049411880b1019a13440278351012a067409e80de8d733c1430d466f89be1db22adc2b90402156a302cc7f191e1e1408687168a9f137c42c441f98fe12bc638408d8eea19bc19986b10d4e023428b43ff8eea0cf420f42e782ea20242a7818f0b9a25643b286b90bea181477f8b7f01fe2e5c15683ff01d2218417383f523111d960ba88090a9e256430d47378ec64a5233dc175182e186a2cfc39101360ab4079816701da15f624380c88aab13846e9454f82ea20242a786b92bb257d49a5454f82ea216c30d44df90b605d60c981748967030497741ef8722026c2cf41eb8dc2009a0bac1ef0afa063c0ba81eb09660aac5ca44b3835215f40ba81eb1b7a15042d685830966215c26f85d0896707bc0ba94a5016206a42be81eb10b2170c1df8f3728061f443ae88270d1201ec7bb87690e5e072c2d087c683d707bc11481eb031e07bc2a085ad03520c2c2c184b31186174448a8957178257545b544b3905e57d20f5c1ef0352063c1148bba82eb15f43b681ef05f606a40f78175061a06a40f784b30b5a15040ba818903721b242a781eb070e15042d681891222316c350882b2aee047c609810d2385153e2c18be517aa1fcc5f1417582ea06240c7888b0ec912ce17d818917be19ec0dc8c510d4212cc1868c530d9257544ad895f11ee153c0a2882b22c1153e47d85830ba222cc2aa8081298251e40708c450a9e13b21c4ccc11cb10c360dc8387076605543e888252bb2584497793eb11820afca08822f12320db41868ba88617170c1df8f37280652940ab87d107122544460807b06151aae19b87952c4515f642e857d03de2164799838b0312026c0b381c7183515f642e818910b20e440f781a901363f84acd81670c322204a01857d01aa050442b8dbd0b5a1e9a0a0c2ad0076034c35a86ab0e6e1c940a0488197fa307c60e871b1849217684581ee8fe712ccab5905a8ecb06240c785830cf62d745af85ad0a8212ccab588808b3f500ca5287690072059a2bec09b0722500c7f08769110d146e1c295888a130e14154882b204d07be0c981ee892f169c3e7838d0a11054605c8783024a0f5c2b0856d0222125c0a845099e0a1dd49e38ab506661a4498d8ebe89bf24544ab88e0891f0ce40e6859e87cf480481c8100858b1e1428d423387121d920f7c233091e0b146e281a907ce14244838e41052e16b42a08e4b09be4bbc0408cbd0d4234740f783790bfa358a284c387111e39042d685411c961d9426fc4b3197a244472643e783520a5ca0d85830a1212cc1f385410ba224544ab890510ba062426f857d17ce4bbc35082010506020411283790bfa302226fd59b09bd15f60c4888487cf062462a42c5891e08cc2c181a90b5e15f416283e7096636f42a085d112264aac46d43e79b2637443f287850ebe04344b48d4110a221f43cd8dca858b15f42d7848f0466160c0d4876d024a215c6e08dbd0a82174448989152556255c3568cf301720f5c162811107ce23822bec5af091e08cc2c181a9031224043f983b111ce12cc483857d0a82174448992ab0d5a1f946738c83053a244430e8d948afb06a42478901046606243f98297120e239c25985af0b062984487896712d625b44ab885311f617442a38cb52baa15f44758d28921f1ab468a49078762026c44494c10ac23cdc99a817a91cf364c71e87e50f0a1d7c086896910a21c5c71b887d1ac11fce2d7858303521fcc25989070a82174448992ab0d5a239a483c1a90fe6241c14b8bf2920f12cc2d785830d5a1b544b5896d10a623ec2be85d117be151c7f08c448fe7364c62887e50f0a1d7c08689690fe6214443e871718912406171848e91eb0a7405c88e491cf1f9414b8bea85c70abc171488f870e223a284c18918b9123e247818f1785123e1f08319046621642a085ad0b06063c2478bbf0966174448992ab11cd123e2d681570b062efc25985d11226245495589570d5a2dd414e878307ae15bc2848b6b2baa123a478c7e519cd123e8118bc087c306a40c78bba81f302e41c292e1091e0f84972896301f2078474548819102286a475d2bf1a3d238e14e95808cf7063c0c48b58846757c46e282b3035257c44758dbd11e208cc05c878307ae23942b08769111223244714233835257c44758dbd11e208cc33d8f051ae61d7c69d467b8cf6238e4708f311ae519ee1c8809b1fc2059c06480b50162052c3e3423391d623c40aa83b704661f3c1ca80592b36238a119c8f111d604940d495f11b7a1504b2288f511c233cc6468dc312aa0ea448892ab095a08cc3fc867b0d9e1d0c25d930908dd23d647280b1024a0e4404d8fe102ce052c06984ad0f4d23961db88e502ed23c6af8876c91d757c442c48e99ac61c6c71c48e78fca2e32464c395119123960928111033a032245dd6511175238e15896110bf2035a470cdc32baa323246dc7e51ae523264198f05209e22ee9009610814b380c05246eb856a1baa458c8370fd9) (ReplayFast.packedGroup 6 0x8bc25980c309c604ac8d04659830e30f20b7c65902de1fa60c68bbc82df207c23d8f89072a0aac4349345209e1d6c0188187189e30446028c470b1203a40b792948cb3207c23d83c3202a4f5c9a28c20856f0dcc32c403f872a169caef803e83470adc1a5838f03461fa23edc2d108d258742b080368fb318e4177c201050222a44528895119a0894177836a811b20cc04647c7921a22d49e447c18de24a823d5c377064a088ca0447a78742247a3bec6d5050a486a3b2c58f2b6d1d861dc909a87970f341e591dc835b0ef440f81ac8e9f30f40c18bbc8bef50449eb41ad835a1584b0a88030dce17da39bc8092ae11ae635186b92ba90f9615983e48e5323bc44b47179e62575235cca3f12b9130e9bc88cb113222bc261467b9132529405593c88cb31964aee466f8daa1f6232ccc6306d50cee0d7833b1e461d3c3ed93ba8c3b209c7bb402f837e00ba304c11f235117d641286088b1b16f445f4583801e0842273c4e7085503b61c68a1301da06740b6454fa49249f422991468a8b10bc06844e784aa139a1b4d3fb00e60da2273c65727e609da26fc29d276910061bd87c087ef1e4c13a430d8b1e1d82185c677004d0bb63d58dac84670cfc0db82b303f9075e4048f168217042c11980df02ea06a4118830b075a072e1c687d1077e170c0f794031e6e529466c876903ae072c0a5807b26be0bb464f430b846205d4186423182160bec06f410b81be05d40d4810b04620aac40f830b061b064c0c78b928463042c06f817504620c341d6410b8466037c3e881750352042c1df85c304ca500ca528f370ed204840e380dd032608a41fb85a10e5e1a249af93cb193d09960ba8400821708cc06f81750352047c1188193031230bc6058bff186a3064085847d037230b46198fe10d922f6434f882b2385042e086810b181508ce06f823304ca0f8406f826504660aac0c98175035203347b683f79b6236dc69c871b1b5d0f86a018125294a04440ce80f381e6121a1d6c193109909961198175032606241718c1884c31dfc1a3423381be05d40c9818f04ca3db45c940f78f2a327c1fb8659057a055c1dc87d12589037e0ba8e1701be05d40d485af075a08cc1f082610326063c6d88d71172615043af82c52c2234e426680f71b5d09860ba80df04660f841d685af0352064c0c781891b6236d45c98c190a824bbcb2883b72b360334045885719164e5409e85d102ee0f5c48980ab19e22264130448d82ea36b21f7c0cd11760f5a1f0c815109508ce1d680df02ea06a41f083b10466383c1f7818f17162ecc41b841d1022137a1f7d61125de594495f85fd0c3a4804060817687c3037c0ba81a904660f841f78811031230ca1f7c5af02ea06241f7826487c30624617423384660eb62d780df02ea06a41d68193031e06241f08db1230630645c98db7091a35c43f2875f021a1e144b48d3910a221f43cd8dae891b15046da85af019a36bc42b871b0ba234e4489815125561ab467843e182ea037c1d685af03520f8424684010a8a383c70a890709ce1f946c445459c4a36343f2875f021a1e144b48d5710a221f43cd8e1c891b05d470a848d02ea0f84200888f11ea139c3568d0489cf259c4ab889e891b05d406f8e128803063c5d743e1831205d406f83ad0b5e06a41328c2f07c20fbe60587e50ebe04343c2896917fe214443e879b18590f861c38c351866223c5ec82f912aa4aac35688e317dd0eb640887ee81bf0eb406f858107c205d43bd8e0c875b037c2c283ac858b1f9408682c4875b05d470a40df82ea037c27380df075a20241f081751c62206c6dc818907de30da06fc3ad10120f840ba81a9102a20340c4854f0b4e0e543f5848d0a8a1d6c2c187ed0ef6108469c8daf01be4a542008d708b0705d41d688150312216c60c454f90121df41f78c34880312bc45c88fc875b05d420083ad09cf064c0c48db9084230da1d6c40107c23c140d481750326062424683ad0bea037c2108d710ebe34e21d6c189032605d460c8bff056a1d7c39483ad1815123661784211b6110060c98175080236e41f08841091a0fbe1d883ee891b05d4418440187c205d420085131b5910060ba81a903121234273854f080234e22a7c75f0a9e10046b8454f918a36dc38d80cd1b5d139e0d481750312123460c8bff070e0ad43af9581181512366d88401185d0f860c9823102ea0f840c78b93176e108424643e187c208c40ba818f17262edc7fb84e71716137e3af8b82891b20345da423184ca05d60c981751012160c0d482310cde137c2a7867b1df2169c1ca95d910d212342c687ed209e1a643ad961125de59440709201010237044088d431b9a1334276959b07ae23e464b8cfd112a0de4aee467b89be05d4302823109be3702320cb9d102e2e7a185c5e1061518261d98fd90619181640b8dc28b9b2024713455b870e559a2a3cc23102e3092246c5410a8e163495f8608883f063c5ae42318462107c26f855b091a21622adc231083e137c0ba88090d821dfc9af8ee50b860efc0ab87d10b0606a40c785cd294a500c79b8689020e3c5c3ab872f19b21da406d8b9503de168403d81cb06da0dbc2ad860511e634ec6e187371b75181647f87171b75156e67b8c911ba634f46ba8dc707460804320441f8462107c0dc876c883f137c9a5423182ea153c33784010d72)))) (q (q (ReplayFast.packedGroup 6 0x259c4ab833b0fd11ab62f682fb0fdd17b60c981890b8e17b40ba8c188ce317cc2f787a48a8f1fd440e8546830b06140e58189187506160c481848c4b1eec62144a78fd22d720c2c1850462072caf884a68b031d143a3867100a1129e0d484a70b020c7497b841f0ff6189440b86ad12ce255c17c833b140516062c08f750b0d1fee0c78b5e8f771b5461f452fa60614ba33bc81b1c7d00c67a188270f26143c01886dd09ca009c33b87ba8b0f16142c38b5e8eb31d646e047f58a8e206c62d47f3902e064640e8dc2830b06140e58c3b031636f20c2c1cb030a06a40c581910bca2d5a3f4cb4905f22d7a2c0c5850b02312a0c2c1a90396306c0c287e88cdf1a7c1bf866e8487027c12144b58b0a0be425a956a8c0716fc30e423199ae08c43f987fb0fea180c4068d1c8ff71fcc2fe8d1a8feb17f417d88de8bfb17f425382648463072c3f982310bca1fb23f9c19319e51fb60c4818f169517b62f294f08397072c35287ec858f13042f641cb8fda072c16387efa5ee037a163c18f170908ae11580ca845b0b1c11647ed8396064c69d473187621cc20bfc17f2952327a0e5c7ed03260bec3f781cb10b11fbe17d805b10b11fb60c9818f0f36037c3f4c5e517291f0e3568bbe8f370ec443544e992ae13a239dcd732c8e36f22f6c09d09ba071c02280d30bda1cea3bdc397062d1dde41982b08db324d425486d90c7220f40f947758d6e0ac208ac0b502291d3e2d78bc283970f840e54407897a02d4243819b080d03c608880f0815b1b5405646eb83222f0a35dc4c10d760ac225cd3d5007a0322087c1cd06721e5484384b9021e19e40fd46e98b7e3a4c3c986e90de6004a18bc1570fa20efc9af86c1294a0c5ca0144ab81a2032426080a8859b164c3e48379010a1bacaea895512be22f442a82cc87470ae41d190f70955033e260809d019d1ce641386e50e8d1c9e260809d2c551bae35180851f4a5752111c2af04451296a0885ef25d5100e1bd87c9217d088e1118dbe87c7100c1f1935c8447357c11186b087c711d42528fb707c5088e15282990dd60acc13f832b06e2390c68b839d26f2233465b869f0402088a375c03f1c8a0acc5b146e384560922105c3b704151af611188cc8d6300fc72243ff8b060ffa353cfbf199518e606294a4862f01ec18b45ed8e4e1ce49af45838b061ddc2a745838896115c22c912a895f017c99c80828813451c9aa8445226d0ffea10914487df011420a438f828643ba198d157028a4a32173c00f21950b661bb832b0ec9049e17395650ff5006e093801b22f604cc86a403f8c7e00fa147c76927a9068e00680fa82df0b641fa8549115623bc198403f9b7e00fc3f44059850a097a01fd59b02de00fc780803f02de016441d83fe80b3068c01f816f19263c1402c41a382de20ccaf7816f007e3c140d183ef1b65068e2c1828f02de20cc01f838f209e12bc0d1818d1b91068e042837d029a10241d387cb02de20cc01f87ed0afe15843ba80e702c221b44378895031a1e0c67c8201034622f2173c5b305cd160e0b7803f1e0a53c2257c16f007e3c145de440982de00fc0468d90851f05bc01f828f1e0a2f342048421031a376a204c28f1e0a4cc217ec7db0cba09da177c4c701a10b4635b84c105630acc7ae428b8b4620cc35b87e70ed63bc41a786bd05a202bc7aa802683a302ccb2540d7840222f201fc63f007d01660c68b6e807f36fc01f87e880a71a9c35880530812135201fc03f02de20cc2f1962d0ef61d6c02c8c9318f232146568cbf06e20cac15c80e90b120b6445588ef252a330c427818717c101660b780d70542016433888330dc61d1c97780c303a1035e0b7962d0eb6589c34c85e30ef620cc2d3803f0f9e035c155884f2c224bbc158820301c2020417e85ab051634fc66e8d551aca359cb0f85890e5258ca145c395051635dc6ed8dcf021a17b2145c37906560a2c2c1863911460bbc45784af1a4d160e6758d991b16366cb0f85890e524a52145c3791a5a1f646d140d78dd605bcb1386a70ef658b41ca8155007e1f3c3a783c12c220a2c06b836d0b0604023a7d62d0eb6016433896270d4e18ac3bd8833015e143c3708eb710020e6415989092c221f0c0708619064610b433081bf1b7e1d3c15c96070c711d3e0c38c108dd734fc0c38c04807f05bc375803f0fd236fa271c3b7024a05dc27180ce807f05bc159803f067219f45568058832b06540a1812d21e10656890812b236502b61008283032a02ac50480ad112519661be96008bdb1e14257875f116e2024481904f0f36372224bc4971c8d0b8626782e081d70edc07544e38222066a130c7cb2556226445e82610fe9129e2d188b082df05bc83482af02dd125e36a8d1682df05bc6df43ef831a2ec20b7c16f0fd10fa625e80ca87bf47241f44209894a129c2078477004504a61de881f0d7a0824094835107de043c1ef802687df207c3b5934e841317e437485ec82df0e54283816f1c21068e19f81a282df390c65b8373050e05bc104903507de1d3c24b8813031a2e3c19483cf0f4e232c5e4866b139a2de224bc18d17990fbe104816f050e1a841b986591c8e204c1f789cd1b2208bc71d43ef90264bbc0408d911a2e0ca415b422f86521e9a104c7e9050e1a8423d87cf072a19641db80cd092e0fbc10482a32c224bbc088815902ee) (ReplayFast.packedGroup 6 0x1b62009c7930b7e05543e884cf1f1e14b423a84770de6004c027865726c251f200ec6a50ed9002e029810b0b4a02740aa82c90d4a1f442e3800b0b860efc15583ab0f06500ca528f37014e0b1c31784dd02fe035490081212676010c3ca875907be129426c8407126a595c31c93e7003a3cb40398c888017014c085809d0d4a16c400585350282178c053817516a6152c0c48c23096a2f5a0bac4bd07c5050602986a50a7e36f2005c05302161a9409484dd01c2178c0c48c1f00163072094c0530eed02ce02992f7021502361d8954080a7216c0598053011a11fa059c0530eaa023604688090b8e0502046c08d00a616d4094405382ea014c40480b3035213043ba818f053505d602980b30352202430381ce81670234029880901660b4402980de816713842aa88151cbd014e046880901660a2c029819302ea36c2059c8090b8e02cc0a0c1a90c5209ec1a780088167023405940538a1e09ec1ac834f09aa014c97a82e4825302346de40b38cee36f2046c8092bea02cc046881d0e65023604680b311363702059c18f016620240468141056a205c09493eb178104a6113812904c902ce42d80b2856b02340a08bbe816702cc04681410a1620242e394f1056a2074408818f0f9e2e841328f170b864d7c1df8cb10b46147215ac18f03262e72151c351063d02ce04680b2844f190440e881b179d01460288226811b216c04642278e8a1d240c8c6dd0615023615181910282142c2e3808d1dfe061424d94f08323089c40a819102821baa113c2a3044e50ec24642278a16171c317814101fe173c113918d09821232113c227031e2dfa0bbc42d21c2018c0bb42a38322073a113c0e501d22e5a0c8c141032205c49a5419182820644145826483230a8c40d81411012089c0c2818d16be064413242a385460a2c24642a38282089c0c28809091a1aec1cb8c1b0d760c5a113c8091dca13f20c8c6bb0ef5062e216815f80c603220a0c8092bea05043c281412c26050429a815f030a089c404959b057e584407088092bb24bbc040869910d21d6c77c85f7054620746c9818b17ee2f8c603832503210a8e9ca8cf30a1648cc69d8dbb1b823234266828304020de427687290449089e40481412bb2169c3e781550a16171c17682b50bea108411388ad29264afc15180d90b890bb640481410c0e037c0a088090c0e3be41d6419186e24bbcb08808101c21f620a0c5c702820bb497b8575072a0eac2a3819102820bb497b881b0c090e560a082ed25ee171c2ba815f030a142c40483950312151a0c8c191030e37721cad4031e2e13743b4920085db037c0a085cd02ea0bb20a0c141072a4bdc0e743958282037a133c7630a1905063938140835b1e447aa414183720eb40af81b90a1620240e5875d04da500c36094a502821b3c083877f0156123440d83c5079a346c65d87c71b29057e35b84a92c26202413395d910d218ac1ca83bd0fa205547c483d3035a1dac0af934528664f5c5d4961084cf0e5423482a10dca099c2d6864f0e8e030c97744a98ab6206c25485868ab720242ad878d0c0b18146e0478d90121adc254855b09fb13f41d6c17507591ade0c988090ab61e1435b880d1b891e16b0980de8d6f12a4404855b0bc512a62e386d101be1b44404855b0ec2584c2ba440f8efa063c5df407f8d6e0a743c1856d0ac20f5c03f81252b02044409e83530336103c4ea92ed0951138e05c829d09c51df629f877d021606240c9818f065a4bdc2f28bfc865b171ca78832d16991df60e5853f8a7e1c6c085818903261df497b8c1b02164bdc2608dbb04570274115477dabe2107a2f1c1890326309229fc10b032614fc97b85e31b8514fe0c78193021657c4260853f173d1ddeb09810a8ec30a8405c80ce8eb3170c3b04141a94a02d4a01824f01360e440f780d502811ade36880f88b97172c94c46ad8ef23712239c77919e50c6e23983c7063519be1bb95b885e31e141784625901619ba25ac817096908262ce820880b30e7402c42c590261df2156c5b30589029615680a480d702dc035410f8532043a2d6c8210fb503de13680f68a3f0e1cac844d58f1a13520c2c2c9030905d623d8174846b187c11a421f8b5a147a00ec01d2032087c8b3401da39a0074904461b864620bcaf045b18b5a16c460f45fd8d461e622d4c69f1c61161e0c58c408b0318945f8453f8d6e1dda27ec82709820a8437284690f161602133c4fd06a6099a29cc2b9064a3fba28fc53f09690b36100814d059914561b883250f4d144e6f08dd5001714e400544298852042a24dc0b907ae0a843b48cd909550fa614c8290813302641f44429865a179420fc19310b10fae6e982f91ba10da623c85a8865b0b244a4818485e30bc43f242fd998a147c66342d5908a32ca133c6e510420bf4a19420d80be3ec2059c7f30eb101fe10680b308ee023c03f41d9897a034406980b70335075625e935c80f701ec0ea409384ce0764049429b853620541f541cf85aa186a035c1cf00d501ce9fd836900e60cb446a438b8886499a14ad15321d6145489c40a58776055c1038295071602944ff43619e420d8437f870525190d86949870d251d0cee068849b019108c61b0842882ff019c0bf4185830a08c40e581890bda1ab419d8513083d0cee2f685fd03121ab43fd82fb031e2d8440685871db6)) (q (ReplayFast.packedGroup 6 0x12fc960422b8b520ab415592550b7a05c423188131a2a0a6c1968d1b061a2554955822b019a1a9a231d2551a390ab615685bd105255d2156c2670a010aae92a8cf304ce4954155818d1a2649542778b7485574f6c689426784ce16a492a86a684cf099c155964724aa166c02d82ad0e6e339c68d847d19ad0ab62cd83628557495468a42678b521334156853d0c2a16f41df8f3724aa05c467f8579053616241fa818d16ea166cad182ab01da319c68d826719ad0ab62d486a51032133492a8d1d0a7a1c6c1568cd719ce118c353c18d16e91a962d492551a3a14f42668813055a495468d8ce7076e063412d8b748b534954679459d899a0ab2280d2551a25106634e8ca68693005415a427d9ac211fc28084a68127024c13e42d586fa579411242c18bde3e6a149c22918da1a8c68642298d3e1a74632421185aa084435085a88423235c717419f96d21a7c5da419990e22f6434f8c3482970a4c61940eb96e223645d94095864e0ae43b187e2802b00540cf805b0446220a045c41d030900561c3801501d6052c0b685611eca0314ac04015802a022c04a80c71105025615780d081174bdc00a808b012a241c0cf80b9016a03040618199090e1cc486682c1042217c420c82290f722104b2181cb0c5615041a885ad024e167200ac3b1070e059c0b685611eca05ec05887690029052e0cf8387024a03ac0b3816d0ac23d94058814b0446034a075c387012a022c1a480ea85830ec41c3815505823d940bd80db002a0db42b3949285830ec41c385610ade0564a4941b7836e0b02342c3db09c6060c2e646778e7e1ef438487152535193e1bb95b6886310ac21888068c83107c407840e8a2f1e2c3b785168017002c765463f80164192315c00b2095125e00584968447002c111403f801600fa314c00b1d6d181e0058cc88c0b002c81a45f7801639c22fac00b1ca917b60058d9a8bc7002c63545d780162fd22e8c00b1a55173e0058e288b9b002c5e545cb801638422e3c00b1c9d17160058cea8b6b002c5c745b1801634da2d7c00b1b1516b60058d808b4f002c6bb45a5801636822d1c00b1b4516760058df28b0f002c70d45858016311a2c1c00b1b31156e0058dc88aab002c690454f8016395a2a5c00b1985151e0058e3a8a83002c6fd453f8016313a29ac00b179114ae0058e228a3b002c6e745138016396a287c00b16b514360058c3089fb002c60844e980163012271c00b1bb113860058db289ab002c6d444b5801631e2254c00b1aa9129e0058d648937002c6b3448d801634fa23fc00b1ad111de0058d6a88eb002c642446980162f82214c00b195910860058c92883f002c5cd440f80162f32203c00b17610ffe0058b8687e3002c5e243eb8016342a1f1c00b16f10f7e0058cf887b7002c62b43d38016376a1e2c00b18b10eb60058e2a872f002c7324395801634b21b8c00b19990d460058e04865b20d4aba4325801a0064295431f973a061c5ae43198d6a42ca18bcdc3030e06345af430b854a034a184c0d301960a6404142f98c464cda176c599106a175a013c7d30faa009a172c3bd2a6d0b861a7948e85a3166c50942c98016390a15ac00b17790aa600586b08537341492a8c2a8517569471e422b9db623c2113c0632951087e00586a6839f002c63c8ccb086a32fa0e5c3ff0b06072c2a7844f2499072e22d93b08353002c6f54193901e1e9a0c7c6cf041906263b18308830b002c6af417f801638d20bac00b196d05060058d908253002c61e410b9032203c62e40f9abe2014a06fc69f0d3a322a059c00b1c8902660058d16811b1b54724407f8016391a029cdbf0017064c005401d8552410a005c18f02520264059800b170a014c214400b811a0c644e68bbb00a6150438d801d0ebe2e3400595f101f21d3c029810b0fae138c03f84bd178e2db425a8ba6811b062404681cb06590236af88b75039e00740ba837b0016037c0c2858500a61f0c4b3895711a61f7c3f0875b0d3206a45dd808d02822f1c17c8b6c82eb014c3be8541081e1c6c5ba800b0e9e0dec06f858500a605fc3e183f10ba2259c5d281751771073e1bd81890016037c3f695f100162d842d785850fae014c5ae894312ce255c3f084a70d3206a604f82a9068253220a0c59d05c102ce5ca809981660a5c059800b0eda037c3b080b30eda27346de8053085234ec094800b01be029c04e876d016627343c1856d09ba03840a083d701aa02e4029871b0ebe026406681d5044d026602984290252372c6478101043e02646d3414180a610a43eb800b1bbe06a464b821f03aa36aa059c0b30252014c3b681cb021605043be84c1045636ec23e873a828305043b6812919e6002c02986f10b8e1f5c42387790b96072c02983a902161de4342896712ae234c4b688fb00161bc42e387d7108e0f6c05385852516174414584ef0a82073a145cc8f1b96248c67a426580c6019ca48412982522f0431f8859025302cc0948dc2844f35bc6bc821f18fd073e1f58c908353002c0298dcd0a26350a0bfc9132556063c3e14175895a13a20a0c00b1b8900765e1800b8016072c00e86a50bd9007600581cb0326002c352818917f9002e00586a5083d002e0c982c900a6042c04e85a5001616fc009801d05561e0ca0194a50c521b5c0d080a709ba1b3408984871322129499d8043080e) (q (ReplayFast.packedGroup 6 0x76404c849912aa090c4854499840221dc435818483b32734368854700fe202c96341619216257c42a8593070212641578099254e1b441eb818500ae044407281d902c202142e54499ac8e151c485895525563b6c7b6807e88b746b488c8133245d110622b84412295115e204838b08ae10fc89d438b88b611641c5440988124d5422e844724c5125e029847b830e04a21e8c3d11c2511ce5d78181031a3062226d0cf08372d5c0c38b9487f716040c3836287d3158ca6b40778e9601da1bac3750cb6113445043d98b6e1e8218fc31f031a0604611438f825a0e3a093c5a707a6049c2ad43d19c2e1b5468243758cb60dd4227843722750dd6895844324790dbe950929f0e164a2a1b1c4730d5a33f21a2c835209d0996154824300ae09940c2828f056a0334b23817f0e36151a147c18d00a5099602983e1096109661fd8421050a178a123c043038d090e01f80b31032216c0294089896a0dc42a5875f08e9015e04483450446015c05c80d10dee132c0648499139a0f5c00a84b9076205dc02e95f5048e090c1ea42478f7201ca121c3d10c2502261a2822300ba1bdc24b86f10112090c908920b08ba4442121c24300ae0ec41a282232085090e121809881131bdc04486f1092e015c3dc8259048e49ac0a3922c84b3099499342478112017402b834504460ec43dc83d5070a026420d824704870a0c0ba4089abea015e1a28223007e017437b8575108e015c24b86f1058a128c038c0a70985015e37b803f108e15d41a2822300ba092c1dd80b909de258c972828f07d2081c13983d927e60d8c02b84cb04b24a2403884070d3a1732038c6f7108e15d405986f709960964944818d0d3a138202bc21300ba05c423d809f0486078c1b7917924ea45c48ad805700e200ac1ba808886c74fcc02e86f706c6090c265825924090d8e0f1836287d30d14111803f0dee15d4423828f09de0ad401f80b30dee258c97580b9108e15d411183d709720fa434f9217232a0a1c072848c851f02e401f805d055a0a3c04e80c889df1bdc01f88470aea0d14111805d13ea275414783530a0e088c14889f50dee00fc42385750a2a486c15a83e9050e014a1f4c18d08410d1601f805d0dee0d14367849713ea13bc2ba8847051e179428a83e8851f1bdc14745158dee15d424b82b50166164c0e6805302ea1406155814089e70dc41e982ab0b4513be1dd829d25510d163cd803f00ba1bdc2ba8847068a1bc427784a2858b486c1fd82c489df1794261c0530963063415a44a38dee132c12c928a88c7014c20ec285031a0f8a162c5e306e20b1421043fb85060a1c1ef43458dee00fc423857500ba0d1414c80b904ee4fcc93d80d10192458c2658499087a497a1bad4b310c50dbe38692790e1a11248b04363a22647ec2249212868b0f5c3c1889d0dee02e401f88470aea017414c80d10192132c24c9122865b49dc3869272848f1bdc24b86f1048e482a147c6070d92132c94482598962172a123d1f9088e44420bcc6d51b2d036e1828486804b0094a3f910a804b0094229844723c902ae95680ab23e611748fa40ab888e112490340a38946370a02ec1a92ada36940d4805d04ae35ec0d48229050a0174a0194a50b7a0efc79b87d124aa055c37b8329105213cc1fd880519621d5c344869501b61cbc1b6859906de130c40c8dee80bb118c0518813035208a436a805d02f21bdc05592550b7a16641e4883506c652dc196828f048e1bc48cb40ab8156118c0518813035208a436a805d073a0a149698259079e232c46792ab10a61fe476d83450a9a0dd46c2866b19450dd61e788cd12ae0c34adb869f193a32642cb93d884b302ac23192d30146204c0d482290daa01741ce82850b7a0ca41958d351902361434f82590e3a12b49608d7d0b161f84280895500b64aac76d8d7e8157118c02e81a92b4614040d495a308c6028c4098229073a0a142de80ab0cd20dd45d583cf119a255c18681a517450d1623180a3102606a411486d5050a12b425f871d1bc61a746f740a38352118c05195a329dd028e0d4834507f620d420e8bad194a028c02e8d8708c6382c2c982aa883b0d140d48229194a0804051805d1b0e118c1ce82852c2617947058d530d3e1eaa1a2cca5014601746c384630352379c0558bad0792382c2c782aa8157063423140a38352118c40c8e0b079253ba02ec1a908c605e492a86f7022201746f881a9076e4fb405581252c8e08a4142956d102637a42d98edb0a76028c4b78345193623449bc804d27d105e623184ef083a06a42de8179016a05ec1db8df1102615e42cd80ed27b2351c6bd85151bd115e60c68ba48a030ca40c68b8889df06a4114828508c706a4ab68da4883b06a4ab68229083a0a146d2441d835216f40bc86f724aa017437880c5222204ac8d142ad8f06158444442ab8d3e0dfc1cd8287065256da14dce4111d23932133d293028a4572115d1c70ddd08a6115858d24aa344c11585ff05560fec37b85e10d9249541338229002a190c0b882ad10162dd414d8c67276e021417dc0c322e90ab611582ab0bc20fec133801524aa0ab420e82fb08c613cc5bb8c6910e6336a231cb7d18de21cc67042fb9a2213cc68442ada4aa099c15583fb0456178411489311a3a0bec66b42ab908608aa133d255045617fc68d422ba4aa099c68985bd0456) (ReplayFast.packedGroup 6 0x7c18480d12a8e09bc135836d02ca0e1c34d8203037502a60f280d300b607a409c846f0a5203940f2831100ca4c4403d8e7f0f0600fc0f4831100ca4c3c08d801f0152081c068954704de0db41c2823d03771d0c16488470aea06ea09cc1e902724fcc132413996a60c4403280e52622273402d40e580b607a4213865f0cba09945a985c10a5a158c2e085d9035101ee02d831d00b60c4403d81e527c60b249f1805f0b7e019406880d32a8e067474980dd0a5d017e00e94f080b713ec02d81e908de017c188805d023d016e02d807b27c60b2203dc1e90622019441381e103ca1d1c39c87fe80b707a4237805f062206fc083832300f615042d682a906a20bc41a0805a80f707a4237805f062206fc083832301ca177c404807a81cb4f146fe407b907e360c1788e0880bf07a4132405b81ca135202bc38d0b3e016c0ab80570fa2500ca5283bf00be1d743b48cd900f5015e2cf819310fa179402d80570b4e16bc23a85830b4617b4302858f0d4614f4266880f0fc256dc4ad8323027223dc159867d09da13ac36f875b07ea0bfc2d6848705dd015e2cf819310fa179402d87d7066e015c1918329056619f42ad862f07a6049c2ce86cf10121d0425d907483270ddc1bf842080af016c2f2859f10fa0cdc02b84e103260eb202bc05b0bca167c43e833700ae014c0ffc80f00fd07660ff834b04020e5418182a10776076202bc34300ae10821a1c58f0c0a56dc3d386a306e10cde28e852b0a96157c289837706521814351960880bf500c02f94a4866b131c1f2867f01a21d1c3a480b9016a0b743ff43138b8202d478a42c58c7e06120dbc4e5036e0baa14ec75f0b4d0a3642184de84cb102422b838b088244e2131c0ff0c25092625a95d50951075e0eb83351fd1075e19a81cd03ae0a743d681fa8413483c37e9210840b166401f41d7866e0ed41a1959083ab1c8c36441c38822471c10241bb86de1acc37e8703253906860fb81fd062615ea0cdc8dd0bb504c60cd91b9245204c489c419b833646ac0999116833704d40a490e682df0ca419585b082a31234271855b08fa169a08ac11507be0ea41e9411587420e741ca41138f961f241cb40f78d3e202c0e187e081e319042e640e5901e0d42030c37b0ec603a40b740578e2e0f4a00ec151031a0ad407282a90bca21f400e858b0b1e161a00ec0e505521bdc030801d00ae096440c8113073a03c42808377007e2dac23a85e50c0e10a4194876481e30aa440c80e500c2015c00e803f0dee03c45b585e507c2181c36480f681e30684154869f02260e7440c8377003a015c03082590eb21b3c07887e10cf62552078c03f003a1bdc3ac811501ca0f8402b80610552162c74f83f101e2066c2528209097a09920d0c1a10afe1534154869f022620641bb80e5024a03b4056840e834300fc37b801d108e0aa434f8113073a20641bb805700c20964adb81430c561bc48b1411385522064072806100ae007401f86f70bc61a7c0c683e30bca1b241f5858f055617141f080f7908e18ac3e040e5803a015c0308259007e1bdc11180e50f9a044c2f18421096a0e74195818d039e2dac12486e3016202d430386c9009e03dc8c24113803a014c154869f003a1bdc01f80e50f9a015c0308259048e591c08985b10556162c2c784a70dc612a2089d6470bea0dfc19581ef2b6e10d42c785550dc60faa072c057055200740d081bb03aa1a7c07288091032075c36083df091a14742d3877f0f9224c408683270ab60e8c1d5814d083d039615481d50d3e0dfc0d08223003a015c03082590f92044c12383df091a107c100814d0b2642ac072895505aa21dc040830104ca169a123c69f031a0f8c1ff832b03df0e7410086bd06d5044e15481d50d3e06840dd801d00ae018412c803f0dee1374a0181c70ed21d64252811283ab06840dd801d00ae018412c82a9007e178c21084b5073a20640ea83ab0656073a0eac421031a2daa0ddc223003a015c030803f0179068637b801d00ae018412c803f0c0e1b24089c223221e051490440f7844604ec90440bd8dee211c2ba862b0de20b12030c06100ae1bdc37886f7003a015c030803f0aea211c3159299028a458a030c1d5054a00fc0ab86f70fa20efc07b8061280607bc1c8809b048e044c02d879f0d260682030c1d505523a7c0a8805701ee17d440c837700c21a6495c896111a210741e78329031a16d2030c2a900ae07540a8828d01ee01842fa82a5017a107413140bd864606ec05e42639d3e20641bb95b70d3a063420340f782a2075402b82a904c60d2407b828c869304541529403049e0e4404d811100750a360c6828c848f091c127428d90320ddc74f83e3080e0ffc142839d0d3a0cacadb426383aa00fc37b87590f7e015ca0841d5803a01c202bc05702ea054415684b082a300740294057803a014c3c1856d0da2015c1548213031a098c20781d5003a00fc37b86d10aea0aa40a884f283ab162c2c7854f075a02740ea41518172054411188e484c706343c185ab0ada1b4402b89cd05521a7c1bf801d007e1bdc2ba80b907420ad42a3828d12aa4aacae487f90fca1dfc367826302810a3618687e10b96162c04e81d502fd007601f801d016507660df863282c30a34855401d869205841d8801d02e905860ec814102c2202c0eb807e83b30ec41c0814d0f92))))) (q (q (q (ReplayFast.packedGroup 6 0x17210fc44f00b9083622c805c8413150c02e4203889201720ffc44700b907be222805c83cf110c02e41e5887e01720f0c43d00b9077e21d805c83b310e402e41d5886e01720e7c45d00b90146413805081734c8405c41cb904e145a0dfc819055506f61c88324811b023472640e380e6038a0d6d5290455068e04b830a83131c8417c415b854e0c620a8c8270359052e29285ea827f08a400e410f854a079a074d4b7007d02ae1d48260812b20ac35540698c4e0fba030c0190345009602e8025269202aa009c06900250166225805c80270c7400981bd29e100c624685a70ab615a420f40138552004c74986212c42202437381bd00620c7402c8061059200fc0a88095014e038a04ac16f030a17dc04a84750312160a04ac47d02fd018674986e70b7e1e4c9f886f326321ba202cc10f002700fc059814b06ee06f40058031037e13a42eb832b00b2180c16480bf050a06349bc84350a1e23342c2895700260c342864059837a06fc01884e9029601642df879309fa0184404818d08fa143c2c285a127e21bcc986815a80c306fc0de84fd029600c4274832b06ee016401f82230b7e09ec1ae8061017e063423e850f0b0a026c2d084cf002651041704061837a00c427482b9044604fc35d85850a1a162c0748061012a223402e41bf830e052a02cc31d00a606f402c818708d1016604c8031007e048c14081d500b20bd40df816f039506fe0de8031063a209c09f827b069e06140c385850b1603a404a80090d46143202cc141037a002c018803f013207543e482010502088c3c983b90f460ce430181cf059202fc34f8059112225542bb937705a6061c27440598d9e048c44c834700b222f40df90050ea607ea0eac1bd007e061c1ed41cf8c0602640e5c0bf037a002c18e8193079e23344ab82c9007e00c40e584b5049209f4009824683970c740c983cf119a255c186803f0062046c0c681cf16d6004c21441bd803a1b5c164419b850a0262018c06900620c7402981998592007423d40f181e2116a0acd3f1099e1f12034c3f710521e4cab880690c2a4b34332414b863a014a08cc54900b902fe12182c880d316e40cd40478332052a002c00527e6117c0ef80d0804719dc3de81cb041100160ea804710f64fcc22f863503be008c137826b05b606f431b800502b208dc06940238cbe01a4023930927e6117c0f081df2606076401180bf058604620ecc07501a507560f0861283971ef4381870b2429070e0e28612831f06a4a9a874680e70e4c01f834500e600fcad194b704c501ce01f80732b65036606c80dd0c1d041e16f954480e700fc1c98345040a00fc08384c5072612fc0e195a3031e16e402e87b700e610b487081bb9f8e183a0c7c205064200fa0b8c835007d054e09b813b229d01f6101847900fa032209ac3cd06c504ae0958145025e43c2095d1bf0256453a078c0f1029220e2093c01f003202fa090c1cb08e20172083c03f106a177a078d145026a43a2067c11f0c52467a05cc4fb289209ca052c42d295219cc984408988de099402e402fa4aa007416495f124aa0074164802f014a273405c83d70542022466c87690956033c1dd80b924aa007416482a107ae273401781bb02424acc2b7856102ae17941c68a1310fa03b41b6882d00ce0834068872b098e0c6c02e40cf811200bc1dd80b9256615844e694a507ae495400e82c905421474067887d01da063c09340cf8172495404489cd07ae1da466c801d059200bc05282a10955022692a801d091e0b22017d255003a0b24247925500a6273492a801d0552048405c94a505920a8401f83bb005e203c0c680f1019e0ab41d6821f1012084c35183cb07fa1b2c3388fba805f49540b7801d05520ddc05c83d7020e2734a5282c90542079406782ad0112054c05c94a524aa27341568089003a0b2415080cf02de0aa430283bb256616ac1eb8107005d04861dd80b9256616ac1eb8107139a529492a801d05920a84191848f05520cfc0f780cf055a064c029860503fe02240a9802f805e16c42d785ed0e3657542c1895525561fe43678e8704f204841a993ae805f05c4295849b2baa0ae44aa92ab115e1fe418186cf005d05c63af87170951054e05c94a524aa181400e82a9007e044c1eb8107139a0b24150817108ee144c2d183ad05720d0c35195d512aa22bc21181d906061e1c45e81bf02a60a449648f2903aa3c7a0ffc0b9294a495402981ff055107be19f89cd07ae495400e82c9091e02e408394a5007e079414780f083cb07940c6848d0a3a0a741e941e587fe107c20785b50a7214d20ddc2bd046106a6235816b86ea01720b2c07300b904e61fa805c82371a7c0f740e5899e510202ec0e516a601746f640e5ab4a06a202dc411238e016a05dc56d0bb502a660f8181173101ee26482a880ab20d43b98fd108ce518c02a85de80b71dc43c0402783d204e423880e500f6009c205805b0622019498880bb03d204e423880e500f6009c202840b0c5a0d5c2b3831100ca0794986811b003e05ac3a8935680f701ec02d81e9027211bc29485c90622019405480e526220a3422640a9862201ec03280e524aa4c4203dc31103d204e423780a900b6148c294847100f6124c0f283008153055c9f0887a80f7016c0f4813908de14a407281e506220194988807b007e02a43c1930f0236) (ReplayFast.packedGroup 6 0x1f5c0708093008e097c0778d6118ba24c408540ef80660a9440c80ef17aa2f9c38d810b84f230e2077c819006606640778c390b161c6c0df8c0904ae2fea077c03304f2310a049c25f0332166c01982a504fe12fc13395a71012024c6048c5d17ce0cac08d829917f1024e0cc82671012166c25f95a7054a1f5c12f812304fe0e842d980931ac20cac1e788cb25560a243fc4093854a00cc5ed827f0332099c40482a50fae097c091822f013a03bc04981da81df00cc61c871b1801024e15287d7058206642838353069e099c404859b097e569c26e803304fe03d4077931718023034195811b17e2195404940e1854200cc15782a5033203a40708c2317ae2d446e1859b0bca4f941bf8c19018e569c61385b30f420a645f640e181d20a840198199067e043415e8257054e042c07081ed80662d5a070c0e900660a940cc85e510fa0b441c693e5008e30e407080c70a7a13342c592b912b623dc27684eb0eb60fcc17581ed02410a9e0198c40821b0cfc074850b00660a9408f82a716be304c2f28329021a011c36491b0854f142c019811f067e03a4152819904fe0a9c2cd85e510fa4f9402386c91872031c2c595a70906042c1c7864e854f0ddc285811f16ba2d3c40c8329021a08bc8da882916c10a860c6825e853700cc157844c82674a4c8ae923702660ce408f91c085130a64019858084f3140c0cc4267897e177a12fc033055e306a12dc16528be05f2081c12702050696928924103fe44ba0cfc6a105f9060e0c1924d033e48ea0c1c183033e08a40d24183830607640f0914a82fb05f410bc21703de080c8a64217a27a073c934405b80aa016a0d2c2792271067e0f7820303be44a20c1d23d24ce08ac89d417da2ae4a340ff927082f305e48a6912d0446455a0bcc179249e073c92c4179845208ac94640f7a6a60302073c69f08310316709957d1c9102ae055913d229a07bc8ab40c1815644f48a681d9225902ae055924f03fe48fa055c22b03c249a2046c033054a0974023818301d500ce15980330182384c157802f011a06642de82a50156031c062863909f252140be92b306be063464a8363010a0a9c10b80f6815702340cc85bd258202ac176818d011a00cc0608e13010a164401782af04fe33ec6e5825d0402039a07bc2a501821b2401786f1055e0d8c12e9172818306940cc40ab80660a9465c408d856603dc5df8033833200cc05593e2806702ac0cc85bd033e00cc01786f70de20694a3982ed054a1bdc1334033833e04fc36a80ab00660a841db81992c8e177406080cd04b6202414d4033805e067c09f82a50daa32f41b980ab0dee06642de827f02f20ca412f8bc30b3617744049379119a2414019817d0512141c04085e707a100ce15286d5197a1bdc13f84b30066023212fc18d033d02ae09f819f015618e412f86d5054306345e1425f833216f406292b306be12fc0be9485005e1bdc31c86f10156067c15282a1031a1284364825e85431bdc10b82678d92063412fc0eb04cd067e09f86f7033216f401782af054a09fc07b819f054212b425f80c50c720d8ca42817d25660d7c1cc83b70556085c6e1825d2932097a10bc5bd02ae166441a834525fa1fac1fc876b042e4b2a155c199054212fc31c82af005e1bdc1b186f1054d097e38e893d127e22644828c8d04020df432c825f1b7215646b842a7854a066425082a685430a84157802f0dee0d8c3788199054a177c41a81a5054f1b2412e826685434f8c0cc428f8be2103423c419f855e2e52075c0eb16d61a840cf425d855e0a9406fcdc301be325434f85fd1c2500ce1b9839d079e233448288cb113208042bb894f032e0204019825d019509b661c8181030e2e5a135c26b23d247f410f910a835753c4136828e80670a1c34f839b060e233c429864506e623344ab87dd120a193c2a9855111961f2415b811b040215dc01988bd0c3e0aec0d588790a221b4c345429d803a3fdc1644295830204a2148d2f7013608fa079d39901e60b22147c05f05910a3630095491db905468f891fb03c2444a028c3bf003a0664164810502a213042f980508503442c0f091e884fb07fc0ec9104846f08dc118c23103be088c8f9416f82de169c193848c834f454487c861f034e21fc995894512521d9c2f4874b0cce454c3d8914a84f7456c111913484f34494111913a831f12740c7426f80f2124423c426b84d6083402c910484d7442411591e684cb0b9c20a414d84aa0342056c1870a19028e05182991a09028e15780ad014636e407b818d176d028e05680a301ef06642de85c9015706642cd85bd018e031414440a3833202b415782a504fe09946458b9301460df40a682010daa164c48580f712aa35c419c83b7015509960c68bae815b385c61582a5194e09fc2db82af046a02b41658dac815b02b41b98dc301d234e211ac2010daa57f44b38957120a053c1d487cb06fe18942018577129e21243ee858b00661d3411a42618b7216542ed94590f6a184a124c80f10263922123c209052908f63799322833308f415981988487224444a92ab12ba57fcaea8396847b0abc02940f3803a04a2073c0e705a903061db812501da15840bd92b30222030407940bb8aca02ea11bd1eb23ea07649034231a3d207bc8f2406d805e04a202ec06d00b908ae229805c8453115402e422388a2)) (q (ReplayFast.packedGroup 6 0xcc028811302ea0dfcaea89550252053c04c820110ee55cc0c2413d9fee0452096c4c9006205d208ac4c9022a04960178496822b132408a8021092d04562648031007e014405981130982131c25685cb02ea04942c786a30229049609c817e822b064c08a87e112aa25744b092ab11da23440a0848500fe026402981750aae15743fb820106d60bdc46341078cfa13040198107041e1324018803f104e1b941de8051100a1d042b5856126fd041eaf883bd00661b94ad481d109920144b0584d1005e53c2050d1fb03be47c201dc2070c7609ca018c0310e5a57d4018872b0e4a131c26480a127e600ea050c0a103ea00c439587250982131c01981fb03ee06cc19c932d0362041c0aa809b07223f844448167037a0ba4170828d0ac24804a348536820f132439584c729e20c4ca348164814300c43958725098e1324a3a803b898600cc04d8fe10142056c01d40318cfa57c401884c1098e13240b284c3006606b404d87fd02b61052025d32d02c900c6263803327e642bc01884c727e600cc1a0867d03ea0ce43a081f7036606c416e804b0026062a025c0330e82131c26493f3007e041c0178277085e19b42fd804b0d7d041e019869900060b742638125085e095433685fb01b6041a092c0330191041e1e081270459012e7f094f080631cf426393f30992130401981f71cd207ec9968341024a030c12a866d0f6a06c44048339055200c41c88fe11112059c025866480630c8c15a810727aa14140c68030824b00cc06484c727e600cc39e81fb0682132404d84c2820f199430780ff020e13fa088c54f02720eb2049c131012603c40f380cd825a446a010c29d09860334010801d059103b62ad848d0e36138a010cff700a60084258403b882e0592010c3b70066239409280b1007603b40e98111004100ee19c803311ca02c433e803b027a07f40218612807704941db817b0ad6158401d81692916067201dc67d0076591c01988e5005e0edc0a581fb002213ec1f380330342219c0d484c70396060a0a5c3b702f61584092803311ca00bc0ce848702da010c151867d034100ee01988e50162049404d83911112093c2b0803a80a3004c02881770982131c0a58ee70cfa06420e5c1190412171a0c8c033086205920bbc051006605dc0a5882703961d143a486e1032105de0a580510066072c413867d0e8e1e3c38f81ea82970cfc0284095830e0f3461c853f0e3613a2028c0510372052a028c01300a205dc16280ff068202520bbc05129e1025604a8629023e186c8be414b80a2125a082d1e90d5e47ca07bc0d31a020482028d4a50162209c360940302964d7c36e803f0b86055c3e88051104e004c16386c1280610cc01985c3020a187433e82330ed20cd4209816480a301441b440c5818a03da022c04523b6051488140458286051c885403b803a0b2401983b72c8e082c00880450076034c39a84c702ee0592016c2b5005a060414185d683f300cc06941eda462488c115911e82b347b48fb81d9241104ce0ac813283b747e48f781d9241506fe88d921f03c248a20cfc19f03fe08ac922419fa286076489a415982b244c40ec914083330784937415983fe08ac9214133a4a649b40f091508247048c923912703fe48e2091c123045607849304123a26e07648a240f781ee492a08dc28123e504362dc85210216088443a410b9012175436240f7a4ca07848a440e7a20207848eb40c792e20b9476240c5818a07540f3912c818b48fc10f913c80df55b4037408d86fe0f62037cdbd011a12fc70780c707420a2c409808d097e166c444806f10fa30a406280e71c7e0b646ae40e78dee067a037c08d097e131414586f70b36222401984f101ce1b24062819f00de47b2073c08d098a12fc14586f70b3622240198835057e10ac0628024818f0d9472040c5850e32d2046d473018d01be09c8e32806702340378033018a031e0c38c3a818b01bc157808d1b7902a60548187031a2d62046c1992b4a00cc1578199011a166c226408d821603140cc85b9054a570c04680e71c2a1a8465d408d833216e42ec80c7053605a49f284c5054a042cae186c9011a043419887ad02b2186499480f6821b0a9408581990b72570c36485d9098a031c14d8169011a198c10b817927e613c499683ef03f2133c2f786a90dd9042e0cc8835011b042c0cc85b9021a088410a811b0b3206642ef8033055e0664262808d023209b2046c2a50d92023494b411baae20662085c1990b72202406285db0b32004c15794a31b86204c72640c5855e37040918013033216e401982a504fe046c2cd85c92b861cdc06393e51c92031462e8211073e042a062c3a1018a042a091c4a10331046e01982af063d0436af4819881df0c7c065d2ef0d91028e1b1914e80df0acc0374093a37246ec0f390ea80df0a6c14c80930146061c285806f01de0432037c1990b360a9436484bf04ce0274ad3806f00660abc0658363095e04aa086c19906ca0a640498187055e142c01983630de24a4c0a3813281df066434c825d013a076a051c0a3012600cc1578181083503860c38dc281270a8404981ed00663104051c199106a4bbc06385de81270a840198b570fae038401982a504fe097c0918093008e03bc3f883a10b66203c08580a30b1e1e84327832b05322fa2085cd6105b2384a077c2a50066) (q (ReplayFast.packedGroup 6 0x21e2ea8006810b174c00340818b36001a03fc597000d01f603e91e90452442a03ec1cf0446441203bc3f900e61efa038c68f00f901ae11380d080c719449f9842f04ed017e00384bf0066034c06880892b86048403185b9093e52a401140539086001a01fd5a5000d00861f68006803b575c003400b88da0592004c00900da0212004c14700da4392003c0f900a601dc06b8385000e0ebc0eb808f02aa026c97b80092981001e04c803f0166001c06d80d725ee4e62003c0d7000e014c07c80bf0592036c03882b5111e3f84005837b003a0f642d1847d0a9d007607c80bf0b5e11f42c3400b80ee0612004c28d01c5001e03b805301f202fc00e80070a1206ac009839100be00247f0809101da002c04a8187015a022c010405f80a6001c284801d007e03841ed402d8cae00ae03f9322800f014c019851b00a6001c103801300660ef405c801d023e03e4164806b021e017c1de805300ee03e41c8809b014e038c1468166800f004c07c82c9000e066c01580f900ee014c05f8114805703e423182c8800f01dc0b7801d023e18a401680f9017e0b2401980a5019e466c3da87af234a469c308863d00be00cc8ce8053000e3f840e540078066014c04d916502ba084c78d90e3125224b4015886510be021c003931c80ef0cfc03b407f8066057a03bc03300a600b4506405380a6023a038c18101b5014e06b82970222014c00e8071052a0ad2038c099006600fc07c92f70d92181c0ba80bf05920a0c90b882b01b601c42e78235075901c606d803301f200fc97b8607017e1b2416481750506485c41583872b0201c42d2808d0b4501c601980f9007e4bdc30380bf0d920b240ba8283242e20ac1c39581003a090c08491a127c201c407c82c90506080401f807f010208944a7837908fd01c601980f9007e4bdc30386c9067a07048ee402d81ae00b403881e303d2194c07c80bf003a00cc01f808f25ee0e1c28f829107ba4c443cb86070d92019403b408f81f203ca03bc629011d01160cb861f00ee53ca016c071039a00b404f80f90592096403881e90066011204fc07103c6027c261802d85c601c40e681e901f20b2400e8033008a380401640bd8236049413e91e4813f03e4019803f0722026c053823e811f470c87787b9236205248de407180e20d0406b407181ae00cc0f9807101f200fc1ee808f1daa3e843489605105600fc07c86c925ee0ad4019833b1daa1a6433180bd013e12b406981c3032902f607c862a813f03e405f82c9003a00fc38c8161127a0f6c7cb8396811f00cc0f980710d32198c07c92e1260e08ecadf81b1211638041cc868101a60324232868d095a539c315803f022603e405f82c9003a00cc0ed8719034a24f449f80e72556023c1e2839708ee0e542d1814f049a1002047c0f9017e0074afe812880e300cc0f980c5011e00cc04f94c900e1023e34080c5025a179407c82c9006602f406980d1011e049c269805e824f03e400e80330106130c0a592a8817b031409685e501f20b24019803f0282049c0ad80bd027a004c218415b81f20b24019803f07ba0e0c3d683d506b20d6c1d9862b0de253b433a81b7085603040ed817505061a7c2e8412781f2007401994fd0192049c26192a725523dc40a5c3b30c561bc40ca4141825a00cc26980d6827b03e4164801d007e0304342869f08c104b6019807b0c250316340932d00661a0433a80f9059204b4068842f018a09ac3888122825b1a0407c84ca824b046c13e822b220d04567f080ec81f303e4088c3c301ad03b601f80ed0a39041e01981c903ed02b600e80ac81b7007409440d7803a125a052c01d006618a430440218b1e0b2405f866e803b035c00e82c90cfa0054010802f0066034c06880b5011219f498180a503f607dc19f82dc81af007416480210cfa0054017803301124c0c0fd833f01ae036a07ac031271d036e33e80150066034406980db031e0ac206dc03301a21ebc18281210062121a06bc67d002a00cc19a83e51cfe1ebc06d80d0806300cc01840cd839e47d2045c16f065600842744085819a43aa03fd4c128f2480203dc1f303f6010cb0c406d828a183202cc1cf0456497202bc27b22a9014610681e500b24492018c04101a5005626495f100a6132425895f10992014c2648031002a041c04c401580f6005440784c900fd00c603d8015101e57c426484c10066131c1e6803110fa1bd4028811103e20ccc02b84968063005403d880f099201fc264803102ea1324018801509820f341ce807b2be2064c256820100a21f242e581850b1e1a8c03681410572122c040942f01ea071c23d406d804211ea00ac4c9007e02cc09684c9002a014c03684c908f501b60368015022a132426080990b96008426b86b9010a0ad443e816e80db132409280158992035c03684c9006205d406b84c902960aa409e86a3002a20bc1d981b9056a04a404285c326be4acc39282fa802b0aa40948015056a01fc1d38099059a210404540d7827a13240a582a90f920454018814f074a056c43e829f02ea0dfcaea8955030a0ae406b809882b713249cc414b89923fdc0a0413d899213042e54115899213042e584ad098e00c426482a9022a04f40a5829f056904f625684c7006213241548115027a005415a814b82fe05d409c8085091104f6264813d055200c40a08115007e) (ReplayFast.packedGroup 6 0x264004800101660084a18808500fa00cc05e83cd014e030c00a864d0ca6033c13b870701b60d8a010c009010a02cc0008095002a0264019804d0016014c1e6842b00ee00840bc40098012021c05680810002026401e804500b201f2022c009007a02b42b385650ac6000404c8033008a015c06d8061017a1c3c0604061a64e53e400c860f022a058a02bc009007a02b4040809900ae016699394f90375015e0228001002a026401980bd01820f343878dc0808b00f410280010186025400a8099006606240a58057005e529402280bd026a033a02bc015040a025401e809902960624000803300ae53e405e80cf079a1c1c6e04057807a005404c8095040a052c0c480ad01020004019860f1f8e0c7c09593290e0e02f201ec087015a02041028001012a005404c800b00a600f403b86c92646025c00c806701fa183a029c05700b24a441149256807b026400081790066013400a83cd00431c3c00ec0db1b81002600480952a3e00cc03885730002005404c80bb003a002c05e80c1019e1eb437f80210296044c3dc8171015200bc6e08a61078e08240df401d817609bc2fc80952a3e00cc03880790002030c04c803527e610ac03382772c7a0c4c3d68179009a005409586ff01b602a407083fa80130264052808d0f720074a7c8008803b018405180a5011a1ee4309803d00a605c400e80d90002005404c8033017a030407286ff01ba0d8c1e381bf015206341048bbf043601ba072c0990002014c0b88015019e038e37880dd805e02a2067c16d034a07640b740cb9b8206345df40a9812a00540ba80d708e60c7c34e8316814b005405180610002030c04a8099006605e4046804d001602a4870947509ce033c09586ff01b60fec22680a5019502a604c800100164fcc06c8033099e148c307803d0202002430782df03ed028e04c809500060232030c09900ba0234029815502ae113202ec10b011901060ab8155063d0006a7e8099012a54a401980a9129a17c413780ad0bde127402086310146096c02e870d01aa023440480610002073c101813720c20c3c8c5406181322534318849d012a54a405694fd006602a4020825b00ba17bc2f8826f01461c3406a84db265a01848a88ea91d4a43e410e830f0c26436c16b81a681ab036c04a80150136021418f87e70197035c0ba406181b6005404c81ef041204ec74d8e9d21b20c3c04d80b300de0c7a02ec09900820254a7e80330152096ca94894d0bde17c413780a3002a4cb4061805d22963aac7568209027604bc86e90ed061e035404d80b3010a047c08e806f089a0cbc030405d828a017484991772396499c84a8269026e21e48c78939061e094c0538963251d02a64a685f104de17bc24e932d2a524c8c35780b301c6133c085815506aa0d9c120941c814702b405190032002443490381ff015247d2051c0ad07e6028c748910b1d1e07bc88380a9a6461abc03380b30a4e4fc2051c0ad039e080c7fe8fff020a47cc05985270479027e367836102b21be48fa81ff221901f60cf925703324552036c1651785019608c813923aa09449284003813e000a026c07d23d6481c115910c808b01dc217842b2646045c067403981ae032a001c1710d3205a403680a900061ee412d802986721da200fc153232646440e790de800705c4aac81230d3200cc001808500e2042c036801f015213640b480911cc21b2406b80530c2613d427b800b0c461eb4361868300521e240d780fa805304cc309803303e6019402680c9007200cc05e8029090200bc02281bf02860f1c0514045828e051402291168153048c34c8033000601b400f817102d21b2407291c700161ee43d980a8808b07fc0ec913321e6445432380448153184c06b803301fa098c04b81b50f39007e042801f01ba58dc085406d82e2048c0b480911cc2021434c803300061b2406b955900e2042c06c816b09b2183c03684f50c46002a036c60f07de002c3d680530122002c3dc812b00da091c530802f015105ae0b881690d3200cc00180e50a66471c3d6800a82d31a6401980030d92035c3df842b2646039403381ba824705c401987bf0a8a05a4091816a82d300c4a2f412382e21b2431181a3082a01460918051024605a489481d5227105de01984b701a105d6023818701bd05be0f0914e82db49ac0d2822b227d05a609181e7043e48ea0b3c32d0e0a1bfc93841658daa2dd2072c0b301c900160fd800503f9039605680e482c30a4c697415982fa0d8438686ff24e607fc8ac415183b6056437d815082bf02ac387870d021b49d494881d924b9001e08680068217042c00340c7818e001a037c06f000d05769f2800680b7016c003415b84c2001a0a7d5b1000d02ee05d8006829755b4003405580aa001a0a4d3e3000d0506ade8006827b140c003412d8b92001a094c649000d049e1f48006824b585c003411b8792001a08ad587000d044e13a8006822325c4003410f8c16001a084c257000d03e611c800681e7086400340ed859e001a073d3d9000d038eaf4800681c31b6c00340db869a001a06bd5a3000d033ea428006818b4e4400340bfa8e6001a05cd3d3000d02ce2dc8006815b165400340a78b76001a052c823000d027e41f8006813716f40034099898a001a04ac4bf000d02464148006811f177c003408d8bb6001a045c5d9000d)))) (q (q (ReplayFast.packedGroup 6 0xcc04580b3029900060048001012a026401980c90016003400380bd006e000c01c4007800e000404a8099006600ac0c584950bf21a1c023400d8016002404c8033001a17bc313862d0056004a006c00b0066001c004809501320fbc20a800f001a004401a963701764f3c3d9801382b200741b04011812a02641f78007000200cc20a800d0092184c00880470d5e004c30780ad023a026c3dc808c80270254307800b000e02b400480990066047404d808d0006007c04f817c8017001c04a80990026002c33c86130052185a005c021000200cc06480950132005c01080010066032404a801501323b14005932d082a4e84006801905cd004e04a8021002a0264009801b1d8a0fbc005401b8042004c00080330192025404c801784e2012c0fb40138042001c04a8015013201a433c802d027a01540a580e30181001e00d8017004200040ae80c501ae026400a8013000e00b404a8411001200cc064803b00f61ee4012403baa8e09c408486f08037026400b8007005a000400d80ff1f8e192c07494690075009601280bc8077026400b8007005a025420880c1002a052c04a80df031a03aa00dc03b0132004c04a8007082200cc00d403b802e008404c8013000e00b404a84110012184c3dc8024803702f4a7c801a802f005404a801700ee00ac04c8007082200cc05e8015012a005c03b802b0132000c0038411001200de022807c802f004c00b8099012a001c2088009006e00e606086ff019d00de04c8095000e104401980bc804b0304387807c802f000401994e70191004e04c8095000e1044019804d004a005c0098099012a001c2088009006600841b081790dfe496c1159158804b026404a800700a5005e04c8095000e104400a803300ee005c0158236802f005404a80770056001c0168013013202542088009002e1c1c939925b03b24a3a00bc099012a001c2088003021a004e04c8095000e104400480150066009434c800300ee00b400b802b01421c14009402d812a005499b80732829009604c802502f2002438680990066008411840258012026401980250df21c348f7822306c1009604c8178802f1c4c3809215084a47bc11491108027497c0ef927a800f005400389630bde002404a8099006619e4009800306c200ac00b80ab046e1bfc386816703b2496a009c099002a19e40038963001202540198013004a10940054017884a005a009c5ef0055001e2f885ef002a029c0098091018e20141a78007040a00da003c015002602440638571000200cc053880506b60d3c85c8007013219e400480950d920092003c5f10bde025404c8033085e229c99194d1000d009600b815f02a1005e9a481590049004e01080130cf2002a009c0151d8a00bc0538001012a026401993530826003c00693510092004c08580c705e6183a009c099012a104c00885f300261362004c02d002e026404a800100660324004932d03ee532c0fe402d8012025404c862700510026016803901320022016c099007200ec0178171005a036c05480c08077005c00a86f1013200e40488009801200cc03e83cd017900e60108016805b005400b809500ee4c5c01680e10d9100b604c8095002a005c03b9411262e0ef4017803300e6062499b862d007a4fcc01d402180020264016401781b600546e08015004200ac02180950132005c019805b00720f340124039827a0924725401d803a07fc066401da20e07bc8864017812a0264021932d00420074019802b002e00e401780188073005400e80210056025404c80db00020c7c01c92ef015205f200cc09b03ee07f40ee9310802f005404a809901b600040068413002e13d4062831f001a0064019857c802f026404a800d082602b400b8415051e18c4a2f801501b6010402e808501aa4a7493c81ef252d010e010802b003a002a01ec015012a036c000803d00720c7a015c001013200aa01ec0150132036c000803d0155008604c802127e6007404a865d0bde010c029c4110015010e04c93f3012a03cc00583ef082a183c0b986128043005400e80210496025403b85ef0002026401980c900a6055c132804280a702542fc800100660324343801d0bde02640298661001610441f78415008e183c30983150ed1014e04a85f9000200cc0648687002a007401085ef1c2602640c58047082201340328e36808f02cc05684cf00b9008600a809500ee007404c8033004200bc863804381b6000400a809902f200f618f92ef0151008600a809500ee036c000809919f600840bc818d16f6035c97781608043025404c8033218d00760008095002a00cc00e80a7012204a40888125100a1ec43d48679015e0d3c1ad80f9029e04f405d86970d924b543cf80c90c26010c081401d803a036c00a8dc10cf2025404c8021005310441f784150c1e184c0ad8028804306340198099002a025406d80010192539c05e80cf079a0f1c1fd8bbf00fa02d405880d7023600e426887b903da06fc08c8388803b005401780db003a035c18f401d800200cc00a80990012018c01780db012a0c7c0778187018a4bbc02380690181002600a801c8003005404c80330002002405380b3010a0084a1880bd00fa0f3401e80531b821c3c38380c1262e033a029c0990012021400080b3004250c403e8033017a005426f80db01da011638380ce807b) (ReplayFast.packedGroup 3 0xc0078017017200240178033050a00449058145222100460c68010800b0d8c001800100660014340812b004e0cfc0838022802f000c05c810f019500260178008801f000400181490172003a00ac001017d001e0488006800b000c340800100660484002808880271b0c0a086c6802301b45df400f805e1bc2006c6810005002e0008081013a039c1229448801304fc68c4003800200cc0688009000200c40fc800b00060224a4a80f5024e023c3dc87b32872071409880f103ca024a005c0ad00fe54a2004c00100660024047812700a203440fc817701661eb43dc81c30a6100260008120800f000404740038002)) (q (ReplayFast.packedGroup 2 0xfc0a58001000a0024059812d089900260a580330002034405b80d3000a000c08f8089024239fc30794490bde17e4005831f0046017c0098008801700cc00080d101a601d4027800a80230014226400f800200cc0354009800200cc07b4005802a00bc00180010172043c0a4800f002e001400a80010292) (q (ReplayFast.packedGroup 1 0x1404080e7001e0034044400582960042001c003021e000c05c8033000203440698075000a0024041800707f604aa004c0090a32000a004c0030d02) (ReplayFast.packedGroup 0 0x30002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34055 : (runProg 6 (evenMask 217) (s34055,get4 s34055 0) p34055).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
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
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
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
  have Z6029 := (m.poolC false [5, 6] [12] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [12] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 43] [12] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 43] [12] 0 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h12 h16 h39 h68 h72 h80 h84 h103 h108 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u76 := (R u12 Z565 12)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3259,Z6470,(R u1 Z3 1)⟩,⟨(R u29 Z1044 29),Z4350,Z7662,(R u29 Z1044 29)⟩,⟨Z1737,(R (R Z5239 u39 39) u103 103),Z1737,Z1737⟩,⟨(R u113 Z2515 113),Z5779,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z247,Z3495,Z6608,Z247⟩,⟨Z1203,Z4519,Z7803,Z1203⟩,⟨Z1940,Z5444,Z1940,Z1940⟩,⟨(R u124 (R u84 Z2674 84) 124),(R Z5964 u68 68),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R Z509 u76 76),Z3718,(R Z6814 u68 68),(R Z509 u76 76)⟩,⟨Z1380,(R (R Z4646 u39 39) u103 103),Z1380,Z1380⟩,⟨(R Z2184 u108 108),Z5546,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2845,Z6114,Z2845,Z2845⟩⟩,⟨⟨(R u16 (R u12 Z778 12) 16),Z4136,Z7227,(R u16 (R u12 Z778 12) 16)⟩,⟨(R u29 Z1510 29),Z5117,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2330 45),Z5667,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3012,Z6280,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3292,(R Z6505 u108 108),(R u65 Z29 65)⟩,⟨Z1114,Z4388,Z7691,Z1114⟩,⟨(R Z1786 u39 39),Z5263,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2532 49),Z5801,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z290,Z3547,(R Z6644 u108 108),Z290⟩,⟨(R u72 Z1237 72),Z4547,Z7845,(R u72 Z1237 72)⟩,⟨Z1971,Z5469,Z1971,Z1971⟩,⟨Z2750,(R Z6000 u68 68),Z2750,Z2750⟩⟩,⟨⟨(R Z562 u76 76),Z3767,(R Z6835 u68 68),(R Z562 u76 76)⟩,⟨Z1412,Z4679,Z1412,Z1412⟩,⟨Z2229,Z5567,Z2229,Z2229⟩,⟨Z2867,Z6150,Z2867,Z2867⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4170,Z7338,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1557 29),Z5147,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2362 109),Z5700,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3043,(R Z6374 u108 108),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u124 Z3308 124),(R Z6544 u108 108),(R u65 Z68 65)⟩,⟨Z1143,Z4436,Z7737,Z1143⟩,⟨Z1824,(R (R Z5290 u39 39) u103 103),Z1824,Z1824⟩,⟨(R u49 Z2579 49),(R (R Z5827 u39 39) u103 103),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z382 72),Z3593,Z6692,(R u72 Z382 72)⟩,⟨(R u93 Z1287 93),Z4584,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u72 Z2072 72),Z5490,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2780,(R Z6028 u68 68),Z2780,Z2780⟩⟩,⟨⟨(R u12 Z581 12),Z3829,(R Z6853 u68 68),(R u12 Z581 12)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z4720,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u12 Z2249 12),Z5604,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2888,Z6200,Z2888,Z2888⟩⟩,⟨⟨Z953,Z4214,Z7388,Z953⟩,⟨Z1604,(R (R Z5170 u39 39) u103 103),Z1604,Z1604⟩,⟨(R u109 Z2421 109),(R (R Z5728 u39 39) u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6412,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3359,(R Z6574 u108 108),(R u65 Z126 65)⟩,⟨Z1172,Z4476,(R Z7769 u108 108),Z1172⟩,⟨Z1847,Z5418,Z1847,Z1847⟩,⟨Z2626,Z5864,Z2626,Z2626⟩⟩,⟨⟨Z459,Z3649,(R Z6766 u68 68),Z459⟩,⟨Z1348,Z4616,Z1348,Z1348⟩,⟨Z2151,Z5520,Z2151,Z2151⟩,⟨Z2818,Z6070,Z2818,Z2818⟩⟩,⟨⟨Z696,Z3879,(R Z6877 u68 68),Z696⟩,⟨(R u93 Z1493 93),Z5072,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2313 109),(R (R Z5628 u39 39) u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2964,Z6242,Z2964,Z2964⟩⟩,⟨⟨(R u84 Z1017 84),Z4250,Z7641,(R u84 Z1017 84)⟩,⟨Z1659,Z5217,Z1659,Z1659⟩,⟨(R (R Z2487 u80 80) u108 108),Z5752,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3182,Z6442,Z3182,Z3182⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3264,Z6476,(R u1 Z11 1)⟩,⟨(R u93 Z1076 93),Z4356,(R Z7668 u108 108),(R u93 Z1076 93)⟩,⟨Z1753,Z5246,Z1753,Z1753⟩,⟨(R u113 Z2519 113),Z5785,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3501,Z6616,(R Z270 u8 8)⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z4524 u39 39) u103 103),Z7811,(R (R Z1222 u8 8) u20 20)⟩,⟨Z1947,Z5454,Z1947,Z1947⟩,⟨(R u49 Z2693 49),(R Z5976 u68 68),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u12 Z518 12),Z3733,(R Z6821 u68 68),(R u12 Z518 12)⟩,⟨Z1385,Z4652,Z1385,Z1385⟩,⟨(R Z2188 u108 108),Z5553,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2850,Z6122,Z2850,Z2850⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),Z4146,(R Z7250 u108 108),(R u16 (R u12 Z784 12) 16)⟩,⟨(R u93 Z1530 93),Z5128,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2334 45),(R (R Z5672 u39 39) u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3023 u60 60),Z6350,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨Z35,(R u124 Z3296 124),Z6512,Z35⟩,⟨Z1124,Z4402,(R Z7698 u108 108),Z1124⟩,⟨Z1800,(R (R Z5269 u39 39) u103 103),Z1800,Z1800⟩,⟨(R u113 Z2552 113),Z5809,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z298,Z3568,(R Z6652 u108 108),Z298⟩,⟨(R u72 Z1241 72),Z4552,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z1975,Z5474,Z1975,Z1975⟩,⟨Z2763,(R (R Z6004 u68 68) u108 108),Z2763,Z2763⟩⟩,⟨⟨(R u12 Z569 12),Z3794,(R (R Z6841 u68 68) u108 108),(R u12 Z569 12)⟩,⟨(R u12 Z1419 12),Z4696,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2233,Z5575,Z2233,Z2233⟩,⟨Z2871,Z6165,Z2871,Z2871⟩⟩,⟨⟨(R Z906 u20 20),Z4186,Z7342,(R Z906 u20 20)⟩,⟨(R u29 Z1568 29),Z5152,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2381,Z5712,Z2381,Z2381⟩,⟨(R u124 Z3080 124),Z6382,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3317,Z6552,(R Z87 u68 68)⟩,⟨Z1147,Z4447,Z7742,Z1147⟩,⟨Z1828,Z5294,Z1828,Z1828⟩,⟨(R u49 Z2590 49),(R (R Z5833 u39 39) u103 103),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R u72 (R Z400 u68 68) 72) u80 80),Z3613,Z6700,(R (R u72 (R Z400 u68 68) 72) u80 80)⟩,⟨Z1307,(R (R Z4591 u39 39) u103 103),Z1307,Z1307⟩,⟨(R u72 Z2076 72),Z5499,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2784,Z6035,Z2784,Z2784⟩⟩,⟨⟨(R u12 Z585 12),Z3850,(R Z6858 u68 68),(R u12 Z585 12)⟩,⟨(R u29 Z1475 29),Z5058,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u12 Z2257 12),Z5610,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2892,Z6210,Z2892,Z2892⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4222 u39 39) u103 103),(R Z7539 u108 108),(R Z959 u20 20)⟩,⟨Z1624,Z5178,Z1624,Z1624⟩,⟨Z2452,Z5733,Z2452,Z2452⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6420,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3382,Z6582,(R u65 Z130 65)⟩,⟨Z1181,Z4490,(R Z7777 u108 108),Z1181⟩,⟨(R (R Z1866 u68 68) u108 108),Z5425,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R Z2651 u20 20),Z5915,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u12 Z475 12),Z3672,(R Z6771 u68 68),(R u12 Z475 12)⟩,⟨Z1354,(R (R Z4624 u39 39) u103 103),Z1354,Z1354⟩,⟨Z2157,Z5526,Z2157,Z2157⟩,⟨Z2831,Z6078,Z2831,Z2831⟩⟩,⟨⟨(R Z719 u80 80),Z3883,(R Z6975 u108 108),(R Z719 u80 80)⟩,⟨(R u93 Z1497 93),Z5093,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2317 109),Z5645,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2971,Z6248,Z2971,Z2971⟩⟩,⟨⟨(R u84 Z1024 84),Z4318,(R Z7645 u108 108),(R u84 Z1024 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5222,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2496 49),(R (R Z5762 u39 39) u103 103),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3206,Z6450,Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3272,Z6482,(R u65 Z21 65)⟩,⟨Z1091,Z4367,Z7674,Z1091⟩,⟨Z1759,Z5253,Z1759,Z1759⟩,⟨(R u49 Z2524 49),(R (R Z5791 u39 39) u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z281,Z3527,(R Z6629 u108 108),Z281⟩,⟨Z1229,Z4532,(R Z7822 u108 108),Z1229⟩,⟨Z1954,Z5458,Z1954,Z1954⟩,⟨(R u113 Z2714 113),(R Z5984 u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z550,Z3756,(R Z6825 u68 68),Z550⟩,⟨Z1394,Z4660,Z1394,Z1394⟩,⟨Z2199,Z5558,Z2199,Z2199⟩,⟨Z2856,Z6134,Z2856,Z2856⟩⟩,⟨⟨(R u16 Z793 16),Z4152,(R Z7274 u108 108),(R u16 Z793 16)⟩,⟨(R u93 Z1534 93),Z5138,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2338 45),(R (R Z5682 u39 39) u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 Z3030 124),Z6356,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3300,Z6528,(R u1 Z39 1)⟩,⟨Z1133,Z4416,(R Z7713 u108 108),Z1133⟩,⟨Z1815,Z5280,Z1815,Z1815⟩,⟨(R u113 Z2556 113),Z5816,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3574,Z6660,(R u72 Z328 72)⟩,⟨(R u84 Z1245 84),(R (R Z4560 u39 39) u103 103),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2042,Z5479,Z2042,Z2042⟩,⟨Z2771,(R Z6012 u68 68),Z2771,Z2771⟩⟩,⟨⟨(R u12 Z573 12),Z3806,(R Z6845 u68 68),(R u12 Z573 12)⟩,⟨(R u84 Z1441 84),Z4706,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R Z2238 u108 108),Z5583,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2876,Z6182,Z2876,Z2876⟩⟩,⟨⟨(R u84 Z921 84),Z4196,Z7348,(R u84 Z921 84)⟩,⟨(R u93 Z1582 93),Z5160,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2386 45),Z5719,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u124 Z3087 124),Z6390,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3333,Z6560,(R u1 Z91 1)⟩,⟨Z1155,Z4456,(R Z7750 u108 108),Z1155⟩,⟨Z1832,Z5299,Z1832,Z1832⟩,⟨(R u113 Z2604 113),Z5839,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R u72 (R Z404 u68 68) 72) u80 80),Z3619,(R Z6721 u68 68),(R (R u72 (R Z404 u68 68) 72) u80 80)⟩,⟨Z1321,Z4600,Z1321,Z1321⟩,⟨(R u109 Z2115 109),Z5505,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2789,Z6050,Z2789,Z2789⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3866,(R (R Z6866 u68 68) u108 108),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1485 93),Z5062,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2299 45),Z5615,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u113 Z2927 113),Z6222,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u84 Z969 84),Z4227,Z7567,(R u84 Z969 84)⟩,⟨Z1645,Z5192,Z1645,Z1645⟩,⟨Z2456,Z5739,Z2456,Z2456⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6426,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3456,Z6590,(R u1 Z195 1)⟩,⟨Z1193,Z4506,Z7782,Z1193⟩,⟨(R (R Z1870 u68 68) u108 108),Z5432,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u124 Z2659 124),Z5939,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z495,Z3691,(R Z6775 u68 68),Z495⟩,⟨Z1358,(R (R Z4631 u39 39) u103 103),Z1358,Z1358⟩,⟨Z2162,Z5533,Z2162,Z2162⟩,⟨(R Z2837 u103 103),Z6086,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z724,(R (R Z3942 u39 39) u103 103),Z7026,Z724⟩,⟨(R u29 Z1501 29),Z5098,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2321 109),Z5654,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z2983 124),Z6258,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u84 Z1033 84),Z4328,Z7651,(R u84 Z1033 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5227 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2507 113),(R (R Z5767 u39 39) u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3211,Z6456,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3279,Z6494,(R u65 Z25 65)⟩,⟨Z1106,Z4379,Z7682,Z1106⟩,⟨Z1763,Z5259,Z1763,Z1763⟩,⟨(R u49 Z2528 49),Z5796,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3536,(R Z6636 u108 108),(R u72 Z286 72)⟩,⟨(R u84 (R u72 Z1233 72) 84),Z4538,(R Z7829 u108 108),(R u84 (R u72 Z1233 72) 84)⟩,⟨Z1963,Z5464,Z1963,Z1963⟩,⟨Z2734,(R Z5992 u68 68),Z2734,Z2734⟩⟩,⟨⟨Z557,Z3761,(R Z6831 u68 68),Z557⟩,⟨Z1406,Z4672,Z1406,Z1406⟩,⟨Z2211,(R (R Z5562 u39 39) u103 103),Z2211,Z2211⟩,⟨Z2861,(R Z6144 u108 108),Z2861,Z2861⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4162,Z7323,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1553,Z5142,Z1553,Z1553⟩,⟨(R u109 Z2358 109),Z5688,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3034 124),Z6364,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3304,Z6538,(R u1 Z44 1)⟩,⟨Z1139,Z4426,Z7733,Z1139⟩,⟨Z1820,(R (R Z5285 u39 39) u103 103),Z1820,Z1820⟩,⟨Z2575,(R (R Z5822 u39 39) u103 103),Z2575,Z2575⟩⟩,⟨⟨(R u72 Z334 72),Z3579,Z6674,(R u72 Z334 72)⟩,⟨(R u29 Z1255 29),Z4570,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R Z5484 u39 39) u103 103),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2775,(R Z6020 u68 68),Z2775,Z2775⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z3818,(R (R Z6849 u68 68) u108 108),(R u16 (R u12 Z577 12) 16)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z4715,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2243,Z5599,Z2243,Z2243⟩,⟨Z2881,Z6192,Z2881,Z2881⟩⟩,⟨⟨(R u84 Z925 84),Z4206,(R Z7363 u108 108),(R u84 Z925 84)⟩,⟨(R u93 Z1592 93),(R (R Z5165 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2409 109),Z5724,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u124 Z3096 124),Z6401,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3351,Z6568,(R u1 Z102 1)⟩,⟨Z1165,Z4467,Z7754,Z1165⟩,⟨Z1836,Z5306,Z1836,Z1836⟩,⟨(R u113 Z2614 113),Z5848,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3639,(R Z6755 u68 68),(R u65 Z441 65)⟩,⟨Z1330,Z4606,Z1330,Z1330⟩,⟨Z2133,Z5514,Z2133,Z2133⟩,⟨Z2809,Z6060,Z2809,Z2809⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3875,(R Z6870 u68 68),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1489 93),Z5067,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2305 45),Z5623,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2942,Z6230,Z2942,Z2942⟩⟩,⟨⟨Z979,Z4238,Z7633,Z979⟩,⟨(R Z1655 u80 80),Z5213,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2483 u80 80) u108 108),Z5745,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3169,Z6434,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3488,Z6598,(R u65 Z227 65)⟩,⟨Z1198,Z4514,Z7790,Z1198⟩,⟨(R Z1920 u103 103),Z5438,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z5956 u68 68),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z505,Z3712,(R (R Z6799 u68 68) u108 108),Z505⟩,⟨Z1368,(R (R Z4636 u39 39) u103 103),Z1368,Z1368⟩,⟨Z2179,Z5537,Z2179,Z2179⟩,⟨Z2841,Z6094,Z2841,Z2841⟩⟩,⟨⟨(R Z772 u80 80),Z4130,Z7162,(R Z772 u80 80)⟩,⟨(R u29 Z1505 29),Z5110,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2325 109),Z5659,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z2987 124),(R Z6268 u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u84 (R Z1039 u68 68) 84),Z4336,Z7656,(R u84 (R Z1039 u68 68) 84)⟩,⟨Z1733,Z5234,Z1733,Z1733⟩,⟨(R u113 Z2511 113),Z5773,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3235,Z6464,Z3235,Z3235⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3260,Z6472,(R u1 Z4 1)⟩,⟨(R u29 Z1051 29),Z4352,Z7663,(R u29 Z1051 29)⟩,⟨Z1749,Z5241,Z1749,Z1749⟩,⟨(R u113 Z2516 113),Z5781,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z256,Z3496,Z6610,Z256⟩,⟨Z1205,Z4520,Z7804,Z1205⟩,⟨Z1943,(R (R Z5446 u39 39) u103 103),Z1943,Z1943⟩,⟨Z2681,(R Z5966 u68 68),Z2681,Z2681⟩⟩,⟨⟨Z510,Z3719,(R Z6818 u68 68),Z510⟩,⟨Z1381,(R (R Z4647 u39 39) u103 103),Z1381,Z1381⟩,⟨(R Z2185 u108 108),Z5550,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2846,Z6116,Z2846,Z2846⟩⟩,⟨⟨(R u16 Z780 16),Z4138,(R Z7231 u108 108),(R u16 Z780 16)⟩,⟨(R u93 Z1527 93),Z5118,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2331 45),Z5668,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3017,Z6284,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3293,(R Z6506 u108 108),(R u65 Z31 65)⟩,⟨Z1117,(R (R Z4390 u39 39) u103 103),Z7692,Z1117⟩,⟨(R Z1788 u39 39),Z5264,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2549 113),Z5802,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z291,Z3563,(R Z6648 u108 108),Z291⟩,⟨(R u84 Z1238 84),Z4548,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1972,Z5471,Z1972,Z1972⟩,⟨Z2754,(R (R Z6001 u68 68) u108 108),Z2754,Z2754⟩⟩,⟨⟨(R Z563 u76 76),Z3773,(R Z6838 u68 68),(R Z563 u76 76)⟩,⟨Z1413,Z4680,Z1413,Z1413⟩,⟨Z2230,Z5568,Z2230,Z2230⟩,⟨Z2868,Z6154,Z2868,Z2868⟩⟩,⟨⟨Z883,Z4171,Z7339,Z883⟩,⟨(R u29 Z1564 29),Z5148,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2363 109),Z5701,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3044,(R Z6376 u108 108),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u124 Z3309 124),Z6546,(R u65 Z69 65)⟩,⟨Z1144,(R (R Z4438 u39 39) u103 103),Z7738,Z1144⟩,⟨Z1825,(R (R Z5291 u39 39) u103 103),Z1825,Z1825⟩,⟨(R u49 Z2587 49),(R (R Z5828 u39 39) u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u72 Z383 72),Z3594,Z6694,(R u72 Z383 72)⟩,⟨(R u93 Z1292 93),Z4587,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2073,Z5494,Z2073,Z2073⟩,⟨Z2781,Z6029,Z2781,Z2781⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),Z3830,(R Z6855 u68 68),(R u16 (R u12 Z582 12) 16)⟩,⟨(R u29 Z1469 29),Z4730,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u12 Z2251 12),Z5607,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2889,Z6202,Z2889,Z2889⟩⟩,⟨⟨Z954,Z4215,Z7391,Z954⟩,⟨Z1606,(R (R Z5171 u39 39) u103 103),Z1606,Z1606⟩,⟨(R u109 Z2424 109),(R (R Z5730 u39 39) u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z6414,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3372,(R Z6576 u108 108),(R u65 Z127 65)⟩,⟨Z1175,Z4479,Z7770,Z1175⟩,⟨Z1850,Z5419,Z1850,Z1850⟩,⟨Z2628,Z5865,Z2628,Z2628⟩⟩,⟨⟨(R u12 Z460 12),Z3651,(R Z6767 u68 68),(R u12 Z460 12)⟩,⟨Z1349,Z4618,Z1349,Z1349⟩,⟨Z2152,Z5522,Z2152,Z2152⟩,⟨Z2820,Z6072,Z2820,Z2820⟩⟩,⟨⟨Z715,Z3880,(R Z6880 u68 68),Z715⟩,⟨(R u93 Z1494 93),Z5088,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2314 109),(R (R Z5631 u39 39) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2965,Z6244,Z2965,Z2965⟩⟩,⟨⟨(R u84 Z1019 84),Z4251,Z7642,(R u84 Z1019 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5218,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2490 49),(R (R Z5753 u39 39) u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3183,Z6444,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3266,Z6478,(R u1 Z18 1)⟩,⟨(R u93 Z1077 93),Z4362,(R Z7669 u108 108),(R u93 Z1077 93)⟩,⟨Z1754,Z5249,Z1754,Z1754⟩,⟨(R u113 Z2521 113),Z5788,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3503,Z6618,(R u72 Z275 72)⟩,⟨(R (R Z1224 u8 8) u20 20),Z4527,Z7814,(R (R Z1224 u8 8) u20 20)⟩,⟨Z1948,Z5455,Z1948,Z1948⟩,⟨Z2705,(R Z5978 u68 68),Z2705,Z2705⟩⟩,⟨⟨(R u12 Z519 12),Z3735,(R (R Z6822 u68 68) u108 108),(R u12 Z519 12)⟩,⟨Z1389,Z4654,Z1389,Z1389⟩,⟨Z2189,Z5554,Z2189,Z2189⟩,⟨Z2852,Z6126,Z2852,Z2852⟩⟩,⟨⟨(R u16 Z787 16),Z4147,(R Z7258 u108 108),(R u16 Z787 16)⟩,⟨(R u93 Z1531 93),Z5129,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2335 45),Z5675,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3026 124),Z6352,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u124 Z3297 124),Z6516,(R u1 Z36 1)⟩,⟨Z1125,Z4406,Z7699,Z1125⟩,⟨(R Z1812 u103 103),(R (R Z5277 u39 39) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2553 113),Z5810,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z300,Z3569,Z6654,Z300⟩,⟨Z1242,Z4554,Z1242,Z1242⟩,⟨Z1976,Z5475,Z1976,Z1976⟩,⟨Z2764,(R Z6006 u68 68),Z2764,Z2764⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z3795,(R Z6842 u68 68),(R u16 (R u12 Z570 12) 16)⟩,⟨(R u12 Z1425 12),Z4702,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2235,Z5579,Z2235,Z2235⟩,⟨Z2872,Z6170,Z2872,Z2872⟩⟩,⟨⟨(R Z907 u20 20),Z4187,Z7344,(R Z907 u20 20)⟩,⟨(R u29 Z1569 29),Z5155,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2382,Z5716,Z2382,Z2382⟩,⟨(R u124 Z3082 124),Z6384,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨Z88,Z3318,Z6554,Z88⟩,⟨Z1148,Z4450,Z7743,Z1148⟩,⟨Z1829,Z5296,Z1829,Z1829⟩,⟨(R u49 Z2591 49),(R (R Z5834 u39 39) u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),Z3614,Z6702,(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨Z1309,(R (R Z4592 u39 39) u103 103),Z1309,Z1309⟩,⟨(R Z2077 u103 103),Z5501,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2785,Z6038,Z2785,Z2785⟩⟩,⟨⟨Z618,Z3854,(R (R Z6863 u68 68) u108 108),Z618⟩,⟨(R u29 Z1477 29),Z5059,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u12 Z2260 12),Z5611,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u49 Z2895 49),Z6214,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4223 u39 39) u103 103),(R Z7546 u108 108),(R Z960 u20 20)⟩,⟨(R u16 Z1625 16),Z5185,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u16 Z2453 16),Z5734,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6421 u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3385,Z6584,(R Z139 u68 68)⟩,⟨Z1186,Z4494,(R Z7778 u108 108),Z1186⟩,⟨(R Z1867 u68 68),Z5426,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z5926 u108 108),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z478,Z3674,(R (R Z6772 u68 68) u108 108),Z478⟩,⟨Z1355,(R (R Z4627 u39 39) u103 103),Z1355,Z1355⟩,⟨Z2158,Z5527,Z2158,Z2158⟩,⟨(R Z2834 u103 103),Z6080,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z720 u80 80),Z3884,(R Z6994 u108 108),(R Z720 u80 80)⟩,⟨(R u93 Z1498 93),(R (R Z5094 u39 39) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2318 109),Z5646,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z2973 124),Z6252,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u84 Z1026 84),Z4322,Z7646,(R u84 Z1026 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5223,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2497 49),(R (R Z5763 u39 39) u103 103),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3207,Z6451,Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3273,Z6484,(R u65 Z22 65)⟩,⟨Z1095,Z4368,Z7677,Z1095⟩,⟨Z1760,Z5256,Z1760,Z1760⟩,⟨(R u49 Z2525 49),(R (R Z5792 u39 39) u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z282,Z3528,(R Z6630 u108 108),Z282⟩,⟨(R u72 Z1230 72),Z4534,(R Z7823 u108 108),(R u72 Z1230 72)⟩,⟨Z1957,Z5459,Z1957,Z1957⟩,⟨(R u113 Z2719 113),(R Z5986 u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z551,Z3758,(R Z6828 u68 68),Z551⟩,⟨Z1395,Z4667,Z1395,Z1395⟩,⟨Z2206,(R (R Z5559 u39 39) u103 103),Z2206,Z2206⟩,⟨Z2858,Z6136,Z2858,Z2858⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),Z4155,Z7279,(R u16 (R u12 Z796 12) 16)⟩,⟨(R u93 Z1535 93),Z5139,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2339 45),(R (R Z5683 u39 39) u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 Z3031 124),Z6358,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u124 Z3301 124),Z6530,(R u1 Z41 1)⟩,⟨Z1134,Z4418,(R Z7716 u108 108),Z1134⟩,⟨(R Z1817 u103 103),Z5281,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2557 113),(R (R Z5817 u39 39) u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z329 72),Z3575,Z6662,(R u72 Z329 72)⟩,⟨(R u84 (R u72 Z1246 72) 84),Z4563,(R u84 (R u72 Z1246 72) 84),(R u84 (R u72 Z1246 72) 84)⟩,⟨Z2044,Z5480,Z2044,Z2044⟩,⟨Z2772,(R Z6014 u68 68),Z2772,Z2772⟩⟩,⟨⟨(R u12 Z574 12),Z3811,(R Z6846 u68 68),(R u12 Z574 12)⟩,⟨(R u124 Z1443 124),Z4707,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2239 u108 108),Z5586,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2877,Z6186,Z2877,Z2877⟩⟩,⟨⟨(R u84 Z922 84),Z4198,Z7349,(R u84 Z922 84)⟩,⟨(R u93 Z1583 93),Z5161,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2394 45),Z5720,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u124 Z3089 124),Z6392,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3335,Z6564,(R u1 Z92 1)⟩,⟨Z1158,Z4462,(R Z7751 u108 108),Z1158⟩,⟨Z1833,Z5301,Z1833,Z1833⟩,⟨(R u113 Z2605 113),Z5842,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R u72 (R Z405 u68 68) 72) u80 80),Z3620,(R Z6748 u68 68),(R (R u72 (R Z405 u68 68) 72) u80 80)⟩,⟨Z1322,Z4602,Z1322,Z1322⟩,⟨(R u109 Z2116 109),Z5508,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2791,Z6052,Z2791,Z2791⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3868,(R (R Z6867 u68 68) u108 108),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1486 93),Z5063,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2301 45),Z5616,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u113 Z2928 113),Z6224,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u84 Z970 84),Z4231,(R Z7581 u108 108),(R u84 Z970 84)⟩,⟨Z1650,Z5208,Z1650,Z1650⟩,⟨Z2469,Z5741,Z2469,Z2469⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6428,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3458,Z6592,(R u1 Z207 1)⟩,⟨Z1195,Z4507,Z7783,Z1195⟩,⟨(R Z1894 u39 39),Z5433,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2660,Z5942,Z2660,Z2660⟩⟩,⟨⟨Z502,Z3707,(R Z6796 u68 68),Z502⟩,⟨Z1359,(R (R Z4632 u39 39) u103 103),Z1359,Z1359⟩,⟨Z2170,(R (R Z5534 u39 39) u103 103),Z2170,Z2170⟩,⟨(R Z2838 u103 103),Z6088,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u16 Z729 16),Z3955,Z7027,(R u16 Z729 16)⟩,⟨(R u29 Z1502 29),Z5106,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2322 109),(R (R Z5655 u39 39) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z2984 124),Z6260,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u84 (R Z1036 u68 68) 84),Z4330,(R Z7653 u108 108),(R u84 (R Z1036 u68 68) 84)⟩,⟨Z1712,Z5229,Z1712,Z1712⟩,⟨(R u113 Z2508 113),Z5769,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3216,Z6458,Z3216,Z3216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3280,Z6496,(R u65 Z26 65)⟩,⟨Z1107,Z4380,Z7684,Z1107⟩,⟨Z1765,(R (R Z5260 u39 39) u103 103),Z1765,Z1765⟩,⟨(R u49 Z2529 49),Z5797,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u72 Z287 72),Z3540,(R Z6638 u108 108),(R u72 Z287 72)⟩,⟨(R u84 Z1234 84),Z4539,Z7833,(R u84 Z1234 84)⟩,⟨Z1966,(R (R Z5465 u39 39) u103 103),Z1966,Z1966⟩,⟨Z2743,(R Z5994 u68 68),Z2743,Z2743⟩⟩,⟨⟨(R Z559 u76 76),Z3762,(R (R Z6832 u68 68) u108 108),(R Z559 u76 76)⟩,⟨Z1407,Z4674,Z1407,Z1407⟩,⟨Z2212,(R (R Z5564 u39 39) u103 103),Z2212,Z2212⟩,⟨Z2862,Z6146,Z2862,Z2862⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4163,Z7332,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1554 29),Z5143,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2359 109),Z5693,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u124 Z3035 124),Z6366,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3305,Z6540,(R u1 Z45 1)⟩,⟨Z1140,Z4427,(R Z7734 u108 108),Z1140⟩,⟨Z1821,(R (R Z5286 u39 39) u103 103),Z1821,Z1821⟩,⟨(R u49 Z2576 49),(R (R Z5823 u39 39) u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z340,Z3585,Z6676,Z340⟩,⟨(R u29 Z1267 29),Z4573,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2056 u8 8),(R (R Z5486 u39 39) u103 103),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2776,(R Z6022 u68 68),Z2776,Z2776⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),Z3823,(R Z6850 u68 68),(R u16 (R u12 Z578 12) 16)⟩,⟨(R u84 Z1450 84),Z4716,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2244,(R (R Z5600 u39 39) u103 103),Z2244,Z2244⟩,⟨Z2882,Z6194,Z2882,Z2882⟩⟩,⟨⟨Z927,Z4207,(R Z7370 u108 108),Z927⟩,⟨(R u93 Z1593 93),(R (R Z5166 u39 39) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2411 109),(R (R Z5725 u39 39) u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z6402,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3352,Z6570,(R u1 Z103 1)⟩,⟨Z1167,Z4468,Z7755,Z1167⟩,⟨Z1837,Z5308,Z1837,Z1837⟩,⟨(R u113 Z2615 113),Z5856,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3641,(R (R Z6757 u68 68) u108 108),(R u65 Z446 65)⟩,⟨Z1341,Z4608,Z1341,Z1341⟩,⟨Z2136,Z5515,Z2136,Z2136⟩,⟨(R Z2810 u39 39),Z6062,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3876,(R Z6873 u68 68),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1490 93),Z5068,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2308 45),Z5624,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2946,Z6232,Z2946,Z2946⟩⟩,⟨⟨Z980,Z4239,(R Z7636 u108 108),Z980⟩,⟨(R Z1656 u80 80),(R (R Z5214 u39 39) u103 103),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2484 u80 80) u108 108),Z5746,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3179,Z6436,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3489,Z6600,(R u65 Z232 65)⟩,⟨Z1199,Z4515,Z7793,Z1199⟩,⟨Z1924,Z5439,Z1924,Z1924⟩,⟨(R u124 Z2671 124),(R Z5958 u68 68),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z506 u76 76),Z3713,(R Z6802 u68 68),(R Z506 u76 76)⟩,⟨Z1369,(R (R Z4642 u39 39) u103 103),Z1369,Z1369⟩,⟨Z2180,Z5538,Z2180,Z2180⟩,⟨Z2842,Z6096,Z2842,Z2842⟩⟩,⟨⟨(R Z773 u80 80),Z4131,Z7176,(R Z773 u80 80)⟩,⟨(R u29 Z1507 29),Z5111,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2326 109),(R (R Z5664 u39 39) u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z2988 124),Z6270,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u84 (R Z1040 u68 68) 84),(R (R Z4338 u39 39) u103 103),Z7659,(R u84 (R Z1040 u68 68) 84)⟩,⟨Z1734,Z5235,Z1734,Z1734⟩,⟨(R u113 Z2512 113),Z5774,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3237,(R Z6465 u108 108),Z3237,Z3237⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3261,Z6473,(R u1 Z6 1)⟩,⟨(R u29 Z1057 29),Z4354,Z7666,(R u29 Z1057 29)⟩,⟨Z1750,Z5242,Z1750,Z1750⟩,⟨(R u113 Z2517 113),Z5782,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z267,Z3498,Z6612,Z267⟩,⟨Z1210,(R (R Z4522 u39 39) u103 103),Z7807,Z1210⟩,⟨Z1945,Z5449,Z1945,Z1945⟩,⟨(R u49 Z2682 49),(R Z5968 u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z511 u76 76),Z3722,(R Z6819 u68 68),(R Z511 u76 76)⟩,⟨Z1383,(R (R Z4648 u39 39) u103 103),Z1383,Z1383⟩,⟨(R Z2186 u108 108),(R (R Z5551 u39 39) u103 103),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2847,Z6118,Z2847,Z2847⟩⟩,⟨⟨(R u16 Z781 16),Z4139,Z7233,(R u16 Z781 16)⟩,⟨(R u93 Z1528 93),(R (R Z5119 u39 39) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2332 45),Z5670,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3018,Z6288,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3294,(R Z6508 u108 108),(R u65 Z32 65)⟩,⟨Z1119,(R (R Z4391 u39 39) u103 103),Z7694,Z1119⟩,⟨Z1789,Z5266,Z1789,Z1789⟩,⟨(R u113 Z2550 113),Z5803,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z292,Z3564,(R Z6649 u108 108),Z292⟩,⟨(R u84 (R u72 Z1239 72) 84),Z4550,(R u84 (R u72 Z1239 72) 84),(R u84 (R u72 Z1239 72) 84)⟩,⟨Z1973,Z5472,Z1973,Z1973⟩,⟨Z2757,(R (R Z6002 u68 68) u108 108),Z2757,Z2757⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z3774,(R Z6839 u68 68),(R u16 (R u12 Z566 12) 16)⟩,⟨Z1414,Z4688,Z1414,Z1414⟩,⟨Z2231,Z5571,Z2231,Z2231⟩,⟨Z2869,Z6156,Z2869,Z2869⟩⟩,⟨⟨Z900,Z4175,Z7340,Z900⟩,⟨(R u29 Z1565 29),(R (R Z5149 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2364 109),(R (R Z5709 u39 39) u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3051,Z6378,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3310,Z6548,(R u65 Z70 65)⟩,⟨Z1145,(R (R Z4439 u39 39) u103 103),Z7740,Z1145⟩,⟨Z1826,Z5292,Z1826,Z1826⟩,⟨(R u49 Z2588 49),(R (R Z5830 u39 39) u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z389 72),Z3595,Z6696,(R u72 Z389 72)⟩,⟨(R u93 Z1293 93),Z4588,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u72 Z2074 72),Z5495,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2782,Z6030,Z2782,Z2782⟩⟩,⟨⟨(R u16 (R u12 Z583 12) 16),Z3847,(R (R Z6856 u68 68) u108 108),(R u16 (R u12 Z583 12) 16)⟩,⟨(R u29 Z1470 29),Z4731,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2253,Z5608,Z2253,Z2253⟩,⟨Z2890,(R Z6206 u108 108),Z2890,Z2890⟩⟩,⟨⟨(R Z957 u20 20),Z4218,Z7501,(R Z957 u20 20)⟩,⟨(R u16 Z1616 16),Z5173,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R Z2433 u103 103),(R (R Z5731 u39 39) u103 103),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z6416,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3373,Z6578,(R u65 Z128 65)⟩,⟨Z1177,(R (R Z4483 u39 39) u103 103),Z7771,Z1177⟩,⟨Z1856,Z5422,Z1856,Z1856⟩,⟨(R Z2649 u60 60),Z5868,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u12 Z471 12),Z3668,(R Z6768 u68 68),(R u12 Z471 12)⟩,⟨Z1350,Z4619,Z1350,Z1350⟩,⟨Z2153,Z5523,Z2153,Z2153⟩,⟨Z2822,(R Z6074 u108 108),Z2822,Z2822⟩⟩,⟨⟨Z717,Z3881,Z6920,Z717⟩,⟨(R u93 Z1495 93),Z5089,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2315 109),Z5633,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z2968 u60 60),Z6246,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u84 Z1020 84),Z4314,Z7643,(R u84 Z1020 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5220,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2491 49),Z5754,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3195,Z6446,Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3267,Z6480,(R u65 Z19 65)⟩,⟨(R u93 Z1082 93),Z4364,(R Z7672 u108 108),(R u93 Z1082 93)⟩,⟨Z1755,(R (R Z5250 u39 39) u103 103),Z1755,Z1755⟩,⟨Z2522,(R (R Z5789 u39 39) u103 103),Z2522,Z2522⟩⟩,⟨⟨(R u72 Z276 72),Z3505,Z6620,(R u72 Z276 72)⟩,⟨(R (R Z1226 u8 8) u20 20),Z4528,(R Z7818 u108 108),(R (R Z1226 u8 8) u20 20)⟩,⟨Z1949,(R (R Z5456 u39 39) u103 103),Z1949,Z1949⟩,⟨(R u113 Z2708 113),(R Z5980 u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u12 Z522 12),Z3738,(R Z6823 u68 68),(R u12 Z522 12)⟩,⟨Z1390,Z4655,Z1390,Z1390⟩,⟨Z2197,Z5555,Z2197,Z2197⟩,⟨Z2853,Z6130,Z2853,Z2853⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),Z4150,(R Z7265 u108 108),(R u16 (R u12 Z789 12) 16)⟩,⟨(R u93 Z1532 93),(R (R Z5130 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2336 45),Z5676,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3028 124),Z6353,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3298,Z6518,(R u1 Z37 1)⟩,⟨Z1128,Z4408,Z7701,Z1128⟩,⟨(R Z1813 u103 103),Z5278,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2554 113),Z5812,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3570,Z6656,(R Z321 u8 8)⟩,⟨(R u72 Z1243 72),Z4556,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z2030,Z5476,Z2030,Z2030⟩,⟨Z2768,(R Z6008 u68 68),Z2768,Z2768⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),Z3799,(R Z6843 u68 68),(R u16 (R u12 Z571 12) 16)⟩,⟨(R (R Z1435 u20 20) u60 60),Z4703,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R Z2236 u108 108),Z5580,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2874,Z6178,Z2874,Z2874⟩⟩,⟨⟨Z908,Z4194,Z7345,Z908⟩,⟨(R u93 Z1580 93),Z5156,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2383 45),(R (R Z5717 u39 39) u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 Z3083 124),Z6386,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3325,Z6556,(R u1 Z89 1)⟩,⟨Z1149,Z4452,(R Z7748 u108 108),Z1149⟩,⟨Z1830,Z5297,Z1830,Z1830⟩,⟨(R u113 Z2602 113),(R (R Z5837 u39 39) u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 (R Z402 u68 68) 72),Z3615,Z6706,(R u72 (R Z402 u68 68) 72)⟩,⟨Z1315,Z4595,Z1315,Z1315⟩,⟨(R u45 Z2084 45),Z5502,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2786,Z6046,Z2786,Z2786⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3855,(R (R Z6864 u68 68) u108 108),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1483 29),Z5060,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2297 45),Z5612,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u49 Z2902 49),Z6218,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u84 Z967 84),(R (R Z4224 u39 39) u103 103),(R Z7547 u108 108),(R u84 Z967 84)⟩,⟨(R u16 Z1626 16),Z5186,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u16 Z2454 16),Z5737,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6422 u108 108),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3451,Z6586,(R u12 Z156 12)⟩,⟨Z1190,Z4498,(R Z7779 u108 108),Z1190⟩,⟨(R (R Z1868 u68 68) u108 108),Z5427,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R (R Z2653 u20 20) u60 60),Z5930,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z491,Z3675,(R Z6773 u68 68),Z491⟩,⟨Z1356,(R (R Z4628 u39 39) u103 103),Z1356,Z1356⟩,⟨Z2159,Z5528,Z2159,Z2159⟩,⟨Z2835,Z6082,Z2835,Z2835⟩⟩,⟨⟨(R Z721 u80 80),Z3885,(R Z7009 u108 108),(R Z721 u80 80)⟩,⟨(R u93 Z1499 93),Z5095,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2319 109),Z5648,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z2975 124),Z6254,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u84 Z1028 84),Z4326,Z7647,(R u84 Z1028 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5224,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2505 49),(R (R Z5764 u39 39) u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3208,Z6452,Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3274,Z6486,(R u65 Z23 65)⟩,⟨Z1096,Z4374,Z7678,Z1096⟩,⟨Z1761,Z5257,Z1761,Z1761⟩,⟨(R u49 Z2526 49),(R (R Z5794 u39 39) u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u72 Z284 72),Z3531,(R Z6632 u108 108),(R u72 Z284 72)⟩,⟨Z1231,Z4535,(R Z7825 u108 108),Z1231⟩,⟨Z1960,Z5460,Z1960,Z1960⟩,⟨(R u113 Z2720 113),(R Z5988 u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z555,Z3759,(R Z6829 u68 68),Z555⟩,⟨Z1396,Z4670,Z1396,Z1396⟩,⟨Z2209,(R (R Z5560 u39 39) u103 103),Z2209,Z2209⟩,⟨Z2859,Z6138,Z2859,Z2859⟩⟩,⟨⟨Z830,(R (R Z4158 u39 39) u103 103),Z7286,Z830⟩,⟨(R u93 Z1536 93),(R (R Z5140 u39 39) u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2356 109),(R (R Z5685 u39 39) u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3032 124),Z6360,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u124 Z3302 124),Z6534,(R u1 Z42 1)⟩,⟨Z1135,Z4419,(R Z7717 u108 108),Z1135⟩,⟨Z1818,Z5283,Z1818,Z1818⟩,⟨(R u113 Z2558 113),(R (R Z5818 u39 39) u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z331 72),Z3577,Z6664,(R u72 Z331 72)⟩,⟨(R u72 Z1247 72),Z4564,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2047,(R (R Z5482 u39 39) u103 103),Z2047,Z2047⟩,⟨Z2773,(R Z6016 u68 68),Z2773,Z2773⟩⟩,⟨⟨(R u12 Z575 12),Z3813,(R Z6847 u68 68),(R u12 Z575 12)⟩,⟨(R u84 Z1444 84),Z4708,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R Z2240 u108 108),Z5588,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2878,Z6188,Z2878,Z2878⟩⟩,⟨⟨(R u84 Z923 84),Z4202,Z7352,(R u84 Z923 84)⟩,⟨(R u93 Z1590 93),Z5163,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2395 45),Z5721,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u124 Z3091 124),Z6396,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3337,Z6565,(R u1 Z100 1)⟩,⟨Z1160,Z4463,(R Z7752 u108 108),Z1160⟩,⟨Z1834,Z5302,Z1834,Z1834⟩,⟨(R u113 Z2612 113),Z5843,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3633,(R Z6752 u68 68),(R u65 Z434 65)⟩,⟨Z1323,Z4603,Z1323,Z1323⟩,⟨(R u109 Z2121 109),Z5512,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2796,Z6054,Z2796,Z2796⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3873,(R (R Z6868 u68 68) u108 108),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1487 93),Z5064,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2302 45),Z5620,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u113 Z2933 113),Z6226,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u84 Z971 84),Z4232,(R Z7590 u108 108),(R u84 Z971 84)⟩,⟨(R Z1653 u80 80),Z5209,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2475,Z5742,Z2475,Z2475⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6430,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3460,Z6594,(R u65 Z221 65)⟩,⟨Z1196,Z4508,Z7786,Z1196⟩,⟨(R u109 Z1905 109),Z5434,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z5946,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z503,Z3708,(R Z6797 u68 68),Z503⟩,⟨Z1360,(R (R Z4634 u39 39) u103 103),Z1360,Z1360⟩,⟨Z2171,Z5535,Z2171,Z2171⟩,⟨(R Z2839 u103 103),Z6090,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z750,Z4122,Z7030,Z750⟩,⟨(R u29 Z1503 29),(R (R Z5107 u39 39) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2323 109),Z5657,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z2985 124),Z6262,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u84 Z1037 84),Z4332,Z7654,(R u84 Z1037 84)⟩,⟨Z1723,Z5230,Z1723,Z1723⟩,⟨(R u113 Z2509 113),Z5770,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3233,Z6460,Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3284,Z6498,(R u65 Z27 65)⟩,⟨Z1108,Z4382,Z7688,Z1108⟩,⟨Z1773,Z5261,Z1773,Z1773⟩,⟨(R u49 Z2530 49),Z5798,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u72 Z288 72),Z3545,(R Z6640 u108 108),(R u72 Z288 72)⟩,⟨(R u72 Z1235 72),Z4540,Z7836,(R u72 Z1235 72)⟩,⟨Z1968,Z5467,Z1968,Z1968⟩,⟨Z2748,(R Z5996 u68 68),Z2748,Z2748⟩⟩,⟨⟨(R Z560 u76 76),Z3763,(R Z6833 u68 68),(R Z560 u76 76)⟩,⟨Z1408,Z4675,Z1408,Z1408⟩,⟨Z2213,(R (R Z5565 u39 39) u103 103),Z2213,Z2213⟩,⟨Z2864,Z6148,Z2864,Z2864⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4166,(R Z7336 u108 108),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1555 29),Z5144,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2360 109),Z5694,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3037,Z6368,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3306,(R Z6541 u108 108),(R u65 Z66 65)⟩,⟨Z1141,Z4428,Z7735,Z1141⟩,⟨Z1822,(R (R Z5287 u39 39) u103 103),Z1822,Z1822⟩,⟨(R u49 Z2577 49),(R (R Z5824 u39 39) u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z343,Z3589,Z6680,Z343⟩,⟨(R u93 Z1281 93),Z4575,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u72 Z2069 72),(R (R Z5487 u39 39) u103 103),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2777,(R Z6024 u68 68),Z2777,Z2777⟩⟩,⟨⟨(R u12 Z579 12),Z3826,(R Z6851 u68 68),(R u12 Z579 12)⟩,⟨(R u124 Z1452 124),Z4718,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u12 Z2246 12),Z5602,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2883,Z6196,Z2883,Z2883⟩⟩,⟨⟨Z934,Z4210,(R Z7378 u108 108),Z934⟩,⟨(R u93 Z1594 93),(R (R Z5167 u39 39) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2412 109),(R (R Z5726 u39 39) u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u124 Z3100 124),Z6404,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3353,Z6572,(R u1 Z104 1)⟩,⟨Z1169,Z4470,Z7758,Z1169⟩,⟨Z1838,Z5309,Z1838,Z1838⟩,⟨(R u113 Z2616 113),Z5859,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3642,(R Z6758 u68 68),(R u65 Z447 65)⟩,⟨Z1343,Z4614,Z1343,Z1343⟩,⟨Z2144,Z5516,Z2144,Z2144⟩,⟨Z2815,Z6066,Z2815,Z2815⟩⟩,⟨⟨Z671,Z3877,(R Z6874 u68 68),Z671⟩,⟨(R u93 Z1491 93),Z5069,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2310 45),(R (R Z5626 u39 39) u103 103),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2952,Z6238,Z2952,Z2952⟩⟩,⟨⟨Z988,Z4246,Z7638,Z988⟩,⟨(R Z1657 u80 80),Z5215,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2485 u80 80),Z5748,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3180,Z6438,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3491,(R Z6602 u108 108),(R u65 Z233 65)⟩,⟨Z1200,Z4516,(R Z7797 u108 108),Z1200⟩,⟨Z1936,Z5441,Z1936,Z1936⟩,⟨(R u124 (R u84 Z2672 84) 124),(R Z5960 u68 68),(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨(R Z507 u76 76),Z3715,(R Z6809 u68 68),(R Z507 u76 76)⟩,⟨Z1375,(R (R Z4643 u39 39) u103 103),Z1375,Z1375⟩,⟨Z2182,Z5541,Z2182,Z2182⟩,⟨Z2843,Z6098,Z2843,Z2843⟩⟩,⟨⟨(R Z774 u80 80),Z4132,Z7177,(R Z774 u80 80)⟩,⟨(R u29 Z1508 29),Z5114,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2328 109),Z5665,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2997,Z6272,Z2997,Z2997⟩⟩,⟨⟨(R u84 (R Z1041 u68 68) 84),(R (R Z4339 u39 39) u103 103),(R Z7660 u108 108),(R u84 (R Z1041 u68 68) 84)⟩,⟨Z1735,Z5236,Z1735,Z1735⟩,⟨(R u113 Z2513 113),Z5775,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3242,(R Z6466 u108 108),Z3242,Z3242⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3263,Z6474,(R u1 Z8 1)⟩,⟨(R u93 Z1070 93),Z4355,(R Z7667 u108 108),(R u93 Z1070 93)⟩,⟨Z1751,Z5243,Z1751,Z1751⟩,⟨(R u113 Z2518 113),Z5784,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3500,Z6614,(R Z268 u8 8)⟩,⟨Z1216,(R (R Z4523 u39 39) u103 103),Z7808,Z1216⟩,⟨Z1946,Z5450,Z1946,Z1946⟩,⟨(R u49 Z2687 49),(R Z5974 u68 68),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z512,Z3724,(R Z6820 u68 68),Z512⟩,⟨Z1384,Z4651,Z1384,Z1384⟩,⟨Z2187,Z5552,Z2187,Z2187⟩,⟨Z2849,Z6120,Z2849,Z2849⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),Z4143,(R Z7241 u108 108),(R u16 (R u12 Z783 12) 16)⟩,⟨(R u93 Z1529 93),Z5122,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2333 45),Z5671,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3019,Z6292,Z3019,Z3019⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u124 Z3295 124),Z6510,(R u65 Z34 65)⟩,⟨Z1120,(R (R Z4392 u39 39) u103 103),Z7696,Z1120⟩,⟨Z1799,Z5267,Z1799,Z1799⟩,⟨(R u113 Z2551 113),Z5807,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z293,Z3566,(R Z6650 u108 108),Z293⟩,⟨(R u84 Z1240 84),Z4551,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1974,(R (R Z5473 u39 39) u103 103),Z1974,Z1974⟩,⟨Z2762,(R (R Z6003 u68 68) u108 108),Z2762,Z2762⟩⟩,⟨⟨(R u12 Z567 12),Z3793,(R Z6840 u68 68),(R u12 Z567 12)⟩,⟨(R u12 Z1416 12),Z4694,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2232,Z5572,Z2232,Z2232⟩,⟨Z2870,Z6164,Z2870,Z2870⟩⟩,⟨⟨(R Z905 u20 20),Z4183,Z7341,(R Z905 u20 20)⟩,⟨(R u29 Z1566 29),Z5150,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2365 109),Z5710,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u124 Z3079 124),Z6380,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3314,Z6550,(R u65 Z71 65)⟩,⟨Z1146,(R (R Z4440 u39 39) u103 103),(R Z7741 u108 108),Z1146⟩,⟨Z1827,Z5293,Z1827,Z1827⟩,⟨(R u49 Z2589 49),(R (R Z5831 u39 39) u103 103),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 Z395 72),Z3596,Z6698,(R u72 Z395 72)⟩,⟨Z1304,(R (R Z4590 u39 39) u103 103),Z1304,Z1304⟩,⟨(R u72 Z2075 72),Z5497,(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨Z2783,Z6034,Z2783,Z2783⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),Z3849,(R Z6857 u68 68),(R u16 (R u12 Z584 12) 16)⟩,⟨(R u29 Z1473 29),Z4732,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u12 Z2255 12),(R (R Z5609 u39 39) u103 103),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2891,(R Z6208 u108 108),Z2891,Z2891⟩⟩,⟨⟨(R Z958 u20 20),Z4219,(R Z7505 u108 108),(R Z958 u20 20)⟩,⟨(R u16 Z1623 16),Z5174,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2435,Z5732,Z2435,Z2435⟩,⟨Z3105,Z6418,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3375,Z6580,(R u65 Z129 65)⟩,⟨Z1180,Z4487,(R Z7776 u108 108),Z1180⟩,⟨(R Z1865 u108 108),(R (R Z5423 u39 39) u103 103),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2650 u20 20) u60 60),Z5871,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u12 Z472 12),Z3671,(R Z6770 u68 68),(R u12 Z472 12)⟩,⟨Z1353,(R (R Z4623 u39 39) u103 103),Z1353,Z1353⟩,⟨Z2156,(R (R Z5524 u39 39) u103 103),Z2156,Z2156⟩,⟨Z2828,(R Z6076 u108 108),Z2828,Z2828⟩⟩,⟨⟨(R Z718 u80 80),Z3882,(R Z6952 u108 108),(R Z718 u80 80)⟩,⟨(R u93 Z1496 93),Z5091,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2316 109),Z5638,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z2970 u60 60),Z6247,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u84 Z1022 84),Z4316,Z7644,(R u84 Z1022 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5221,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2492 49),Z5760,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3205,Z6449,Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3268,Z6481,(R u65 Z20 65)⟩,⟨(R u93 Z1083 93),Z4366,Z7673,(R u93 Z1083 93)⟩,⟨Z1756,Z5251,Z1756,Z1756⟩,⟨(R u49 Z2523 49),(R (R Z5790 u39 39) u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3506,Z6624,(R u72 Z277 72)⟩,⟨(R u84 Z1228 84),Z4531,(R Z7819 u108 108),(R u84 Z1228 84)⟩,⟨Z1950,Z5457,Z1950,Z1950⟩,⟨(R u113 Z2713 113),(R Z5982 u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z524,Z3739,(R Z6824 u68 68),Z524⟩,⟨Z1393,Z4656,Z1393,Z1393⟩,⟨Z2198,Z5557,Z2198,Z2198⟩,⟨Z2855,Z6132,Z2855,Z2855⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),Z4151,(R Z7272 u108 108),(R u16 (R u12 Z790 12) 16)⟩,⟨(R u93 Z1533 93),Z5133,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2337 45),Z5679,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3029 124),Z6354,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3299,Z6524,(R u1 Z38 1)⟩,⟨Z1131,Z4414,(R Z7705 u108 108),Z1131⟩,⟨(R Z1814 u103 103),Z5279,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2555 113),Z5813,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3572,Z6658,(R (R Z323 u8 8) u39 39)⟩,⟨(R u84 (R u72 Z1244 72) 84),(R (R Z4559 u39 39) u103 103),(R u84 (R u72 Z1244 72) 84),(R u84 (R u72 Z1244 72) 84)⟩,⟨Z2041,Z5477,Z2041,Z2041⟩,⟨Z2769,(R Z6010 u68 68),Z2769,Z2769⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),Z3800,(R Z6844 u68 68),(R u16 (R u12 Z572 12) 16)⟩,⟨Z1440,Z4704,Z1440,Z1440⟩,⟨(R Z2237 u108 108),Z5582,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2875,Z6180,Z2875,Z2875⟩⟩,⟨⟨(R u84 Z920 84),Z4195,(R Z7346 u108 108),(R u84 Z920 84)⟩,⟨(R u93 Z1581 93),(R (R Z5157 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2385 45),Z5718,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u124 Z3085 124),Z6388,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3328,Z6558,(R u1 Z90 1)⟩,⟨Z1154,Z4454,(R Z7749 u108 108),Z1154⟩,⟨Z1831,Z5298,Z1831,Z1831⟩,⟨(R u113 Z2603 113),Z5838,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z3617,Z6710,(R (R u72 Z403 72) u80 80)⟩,⟨Z1316,Z4599,Z1316,Z1316⟩,⟨(R u109 Z2110 109),Z5504,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2787,Z6048,Z2787,Z2787⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3861,(R (R Z6865 u68 68) u108 108),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1484 93),Z5061,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2298 45),Z5613,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u113 Z2921 113),Z6220,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u84 Z968 84),Z4226,Z7552,(R u84 Z968 84)⟩,⟨Z1628,Z5188,Z1628,Z1628⟩,⟨(R u16 Z2455 16),Z5738,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6424 u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3455,Z6588,(R (R Z164 u8 8) u20 20)⟩,⟨Z1191,Z4500,(R Z7781 u108 108),Z1191⟩,⟨(R (R Z1869 u68 68) u108 108),Z5430,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R (R Z2654 u20 20) u60 60),Z5938,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z492,Z3677,(R Z6774 u68 68),Z492⟩,⟨Z1357,(R (R Z4630 u39 39) u103 103),Z1357,Z1357⟩,⟨Z2160,Z5531,Z2160,Z2160⟩,⟨(R Z2836 u103 103),Z6084,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z722,Z3886,(R Z7017 u108 108),Z722⟩,⟨Z1500,Z5097,Z1500,Z1500⟩,⟨(R u109 Z2320 109),Z5653,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z2976 124),Z6256,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u84 Z1030 84),Z4327,Z7648,(R u84 Z1030 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5226,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),(R (R Z5766 u39 39) u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3209,Z6454,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3278,Z6488,(R u65 Z24 65)⟩,⟨Z1102,Z4378,Z7681,Z1102⟩,⟨Z1762,Z5258,Z1762,Z1762⟩,⟨(R u49 Z2527 49),(R (R Z5795 u39 39) u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3533,(R Z6634 u108 108),(R u72 Z285 72)⟩,⟨(R u84 Z1232 84),Z4536,(R Z7826 u108 108),(R u84 Z1232 84)⟩,⟨Z1962,Z5463,Z1962,Z1962⟩,⟨Z2731,(R Z5990 u68 68),Z2731,Z2731⟩⟩,⟨⟨Z556,Z3760,(R Z6830 u68 68),Z556⟩,⟨Z1402,Z4671,Z1402,Z1402⟩,⟨Z2210,(R (R Z5561 u39 39) u103 103),Z2210,Z2210⟩,⟨Z2860,(R Z6142 u108 108),Z2860,Z2860⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4159 u39 39) u103 103),Z7289,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1552,Z5141,Z1552,Z1552⟩,⟨(R u109 Z2357 109),(R (R Z5686 u39 39) u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3033 124),Z6362,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u124 Z3303 124),Z6536,(R u1 Z43 1)⟩,⟨Z1138,Z4422,Z7723,Z1138⟩,⟨Z1819,Z5284,Z1819,Z1819⟩,⟨Z2574,(R (R Z5819 u39 39) u103 103),Z2574,Z2574⟩⟩,⟨⟨(R u72 Z332 72),Z3578,Z6666,(R u72 Z332 72)⟩,⟨Z1254,Z4568,Z1254,Z1254⟩,⟨(R Z2051 u39 39),(R (R Z5483 u39 39) u103 103),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2774,(R Z6018 u68 68),Z2774,Z2774⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z3816,(R Z6848 u68 68),(R u16 (R u12 Z576 12) 16)⟩,⟨(R u124 Z1446 124),Z4714,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2241,Z5593,Z2241,Z2241⟩,⟨Z2880,Z6190,Z2880,Z2880⟩⟩,⟨⟨(R u84 Z924 84),Z4203,(R Z7355 u108 108),(R u84 Z924 84)⟩,⟨(R u93 Z1591 93),Z5164,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2398 45),Z5723,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u124 Z3093 124),Z6398,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3339,Z6566,(R u1 Z101 1)⟩,⟨Z1161,Z4466,(R Z7753 u108 108),Z1161⟩,⟨Z1835,Z5305,Z1835,Z1835⟩,⟨(R u113 Z2613 113),Z5846,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3635,(R Z6753 u68 68),(R u65 Z440 65)⟩,⟨Z1327,Z4604,Z1327,Z1327⟩,⟨(R u109 Z2122 109),(R (R Z5513 u39 39) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2802,Z6058,Z2802,Z2802⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3874,(R Z6869 u68 68),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1488 93),(R (R Z5065 u39 39) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2303 45),Z5621,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u113 Z2934 113),Z6228,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u84 Z972 84),Z4234,Z7601,(R u84 Z972 84)⟩,⟨Z1654,Z5211,Z1654,Z1654⟩,⟨(R Z2482 u108 108),Z5743,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3158,Z6432,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3465,Z6596,(R u65 Z226 65)⟩,⟨Z1197,Z4510,Z7787,Z1197⟩,⟨(R u109 Z1906 109),Z5436,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 Z2665 124),(R Z5954 u68 68),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z504,Z3710,(R Z6798 u68 68),Z504⟩,⟨Z1364,(R (R Z4635 u39 39) u103 103),Z1364,Z1364⟩,⟨Z2172,Z5536,Z2172,Z2172⟩,⟨Z2840,Z6092,Z2840,Z2840⟩⟩,⟨⟨(R Z771 u80 80),Z4123,(R Z7152 u108 108),(R Z771 u80 80)⟩,⟨(R u29 Z1504 29),Z5109,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2324 109),Z5658,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z2986 124),(R Z6266 u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u84 (R Z1038 u68 68) 84),Z4334,Z7655,(R u84 (R Z1038 u68 68) 84)⟩,⟨Z1727,Z5231,Z1727,Z1727⟩,⟨(R u113 Z2510 113),Z5772,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3234,Z6462,Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u124 Z3291 124),Z6500,(R u65 Z28 65)⟩,⟨Z1111,Z4384,(R Z7690 u108 108),Z1111⟩,⟨Z1774,Z5262,Z1774,Z1774⟩,⟨(R u49 Z2531 49),Z5800,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u72 Z289 72),Z3546,(R Z6642 u108 108),(R u72 Z289 72)⟩,⟨Z1236,Z4546,Z7839,Z1236⟩,⟨Z1969,Z5468,Z1969,Z1969⟩,⟨Z2749,(R Z5998 u68 68),Z2749,Z2749⟩⟩,⟨⟨(R Z561 u76 76),Z3765,(R Z6834 u68 68),(R Z561 u76 76)⟩,⟨Z1409,Z4676,Z1409,Z1409⟩,⟨Z2215,Z5566,Z2215,Z2215⟩,⟨Z2866,Z6149,Z2866,Z2866⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4167,Z7337,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1556 29),Z5146,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2361 109),Z5697,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3038,(R Z6373 u108 108),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u124 Z3307 124),(R Z6542 u108 108),(R u65 Z67 65)⟩,⟨Z1142,Z4432,Z7736,Z1142⟩,⟨Z1823,(R (R Z5288 u39 39) u103 103),Z1823,Z1823⟩,⟨(R u49 Z2578 49),(R (R Z5826 u39 39) u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3591,Z6690,(R Z352 u103 103)⟩,⟨(R u93 Z1286 93),Z4576,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u72 Z2071 72),Z5489,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2778,(R Z6026 u68 68),Z2778,Z2778⟩⟩,⟨⟨(R u12 Z580 12),Z3827,(R Z6852 u68 68),(R u12 Z580 12)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z4719,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨Z2247,Z5603,Z2247,Z2247⟩,⟨Z2886,Z6198,Z2886,Z2886⟩⟩,⟨⟨Z936,Z4211,(R Z7379 u108 108),Z936⟩,⟨(R u93 Z1595 93),(R (R Z5168 u39 39) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2420 109),(R (R Z5727 u39 39) u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z6410,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3357,(R Z6573 u108 108),(R u65 Z125 65)⟩,⟨Z1170,Z4471,Z7765,Z1170⟩,⟨Z1845,Z5312,Z1845,Z1845⟩,⟨(R u113 Z2617 113),Z5862,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z455,Z3645,(R Z6760 u68 68),Z455⟩,⟨Z1347,Z4615,Z1347,Z1347⟩,⟨Z2150,Z5517,Z2150,Z2150⟩,⟨Z2817,Z6068,Z2817,Z2817⟩⟩,⟨⟨(R u16 Z682 16),Z3878,(R Z6876 u68 68),(R u16 Z682 16)⟩,⟨(R u93 Z1492 93),Z5071,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2312 45),(R (R Z5627 u39 39) u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2953,Z6240,Z2953,Z2953⟩⟩,⟨⟨(R u84 Z1016 84),Z4247,Z7640,(R u84 Z1016 84)⟩,⟨(R Z1658 u80 80),Z5216,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2486 u80 80) u108 108),Z5749,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3181,Z6440,Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z244,Z3493,(R Z6604 u108 108),Z244⟩,⟨Z1201,Z4518,(R Z7798 u108 108),Z1201⟩,⟨Z1937,Z5443,Z1937,Z1937⟩,⟨(R u84 Z2673 84),(R Z5962 u68 68),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R Z508 u76 76),Z3716,(R (R Z6811 u68 68) u108 108),(R Z508 u76 76)⟩,⟨Z1378,(R (R Z4644 u39 39) u103 103),Z1378,Z1378⟩,⟨(R Z2183 u108 108),(R (R Z5543 u39 39) u103 103),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2844,Z6102,Z2844,Z2844⟩⟩,⟨⟨Z776,Z4134,(R Z7181 u108 108),Z776⟩,⟨(R u29 Z1509 29),Z5116,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2329,Z5666,Z2329,Z2329⟩,⟨Z2999,Z6276,Z2999,Z2999⟩⟩,⟨⟨Z1042,(R (R Z4340 u39 39) u103 103),Z7661,Z1042⟩,⟨Z1736,Z5238,Z1736,Z1736⟩,⟨(R u113 Z2514 113),Z5777,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3258,(R Z6468 u108 108),Z3258,Z3258⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34055 ok34055)
