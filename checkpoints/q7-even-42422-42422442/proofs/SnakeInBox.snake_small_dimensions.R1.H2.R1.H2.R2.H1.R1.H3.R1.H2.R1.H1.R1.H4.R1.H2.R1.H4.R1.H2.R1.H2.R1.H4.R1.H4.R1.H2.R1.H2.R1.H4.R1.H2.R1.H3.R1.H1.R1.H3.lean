import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s35976 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342703) (lf 135247849783318) (lf 57349)) (node (lf 846771849111306380) (lf 711654512695427100) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1071978771065159878) (lf 9371810772940340330536) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16040911023) (lf 1130494775330652172) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476787339) (lf 819744752848519196) (lf 11476787339) (lf 11476787339)) (node (lf 16711606453) (lf 954863186225037366) (lf 16711606453) (lf 16711606453)) (node (lf 66526963769429) (lf 105564793733166) (lf 66526963769429) (lf 66526963769429)) (node (lf 9372063017957968363734) (lf 16845045782) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10182981059645553156114) (lf 900815593925050414) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 8523358271) (lf 95667980976156) (lf 8523358271) (lf 8523358271)) (node (lf 15101321425) (lf 117659958689846) (lf 15101321425) (lf 15101321425)) (node (lf 1157564759124213952) (lf 1130538759554515012) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 125906229469349) (lf 918844288233209928) (lf 125906229469349) (lf 125906229469349)) (node (lf 1646665) (lf 9371729702649489375262) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 123159530176596) (lf 16577798375) (lf 16577798375)) (node (lf 3408183) (lf 1130538762238869612) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1204359) (lf 3506557) (lf 140748494929956) (lf 1204359)) (node (lf 1071952929991475342) (lf 819742003264143390) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15101206673) (lf 139649252048936) (lf 15101206673) (lf 15101206673)) (node (lf 68727329169461) (lf 140747891376140) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 112709673787525) (lf 1134996726765027356) (lf 112709673787525) (lf 112709673787525)) (node (lf 1116998272919437480) (lf 1117002668415320136) (lf 1116998272919437480) (lf 1116998272919437480)) (node (lf 1826971) (lf 136351119769646) (lf 1826971) (lf 1826971)) (node (lf 17249018103) (lf 90170356072484) (lf 17249018103) (lf 17249018103))) (node (node (lf 1302683) (lf 900827139937992756) (lf 1302683) (lf 1302683)) (node (lf 17114325151) (lf 105563585773596) (lf 17114325151) (lf 17114325151)) (node (lf 1925349) (lf 7896125303430559924288) (lf 1925349) (lf 1925349)) (node (lf 3383707) (lf 1107994370387132486) (lf 3383707) (lf 3383707))) (node (node (lf 96218610196615) (lf 963882483530252364) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729259970569) (lf 105563719991326) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196222757367775272) (lf 136354475212896) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3260741) (lf 5905743880) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630683653) (lf 98966986424372) (lf 8560226106682844512324) (lf 4630683653)) (node (lf 16308936883) (lf 11275468840) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400632900) (lf 8265006130714777223212) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664330421) (lf 1071941932995690510) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 25840603750407) (lf 10603749406) (lf 25840603750407) (lf 25840603750407)) (node (lf 1564827) (lf 16644178040) (lf 1564827) (lf 1564827)) (node (lf 15101305045) (lf 8265042163909842763828) (lf 15101305045) (lf 15101305045)) (node (lf 114852565098911132447113276) (lf 1130512369261789222) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1302685) (lf 954863182198366262) (lf 1302685) (lf 1302685)) (node (lf 46734412161093) (lf 9298113862040845713436) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 9150593972437638709312) (lf 7852597349) (lf 7852597349)) (node (lf 3277077) (lf 140751448006736) (lf 3277077) (lf 3277077))) (node (node (lf 7046766631) (lf 1117009263874179139) (lf 7046766631) (lf 7046766631)) (node (lf 1679563) (lf 117658348077086) (lf 1679563) (lf 1679563)) (node (lf 9224444023324234301610) (lf 90170355646472) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424599) (lf 108857557303304) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4765048839) (lf 123156242235488) (lf 140751447720016) (lf 4765048839)) (node (lf 1499191) (lf 963865987433283630) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 8265105209906579554348) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 113039213253971786519593014) (lf 138004279394324) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 6420178585566483398790) (lf 864785690750451747) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 4094009373) (lf 6420223628153316507676) (lf 4094009373) (lf 4094009373)) (node (lf 15101321431) (lf 7379562420672666271798) (lf 15101321431) (lf 15101321431)) (node (lf 9445881521099734106334) (lf 140754334040102) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 352291) (lf 963875879145463872) (lf 352291) (lf 352291)) (node (lf 8412670172895966150788) (lf 8264898036627138740254) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547845) (lf 123158724870216) (lf 16443547845) (lf 16443547845)) (node (lf 3195173) (lf 1062977065811017832) (lf 3195173) (lf 3195173))) (node (node (lf 15772000427) (lf 15033172035) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898132676) (lf 94569274638376) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413930598604) (lf 130852286480392) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3162467) (lf 1153055654421626892) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 548869) (lf 3211639) (lf 7674593222366639472676) (lf 548869)) (node (lf 8707709974640019669132) (lf 810733704497758236) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071978771065127054) (lf 9150485872852442087464) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16577896691) (lf 936833944040112140) (lf 16577896691) (lf 16577896691))) (node (node (lf 42333143932939) (lf 918841536836894748) (lf 42333143932939) (lf 42333143932939)) (node (lf 16711606441) (lf 1144014370574942262) (lf 16711606441) (lf 16711606441)) (node (lf 778333) (lf 109962840309806) (lf 778333) (lf 778333)) (node (lf 9372063017957162926262) (lf 130852286480406) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 47830836371475) (lf 954858784151855150) (lf 47830836371475) (lf 47830836371475)) (node (lf 4228243487) (lf 8264952078723155656732) (lf 4228243487) (lf 4228243487)) (node (lf 17248821457) (lf 9371954895824997842998) (lf 17248821457) (lf 17248821457)) (node (lf 3187075) (lf 936857584546742342) (lf 3187075) (lf 3187075))) (node (node (lf 8412526040113757855906) (lf 963880284506996808) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 40136939708425) (lf 9297969747952281223198) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 138552693194836) (lf 16040911047) (lf 16040911047)) (node (lf 3506491) (lf 1099009161364930670) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597579) (lf 3408255) (lf 8560172046994641551398) (lf 1597579)) (node (lf 3154485289) (lf 954849992085504030) (lf 3154485289) (lf 3154485289)) (node (lf 14430150867) (lf 7527055302971760164908) (lf 14430150867) (lf 14430150867)) (node (lf 136905641320661) (lf 1130494775464869902) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 95118293049477) (lf 810737553727979550) (lf 95118293049477) (lf 95118293049477)) (node (lf 516147) (lf 13691387980) (lf 516147) (lf 516147)) (node (lf 2056395) (lf 9372062977818008420398) (lf 2056395) (lf 2056395)) (node (lf 16712114409) (lf 1130533259848810532) (lf 16712114409) (lf 16712114409))) (node (node (lf 10478164998020038606868) (lf 1008905283517022260) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 17248559295) (lf 7527172387765978988572) (lf 17248559295) (lf 17248559295)) (node (lf 1925351) (lf 9371864829330008408128) (lf 1925351) (lf 1925351)) (node (lf 3260681) (lf 140754334302278) (lf 3260681) (lf 3260681))) (node (node (lf 100617059360903) (lf 13691805772) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333745161) (lf 109961766567966) (lf 57730333745161) (lf 57730333745161)) (node (lf 1117020816129425608) (lf 9372063005305799114848) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3211591) (lf 17180049416) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221798021) (lf 107214598701110) (lf 140750642413636) (lf 13221798021)) (node (lf 8929043885775664726162) (lf 819749699845537836) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 120960574963908) (lf 7822320301741961707564) (lf 120960574963908) (lf 120960574963908)) (node (lf 9298276040563618382004) (lf 90170355646484) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1215997190170861574) (lf 1135014319085289502) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 2056371) (lf 1144050654458658936) (lf 2056371) (lf 2056371)) (node (lf 14832803997) (lf 9150503893848021368884) (lf 14832803997) (lf 14832803997)) (node (lf 9445872513900345131228) (lf 137999850078246) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1843359) (lf 12215148598) (lf 1843359) (lf 1843359)) (node (lf 97926681115941660810297348) (lf 9150548916650155622428) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 139650862661696) (lf 7315693637) (lf 7315693637)) (node (lf 3326231) (lf 129752774836312) (lf 3326231) (lf 3326231))) (node (node (lf 57727112224777) (lf 1144030862041055299) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663115) (lf 123155906297886) (lf 1663115) (lf 1663115)) (node (lf 68726792429613) (lf 107762541953032) (lf 68726792429613) (lf 68726792429613)) (node (lf 3342681) (lf 114355115524104) (lf 3342681) (lf 3342681)))) (node (node (node (lf 108862792384647) (lf 1179715) (lf 1108015258624950360) (lf 108862792384647)) (node (lf 11437512784544503578662) (lf 819754097892048948) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804653068487) (lf 9298167914032467279916) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775538359) (lf 134150821412884) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 14026940557) (lf 918841537910636588) (lf 14026940557) (lf 14026940557)) (node (lf 12953559213) (lf 9297915703657241051164) (lf 12953559213) (lf 12953559213)) (node (lf 17114587351) (lf 8265006136212335362102) (lf 17114587351) (lf 17114587351)) (node (lf 9408965512754617893054) (lf 1130517868833275972) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1400995) (lf 12885450816) (lf 1400995) (lf 1400995)) (node (lf 12027736542807803314182) (lf 7527046288075924013086) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892455) (lf 139651399532616) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 1099005862830047336) (lf 3162407) (lf 3162407))) (node (node (lf 3020251173) (lf 16643981347) (lf 3020251173) (lf 3020251173)) (node (lf 8707854107422429315212) (lf 7527055300772736909352) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298226494919463764140) (lf 135250333057032) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3178857) (lf 1153052356020912142) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 155659) (lf 3424633) (lf 1153030367264423972) (lf 155659)) (node (lf 3154436111) (lf 10470162460) (lf 3154436111) (lf 3154436111)) (node (lf 184723389907016) (lf 116559507521576) (lf 184723389907016) (lf 184723389907016)) (node (lf 16577880243) (lf 1130531059214909452) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887652997285959254020) (lf 963877533110681628) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16711688373) (lf 12886081600) (lf 16711688373) (lf 16711688373)) (node (lf 1827037) (lf 112161863598126) (lf 1827037) (lf 1827037)) (node (lf 66528440295513) (lf 1130494776941264932) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10256777031044682629126) (lf 11677491246) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953575599) (lf 8264961085922410414108) (lf 12953575599) (lf 12953575599)) (node (lf 827459) (lf 9372080996614564446262) (lf 827459) (lf 827459)) (node (lf 3260675) (lf 1044943975603830854) (lf 3260675) (lf 3260675))) (node (node (lf 1368103) (lf 1117002666804314179) (lf 1368103) (lf 1368103)) (node (lf 57730333745223) (lf 8264961087021922041886) (lf 57730333745223) (lf 57730333745223)) (node (lf 15503777959) (lf 9372081013107238862932) (lf 15503777959) (lf 15503777959)) (node (lf 3408193) (lf 140753461534830) (lf 3408193) (lf 3408193)))) (node (node (node (lf 872488965) (lf 107214463729699) (lf 1153049059096592422) (lf 872488965)) (node (lf 167128854790184) (lf 1144001176435408926) (lf 167128854790184) (lf 167128854790184)) (node (lf 14430134419) (lf 7527082324569524437036) (lf 14430134419) (lf 14430134419)) (node (lf 134706483601589) (lf 1130512367651176462) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 6346382602072256233604) (lf 900827138461597726) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 94905178124558540946620442) (lf 14228258900) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321741) (lf 7527136372163099492404) (lf 6510321741) (lf 6510321741)) (node (lf 1040507) (lf 1107975678689460260) (lf 1040507) (lf 1040507))) (node (node (lf 990895282651873420) (lf 1135006073083625524) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 581699) (lf 9298059818845317169180) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 9298113881832055013440) (lf 1990891) (lf 1990891)) (node (lf 3195149) (lf 1130531063778312272) (lf 3195149) (lf 3195149))) (node (node (lf 8486285992611741450374) (lf 1144026468625399884) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128107132035269) (lf 112160789856286) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117020816129196200) (lf 129752774959212) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3342663) (lf 140748628738056) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1543577607) (lf 112161125957708) (lf 1153035867104346182) (lf 1543577607)) (node (lf 64324987297813) (lf 11543904300) (lf 64324987297813) (lf 64324987297813)) (node (lf 134155184283844) (lf 7822338316140471222316) (lf 134155184283844) (lf 134155184283844)) (node (lf 2023543) (lf 107762541953044) (lf 2023543) (lf 2023543))) (node (node (lf 9731956871) (lf 810740295393411107) (lf 9731956871) (lf 9731956871)) (node (lf 9224227824150015983770) (lf 6715326497336932417564) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 9298167940976408625308) (lf 8265105214304626065460) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9335178535360133824700) (lf 1130533259983028262) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12953297041) (lf 900827140743299136) (lf 12953297041) (lf 12953297041)) (node (lf 117111478853765) (lf 9150593952646429409308) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 112163608428616) (lf 6778560549) (lf 6778560549)) (node (lf 3490077) (lf 134150821412952) (lf 3490077) (lf 3490077))) (node (node (lf 15637749927) (lf 14362894422) (lf 15637749927) (lf 15637749927)) (node (lf 59928820162629) (lf 138549069316126) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429788191944845393964) (lf 114359611817992) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3539291) (lf 134148203937800) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9740205152082650513412) (lf 136352529252472) (lf 9076861061328427384936) (lf 9740205152082650513412)) (node (lf 12819292327) (lf 954862086713409588) (lf 12819292327) (lf 12819292327)) (node (lf 135254360342726) (lf 7527082325669036064814) (lf 135254360342726) (lf 135254360342726)) (node (lf 136905775440087) (lf 90170355646486) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 115460667555987) (lf 11543085091) (lf 115460667555987) (lf 115460667555987)) (node (lf 16980091061) (lf 7527046286976412385308) (lf 16980091061) (lf 16980091061)) (node (lf 17114587295) (lf 9371810780636921724982) (lf 17114587295) (lf 17114587295)) (node (lf 141304358969569) (lf 1130531062973005892) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 88253503491431971867082756) (lf 1135012667535654947) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15503794375) (lf 9297933719155262193694) (lf 15503794375) (lf 15503794375)) (node (lf 7047274535) (lf 123158993305676) (lf 7047274535) (lf 7047274535)) (node (lf 3309863) (lf 140754334580840) (lf 3309863) (lf 3309863))) (node (node (lf 3020201997) (lf 16912449603) (lf 3020201997) (lf 3020201997)) (node (lf 14027382927) (lf 7527082322370501181480) (lf 14027382927) (lf 14027382927)) (node (lf 13503584176538450182190) (lf 17181925384) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3342697) (lf 1108015258624950292) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 8781587017975575740452) (lf 1138821)) (node (lf 96218744414351) (lf 756691608480841758) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027432137) (lf 123156577386536) (lf 14027432137) (lf 14027432137)) (node (lf 68727597867123) (lf 1130534357749841932) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 95118293049483) (lf 10469531676) (lf 95118293049483) (lf 95118293049483)) (node (lf 1581225) (lf 918844284810657864) (lf 1581225) (lf 1581225)) (node (lf 1810587) (lf 8265105211006091182126) (lf 1810587) (lf 1810587)) (node (lf 141303956300021) (lf 1130512369127571492) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1269787) (lf 819754099167117364) (lf 1269787) (lf 1269787)) (node (lf 12819292319) (lf 7379562406379015110684) (lf 12819292319) (lf 12819292319)) (node (lf 843811) (lf 9150485886046581620800) (lf 843811) (lf 843811)) (node (lf 3416479) (lf 1071965573368102982) (lf 3416479) (lf 3416479))) (node (node (lf 88859811084653856798556166) (lf 1144024264971190339) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874309) (lf 7379562407478526738462) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196222757368004680) (lf 9371954913417183887446) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3547567) (lf 140754334679156) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 107212988088350) (lf 891820484265033796) (lf 1409392645)) (node (lf 3557187603) (lf 819747500822282280) (lf 3557187603) (lf 3557187603)) (node (lf 64327403610181) (lf 8264961094718503436332) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905641205973) (lf 1044920335231418382) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 7527046286980775231620) (lf 963859941058854942) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1548443) (lf 14362476630) (lf 1548443) (lf 1548443)) (node (lf 6241820701) (lf 105565196386356) (lf 6241820701) (lf 6241820701)) (node (lf 2056427) (lf 140754334023716) (lf 2056427) (lf 2056427))) (node (node (lf 10551960982613777399830) (lf 864791188308672547) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630403) (lf 9298077833243826683932) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 9150548936441364922432) (lf 1990819) (lf 1990819)) (node (lf 3244303) (lf 1130534362313244752) (lf 3244303) (lf 3244303))) (node (node (lf 2751782949) (lf 1008922877850550356) (lf 2751782949) (lf 2751782949)) (node (lf 127556839325892) (lf 9150539910550412492830) (lf 127556839325892) (lf 127556839325892)) (node (lf 16040960235) (lf 137998238859272) (lf 16040960235) (lf 16040960235)) (node (lf 3244369) (lf 1044942872669356040) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2617368583) (lf 116561319952468) (lf 1153055658313941062) (lf 2617368583)) (node (lf 12148170917) (lf 810743600102408238) (lf 12148170917) (lf 12148170917)) (node (lf 65426915254295) (lf 9150503889449974857772) (lf 65426915254295) (lf 65426915254295)) (node (lf 66528440148023) (lf 114359611818004) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 11745222795) (lf 13087604776) (lf 11745222795) (lf 11745222795)) (node (lf 8389140541) (lf 8264852999531353325596) (lf 8389140541) (lf 8389140541)) (node (lf 6510338079) (lf 9298167918430513791028) (lf 6510338079) (lf 6510338079)) (node (lf 115457101795695841518534718) (lf 1130537658029604902) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1843393) (lf 954868685058244672) (lf 1843393) (lf 1843393)) (node (lf 8412670172896167502018) (lf 139648446742556) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241445) (lf 116561655005256) (lf 15638241445) (lf 15638241445)) (node (lf 3440927) (lf 138005219033176) (lf 3440927) (lf 3440927))) (node (node (lf 3020251147) (lf 1135024766928781398) (lf 3020251147) (lf 3020251147)) (node (lf 130306155323589) (lf 6420241649148895789096) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127590605) (lf 127553751547912) (lf 139104127590605) (lf 139104127590605)) (node (lf 3440993) (lf 140753863868424) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1006739467) (lf 734173611149213724) (lf 9076897092324469669996) (lf 1006739467)) (node (lf 1107989974220161190) (lf 1144013271063314484) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526426882133) (lf 7379562416274619760686) (lf 66526426882133) (lf 66526426882133)) (node (lf 140204310323415) (lf 108862053597206) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 46731190509573) (lf 1135001675037114412) (lf 46731190509573) (lf 46731190509573)) (node (lf 1564735) (lf 9150359765465805717532) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348696) (lf 116560447045686) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304224751809) (lf 1130534361507938372) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 99517413531813) (lf 1144019869408149568) (lf 99517413531813) (lf 99517413531813)) (node (lf 15503909063) (lf 7822203200455068467230) (lf 15503909063) (lf 15503909063)) (node (lf 7986798663) (lf 117661971955796) (lf 7986798663) (lf 7986798663)) (node (lf 3244337) (lf 1130537662727225452) (lf 3244337) (lf 3244337))) (node (node (lf 95119232770189) (lf 17047249022) (lf 95119232770189) (lf 95119232770189)) (node (lf 13624729743) (lf 7822284270745919422504) (lf 13624729743) (lf 13624729743)) (node (lf 140203773485231) (lf 85221546573836) (lf 140203773485231) (lf 140203773485231)) (node (lf 3309933) (lf 140748494503958) (lf 3309933) (lf 3309933)))))) (node (node (node (node (node (lf 90117) (lf 3195253) (lf 17180590102) (lf 90117)) (node (lf 1062952877763674276) (lf 756690508969213980) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 999913480043151502) (lf 7527172394363048755240) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 17114718383) (lf 882790748511567884) (lf 17114718383) (lf 17114718383))) (node (node (lf 7453250302387237781643) (lf 878301993364799516) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12953510057) (lf 12214992950) (lf 12953510057) (lf 12953510057)) (node (lf 66526963769417) (lf 9298023799943902789678) (lf 66526963769417) (lf 66526963769417)) (node (lf 9372063017957968363702) (lf 127553751547926) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10182981059645083369476) (lf 900815587818102830) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4228309039) (lf 7379508363183486566428) (lf 4228309039) (lf 4228309039)) (node (lf 17248821471) (lf 123157516910646) (lf 17248821471) (lf 17248821471)) (node (lf 1157564758855778496) (lf 140750642962500) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 99517413499013) (lf 954873077803057219) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453701) (lf 7084360459103108497438) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257863) (lf 9150593983432754987092) (lf 15638257863) (lf 15638257863)) (node (lf 3424567) (lf 140753327317100) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335431) (lf 3539325) (lf 1153049058962374692) (lf 1335431)) (node (lf 1071961176664260750) (lf 864777999537930270) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 114912724066449) (lf 6715398563727063498796) (lf 114912724066449) (lf 114912724066449)) (node (lf 112434676557187077582389332) (lf 85221680791566) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 95118293082253) (lf 1135014318951071772) (lf 95118293082253) (lf 95118293082253)) (node (lf 499763) (lf 1135017066924834888) (lf 499763) (lf 499763)) (node (lf 1728715) (lf 138550143057966) (lf 1728715) (lf 1728715)) (node (lf 16712130793) (lf 1044925283906158628) (lf 16712130793) (lf 16712130793))) (node (node (lf 1269907) (lf 954862087988478004) (lf 1269907) (lf 1269907)) (node (lf 1581121) (lf 9150449837458353291292) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 112163071557696) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 1130538759688732742) (lf 3178761) (lf 3178761))) (node (node (lf 127005338443943) (lf 1008918477656555596) (lf 127005338443943) (lf 127005338443943)) (node (lf 57730333810761) (lf 9150449838557864919070) (lf 57730333810761) (lf 57730333810761)) (node (lf 13282196222757233557544) (lf 138553498501216) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3293509) (lf 17180033032) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630814725) (lf 107214464483380) (lf 9076734940747651481668) (lf 4630814725)) (node (lf 12282388627) (lf 1116985076229275688) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632852) (lf 105564659515436) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 134705544077493) (lf 1130534357884059662) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 9961448981879698046982) (lf 13087522846) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 2056383) (lf 16912613500) (lf 2056383) (lf 2056383)) (node (lf 16980386013) (lf 109963242962996) (lf 16980386013) (lf 16980386013)) (node (lf 141304224719085) (lf 936839992360697894) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12953313437) (lf 963870381587324982) (lf 12953313437) (lf 12953313437)) (node (lf 97926681115943860034904130) (lf 9371900838335818137628) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047258181) (lf 9298167925027583557696) (lf 7047258181) (lf 7047258181)) (node (lf 3162391) (lf 140754334384208) (lf 3162391) (lf 3162391))) (node (node (lf 57727112241161) (lf 1117009268907638868) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772262603) (lf 9150548917749667250206) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 137999715434504) (lf 1941613) (lf 1941613)) (node (lf 3539287) (lf 1044943972181000200) (lf 3539287) (lf 3539287)))) (node (node (node (lf 11208351879) (lf 123158389719136) (lf 1153049061915164752) (lf 11208351879)) (node (lf 65424633258007) (lf 11678122030) (lf 65424633258007) (lf 65424633258007)) (node (lf 103366625961301253300994070) (lf 117659287601196) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 113038991888536552793096246) (lf 129752774836244) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 9731956877) (lf 864785697394393132) (lf 9731956877) (lf 9731956877)) (node (lf 8389107757) (lf 7527028272577902870556) (lf 8389107757) (lf 8389107757)) (node (lf 1843423) (lf 7527136373262611120182) (lf 1843423) (lf 1843423)) (node (lf 9445881521099734106302) (lf 891820488761327684) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 417827) (lf 1008911880586788928) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 92369580261406) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 9298167929425630068808) (lf 16443547813) (lf 16443547813)) (node (lf 3227941) (lf 1130533264412213352) (lf 3227941) (lf 3227941))) (node (node (lf 11745452171) (lf 15033983072) (lf 11745452171) (lf 11745452171)) (node (lf 8117504253868195217548) (lf 9371720700947792756776) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135037413930598572) (lf 138004682096648) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3195235) (lf 7674584203072756809742) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 90119) (lf 3252619) (lf 1153012775078117412) (lf 90119)) (node (lf 1062952877763625100) (lf 819740903752515612) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1071978770662473870) (lf 9371846801737359360040) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16443662547) (lf 1130517865075179532) (lf 16443662547) (lf 16443662547))) (node (node (lf 24740957888517) (lf 954852741669879836) (lf 24740957888517) (lf 24740957888517)) (node (lf 2039991) (lf 900825488254632000) (lf 2039991) (lf 2039991)) (node (lf 761939) (lf 9150485876150976970798) (lf 761939) (lf 761939)) (node (lf 2039929) (lf 138004682096662) (lf 2039929) (lf 2039929))) (node (node (lf 47832446984211) (lf 1008901980485435427) (lf 47832446984211) (lf 47832446984211)) (node (lf 8523341871) (lf 98966515908636) (lf 8523341871) (lf 8523341871)) (node (lf 843877) (lf 136351656640566) (lf 843877) (lf 843877)) (node (lf 3195139) (lf 1130517868967493702) (lf 3195139) (lf 3195139))) (node (node (lf 8412490009117514285188) (lf 13422362659) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48933703852103) (lf 9371756724247253647390) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911015) (lf 139652204838996) (lf 16040911015) (lf 16040911015)) (node (lf 3522875) (lf 1130537662861443182) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335443) (lf 3441023) (lf 936839987864404006) (lf 1335443)) (node (lf 4362461229) (lf 10604380190) (lf 4362461229) (lf 4362461229)) (node (lf 16309199059) (lf 7895990184446622285868) (lf 16309199059) (lf 16309199059)) (node (lf 136905641320629) (lf 882790748645785614) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 112710479093893) (lf 819744752982736926) (lf 112710479093893) (lf 112710479093893)) (node (lf 516123) (lf 1117004867438575692) (lf 516123) (lf 516123)) (node (lf 1663131) (lf 7084369478396991160372) (lf 1663131) (lf 1663131)) (node (lf 17249018089) (lf 1071946881670430756) (lf 17249018089) (lf 17249018089))) (node (node (lf 10478164998020038606860) (lf 1008913530995081268) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1581245) (lf 7822320292945868685340) (lf 1581245) (lf 1581245)) (node (lf 1990887) (lf 7896161332227578953792) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 114359611883600) (lf 3293449) (lf 3293449))) (node (node (lf 127005875364007) (lf 1117004870861127756) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455614661) (lf 9150485867354883948574) (lf 114912455614661) (lf 114912455614661)) (node (lf 1117020816129425576) (lf 138555109113976) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3227975) (lf 936838887815544840) (lf 3227975) (lf 3227975)))) (node (node (node (lf 107763146522757) (lf 105564056191040) (lf 9076861041537218084932) (lf 107763146522757)) (node (lf 1482805) (lf 864785696119324716) (lf 1482805) (lf 1482805)) (node (lf 134155184283858) (lf 7896107278036934131756) (lf 134155184283858) (lf 134155184283858)) (node (lf 9150688575524852891828) (lf 137999715434516) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 96216999387275) (lf 1144021518340046878) (lf 96216999387275) (lf 96216999387275)) (node (lf 1400987) (lf 1144052853481914492) (lf 1400987) (lf 1400987)) (node (lf 16980353229) (lf 8265096207105371308084) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513900345131196) (lf 1044926383417786406) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1286289) (lf 13087719478) (lf 1286289) (lf 1286289)) (node (lf 97926681115943859833552900) (lf 9298122869240100470812) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 9298276011418640646208) (lf 7315693605) (lf 7315693605)) (node (lf 3375389) (lf 138004547862616) (lf 3375389) (lf 3375389))) (node (node (lf 7046766601) (lf 1144030866671910996) (lf 7046766601) (lf 7046766601)) (node (lf 1679437) (lf 9298167906335885885470) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 138001863180296) (lf 68726792233005) (lf 68726792233005)) (node (lf 3359067) (lf 1044949469739221000) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1188972292462395396) (lf 1597584) (lf 140753326932056) (lf 1188972292462395396)) (node (lf 11437512784544503578646) (lf 864790094165835828) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108007568553951430) (lf 136350985551916) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204444672231) (lf 138005084798996) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 114358941237388) (lf 954857689941966892) (lf 114358941237388) (lf 114358941237388)) (node (lf 16980123837) (lf 6715389547731715719196) (lf 16980123837) (lf 16980123837)) (node (lf 14967038111) (lf 105565330604086) (lf 14967038111) (lf 14967038111)) (node (lf 141304359002361) (lf 107762542116932) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1466531) (lf 13087801408) (lf 1466531) (lf 1466531)) (node (lf 98531217821732469624815622) (lf 8264916051025648255006) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449944167) (lf 9372062992111659581512) (lf 7449944167) (lf 7449944167)) (node (lf 3211559) (lf 1130537662458789992) (lf 3211559) (lf 3211559))) (node (node (lf 3020251149) (lf 16643981379) (lf 3020251149) (lf 3020251149)) (node (lf 8707854109071898083468) (lf 7895990182247599030312) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135037413527748780) (lf 138005219033096) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3211625) (lf 936838887815544852) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 548883) (lf 3449251) (lf 936838888352776228) (lf 548883)) (node (lf 7449468967) (lf 1116978479159509020) (lf 7449468967) (lf 7449468967)) (node (lf 184724396580940) (lf 8265105207707556298792) (lf 184724396580940) (lf 184724396580940)) (node (lf 16309182643) (lf 1062934733606715404) (lf 16309182643) (lf 16309182643))) (node (node (lf 9887797121270128132100) (lf 1008895937198424092) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1482921) (lf 1116998270368809024) (lf 1482921) (lf 1482921)) (node (lf 1810643) (lf 9150503890549486485550) (lf 1810643) (lf 1810643)) (node (lf 66528306077785) (lf 882795697320525860) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10256777044239291965458) (lf 13087653934) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12953575583) (lf 100066027552796) (lf 12953575583) (lf 12953575583)) (node (lf 827427) (lf 7822320312737077985344) (lf 827427) (lf 827427)) (node (lf 3285391) (lf 1130531063107223622) (lf 3285391) (lf 3285391))) (node (node (lf 30239724216359) (lf 1117002671837872200) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166964745) (lf 100066161770526) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870068535266164902) (lf 123159664394326) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440961) (lf 140754334629998) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409359877) (lf 89620667826204) (lf 9076861025044543668262) (lf 1409359877)) (node (lf 167130062766120) (lf 774711504548495400) (lf 167130062766120) (lf 167130062766120)) (node (lf 1744981) (lf 7822230229749414133804) (lf 1744981) (lf 1744981)) (node (lf 139104933028069) (lf 936833944174329870) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7526974222789667537028) (lf 918841536971112478) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1564861) (lf 1117009265485086804) (lf 1564861) (lf 1564861)) (node (lf 8389402717) (lf 7822284277342989189172) (lf 8389402717) (lf 8389402717)) (node (lf 2072827) (lf 1130538757407031332) (lf 2072827) (lf 2072827))) (node (node (lf 1302559) (lf 1135006070465912884) (lf 1302559) (lf 1302559)) (node (lf 614467) (lf 9371846795140289593372) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 9371900858127027437632) (lf 1925315) (lf 1925315)) (node (lf 3244301) (lf 1062963871671484496) (lf 3244301) (lf 3244301))) (node (node (lf 8486322021408760414342) (lf 963886874261880899) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1044949476249747652) (lf 9150503881753393463326) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1117020815994978472) (lf 85221546491912) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3195211) (lf 891820483057057800) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2617319431) (lf 112159850332227) (lf 1044943972181147718) (lf 2617319431)) (node (lf 11363464594523139899412) (lf 1116987275252531244) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1761367) (lf 7896125292435443646508) (lf 1761367) (lf 1761367)) (node (lf 69827109511271) (lf 138001863180308) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 96217938927759) (lf 900827139132686376) (lf 96217938927759) (lf 96217938927759)) (node (lf 4362575925) (lf 7084261378811794538524) (lf 4362575925) (lf 4362575925)) (node (lf 1826911) (lf 117659824472116) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 1071947981182058534) (lf 2089087) (lf 2089087))) (node (node (lf 15100780689) (lf 918839882200645667) (lf 15100780689) (lf 15100780689)) (node (lf 125907571875973) (lf 9298167905236374257692) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906709733) (lf 9298077857433082495048) (lf 15906709733) (lf 15906709733)) (node (lf 3522845) (lf 134148673929304) (lf 3522845) (lf 3522845))) (node (node (lf 15637749925) (lf 1117010363385823299) (lf 15637749925) (lf 15637749925)) (node (lf 44535388872717) (lf 139648580960286) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639757) (lf 138002668584968) (lf 139104127639757) (lf 139104127639757)) (node (lf 3318163) (lf 17180590088) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1188989886728839174) (lf 138549405024380) (lf 1153055660595642472) (lf 1188989886728839174)) (node (lf 16577388711) (lf 12080775220) (lf 16577388711) (lf 16577388711)) (node (lf 135254830145734) (lf 98967723868206) (lf 135254830145734) (lf 135254830145734)) (node (lf 136905775308983) (lf 91269867290646) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 29139004465171) (lf 11544059948) (lf 29139004465171) (lf 29139004465171)) (node (lf 12684992669) (lf 7822194192156302082076) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 7896107283534492270646) (lf 1843297) (lf 1843297)) (node (lf 141304358969537) (lf 1062957274601717828) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 88255274378863047984037892) (lf 1135012667535679552) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512007) (lf 9371720695450234617886) (lf 13490512007) (lf 13490512007)) (node (lf 7986864231) (lf 136353133035596) (lf 7986864231) (lf 7986864231)) (node (lf 3326247) (lf 1071986464089030764) (lf 3326247) (lf 3326247))) (node (node (lf 7315234853) (lf 16913031292) (lf 7315234853) (lf 7315234853)) (node (lf 16040845521) (lf 7084369471799921393704) (lf 16040845521) (lf 16040845521)) (node (lf 1648378493627318318) (lf 698136016963354636) (lf 1648378493627318318) (lf 1648378493627318318)) (node (lf 3178861) (lf 140753326931988) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1335429) (lf 3375485) (lf 9002947946860493013028) (lf 1335429)) (node (lf 131403384938639) (lf 774706006990356510) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027432081) (lf 9298167911833444024360) (lf 14027432081) (lf 14027432081)) (node (lf 68727597867093) (lf 1098963530625744908) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 112710479093899) (lf 13087506460) (lf 112710479093899) (lf 112710479093899)) (node (lf 16711688361) (lf 954873081829687368) (lf 16711688361) (lf 16711688361)) (node (lf 1827027) (lf 117659421818926) (lf 1827027) (lf 1827027)) (node (lf 136905775554793) (lf 936838892849070116) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 237595) (lf 864790088797028387) (lf 237595) (lf 237595)) (node (lf 17114325175) (lf 7822284264148849655836) (lf 17114325175) (lf 17114325175)) (node (lf 942147) (lf 9298059838636526469184) (lf 942147) (lf 942147)) (node (lf 3449251) (lf 1130534361642156102) (lf 3449251) (lf 3449251))) (node (node (lf 88859811120682653817520134) (lf 1144024269602144328) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120437257) (lf 7822284265248361283614) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282196222757368004648) (lf 136353804124246) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3178821) (lf 140753998405750) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483134469) (lf 92369916657704) (lf 8560181070686570725444) (lf 2483134469)) (node (lf 7717953587) (lf 864783497096069160) (lf 7717953587) (lf 7717953587)) (node (lf 48933972254741) (lf 100067101294636) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905641074869) (lf 1130531059349127182) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7527046286980976582788) (lf 963877533244899358) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 2056381) (lf 1117010364996714582) (lf 2056381) (lf 2056381)) (node (lf 8389369933) (lf 9150449850652492824628) (lf 8389369933) (lf 8389369933)) (node (lf 2072701) (lf 882796796832153638) (lf 2072701) (lf 2072701))) (node (node (lf 10551960982613777399822) (lf 864791194952532022) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1663171) (lf 7896161312436369653788) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 9298122889031309770816) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326223) (lf 1098992668690514000) (lf 3326223) (lf 3326223))) (node (node (lf 22542605918217) (lf 14227767331) (lf 22542605918217) (lf 22542605918217)) (node (lf 127557309112518) (lf 9298113863140357341214) (lf 127557309112518) (lf 127557309112518)) (node (lf 15906726091) (lf 10402037768) (lf 15906726091) (lf 15906726091)) (node (lf 3391829) (lf 1107993268392067080) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4764852231) (lf 117658684096598) (lf 1044949469739286608) (lf 4764852231)) (node (lf 12685058213) (lf 819750799357165614) (lf 12685058213) (lf 12685058213)) (node (lf 65426781003847) (lf 7896161321232462676012) (lf 65426781003847) (lf 65426781003847)) (node (lf 69826975260759) (lf 138002668584980) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10671480967) (lf 783720904101576748) (lf 10671480967) (lf 10671480967)) (node (lf 4094074925) (lf 86871887822876) (lf 4094074925) (lf 4094074925)) (node (lf 8523604055) (lf 136351522422836) (lf 8523604055) (lf 8523604055)) (node (lf 141304358953199) (lf 1107976778201088038) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1008911880251736208) (lf 954868679756505152) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 7822338331541218279556) (lf 9372080982320913285148) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443613413) (lf 9298113886230101524552) (lf 16443613413) (lf 16443613413)) (node (lf 3490079) (lf 17181139032) (lf 3490079) (lf 3490079))) (node (node (lf 7181017131) (lf 1144031961552699459) (lf 7181017131) (lf 7181017131)) (node (lf 114912724033677) (lf 6715389554328785485864) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127590573) (lf 138004279394312) (lf 139104127590573) (lf 139104127590573)) (node (lf 3490145) (lf 140753998102536) (lf 3490145) (lf 3490145)))) (node (node (node (lf 5033271307) (lf 774708756574732316) (lf 1153056760375722092) (lf 5033271307)) (node (lf 12953510069) (lf 864791193677463606) (lf 12953510069) (lf 12953510069)) (node (lf 53332287348809) (lf 7822284274044454305838) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310323383) (lf 138001997414422) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 46732801187861) (lf 1144021519279570988) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362592311) (lf 9297933718055750565916) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457348688) (lf 9150539923744552026166) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141303956119745) (lf 1098986071620747332) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 95119098552453) (lf 1144019866924638272) (lf 95119098552453) (lf 95119098552453)) (node (lf 14430036103) (lf 8264925058224903012382) (lf 14430036103) (lf 14430036103)) (node (lf 7986798631) (lf 9150548947436481200212) (lf 7986798631) (lf 7986798631)) (node (lf 3309873) (lf 1108015258624950299) (lf 3309873) (lf 3309873))) (node (node (lf 130303739125901) (lf 1135043458626453624) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040681615) (lf 8265006128515753967656) (lf 16040681615) (lf 16040681615)) (node (lf 16040943791) (lf 738675560435449868) (lf 16040943791) (lf 16040943791)) (node (lf 3162479) (lf 891803990382395414) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 155653) (lf 3342709) (lf 1108015258624950294) (lf 155653)) (node (lf 1062944631225090188) (lf 774704907478728732) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1071971074081079438) (lf 7822320299542938452008) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1144045712696983726) (lf 891797947766325260) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1155085) (lf 864780749122306076) (lf 1155085) (lf 1155085)) (node (lf 1581239) (lf 1116992772810670134) (lf 1581239) (lf 1581239)) (node (lf 12691900403601495457864) (lf 9371810776238875213870) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 9372063017957968232630) (lf 138004279394326) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10182981059645553156100) (lf 918841538044854318) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 4228309023) (lf 7822230220953321111580) (lf 4228309023) (lf 4228309023)) (node (lf 15101305041) (lf 9150593966940080570422) (lf 15101305041) (lf 15101305041)) (node (lf 1157563659344150720) (lf 140750642700356) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 125906229502117) (lf 954873085252239432) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964805) (lf 8264952079822667284510) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257831) (lf 9298167936022699835476) (lf 15638257831) (lf 15638257831)) (node (lf 3359035) (lf 140753327054956) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597575) (lf 3359103) (lf 9076861023945032040484) (lf 1597575)) (node (lf 1071961176664227982) (lf 900806796556959774) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1008921229187940496) (lf 7084333445201925619756) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 112434676557187077582389300) (lf 738675560569667598) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 112710479126669) (lf 1144021518205829148) (lf 112710479126669) (lf 112710479126669)) (node (lf 499739) (lf 1144024266179592264) (lf 499739) (lf 499739)) (node (lf 2056403) (lf 139649654702126) (lf 2056403) (lf 2056403)) (node (lf 141303956283625) (lf 1130531060825522212) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1269899) (lf 963877534721294388) (lf 1269899) (lf 1269899)) (node (lf 175926223028284) (lf 9298023790048298139676) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876163) (lf 9150503900445091135552) (lf 1876163) (lf 1876163)) (node (lf 3211529) (lf 140750777180230) (lf 3211529) (lf 3211529))) (node (node (lf 100616656707719) (lf 1008918479804039244) (lf 100616656707719) (lf 100616656707719)) (node (lf 48933703852041) (lf 9298023791147809767454) (lf 48933703852041) (lf 48933703852041)) (node (lf 136904835915977) (lf 139653010145376) (lf 136904835915977) (lf 136904835915977)) (node (lf 3342661) (lf 91262015422472) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074117765) (lf 100065222246435) (lf 1153035866970128452) (lf 11074117765)) (node (lf 16308953267) (lf 1134999474738790440) (lf 16308953267) (lf 16308953267)) (node (lf 134705007206597) (lf 9150449846254446313516) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298276040563618513108) (lf 1098963530759962638) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1215988393071165446) (lf 1116982328389730334) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1466539) (lf 17046831230) (lf 1466539) (lf 1466539)) (node (lf 14832804045) (lf 9371846808334429126708) (lf 14832804045) (lf 14832804045)) (node (lf 141304224653501) (lf 1130517866820010022) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1302673) (lf 1008906383028650038) (lf 1302673) (lf 1302673)) (node (lf 97926090784102505085681668) (lf 8265105201110486532124) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258149) (lf 136352327729216) (lf 7047258149) (lf 7047258149)) (node (lf 3211543) (lf 127553751547992) (lf 3211543) (lf 3211543))) (node (node (lf 2751766537) (lf 1135023665269669972) (lf 2751766537) (lf 2751766537)) (node (lf 13758980235) (lf 9298122870339612098590) (lf 13758980235) (lf 13758980235)) (node (lf 68726792478797) (lf 91269867290632) (lf 68726792478797) (lf 68726792478797)) (node (lf 3211609) (lf 1098987168514752520) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13355835527) (lf 1179683) (lf 9076861048134287851600) (lf 13355835527)) (node (lf 65424633159703) (lf 1116988374764159022) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151126) (lf 9150548925446248644652) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204444672243) (lf 138004547862548) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 114908697059469) (lf 900814488306475052) (lf 114908697059469) (lf 114908697059469)) (node (lf 8389107741) (lf 8264898035527627112476) (lf 8389107741) (lf 8389107741)) (node (lf 17114603743) (lf 7822284278442500816950) (lf 17114603743) (lf 17114603743)) (node (lf 9445881521099733975230) (lf 1130512371275055172) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1351843) (lf 12885426211) (lf 1351843) (lf 1351843)) (node (lf 12027736550504451858498) (lf 9371702681051725103134) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15369543845) (lf 136352864600136) (lf 15369543845) (lf 15369543845)) (node (lf 3309861) (lf 1071984265065775208) (lf 3309861) (lf 3309861))) (node (node (lf 15772016811) (lf 1117015863829921888) (lf 15772016811) (lf 15772016811)) (node (lf 8707800064226900869260) (lf 7084333443002902364200) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1067481769849749676) (lf 134150821412872) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3228003) (lf 1153012773601722382) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 155655) (lf 3277175) (lf 7674728330355460833316) (lf 155655)) (node (lf 1433647) (lf 864776900026302492) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 7822338313941447966760) (lf 1712209) (lf 1712209)) (node (lf 16443662515) (lf 85221547114508) (lf 16443662515) (lf 16443662515))) (node (node (lf 42333143932933) (lf 954870333855924252) (lf 42333143932933) (lf 42333143932933)) (node (lf 12953493673) (lf 918839886764146752) (lf 12953493673) (lf 12953493673)) (node (lf 778323) (lf 7822338317239982850094) (lf 778323) (lf 778323)) (node (lf 66528440393833) (lf 17181925398) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 47832447049751) (lf 11677319203) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341855) (lf 7084369465202851627036) (lf 8523341855) (lf 8523341855)) (node (lf 876645) (lf 138550679928886) (lf 876645) (lf 876645)) (node (lf 3219847) (lf 108862053744710) (lf 3219847) (lf 3219847))) (node (node (lf 8412526037914533249156) (lf 13423370312) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729796874311) (lf 7084369466302363254814) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781959) (lf 9298276022413756923988) (lf 16577781959) (lf 16577781959)) (node (lf 3350935) (lf 1108016360619688046) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 1153035864956862502) (lf 7158066364012550996100)) (node (lf 4362461225) (lf 1116979578671136798) (lf 4362461225) (lf 4362461225)) (node (lf 14295916691) (lf 95669054717996) (lf 14295916691) (lf 14295916691)) (node (lf 139104664576213) (lf 1130511268139532302) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 112711552835717) (lf 864780749256523806) (lf 112711552835717) (lf 112711552835717)) (node (lf 1007679) (lf 1135019265948090444) (lf 1007679) (lf 1007679)) (node (lf 9224371956932425629850) (lf 100067638165556) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1153058410315284712) (lf 1098968479434702884) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14832345229) (lf 12080930868) (lf 14832345229) (lf 14832345229)) (node (lf 2105537) (lf 8265042150715703230492) (lf 2105537) (lf 2105537)) (node (lf 1892547) (lf 116561118134336) (lf 1892547) (lf 1892547)) (node (lf 3326217) (lf 138002668650576) (lf 3326217) (lf 3326217))) (node (node (lf 127005338427527) (lf 1135019267223158860) (lf 127005338427527) (lf 127005338427527)) (node (lf 128106595147973) (lf 7822338308443889827870) (lf 128106595147973) (lf 128106595147973)) (node (lf 1049465172316979368) (lf 139654620758136) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3260743) (lf 140748494503944) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1105927) (lf 109960827043875) (lf 1153051260133146692) (lf 1105927)) (node (lf 29140480991253) (lf 918828891647868972) (lf 29140480991253) (lf 29140480991253)) (node (lf 134154714497220) (lf 109962706092076) (lf 134154714497220) (lf 134154714497220)) (node (lf 9298262528114529304756) (lf 91269867290644) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 9731956875) (lf 774711505823563816) (lf 9731956875) (lf 9731956875)) (node (lf 2056363) (lf 6198817663272125448220) (lf 2056363) (lf 2056363)) (node (lf 14832738461) (lf 116560312827956) (lf 14832738461) (lf 14832738461)) (node (lf 9445872513900345000124) (lf 1130531060959739942) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1581213) (lf 1116992774085738550) (lf 1581213) (lf 1581213)) (node (lf 117111747322053) (lf 9371909845535072895004) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 9372062987713613070400) (lf 7852564549) (lf 7852564549)) (node (lf 3391773) (lf 130852286480472) (lf 3391773) (lf 3391773))) (node (node (lf 11342766245) (lf 1008923975214694486) (lf 11342766245) (lf 11342766245)) (node (lf 59928820162635) (lf 9371954882630858309662) (lf 59928820162635) (lf 59928820162635)) (node (lf 13429788191944845590572) (lf 108862053597192) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3391835) (lf 140751447654408) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1188989884648439812) (lf 136350381768824) (lf 140753863868504) (lf 1188989884648439812)) (node (lf 11437512780695877238806) (lf 900818891184865332) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122060220809414) (lf 138550008840236) (lf 122060220809414) (lf 122060220809414)) (node (lf 140204444672215) (lf 135250333057044) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1543675923) (lf 954857684640227372) (lf 1543675923) (lf 1543675923)) (node (lf 12685058221) (lf 7084324429206577840156) (lf 12685058221) (lf 12685058221)) (node (lf 2089183) (lf 9150449851752004452406) (lf 2089183) (lf 2089183)) (node (lf 141304359002337) (lf 138001863344196) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1351717) (lf 1116998271643877440) (lf 1351717) (lf 1351717)) (node (lf 12027736550504384708614) (lf 94568603549726) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986815079) (lf 9372081006510169096264) (lf 7986815079) (lf 7986815079)) (node (lf 3227943) (lf 1108013062084804712) (lf 3227943) (lf 3227943))) (node (node (lf 7315234859) (lf 16644595832) (lf 7315234859) (lf 7315234859)) (node (lf 14027415751) (lf 8264925063722461151272) (lf 14027415751) (lf 14027415751)) (node (lf 1957999) (lf 17181138952) (lf 1957999) (lf 1957999)) (node (lf 3228009) (lf 140750776483860) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 8560226089090658467876) (lf 77978150488493595035746308)) (node (lf 7449468943) (lf 1134992877669023772) (lf 7449468943) (lf 7449468943)) (node (lf 184724396580936) (lf 117659019165736) (lf 184724396580936) (lf 184724396580936)) (node (lf 9224480056519836713138) (lf 1130533258238197772) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 95117487743115) (lf 1008913529384468508) (lf 95117487743115) (lf 95117487743115)) (node (lf 16711590057) (lf 1135012668878323776) (lf 16711590057) (lf 16711590057)) (node (lf 1810635) (lf 9298077843139431333934) (lf 1810635) (lf 1810635)) (node (lf 1693419988264583256) (lf 1130511269615927332) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10256777044238822162438) (lf 1116988376039227438) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 17114341567) (lf 9297978754052024352796) (lf 17114341567) (lf 17114341567)) (node (lf 876647) (lf 7896107289032050409536) (lf 876647) (lf 876647)) (node (lf 3293443) (lf 1062958374113345606) (lf 3293443) (lf 3293443))) (node (node (lf 88858040197222780681601030) (lf 1135017070347386952) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259986953) (lf 9297978755151535980574) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 9150593984532266614870) (lf 1908841) (lf 1908841)) (node (lf 3506497) (lf 1130538762775740532) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483101701) (lf 89620802043934) (lf 1153052357631524902) (lf 2483101701)) (node (lf 167130062749736) (lf 783718703803252776) (lf 167130062749736) (lf 167130062749736)) (node (lf 64327403610195) (lf 98967589650476) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104933028053) (lf 1130517865209397262) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7527046280383705464964) (lf 954852741804097566) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1548467) (lf 1135023663994601556) (lf 1548467) (lf 1548467)) (node (lf 6510321693) (lf 7896071253637961613364) (lf 6510321693) (lf 6510321693)) (node (lf 2089211) (lf 140748495478820) (lf 2089211) (lf 2089211))) (node (node (lf 34636696838159) (lf 1144013269854871604) (lf 34636696838159) (lf 34636696838159)) (node (lf 680003) (lf 7822338307344378200092) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 8265105220901695832128) (lf 1925283) (lf 1925283)) (node (lf 3162383) (lf 1130533262801600592) (lf 3162383) (lf 3162383))) (node (node (lf 8486322024707295297670) (lf 963886881576763476) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114362699792580) (lf 7896161313535881281566) (lf 114362699792580) (lf 114362699792580)) (node (lf 7449976939) (lf 137998104625160) (lf 7449976939) (lf 7449976939)) (node (lf 3244363) (lf 936856480001851400) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4764803079) (lf 116559172468820) (lf 140750776631366) (lf 4764803079)) (node (lf 11363716799950764785700) (lf 1135001673762045996) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 65426915254343) (lf 8265060173910305767468) (lf 65426915254343) (lf 65426915254343)) (node (lf 69827109511255) (lf 108862053597204) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 11745239183) (lf 954870334661230632) (lf 11745239183) (lf 11745239183)) (node (lf 4362575917) (lf 7822131141761518780444) (lf 4362575917) (lf 4362575917)) (node (lf 6510338135) (lf 123157382692916) (lf 6510338135) (lf 6510338135)) (node (lf 14093884496544902398014) (lf 1130534359494672422) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1581201) (lf 918839882200670272) (lf 1581201) (lf 1581201)) (node (lf 117111747289221) (lf 136349911810076) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443580645) (lf 7896161336625625464904) (lf 16443580645) (lf 16443580645)) (node (lf 3359007) (lf 138005084799064) (lf 3359007) (lf 3359007))) (node (node (lf 127554691580068) (lf 1117010368419266646) (lf 127554691580068) (lf 127554691580068)) (node (lf 59928820162573) (lf 9372062969021915398174) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639725) (lf 10402594824) (lf 139104127639725) (lf 139104127639725)) (node (lf 3375457) (lf 140753058463752) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1188989886728839172) (lf 139647641436227) (lf 1153056760107286632) (lf 1188989886728839172)) (node (lf 135801968418983) (lf 1116991673299042356) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553951430) (lf 7084369475098456277038) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204310421719) (lf 107762541953046) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 46731190509587) (lf 13087637548) (lf 46731190509587) (lf 46731190509587)) (node (lf 16980091053) (lf 7895981168451274506268) (lf 16980091053) (lf 16980091053)) (node (lf 12986944728738600517712) (lf 109963377180726) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358772929) (lf 1130533261996294212) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 88255274414891845003001860) (lf 1135014321366990912) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023060679) (lf 7084333437505344225310) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927751) (lf 138552156323916) (lf 7449927751) (lf 7449927751)) (node (lf 3178801) (lf 1130534364192292972) (lf 3178801) (lf 3178801))) (node (node (lf 7315234829) (lf 17046986878) (lf 7315234829) (lf 7315234829)) (node (lf 16040730767) (lf 8264961092519480180776) (lf 16040730767) (lf 16040730767)) (node (lf 1648386740300070958) (lf 85221546557452) (lf 1648386740300070958) (lf 1648386740300070958)) (node (lf 3195245) (lf 140753863868436) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1597573) (lf 3391869) (lf 9076734923155465437220) (lf 1597573)) (node (lf 855780147877691534) (lf 783713206245113886) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15101206729) (lf 136350717116456) (lf 15101206729) (lf 15101206729)) (node (lf 68727597867061) (lf 1130537656284774412) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 112711552835723) (lf 1116982328255512604) (lf 112711552835723) (lf 112711552835723)) (node (lf 2040001) (lf 963880281084444744) (lf 2040001) (lf 2040001)) (node (lf 1827019) (lf 9150548926545760272430) (lf 1827019) (lf 1827019)) (node (lf 16712130805) (lf 936838890701586468) (lf 16712130805) (lf 16712130805))) (node (node (lf 253979) (lf 864790095440904244) (lf 253979) (lf 253979)) (node (lf 12819226783) (lf 7896071240443822080028) (lf 12819226783) (lf 12819226783)) (node (lf 106994141370981130044981282) (lf 9371846814931498893376) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3514795) (lf 1098987171132375110) (lf 3514795) (lf 3514795))) (node (node (lf 88859811120685952352403462) (lf 954875284275494988) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745221) (lf 7896071241543333707806) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282128667113555558440) (lf 138552827412566) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3195205) (lf 140753998143606) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630618117) (lf 94568939913260) (lf 1153030369411907652) (lf 4630618117)) (node (lf 12282405043) (lf 900812294115098664) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610133) (lf 7822284272944942678060) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104664461525) (lf 1062934733740933134) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1171471) (lf 1008895937332641822) (lf 1171471) (lf 1171471)) (node (lf 1564851) (lf 15033565280) (lf 1564851) (lf 1564851)) (node (lf 6241755165) (lf 9371810779537410097204) (lf 6241755165) (lf 6241755165)) (node (lf 14020088513050675216444) (lf 1130511269750145062) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12819095695) (lf 864791188510081078) (lf 12819095695) (lf 12819095695)) (node (lf 1728707) (lf 116558702215196) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 9371909865326282195008) (lf 1876069) (lf 1876069)) (node (lf 3178773) (lf 1130537660848177232) (lf 3178773) (lf 3178773))) (node (node (lf 57727112241189) (lf 14227767363) (lf 57727112241189) (lf 57727112241189)) (node (lf 127557309112516) (lf 9371900839435329765406) (lf 127557309112516) (lf 127557309112516)) (node (lf 15906726059) (lf 16844488712) (lf 15906726059) (lf 15906726059)) (node (lf 3539285) (lf 140750642249736) (lf 3539285) (lf 3539285)))) (node (node (node (lf 2617434119) (lf 117657408553027) (lf 1062963868517204048) (lf 2617434119)) (node (lf 16443154597) (lf 900815592649981998) (lf 16443154597) (lf 16443154597)) (node (lf 65426781003799) (lf 116559775957036) (lf 65426781003799) (lf 65426781003799)) (node (lf 69826975031351) (lf 16845045780) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 11745222791) (lf 878297596391964716) (lf 11745222791) (lf 11745222791)) (node (lf 4094074909) (lf 9371657643955939688476) (lf 4094074909) (lf 4094074909)) (node (lf 6376054815) (lf 138550545711156) (lf 6376054815) (lf 6376054815)) (node (lf 141304358953183) (lf 1130538757541249062) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 303139) (lf 963875879145439267) (lf 303139) (lf 303139)) (node (lf 8412634141899923931268) (lf 6420223629252828135454) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 9371900862525073948744) (lf 15906676933) (lf 15906676933)) (node (lf 3522847) (lf 17180876888) (lf 3522847) (lf 3522847))) (node (node (lf 11745468587) (lf 15033172003) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323533) (lf 7379472340983537303592) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307497500845) (lf 129752774836232) (lf 130307497500845) (lf 130307497500845)) (node (lf 3514795) (lf 9002749775282748817420) (lf 3514795) (lf 3514795)))) (node (node (node (lf 5033287691) (lf 878297595318222876) (lf 5033287691) (lf 5033287691)) (node (lf 12282405033) (lf 900819990696493110) (lf 12282405033) (lf 12282405033)) (node (lf 66526963769431) (lf 7896071250339426730030) (lf 66526963769431) (lf 66526963769431)) (node (lf 140204310192311) (lf 114359611818006) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10182836931262867980292) (lf 819750800632234030) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4362592303) (lf 7379481341585722294300) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457315920) (lf 9298113876334496874550) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1157564759124410560) (lf 1130537660042870852) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 125905692598437) (lf 918844280247222307) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503777927) (lf 95668115193886) (lf 15503777927) (lf 15503777927)) (node (lf 6912794663) (lf 9298122900026426048596) (lf 6912794663) (lf 6912794663)) (node (lf 3391797) (lf 1108015261108060268) (lf 3391797) (lf 3391797))) (node (node (lf 130303739076749) (lf 1144050653250650179) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966907023) (lf 105564391079976) (lf 14966907023) (lf 14966907023)) (node (lf 17114718439) (lf 1130493675819008012) (lf 17114718439) (lf 17114718439)) (node (lf 3244399) (lf 140748628738070) (lf 3244399) (lf 3244399)))))) (node (node (node (node (node (lf 286725) (lf 3162487) (lf 140753326931990) (lf 286725)) (node (lf 1062952877763674252) (lf 783712106733486108) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1071978771065159822) (lf 109962437656616) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7986913395) (lf 1130512367516958732) (lf 7986913395) (lf 7986913395))) (node (node (lf 24740957888523) (lf 900827138327379996) (lf 24740957888523) (lf 24740957888523)) (node (lf 1499305) (lf 1135007171320184886) (lf 1499305) (lf 1499305)) (node (lf 12691900407449987498056) (lf 7896107279136445759534) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 9150697582724241866934) (lf 129752774836246) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 30238650327059) (lf 954858789453594670) (lf 30238650327059) (lf 30238650327059)) (node (lf 8523341879) (lf 7896017197248293535772) (lf 8523341879) (lf 8523341879)) (node (lf 17248821469) (lf 9298167919530025418806) (lf 17248821469) (lf 17248821469)) (node (lf 3162371) (lf 140754334285892) (lf 3162371) (lf 3162371))) (node (node (lf 125905692565637) (lf 963880282359513160) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259987013) (lf 98966650126366) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 136353669906516) (lf 16577847527) (lf 16577847527)) (node (lf 3391803) (lf 140754334613612) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335435) (lf 3383707) (lf 1153056755543883812) (lf 1335435)) (node (lf 8781505959233624260750) (lf 918821195066474526) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839167571) (lf 7379481350381815316524) (lf 5839167571) (lf 5839167571)) (node (lf 139104933028083) (lf 747682759824424974) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 112711552868493) (lf 878296495940796446) (lf 112711552868493) (lf 112711552868493)) (node (lf 1007677) (lf 954875280852942924) (lf 1007677) (lf 1007677)) (node (lf 1728667) (lf 9298276001523035996206) (lf 1728667) (lf 1728667)) (node (lf 17249018101) (lf 1062939682415673380) (lf 17249018101) (lf 17249018101))) (node (node (lf 1286173) (lf 1008905279020367907) (lf 1286173) (lf 1286173)) (node (lf 1581247) (lf 9371810766343270563868) (lf 1581247) (lf 1581247)) (node (lf 1876131) (lf 9298077853035035983936) (lf 1876131) (lf 1876131)) (node (lf 3227913) (lf 140750776918086) (lf 3227913) (lf 3227913))) (node (node (lf 127004935774343) (lf 13691543628) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729796874249) (lf 9371810767442782191646) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835670185) (lf 9298276029010826690656) (lf 136904835670185) (lf 136904835670185)) (node (lf 3162439) (lf 108856348950536) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221601413) (lf 100066498052150) (lf 1044942872669519940) (lf 13221601413)) (node (lf 16308920467) (lf 1144006673993547816) (lf 16308920467) (lf 16308920467)) (node (lf 1098999269653364932) (lf 7527172396562072010796) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298276040563618513076) (lf 1107970730014720014) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1215997189164187654) (lf 1116999920575774750) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1466523) (lf 1135043455203901560) (lf 1466523) (lf 1466523)) (node (lf 16980353237) (lf 112162266251316) (lf 16980353237) (lf 16980353237)) (node (lf 139104664527069) (lf 91269867700262) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1581215) (lf 12214255651) (lf 1581215) (lf 1581215)) (node (lf 97926681079912863791333380) (lf 117658213859356) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 138551351017536) (lf 7852630117) (lf 7852630117)) (node (lf 3277079) (lf 138004279394392) (lf 3277079) (lf 3277079))) (node (node (lf 7046766629) (lf 1135023667417153620) (lf 7046766629) (lf 7046766629)) (node (lf 1925323) (lf 9371909846634584522782) (lf 1925323) (lf 1925323)) (node (lf 68726792429645) (lf 137999849668616) (lf 68726792429645) (lf 68726792429645)) (node (lf 3277145) (lf 140750776483848) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13356032135) (lf 1335440) (lf 1153055658985029712) (lf 13356032135)) (node (lf 11437260579116744491030) (lf 1144009972528431150) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 135804116164807) (lf 123156845821996) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775538391) (lf 130852286480404) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 14026940559) (lf 918828892922937388) (lf 14026940559) (lf 14026940559)) (node (lf 12953559221) (lf 92369446043676) (lf 12953559221) (lf 12953559221)) (node (lf 1827031) (lf 7896071254737473241142) (lf 1827031) (lf 1827031)) (node (lf 9445881521099197104318) (lf 936856485035114564) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1368227) (lf 12886237248) (lf 1368227) (lf 1368227)) (node (lf 12027664485213765386246) (lf 7379472335485979164702) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9003074085041038983332) (lf 138551887888456) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3326245) (lf 1130534363923857512) (lf 3326245) (lf 3326245))) (node (node (lf 1417261) (lf 1135030262339436640) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132620) (lf 7379481348182792060968) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135037413930401964) (lf 138005084798984) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3309923) (lf 9076861011850404134926) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 548871) (lf 3342711) (lf 7674737337554715590692) (lf 548871)) (node (lf 3154468903) (lf 954848892573876252) (lf 3154468903) (lf 3154468903)) (node (lf 53331750395977) (lf 112161460944936) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880275) (lf 1044920335097200652) (lf 16577880275) (lf 16577880275))) (node (node (lf 42334217805837) (lf 963859940924637212) (lf 42334217805837) (lf 42334217805837)) (node (lf 1581237) (lf 954868683783176256) (lf 1581237) (lf 1581237)) (node (lf 104576584825608356753915930) (lf 7896125293534955274286) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 66528440393817) (lf 747687708499165220) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10256632915856606773254) (lf 11678277678) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953575607) (lf 7822239228152575868956) (lf 12953575607) (lf 12953575607)) (node (lf 942181) (lf 139650191573046) (lf 942181) (lf 942181)) (node (lf 3227907) (lf 138001997561926) (lf 3227907) (lf 3227907))) (node (node (lf 8412526040113556504708) (lf 1117002669690388552) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453641) (lf 7822239229252087496734) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781927) (lf 9372062998708729348180) (lf 16577781927) (lf 16577781927)) (node (lf 3375425) (lf 1130538762373087342) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1089541) (lf 3539327) (lf 140748629147686) (lf 1089541)) (node (lf 4362444841) (lf 1134993977180651550) (lf 4362444841) (lf 4362444841)) (node (lf 16309215443) (lf 7084360466799689891884) (lf 16309215443) (lf 16309215443)) (node (lf 139104664576181) (lf 891797947900542990) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 112711552966797) (lf 864777994370547742) (lf 112711552966797) (lf 112711552966797)) (node (lf 417835) (lf 1144026465202847820) (lf 417835) (lf 417835)) (node (lf 6510321749) (lf 7379562419573154644020) (lf 6510321749) (lf 6510321749)) (node (lf 1024123) (lf 1130537657895387172) (lf 1024123) (lf 1024123))) (node (node (lf 14832607389) (lf 13087703092) (lf 14832607389) (lf 14832607389)) (node (lf 565315) (lf 109961632350236) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 9150539929242110165056) (lf 1892515) (lf 1892515)) (node (lf 3178765) (lf 1044949473161969744) (lf 3178765) (lf 3178765))) (node (node (lf 8486322024707362447522) (lf 1135019269370642508) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 128107132035271) (lf 7896125284738862252062) (lf 128107132035271) (lf 128107132035271)) (node (lf 9150634525732254580904) (lf 139654889193596) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3293511) (lf 891803990382395400) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1006706695) (lf 109964250185800) (lf 8560226107782356140102) (lf 1006706695)) (node (lf 33538661720085) (lf 954857688666898476) (lf 33538661720085) (lf 33538661720085)) (node (lf 1098999269653364932) (lf 9371846803936382615596) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298276040562678857908) (lf 137999849668628) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 96216999387271) (lf 783718705078321192) (lf 96216999387271) (lf 96216999387271)) (node (lf 2056347) (lf 6346391615862070296604) (lf 2056347) (lf 2056347)) (node (lf 16980353181) (lf 9150539922645040398388) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513899808129212) (lf 1062940781927301158) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1843357) (lf 1144014369366499382) (lf 1843357) (lf 1843357)) (node (lf 112713432342661) (lf 123155772080156) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564517) (lf 9372081002112122585152) (lf 7852564517) (lf 7852564517)) (node (lf 3440925) (lf 138004682096728) (lf 3440925) (lf 3440925))) (node (node (lf 128104447402149) (lf 1008923977362178134) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551710733) (lf 136350046027806) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429720636300764741676) (lf 138001997414408) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3490139) (lf 127550328864776) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9740205152082650513412) (lf 136349106503747) (lf 140753998102616) (lf 9740205152082650513412)) (node (lf 11437512784544503480342) (lf 918833289694380084) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 135254830145746) (lf 139649520484396) (lf 135254830145746) (lf 135254830145746)) (node (lf 140204444672183) (lf 17181925396) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14161436819) (lf 963864889196724268) (lf 14161436819) (lf 14161436819)) (node (lf 12685058205) (lf 7379472334386467536924) (lf 12685058205) (lf 12685058205)) (node (lf 1826975) (lf 9298023804341949300790) (lf 1826975) (lf 1826975)) (node (lf 141304359002305) (lf 1044942876092203076) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 29140078370853) (lf 1116998268757762112) (lf 29140078370853) (lf 29140078370853)) (node (lf 14430052551) (lf 9150359766565317345310) (lf 14430052551) (lf 14430052551)) (node (lf 7047274567) (lf 116561923440716) (lf 7047274567) (lf 7047274567)) (node (lf 3260711) (lf 1130538761970434152) (lf 3260711) (lf 3260711))) (node (node (lf 4094009381) (lf 16912769148) (lf 4094009381) (lf 4094009381)) (node (lf 16040730823) (lf 95668786282536) (lf 16040730823) (lf 16040730823)) (node (lf 1648386740300103782) (lf 17180876808) (lf 1648386740300103782) (lf 1648386740300103782)) (node (lf 3309929) (lf 17180590100) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 8707800041680603316260) (lf 1106053)) (node (lf 61026049777679) (lf 1144000076923781148) (lf 61026049777679) (lf 61026049777679)) (node (lf 1513262256791060552) (lf 9150548923247225389096) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 2007157) (lf 1071941932861472780) (lf 2007157) (lf 2007157))) (node (node (lf 112709673787531) (lf 10940022812) (lf 112709673787531) (lf 112709673787531)) (node (lf 2039989) (lf 1144019868133081152) (lf 2039989) (lf 2039989)) (node (lf 2056413) (lf 116559910174766) (lf 2056413) (lf 2056413)) (node (lf 1693419988264484952) (lf 891802896575283236) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10256777044239291965446) (lf 1135002774548742190) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12819292335) (lf 9371765730346996776988) (lf 12819292335) (lf 12819292335)) (node (lf 843843) (lf 109964048269376) (lf 843843) (lf 843843)) (node (lf 3350935) (lf 1130533262130511942) (lf 3350935) (lf 3350935))) (node (node (lf 88859811120685952419553314) (lf 1144024267454660680) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 48933703852101) (lf 9371765731446508404766) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500509225) (lf 9298167937122211463254) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522881) (lf 140753863925876) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630585349) (lf 86871082819614) (lf 7674737355146901635140) (lf 4630585349)) (node (lf 3691421747) (lf 810740301567524904) (lf 3691421747) (lf 3691421747)) (node (lf 64327135158293) (lf 7084369473998944649260) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028021) (lf 85221681332238) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7527046286980976582794) (lf 954870333990141982) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1548459) (lf 1144030863249358932) (lf 1548459) (lf 1548459)) (node (lf 8389369941) (lf 8265006135112823734324) (lf 8389369941) (lf 8389369941)) (node (lf 2056435) (lf 140748495216676) (lf 2056435) (lf 2056435))) (node (node (lf 10551816850382935736334) (lf 1144021519816441908) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1614019) (lf 112160655638556) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 117660629778496) (lf 1990851) (lf 1990851)) (node (lf 3211535) (lf 1071971070926241872) (lf 3211535) (lf 3211535))) (node (node (lf 1384489) (lf 1008922875703066708) (lf 1384489) (lf 1384489)) (node (lf 1044949476249747652) (lf 116558836432926) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7315742795) (lf 85221680726024) (lf 7315742795) (lf 7315742795)) (node (lf 3178833) (lf 107758045659144) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1543626759) (lf 116557896908867) (lf 9076861042636729712710) (lf 1543626759)) (node (lf 11363716799950764785684) (lf 1144008873016803372) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 48934106488855) (lf 112161729380396) (lf 48934106488855) (lf 48934106488855)) (node (lf 69827109511223) (lf 138001997414420) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10671480971) (lf 11275624488) (lf 10671480971) (lf 10671480971)) (node (lf 4362575901) (lf 7895918118056491204636) (lf 4362575901) (lf 4362575901)) (node (lf 8523620447) (lf 9150593965840568942644) (lf 8523620447) (lf 8523620447)) (node (lf 14093884496544365527102) (lf 1098969578946330662) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1843345) (lf 954868679756480547) (lf 1843345) (lf 1843345)) (node (lf 125907840311429) (lf 138548935098396) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638241477) (lf 8265096218100487585864) (lf 15638241477) (lf 15638241477)) (node (lf 3408159) (lf 135250333057112) (lf 3408159) (lf 3408159))) (node (node (lf 1400875) (lf 1135024764781297750) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 9372080983420424912926) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 16845045768) (lf 130307900154029) (lf 130307900154029)) (node (lf 3408225) (lf 1108015258624950280) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1138699) (lf 139651064135806) (lf 9076870070726705397868) (lf 1138699)) (node (lf 135802505322663) (lf 1135006071808557108) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348821) (lf 100067235512366) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310421687) (lf 138001863180310) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 29139004465157) (lf 1116987276527599660) (lf 29139004465157) (lf 29139004465157)) (node (lf 16980091037) (lf 94568469331996) (lf 16980091037) (lf 16980091037)) (node (lf 12986944728738600517712) (lf 9150485880549023481910) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304224751841) (lf 1071964473856475204) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 88255274414894044026257412) (lf 1144019866924613667) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 118210990497927) (lf 7379481342685233922078) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927719) (lf 139651667968076) (lf 7449927719) (lf 7449927719)) (node (lf 3211569) (lf 1099008061853302892) (lf 3211569) (lf 3211569))) (node (node (lf 59926403915789) (lf 17046683715) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040681671) (lf 100066832859176) (lf 16040681671) (lf 16040681671)) (node (lf 17114718443) (lf 137998104690700) (lf 17114718443) (lf 17114718443)) (node (lf 3244397) (lf 936838887815544854) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 1153035864822644772) (lf 1138823)) (node (lf 1071961176664260774) (lf 810734804009386014) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14027399313) (lf 138549740404776) (lf 14027399313) (lf 14027399313)) (node (lf 66528305913909) (lf 1107970729880502284) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 95117487743109) (lf 1116999920441557020) (lf 95117487743109) (lf 95117487743109)) (node (lf 2039977) (lf 13422952520) (lf 2039977) (lf 2039977)) (node (lf 2056415) (lf 123156980039726) (lf 2056415) (lf 2056415)) (node (lf 141303956300009) (lf 1130517866685792292) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1286299) (lf 864790088998453300) (lf 1286299) (lf 1286299)) (node (lf 17114325167) (lf 8265006121918684200988) (lf 17114325167) (lf 17114325167)) (node (lf 1892581) (lf 7822338327135587500096) (lf 1892581) (lf 1892581)) (node (lf 3547567) (lf 1130537660177088582) (lf 3547567) (lf 3547567))) (node (node (lf 100617059377319) (lf 963882481382768716) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933166948361) (lf 8265006123018195828766) (lf 48933166948361) (lf 48933166948361)) (node (lf 108807751456828358694338600) (lf 9372062999808240975958) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227973) (lf 140754334695542) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483200005) (lf 95668451541038) (lf 936856480538820676) (lf 2483200005)) (node (lf 12148170899) (lf 954855489643642920) (lf 12148170899) (lf 12148170899)) (node (lf 64327135043605) (lf 7896071249239915102252) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461493) (lf 1130533258372415502) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 25840603750411) (lf 10940039198) (lf 25840603750411) (lf 25840603750411)) (node (lf 1564843) (lf 1117015862554853472) (lf 1564843) (lf 1564843)) (node (lf 8389369885) (lf 7527172400960118521908) (lf 8389369885) (lf 8389369885)) (node (lf 14020088513050138345532) (lf 891803996086911014) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 999903581552459918) (lf 954863187500105782) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1613893) (lf 9150539909450900865052) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 123158187999296) (lf 7315726437) (lf 7315726437)) (node (lf 3195157) (lf 1130538760359821392) (lf 3195157) (lf 3195157))) (node (node (lf 2751782921) (lf 14228676692) (lf 2751782921) (lf 2751782921)) (node (lf 12175328511995280900106) (lf 8265105202209998159902) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16040943819) (lf 10402054152) (lf 16040943819) (lf 16040943819)) (node (lf 3359063) (lf 936857579513495560) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4764917767) (lf 117660831580246) (lf 1071971067906162768) (lf 4764917767)) (node (lf 1098981675319574692) (lf 954858788178526254) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 65426780905495) (lf 9150539918246993887276) (lf 65426780905495) (lf 65426780905495)) (node (lf 113039213253971786519593046) (lf 127553751547924) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 11745353871) (lf 810742501865848876) (lf 11745353871) (lf 11745353871)) (node (lf 8389107765) (lf 6346436651858344083484) (lf 8389107765) (lf 8389107765)) (node (lf 8523603999) (lf 139650057355316) (lf 8523603999) (lf 8523603999)) (node (lf 141304358887647) (lf 140748629696550) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 319523) (lf 963875884313002048) (lf 319523) (lf 319523)) (node (lf 8412670170696942895236) (lf 7527028273677414498334) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 117661166649416) (lf 15906676901) (lf 15906676901)) (node (lf 3178789) (lf 17181925464) (lf 3178789) (lf 3178789))) (node (node (lf 11611234443) (lf 15033720928) (lf 11611234443) (lf 11611234443)) (node (lf 130305886822541) (lf 7527046293573482151976) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127393965) (lf 138004547862536) (lf 139104127393965) (lf 139104127393965)) (node (lf 3539297) (lf 9076861010750892507148) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9597722763) (lf 810737553593761820) (lf 9597722763) (lf 9597722763)) (node (lf 1499317) (lf 918834389206007862) (lf 1499317) (lf 1499317)) (node (lf 53332287332425) (lf 8265006131814288850990) (lf 53332287332425) (lf 53332287332425)) (node (lf 135805189939383) (lf 138002668584982) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10182981046450943836164) (lf 900815587817930787) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4362592287) (lf 7895990175650529263644) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401323098192) (lf 8265105215404137693238) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 9482770506747171569856) (lf 1107993270875504708) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 99517145063557) (lf 918844286085726280) (lf 99517145063557) (lf 99517145063557)) (node (lf 8486466154191170060422) (lf 9297942726354516951070) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040927463) (lf 9371909876321398472788) (lf 16040927463) (lf 16040927463)) (node (lf 3424565) (lf 1108015258960576620) (lf 3424565) (lf 3424565))) (node (node (lf 130304812884109) (lf 1144052856904466556) (lf 130304812884109) (lf 130304812884109)) (node (lf 16040648847) (lf 9150449844055423057960) (lf 16040648847) (lf 16040648847)) (node (lf 140203773452463) (lf 747682759690207244) (lf 140203773452463) (lf 140203773452463)) (node (lf 3285391) (lf 140750776483862) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p35976 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7442d551cba39617828f9c6090d8619121b3d01506ce404c8f9900900a601cc8f8872510321e74327d1f90b06193a8fcc3ad23f240328fac19923ea084c80c464fa3f2193c80651f9865e00dc8fbc34908763faa8fac3ff04223f8a8f9d0130b06059c0e88ff703660144130827300e640743918459102e1d0c08a80ed1fd547c6355901ea3df1d343ab51ed89be446a8aad1550f3947ae01b91c8a3d3057c2be819aa3cf08440cc51e580aa01cc8f1c72d0f1a1ec48b34c178516305a1b3c3671fed4786198857908aa0daa1b3d00f00aa404c039872d0f1a1ec4198845706cd477e3918070a3bb1a8480f51db8fa61dc28ecc5310c09475e29f859ea3a7474c2cf51d5a2ca474e89d87e8a3a3084c0cc51cf8d8647362f191cb8a6219128e4c32f0a9a10e41a451c78f4e471640b8723238701c40198feaa383115c7fb51bf8e5a46f63c687b122c946ee198836688e70cc43d6836688e311c424d8472a37310a423751b78c12158429d51b588760d228d9c051022a001403851b1806e01c28d2c265234946be2bc845f06d546b68c980550fde01c48d5c7d30e5546a62aa86a90b5d469e32282410bd546960af91a0a3471db439cc80b0e7146862b8805d0335467e304869d0d0d1dbe3b7919d8ffe1d1a8cdc4e706de11aa86dc06721b54666275846ea32f132422550e5863e43928cac3b10c9f155c2d446498782100a2f5c64f0a4619222f3c5eb0a42179a8c9c56f0b3d46462b2818ea31f18242b08646a31b14e4016518b8a3e148430251898f1a1fc28c3c8170f4e45920b9c15d007607dc0b9518580fe03828c1c07f0169460635a86b30dfd1a26304864a8d0b1a142958688a2ff059c0dac58f036945f618890ea8f1720bc15887990f1545ee135882b0f07204c3c151798b0e1b6c341517788da1a028bac28d0536193a8b9c125023e02ca8b8c42b0c29200e40c8802a2df05a40ef802ca2db1b6c302516b80aa452a8b4c0230a75459e2be916586620da28b1c33100c20daa8b0c23d05a1457e15c82cb040145760b3858b0a75456e3cb8722a27b0e3c89e5159a2b229dc30d8a70a2b3187430f8ab4a2af01bc3b0c76122ab206439251538fda1de64058778a2a316748a7c199229b1e5c3f45145902e1dd289ed13d228a01ba8a5c33106d2452603791478f4e451640b8722a2870e9c1c68dcea283077410e513f8c060384201460f8a761adc30784aca27b0cc40af87690f4e066c32c836a903b15fc2d54719903a1c643eb84f890230b5c192471b8e3620421a3c32f068d44ee40b87a6a273126425583e2a26f05740b9460b8d6e182a89ac32f0a860e641a3460b8c1612b2899c543073a167a898c6410d9902ee275813e816f13c419086e6803302dc00c80baa25f13141a683e2a25b1ad4274867d0dc944ae31e862d0a7544a617185cb0d7d449e3ed87dd0f294496257847f09e9448e35984c70c6a1b423e0c3150dcd119623287c10eb1448608d84f9087a04a2367c4cb0d9d447e1e386b909da17dc37382bf0b811c3635986cd0d9e18242ad853a8e170054386870aa23b1ad433286e50936185288dc4fb0dae446641287d4a22f0c7c37451158aae0d62889c559039e16b2888c56b0b41443e2a28172a21b0c6c371421989e6056a040c08104320382885c6630a1e167a884c24505a1441e26283e68f8f0ce41d7858306fd1c4e38987c709091ba635a86e8a2070cdc8815105866e0594024802ca2070d8420c835ea2031314256473f90321cfa3fdc8170ff50b9e173815a9c87390c72084aca1ff1594024835c8f471f4c3d1476790321d8238bc7170ecd020e0928082a19b1ffc3e34755a19a1d5287ec5890b22087a87dc16721f543d61f890f4a1f706cc2c28591077143be8778754a1f317b411147218eaa1c8487bc7d509f543d61f78222a1e71ad40da858b0b1e1ba2878c167036943be41387d4a1db037c875c1dd044543a62628448a1cf435c27d50e58d6a13b430186e6a1c7059c2c881b4a1c31e7c399c80b0e651d063ff87408fef202c3fb50df8d661b3a86ec8190f39436e2c881b28f7f209c3df50d98e9a1f5a86bd08b0fad4336413881a8f831c6c3e04adda19a2e9c0a68adca19b051c86650d58f461f4c3b250d389960fa2868c2e921591f16242879d10321f12867c77f10261d3a866c141164d1b8e35a86e2a1971e7440c87eaa1930c041858c78a18f187416f86bca18b16e42f150c383ba087a860c1dd0bba05f410145b38a3e1a0a2d8c5b10a3e16ca85fc71d104142f604285c3215942ee2c38682a1730d5422850b7904a206a85ad08b21530b7485450b384f242c61628226a15f05a40b582d0a15b077410350ab8d660bd42ef86d0a1231abc84850a98d5e12fc30e86bca14f425419250a58f221d3640f874ca14705e417682008efb207c3be50a186760cf4256509f86aa00b284ec6170895426e11e909983ba0bb41685097823612fc0945095a1161e42849c23704d5424625f86bc8fc31d7c3cbc8170ed11c7e38f87968e131c243f0851ca11f0c7c18886fca11b10a4225508b903e2072844c78f210f209c3aa5085905a1d6e3ee875a904b209c4125083810a081a840c2ed04051d4641288270f1d1c7638e875089ff046c25a82d7025113f608e84d905fe04e2244c4ff091213f283fc5c1059612b283ec3c70801) (ReplayFast.packedGroup 6 0x1b9a0d8c167036106be0b381ae8263047c098418f82ca063a0c6c165031906260b28188831705940c5435b866e0d6a1b0c33706c1170635c85c08d9b1acc36646cb8d661b2a364c6b30d910dfe19c837e849305ac124413f824204fa368c6b30da14246172909086bb0cdc1ae4359866e0d62806c4ed201943fe18d912c816f1ad405b50e380ce438a86dc33721fd42ae26590aaa1370f6c1ae43658ade0cc48e98364a03f10a42354e9d873a3a72105c50d0be5081610282b70415407624a84068edf01740af921b0ede46823b4c39d0ed1406e03c80c6a03301043b44fe383823f8a80bc5b90bc1404e2ae9214a01f0c5c84d47738f1a1dca804c6db0d093fde0e0815f2222084c8a74feb87820f9a234c58708d13f8e0af821322a13eae8a6859c9d3f15bc8de4e9d808244cc86587688e93198c8fb87489d3747542ce4d6b894611d267bc4e708dd1fc60b382730b1e06ba3e4c167238d1eee40f87ba8ed30cbc2a191b48e6b0cc492245f1887e0d2619783488337057c0cd44878ade46fa234c6db0d0106d62ad91f2819315bc8b240739f56404c0da80c900e507ee001806e80e701cc0e5845308d2403c0fd900923ea0ea43b441fb80e60ea40b390db04c23fac7fb878d0e5a1d248d940c99f56404c0da80730b2a07547fb80730752072c02891c308a611a4807806700e60ea40e58e9f1d361cb43c687c90fe23fac87180c9203a15b4348859f23ae121429e8541202e10cc0fd40c988a611a4807806700e6072c1d4872d0f1a3fac871820d0e46205c39a88010fe21f2402885911d3a17c42428487222212bc80c821b1fc6407c1b786030d4203246b58cf7060a47b22f8c0730d161a4c80d901f0c1245e434190190da615ac2f8850d0b393fae40787f100e60984139901d0ada1a448854c1780a2143c327921a88d301cc1d483310ade0154234836a86d315043499192836b3eac8098369036a3fdc8fa80730752072c60b90090ed33fac8e287689fd701cc2b8815f039606648f891a6982f01cc0b390db04e640743488459182d06d61b480731f56404c2ca81d5036a3fda287c03300e106d603381b51fd507ee80d901f0d4e07ea0dac05100e60ea40e5803300e21cb43c687c90fe2203c0da901d0ada1a4422c859f23ae48f4242850f0a7a405c80d84330cbe407c36186d30d4e45d437e41b5900247740da40d981b200b2922c45706d547460af91d0a403059c13990daa3e315c48f351cf8a8615ac2ce436986d2403a8e3c58f24010da67d5805500e60e542b7833108d20da22fac5b90d8617820dac16700e609cc0da8685041a180c36990190ad617d28c4c72d2312167280ad1890e594036301911688d301cc1ca81cb238d01ce80a91f11f5640548e7900d00e5119e23484668e5701ac0fa872b04621f4c3bd52438ed2205c920c72300d50ff61fe84aca46b131422551a78426469a008c011018d489e1c085a8a237135c88d500da0260e7c80647f590321fd28e7d00f00e6404c1c98faa88130f042564405880a1274204480d902e1cd23fec80b0ff91ffe0fa854907ae48823ced14504611e160af92268e8f17cc3b9878d10011ca641387850561193e3a387ff0e5101ce80a8073009a48d403390091fee3eac327868b0d461aa4809901d203609942bd84590c0e198c406880f0ffe1e343948749239d193e0328fe31f56019c804804d202606fc03a87250e5620643e9879d0ee2479c285864ea01b4034901c583240548fe0af821100ea456c0ca523d887a121291ad23500e5479e0af81bf23cd48ee3048680a47306fc0385235809a403c7fb8fab2026115c7f58033246a01b291bc55303fd48d6396878d0f6246ea039c0731f5511460b390da889b11342498450a46719cc23852318b02467a1afc33706bd48be8b2922d818e1ce43d5522b8b0216aa914c4a3093a11aa913c199046645168a28768a44b010421d80ed069204543cd8743902e1d0a90ac337008e4852911c3c1080d48862da85cea43f155c2d5521d88a61a1290dc0ed022948661988265235e47a48edd1db0f5d485e19c8553008e0eb490ac3df06b9484e0288070a407155c901446788ce12b2908c4e7095911ce3a387ff08e5483e8a49166a3eb01447fb43678aea4592039d01506ce47c4039920f23e946f68de8772a41f01cc0db853d241b16142d54073a3e201ca8e0c769102e1c8c03a508f80aa45923d3c6650a75144e02a91e080e7144c28587a700e647043d38583211d01ce804805300e509de13a827705a1482e285916aa38314f480b8549201a1e9c2c192028f4f403c02a901300ea1444285872d0f1a1ec48e0836a86cf40543d38366a4130eb42d651f78f1a203a3f1c8190fc614720d9c16703651e9e8f887a6900f205c40347a78f4e06dc902900d202647dc7fb52078e4a01b2902c583075a155c2d751f780a20cbc01b806d0e4a20643ce91f6a3fb455403647a7a01e06dc3d391f5837e40228f1c05523c601b23d3c0550662059c2c281b31fee0984139901d235e117c3d387ad102e1ffc3918747239f01b4002811480e701cc39587d30ee247d28d3d01907fe3f8a847c55323f107fe2dc85e483f747f48e786c303fe07ec8d3908f05a101d6039800100e9480e1d685a8a40309cc0d951ff865e00dc1a451fda39e1b0c0ee90a30bd547ee0f385e4a3f3)) (q (ReplayFast.packedGroup 6 0x3f5c0198551088b4a2c83443f98e4e1ee4392876707e241940328f811efa155c1d690f307f210441e5911321b64acc9469025008e11147ef90790a9e4a6a93fc1cf24fd4b562ab92b287fb0fe41fe51d18aee4742969c06f250f1044934c7b90e4d09c67f38fd720ee4b4c3cb92cd2066074489d880d009e085406380791fbe4a1c82b845104e209842c2806703620ce480281670e864b449528ff101da01ac39290dd022a114c87987c707020eb4934904b20d20114945855120494b4e9688fd7009e4a9492052d19fae4b3e0198ff0a50f4a1c1b352cd8aee202a965c5550d4a16a2964c3cb258f15441a352af8aee00c495752c5871245928dbc551236d4b0e2ba92c1806245aa1e1c3c30b814afe21d9280a57b491439152879fae4a1c1c4804720954aee1d29068a573160c1d691a8a56f155c82552af842e4a9e037915b03314a967eb92a5256e4abc7ef8045254d4ade7eb81c5204a0124825839f20d14abe9579071005e005c0db8fd7037e071481990250b0a01240d9900520963fc4130805101da01b439187270e861ee408a8453256a41943e3905708ae41a295ac3d3082117c62f89078a5670eb41ae52b18d5641ea957c1cb1fad4ab62c881b0a55715d402a803125534a8c8b252a59fae4a94953c1c520494a1e7eb8381071e0e2494352a59fae4a940df9032a54b06dc7eb81cb20e215642c2818d052e16aa951d14700d90e361c6859ca5431cbc049529f868e432c2ce529da48a40ca94dc03b03e244da94cc5630319454e11891530b414a5e248846ea52b0bb485652938ab2062a948c7670fd61672947c3a318994a3621492108e2f1e9438b8174a51710ec1a45289a48e1672943d0652096155c40b528588ae0e2c1b552838afe16a2940c551226e43541a4527f8b0a15640d981b1031a403c0c5527d8aca063293dc2bf040d49e62b2818a8e271c4c3d6527789ce11aa8a6c571229949d62b881c303310fae02981c30a1d0f961f2849507d549ce2be8061042644c2929c04124a52afe2c880d503612aee55d8abf08ee2aca8f4c56f071a45943d5913b0f721fa48f452718436162c8785129843644a28d9d1b322f11cd602f8734a4df189c29d526d8faa13e2917c0790af248ba935c3cb0bc1498e27c87890fad14362869262a45b016c1b3821524590916122912ca4d3088c16281e3005a03c4933c49b0946101a90cd13b2431499625084ab0805498e10a85f2a4c314a42f0525f89de04fa92ed17907a6168a92dd0cb0b3143862a48079007a07d404990e1068d49662b881c12279495e2bf85530b5549561e891348b47168c208525388760d128b3c6a522cd49462aa85810d3616aa927c3c107c1493618d82d0a49714fc2cc524989821122804c6a1201145368a691a2a48f1fa4922d13b222948fe86e923b8fd6168290cc7e9234148562dc87e6a2f300f48bc51f78a9a0d223fecfe30eda14343fe51e9882216741e591e8a3eb150c7f151f389de0c6409f51f184220662387c70f018d44f6108913ca3db160435185aea3d314f41ae4a9d94fa043454e51ad887646b28f3c5810d3648ea8eeca83021a2ae28edc50b068d1c3e39c870ea3af112425183e28b471ee43cf45a18b46142c2d051d58f7210428e9c0790e1547362ae8feaa38f15fc2d651c589e204fa8e1c3c5010546f674b8e99095942ce18b90b2a36f0f4c1a351b58aa616b28d9d0cb234145368a691a0a35f1e3c19251ada342150c02087eb21ba0d228d3c3cb0821468e02c82110ae206628d0c5430b39464e346859aa323476c8a8517987a644d28bbc05b22e144c68989114a2eb126c2518402a2e344542be8211226144f606391a3033144c63d88773033144a62c581b0a18f124486351218a7e166a3a0c74100291ff63fe85f2a21f16441bf50f38b060dfa863c495080542e62bd913ca13712d4890507f8b1e45da80cc1bf247d3fde1ca91ac9fc715c47f148278ae23fda40fc16721e5206635c907e902f0cdc84d436987220da2409c04f23e1202e02991e68fcf0cdc8db47e580c248623eec331235d1f6e0ae910e8fa71abc89447d18d6644c23e7c4c5217104a608d8128826f047409b413b823a04ea360c6af0d8105de0ae817682e305740b8417582ba05d2095c11b02550d0e1978342868b0cbc1a2434b865e0d2a09cc11d027106760af819c832b057c0ca436b86620daa0ccc15f0331065e0af81968db31ac436c46d58d621b523e6c6af218d1af635786bc86db0cc41b646bf8d5e1afa36bc6b10dad1e661ce9018836b1a640da475d8f321d723a9c7990ea51ece3ee87b28f1b1f743ed473b8f1a1cea396c78d0e591c563e987148f5f1f4c3d7477f90261dfa3c4c81f0f111c4640f87108f6b209c3da43bf90160efa3dcc80b0f711e1e40c87868e6320643984707902e1c1a28ec7e70a391f2e3f2851c891f1f4424747b58f96123a3d9c7cf091d1e263e6848e877f1ed41df47878f660efa158c78905611c463c382b0802b1c4400a470f8e1e0052383c70700291c5638a8014a2cf1b0c2ad91cc86cf016c1b3515180c247a2289c3930a25453e0b29190a25b1adc8b841738a9605ca88ac06122cd02ee09080ba8d9f1acc36747c18d6a1f02889c3372229442e2c291128103018c04040f1824603c230ac6b70c291b8635a86e08dcb1ad437246e78d6a) (q (ReplayFast.packedGroup 6 0x175497f530b813e4c2a986c1dd01aa180c18f8222a6170254016530989be4192983c2f50dee130c36653058f061d62981c56106b94c062c581aea5ff161c38652fd904a1b5a97dc42d01e11ef63a987bca5d3195436a52e7885211b2968c61f0d294b3e1bc853aa56f018c01652b186f611c227ac8210f1a13d2952c0a7040d4a7623e8488a5070c3436a90850275489e305864aa41320a484587cca3ef12dc30d86bca34f186c8485147a16e1af2894c7b3105941c632e86d4a0cb0c1c82bc6570da93fee10081e10bc13ebe0cf821c9f4f15640c44fa59ff63e9c030805f1f493e9e7fd8faf00ba3e9a7fdc05100a601547fd503380a60e4c2be8071228e0daa802c55125351f1621d80410f8a0d227efc55724113f5e027806a84e30a7c2d440779fae4b3c7ef827100ee0ffc82b8fd707ea41941c79005254a01ba7efc27100ee0ffc82b8fd707ea41941c790711fbe1c8c89d9115206541ee2be8198a06707448195079a2ae4a6a83bc50b033140161388077200a3f5a838c07704e23f5c838900580aa4012838c07704e240147eb92cf1fae41c41ca856f237e4a940388fd6a09700d48ab92f89fbf01dc13883ff1fbd40962b88ff18a8a16727efd04b1fae3fc4812803504e201dc7c0903300a64a948ef8fdf20ad41a627286e49fbf3f7c825c07704e23f5c1ff9057072a41c4138857f256d3fc603b82711fae3fc41c083ff20ae0e54838857f0ab216b27f8c27100ee3fc4802c3ff20ad1da6019850f22aa1da27f8cfd71fe200cc13880771f0240cc02992a5241d3f9e21f91f69fbf09c403b929d1f03018c8944f7f80f2065406181070e153dee39187971025234639680748be30fbc1f3424f80660e7c94540779fe2093c03b9070888b1594973407780ee40cc7eb81c300663f9c02792432345093e03b90331fae093c81281bb00663f9c027806b00ee40cc7eb824f204a06ec138857f00663f9c02787250e4643743cb91f1049a142c2be907920ae15543549069244e3f5c01982712516412c1d69282849f3f9c03b903304223f5c0df81d30ab200cc027806b0e4a1c8c3cb880d23e2145c83480110e7e3f5c01980772066057c7f3804f0e1601e47ef8045031a092c12e8103087a41e2126c1c50a9e0944035876102e901de03b9071049a412c2ab827103a24ac440e424d80ee41c47eb8fe7009e09c401b824d20f2093c81281c500d61c9486e9069073e4722127c1d10b16156440e828b052e06cc00b818c849b01dc8388271026b15540e886a91039043e0e7818c80ef3f9c03b92d11fae072c03a872521ba09c42c58f811efa11147f88033021e409402285f1031a062c1268067026a15bc82b424d8362403c0d94135a5a23f5c033916b20ad043e7eb803325a2072c03a91ab0fde1c8c3a187250ece013c7bd8f7f0a8a05d43ed824b049a093c0f4900501da2344345907b065a0a84130810f026a1ca43c7832517f923469688fd703961682222cfd7009e3f7c03c8ff11fae072c96880750e4a1d9c7ef92f9204a437446892d11fae3f7c01885f104e2162c222904b0092062c94a827f035d111696885430889234686e8fd7006217c43988189031a079c024809120960cbc2a1834901f603d4468870a8be314f42b285630be2412a0aed1ab00d501de13892e920ae0fbc974905720ee3f5c7f3804f039601dc825803700de46ac3f790650b42150c39290dd06921c9c3dc8415090241a203bd2e920ae3f5c7f3804f00ee41a207fc04706b501de83b8fd703964bec03791ab0fde168439387b90e4a1d9c3499079039a1584812815d0a8a1f6c97c859d03ce3f7c28b804725be41947f892fd086603fc8d38076a5fb011c2b091a706c14bee7eb8035039a4092974cfd7072a15bc7f3804f237e4ba207fc0ed200901de39f870b01fe01dc09380b8a5d306dc974507784e241dc7eb52f98a8a4a6a97bc56500920d8297ac28721c54bce8d587ef0b414bae2b78395006a4b8e2a292e4a56f3f5c1c08389256e16b283bc3a707de4192286c5310a42192a138d077254a09c4838850d1fbe4b8c975902525e315142b5929125354bb6018804f00dd4bae97587230f2e41dc9528fd725da40cc977c05323a14bb697591ab0fde4b8c83b827120e215ac95291a10b3a412c29e8541009241e412e81cd03194bae97192a525d301d47eb52e780920d7a972d18900dd4b469688fd6a5c73f5c13892d120e1143613890711fae1434968c3a920d149fe1e583468a1b4b449528fd724fe3f9c027807124fe3f9c83b827120e215ac952872323561fec3f7850d0b3949fe071927f20ae41dc138907107e241949528fd7153e0dbc55c906900ea1c9c8d587b90fde105423e9110a5c3085c93a52df87564b5a96ec59d25b71fbc96cd1ab00e949fe7eb92cf24fd4aee2b58e9aa4ff09c48388fd700aa41dc2b592a522950fe62ab83b125ad09c67eb83f920ae09c41c9906884e341dc1fc9057254a09c4939903284e34aec825907707f2415c2ba8fd704e24a947c08f7d00c649fc812803522d549fe024927ea5af011c40b52bba0ee0fe482b85751fae4a9495ac03722d50fe67eb83f900a240121fcc27107e241947eb92bb20ee4a947eb8ff1006601ac391879723a240cc39387b90e4a437413883f120ca01947c08f7d07f2412c95a8fdf25ae4094022927ea5af) (ReplayFast.packedGroup 6 0x37449778db6a6ab451415c82cb040e17c41a5887d0b6a4d4c2a581730ec61fdc2e783d50ef230a43b2823104264d549a985f1005e4dbc8d5806b00a239f29b7c2b90596081c5f08a5101ce12ac25092f508154d5609281211c4e3b0c977c0e701c1451615c82cb040e17c41a5887d26a600bc6fd8db30a96071489b875f0f2e45149aa92ef1bfd4d566fd854b005e071489b87670fd64d540e88e0ea6cf3f5c6f953558ad616741d48e0ca5cb014490d514585720b2c1038be098530854118487da6a63aac6f0887d1c2e00bc0e28a3302e61d8c3b28733235630a40738fd71c8130a66148e1690fb385c01781b702e61d8c3b287332356378443e8c299e6e0f543a3487d836e12ac2508499094e3f5c0358e4300aa0fc478c47478126002c035434b8be20ae416582070956048c08f8499094e049488283e906963bdc70b8de11cce0f5c0fa8af10e8e05fc61880fb089231423a3cbdf037e072c7698f650b0a06c21a5c49909560494091910507d217c415c82cb040e16d41a5887d1c0636cc2a487471bfe06c42c885851c0a383c1c4805503964aea3a3c1bf0e8d21f60fa887d07ae315a43ec1f51b9221f475d81b10b0a3bbc0e58be090fb084c0df8bd8869704940919105005e06dc0bf887d03ea0d2c6e481cd1d76244e109857700a608c48a28198920b0ea4775434b83ea047c1eb85490ffe30a45788c310ff2084c3d18347069603ec7268dbb039e0e8472f487d836e16d46d98747039a37fa3a3c2130aee014c3a381988be30ae4165820702460b0409285f126ce05940b6910526c600b49aa887d03ea4b9470b8dff043e084c489487d8672126425583e90596047c1608e131ee63bcc78a936f043e3b3c1098905011e21f29b7c575007a06dc0e78ddd1ec20e249b6c05526d701bc9b4d01523414d5615c82cb040e4d529b3c2b90596081c9a99355824604949b45353a6aa4d4c709535583e207d47535187a30e08541088ed2a30f12ac2508499094e389c1098e4291b70494090841b01c117c615c82cb040e12ac09182c1093204949aa85f1230e08749b3936b02ca441401683e90672236c6ff8df31c06381402c9171071236ca46dc1f526de236a9b5c2c105720b2c1039355230e08742f884ab02461264092936d03ea4dac46d802d066e0fa49b7c8e907ae3aec1088e2aa6db37fc6f98dfb042207cc46d536b85720b2c10385f103ea23ca9b3d355024604949b381f526d323d49b45363824604949b15367836e4daa8c3c5f105720b2c1039355095612641fa83e7230e06dc9b3936b9bfe06e40e08dfb2526383a9b3c123024a07d4474935707aa441476181b900e5461e1ff83f5024604949b381f511d24d5c1ea8337220a3b0c784802d00e615f4030852702e60d743af8381230d4d9e1fa8123024a4d9c6fd81f311d24d5c19b936991e600b29b3c3f5024604940b29105005a4d5c4d45365a2b601ba9b1c18b02ca1494016535f85fe0c92474c123024a239c474802ca6af4d5c1ea83d11c054d5e70483d71dcd233646681b9038a3712466ce8f037e37022f8c2b90596081c9aa8123024a384c7679357005a05942938ea703e206e4466935f1de617c478a857d1c260594753803b0a4e4d8c1ae838122d637729b1ce1302ca3a9c0f884ab09320f9c20d883c8be312ac24c93610be20d729b0c3ad03a94d7e15c82cb040e3b3c0b28ea70372384c0f884ab09320cfc80283e90ebe239c3cb83d31e664d769ae83ef1e294d762be806126b94d5e15c82cb040e4d547678e130956126419b833907d23bcc78a803d0afa01849ab8ea703e215440dc88e9226e0f4c3af8f330f2e4d768f883f51c794d5e76783391e2a15f419b8ef3007a14940c581b71bba0e248b55355824604940b3802d066e0ce429293551c263bcc78a803d26ae3a9c0c581b7039e37747b083a126b715bc8b55357a6ae07146ee5357866e3bcc2a8803d06723c546ee838926ad4d569aa92e4a6b3071c94887daa6af015483c535583e623d2972c52506720cdc97281f511e94b967018e051bf615240c581b7039e36cc70780370742015446ec56f25c9236e091812511ba236c016535383e637ea3e8c4c705e21f42389c4550e2647829a8c25d03114d3e047812a954311fc2408aa0a69b2ac42408ac0a6970cf419c846ca69315742ad8446a68f12cc85386bea68b19cc23747938f061e4a9a1c6b90b7f16fc256534189ae1ac408d84b50f114cfe2148448a67b18bc31f853aa677135c82b911909f1415e1839056a673436427c435f8ac20d7c99bc0ab02611276251849d08dd4cd609d90efa1de13e2999c825210e0c3498e813b0bda02f4205533188524cbe273836f08d94cb626b84d9174d0c4e18983210e05413e8208fcb0712413a995c2f70d991f4e26787d2a653139c1bd840a857f0c7c112c66d09d21b92110c225057e0882993c66d20194c962c781aea64712cc3e65321886203c298fc45108094c7618684df0dad4c6e2af818aa3b314ac8ec478b8d62195c11b878b0da9094e0f48252a1f302f487c53198cde1b9298bc1890ac6157c368505789ae415a98ac36308151f4e17b90de855f12ec3e94255855e07a412a531386fa101237bc6f70c6e1b321e4c3c9019a020a974c4db25d14c4618086d4a61f0b7c31086bca5ff130c17a84e50dda0c6c86f86e50dce)))) (q (q (ReplayFast.packedGroup 6 0x2c6d9802f1baa314c0b983ef1b9a1dec1eb872b1b92152c6dd81350ece1fac62a8dd9038e15bc1c8859c98ab0f2c24c84a722264dbc225477b80160d2c2f882b90596081c6d98c5302e60fbc6e68dd503ea00bc3bd872b1b7604d40aec7630e660574526c07901251dee2558499067e0e141f48c4682e717c40058db318a612ac24c8173067e0f5c1f4877a82e70e043958dc90a960ec41d58dd91b9a071c2b7929102e51dee1c085f10696002c15c82cb040e36cc6298dd503ea0fd46db877b18aa2932629c1f505720b2c10384ab0932314a62ac11f15e237246dd835118a203ec6188157052e31542408c5898a70f9c6e8817787aa315a0aec3f51b6d04d62a5816d03ea05cc0bb81b7119a071c128858b1bb246a46f2400b8696002c0ae8e050be200bc091812507de382409a91051c064d5c2a4839b0b47168c1a3413580160574702834b0be200bc6fd854b038a04d43b291ab07fe4d9a0aec00b069617c401788dd1c1e15fc0ae8c5307263832629c02f00aa01bc39290dd0ece314c6fd854b0269314e0918125220a4bba0aece0f05720b2c10381b7037e07146ff8dfb18a606ca09ad353226e37ea005c34b0be200bc005813521c2057446e83f51c71237602a853f03960e5446e415d80aa00bc8c492d91dde012475181c502e605743b252d987121dea8c4c53f03960e542b7918925d9438601783ef1e22072c870872507ea3f5c71750e18a7e12ac09184a10932129c09290dd0ece05cc8de91051dc60f5c1d08346826b002c1a585f1005e04d487083d526ae3cbc7848049039601cc97c876523560ffc7eb8e32a1c304d4255849907ce002c0fa834b0be20ae41658207149a03ac9bb81f52536311c87083ff076d4a6e1d383ff1e21438602483ff1d2e3c44619c1c50e8f4be496c8764826b12ac24c83e7001607d42f882b90596081c62b805507aa4d5c797804903964bac039400b869617c401781350a96071494d876523561d1c87081c50a964a6c3b291ab0ec61ccc0fa802f00d6002c027809307aa4de23a3c135069617c41f78747038a152c94d8765235600bc61990e180aa01aa619c2b903ea0b2c1038f1d02da0ae424c82c7094e3c3412f8e550896094421e8c328e8f07142a5929b0eca46ac3b1873303ea00bc8708746a6f74dec78483a51e194dee1c783931e55438601790e107aa07142a5929b0eca46ac9b78f2b00ea3f5c1c993799c664dde1ff8f08a6df15fc3549194a1c30f5c2a5857f26ae43849658f02a1c307141c083af20f201547714135869617c409a90e103a64dba9bac62101f639a29b7c1f5005e0ae416582070932129c747805326ea4ddc1e583d726de3a4c2d3844b22254dde2bf93771d6a1aac8ca804aa6ef12ac24c9376a6eb06dc0fa82b90596081c25584990aaa1aa49b7937526ef0f9c62b53758afe46542d48e93070215241a39373a2aa01ba9b7c57f07ae0f54749919500e5438609a81f505720b2c10390e1119a2f82870c1f505720b2c10384ab024612642538125220a15641f49351089e2f840df8ebb1c9a3b5c1eb843f18a104d60e8834b0afe07d415c82cb040e06cc09a8c538ab23e9c5b4c2810b551dee1eb90e0826b15fc0d982b90596081c25084a70f9239c475881351d4211bc75684590d1e0a2c63245d1858e129c3e49374869717c400d801d05720b2c10384ab09420b0424c82c7094e20641a5821f0ba206dc9b781c50396314c3bd8eab16d23d92629c2c7094e37ec7078b698ab216143e493768ef7126425585f10942129c40c82cb05820d2c10f85d1036e4dbc0e281cb26e60fa4111802f0036007415c820718a62da41eb877a96d307d45b44c5398a63bbc2a487ff07ae0e243fcc7f90f460d1a629c1f50b0a0b1c25387c918a615649bbc53b26eb4d4430a4c5389420d8c25384751d2639c475883d708be314a9b9c01b003a0b1c25380491bf63a8c2c285570f9214ec30a91a925720e049558e96a6df17440db82cb05820d2c10f8499094212ac25388190be2006c00e82c726de0cfc39581c71bb216142ab87c90a7618548d492b9076210029b7cdb303ea0ae4165820705820d2c11184ab09320fa46e483d716d3035452645d1869608342f885d11bc22da46d953558ece1dda5b4c1f504621ddc3fa87670ffe05cc395cdc9009237022e8c2cb05820d2c111820d0be200bc39593530ba2152c89b887d8ec61de4118472b85960b041a582230be204940919105041a00bc43e93550e56380c1c48b68a6ab0494091910526aa01ba43ec1250246441443e807526ab1c9439390dd0ef208c40fa92ef9c0637d42a4824f1c1921f602a800b16d221f477b8f19073645161f88f3696d3380c702839b07e2382243ec1f504621ddc3fa87310ffe024c3bdcee307e24d5a2e8c02f0956128424c84a726a637ec11887770ef61cc48d5806b0016015404991bd07aa0fc4039434b86964bbc9aa91451b820ae416582070be221f42da935309561264092812126de1c9439387f50ef21ee461482350462389417e80e101ce0f9c03983d50822104c5b485d1074a12cc9b8c4d926694dbe017806b00a239c29aacdc1036e23340e581b10b0a3a8a977c34b25de06dc46681c5038e06c42c28dd8a5df152c8a282b90596081c2f8834b10fa16d49a98125024205cc3b187f70ef2173c61483d526aa) (ReplayFast.packedGroup 6 0x157c092812302ca1a8c2d585a902f600b4490c41f10d51c4e08f818d0b4e26144ca892126ea221a334c091001616e415c82cb0402157c2fa8125024644140b28dc91bb215fc1f78dcd1baa30a4016853b02f636ec2d5843b0d1619a46e28061186637546e687131bd119a63458dd51b9a06cc7c086691b6e37a402d871298530fbc6144c338d3e37b2614cdd51b9a15fc2af84a1094e074c2d586a31bd211ac22a89d08beb0494091910507de05fc6e68dc9070a37520bfc17f07120e7c786417f9dc60e4c775409180160b2c09182b9024a02440bf85f5122244141008e2092230fbc48883a1072a3e42488cdcd070e3722418c83107420e9c77348319ba20e646e4417f82fe17d604885f51ba20e8c6ea45f587520e9c795417f812205fc2fa83a9072a38347868f4d07e2072c7508e3703e24be49aa8c288beb05fc0488db31bc237040f881c725f21d8c3bc8c291b6e0fc46e683911ba905fe04882cb02460b04092910502fe36cc6f08dc9070e37341f88db7044608542fa81b703824ab46e245f5824a048c0b28339005a047c5f78a63160205ec616808f083632420bfc125024644140b281cb07420e547018ee3067200b41f88e5100623bdc165811f0582088c7158079009e08544888bef160224340bf8c7301e61c2c392806a812302448c685f51d3604940919105039601d48d587ef0ef73d348e78eea812346346198e9b0ef600c40928123220a002c2af8165039616e48478f91065e150c1fa83ef1c5e01e402792ed0e4a1c8c86e87310f2e20341a483471026031c1e58ebf041a17942c581b103ce05ec0bc8091005a395407a80fb10621c2a847d18d18663a6c95c877b824a048c8828e03211e1dec70b508f824a048c8828e030a86072c2b591cf25ba1fa4702913b211d1dee01b83ef0ef63812710c55d1c413a6e619918d039617d474d92eb26ae4b6475052eba4e23a8274dc1cb1bf6151496e8e050ade015474d52dd83960fbc70b925d8ad64b72619c5f51c1a463461992eb095612640928123186644141f1800b0abe05948c681cb067200b492e85b90bca05ec7c68a40a4bb12ac24c8125024630cc88283e3231a17d42ca925d1dd60ef41e98d50a4bb0494091910524ba3b9a619d18d186617d47505357839612ac2508499094e46f482592f180a239e2975c0310396048c092910525d64bbe9ad8ee2a5d700c49758f090ade4db2975c72b22f14b660e5904b25e2013c7a683ff1c6d49760e592db239e497479b52b980621dea948cdfb1c0a49c602a92eaa31b17d46ea511389561284200509f80f248b27c6c3ff01d51d1e0e392f88beb002c1658123057204942fa87471b6637242ae9105040237040e392f925e21d9c6f087eb0b723e343498de51bda1b0c2f14f8d824a048c8828dc1038e16823a3c1cb0e8e3e327c8c3ef1dc53e3697980749c430f640ff47478396002c1658123057204943498691222644141008e210e8e386c756904b25e2014c0278f891dae391413992709c43072c70f8eb120964bc402a804f1f1a3c841ff8e468e8f04940919105066e072c3a381b51c423ad482592f100a63e423a3c125024644140e5909f1c421d1c75a509f8d86157419b8123024a178c2f38535213d444e24c84a71df63c0c8898efe8beb002c19f918d0d261a4494881cb0be94a4624c84a71bca37b46f49113889206d27cdcf9b0b16161c76d4f9b9f1a163c76945f5801646348d986910d261c948d590dd0fde473c9b4856f0ae200dc2a183490866444c19c834707963e6c2fa91791c3548c602a836aa31b46340e592f3231a46ce0e58074a31b150c6d9918d036e07046e291b30f3236ea8d9c7c91bd215b492d518da31a15a42b685711bd2371413987c921e207341068dc103e2454a8c6ce9d1b753e6e01b91eb068e0d241e58433222617d47c483ef1e7517d62ad8f911f1a17d47cd4f918ab618240da8f911dbe46262dc915ca2273c8479281b51e39438619b8339077131462ae8c5098b315b4348859e98ab060c1004c538246049429b918c98a30f641ae4c31883216b25efc5290bd1234621d8c0c8e5723443d245f1871e45aa0b9c6350895002e00581731bb90d4e250840286970fc471e417380160ae416582070be205cc7798e13005e0d2c7b081cb07421cac5ef8f1507fe3dcc2b591b306a52f7e1d0877b83964d6a395c00b05720b2c10385f102e63bcc0178e1306963d841d081cb1cc638f402787691e910d2e779834b1d4e1dec3958b2b873e3d223bdc559036e06fc0c48ecf0b0a2da40d9472b9de60d2c75385591cc61dec392872321ba44ec7f38f770e563c5488a8ecf039e4d42395ce631de6047c24c84a71e921124929843b07a63ccc1d78c49011e2caa1a5c1c5200a1d948d580751fae0e241cd872a82e7384c017804926a63a9c6ee81c502e60d2c3bdc77b1e912bc6028806a8ef701d47eb8393074a1cae71e8f1506a70fc4799434b9c26071439287230ece1e5c89d913725f2142c2a78f611eee3d241a58f1525720744767805323e2474471e83ff1ee50d2e02a83930a262f741b58f7d050e114c91841739bba012475381c5005e0d4c1a881730e4a1c8c3b3913b226e05c497c854f04963d847bb83ad1e2a1aa47a485130c9618247be4173870201d209ac11f15e231445ef80fb052630c2005c5f10696)) (q (ReplayFast.packedGroup 6 0x309a7c4cdd11b6612ac24c83e31b920f4c6484e1b8fc237140ae8dd11b6605cc2c1800b067212ac1658123058212642538125036e23340b2910507c637246dd84491baa0f4c21d8e0d043e37841098c8c9c1b154c16384a70b72495c29d86a90d4618523f0c15d024604943f081bf119a37fc76191050062452475d8e4d1d8e0f4c92987a50e5a39cc028806c8fc305740b985830016154c19c84ab0596048c15c8499024a1f846ff80531f1246dc1f190fb1c0601bc392872321ba1e5c8e88e170b7217942f082011c1a05948e4802d0a76386c0bd862724ad46de7c487e11bfe014c0918125220a3f7c6188e1722b701bc8ad91d09f131f846ff815d1c12048c092839b1c0644147ef8c311f1a385a3f0c15d0fc23e2476183a51d8d3e260ae87e1067205cc2c18f891fbe46dc79b83a51e993f7e15c82cb024a048c882820102e6160c0ae82c107fe480c7ef80eb043a0a6c42751b780623e327c4c38100620574255849907c628cc7c48f8d22933b0c1cd8eba9f1b014c92191d09f133cdc1cd8ef69467002c2a982cb02460ae409285b90bca16b4100817b02ca00b23f0c15d02e6160c0058553067212ac16581230572126416384a7024a1f841f18a330b7217942f0820102ca00b429d817b24ae189c30a869f0d9928ce0188a3300a601bc392872321ba1e5c8e88f371dee399c1e992531e9928ce7618ebb07a64a1c03a48dba1aa46da3f0c15d02e6160c00582cb02460ae40929105075a080438987e100a6236a3f0c125024644142a987e111b73a3c0f88c4c8fc300c403787230f2e0494091910523a23aac83c854f0fc23e22389c3ad07fe03ac54f417382ba02441658123057204947078dd91e5e3b2c0df81731eca1c4c777910504023a8c0ea81f11f1a28ca389c1731eca014c0df803107a60e6c03787250e4643743cb83470a16202c389417380a606fc0188123024a084c8e8876d0ee21de48d5823100de07c41cd8ea3220a3bba0aec09102e6376446d82cb02ba0b041f882232292383c71c80791eca08540278031018e1ce43938fd6a29306dc0df92ad1d95236e04881731bb2383c018815d1eca048c0928f110aea236c7b28f110aea37640188eef0712015495448dba20a3a8c0e28f45072645aa0b9c8db02ba12ac25081730b06102a0b9c8db0596057415c81730402002c2a9914923f146366ff8ed31d7e427c713514982ca048c0928339075e00b40bd85aca1f700c401b8e0291b7049409182b9059605cc10091050016154c0ae82c10242039c070821f0b0a442c0e785ab051643ea0b9c15d001605cc20c855305960b0446d821f211f16140e885ac91b705740b9841911b6423c8c68669230e452414c8a348cd3161433451f989561284205518d883605ca8a4c1b7119a16c41488fa6a11f05cc614c41b109f298c548822b14a105ce005855302ba12ac16582b909420b0424c85e50bce14a40b986cd0d5616ac2d481d1075e087c614840a82e7002c2a985e50a52057416582c1109e05cc614821f0d5247e2614c1250242107c07041738016154c2f2852902e606dc35485aa82e70b2c0ae82c10446002c2a985e50a5205cc0d8918717dd05ce00581250246154c2f285330a6a00b40b981d30095213e00585530bca14a43f0c6a90b5105ce2a98499094e0f641d883590bca179c294817323291a96111866983a206c22e8c281036507fe3f0819883131aac35486cc82bb002c2dc86691c4217442a981ff0bc60f2c3528189185206dc4278db31b8237240f8900500760572427c00b07de38840bf884e986300d40188dfa909f002c2a981ff0832213a614c57f1861213e00585b90aa607fc2f186a502ce15fc15c8499058e129c2d48c290d9a1a7c30a853b0836213a614c5e30c4e263429d41898afe073c0c446a58afe0ae425082c1093230cc20c85a90dd61b3434d86e48beb071480245d1801619a471080911c1e376477780310d4a174475190050aa21d948d585f520f24bb402a8c288beb0e2484745d19bb217d42e88055009e30a6788871387fe38e22e8c55f03fe0f2c3528e211dde01bc39290dd068e142c1f7916b1e2106260b282b909320b1c25393630312007499e853b0d9a18542e886db18651a962dc81b7037e07147658ea302ce162c2af93630ba2007429d466981220b2c15c82010bea19a43528e0f00623d1438981b7037e30a47658f6d0b163e040d98e3904c23a0c027845900da1c8c3a1921b1cbd1c4e2fa812502464414777832f07de1c4c788508f87de3c4274dc0552292144a614c1b7037e1f247654713806201540378723101a44ec39283f51c7245ac8dd8079018a146438581091d051a9633482b9059608042fa86a518520fbc005855f0b72128416087130dca15fc7068f0d1eae00c42bc916b036e38de35585aa8e2715fc30283f5041a38347868f571c6e015491746a58afe002c2dc82b9059608042af85f502ca1284160849918523a6c35286e51866442c20c85e10d9a189c31b853b003a043a352c3ef094e1284235857f024a048c15c82cb04024414005855f02ca16e424c82c70d4a111c30a853b0e2630cc885841f083a218c42f847710b11c4e00e86a50afe002c15c82cb0402157c2dc86eb0bc21c4c8518c309d3715fc2af81d30b5530ce16582c10c0a0fd410e4c298afe002c15c82cb0402) (q (ReplayFast.packedGroup 6 0x2f4165821d1b660ae439782071bba07d4616472f835a373401d83730e661cbc2a981ad1b9a160c01d80671b8a08446df82c1017a0b2c10e82b90b52074c3518289040237a41328c228e671cbc6d981f103a63702397c1b7007606b46e680671b8a36cc03c804d1bb215c489e436d83ce1cca0d6cdd506c602f425584a1080646dc6e28dbf08ae1284253836308da36cc16582b9035a083410a8de115fe00ec6d9804d05960ae41b68a611bb2073c1008dc103e21cba530cdbf08ae01341c891bb0f521d9c3a381cd1b810db62c58dbf08ae0134980826106da46ec3d6919d243636ea1b6c3810722312a0d6c03b236e37146df84570942129c1b1846d1b6601e40268a61034206b461580c70e721eac1b691bb0ade0e04625d1b51bb130ae22b8db305960ae457fc2071bba07d4631473383e24c6c6e0472f9c4237241c28dbf08ae1284253836308da312c397923707711cbe1e583d91b9200f41c28a4d0e5e1ccc89d879f23b60daa530cdbf08ae1284253836308da298457f8dd90722107c6434aff823e1284253836308da36fc22b8aff14c236cc16582b9083e106c8858c8f0402023c61551b786c602f401d819100d13f7e336846a9f13115c8194df5806637d2738c6a32455386e02c913c9c070ce42014c499c1e07c4751454d8a9a380a613c4ab094212642538e0503e246f2475ce3904223b2a3f0ce8f042238923bbd237080d15360f88e9286a712ac1b1835282bb0a5c92b413585960b04092812101c20ffc10f409186c6444a01dc15d026a374401d8f0900aa23ac70480910fc212ac2508401080615348f18ec31f0231240db877700e515360ae803b026a4dec6e84135801602440ae803b0fc212ac1658123057212840928135079615344758401080648dc100910502fe312461383d31dc637ee8f18eba984f38148f18dfe91d7048c0928c31220a43ea2a6c135079602440ae803b0fc2002c25582cb02460ae425081251b660f4c6e491050402309a09ac00b0122057401d87e10aa612ac09184a10932049409a8db31b9a23ac6e0910507c6372401e8383222616e42f084031bda1b0c6f2854d068e1e6c89d91151b8a31260e78f809653035407548eb826a36ec01d815d0956128420082b9059605b41008db303e2002c048815d00761f842a984ab024604942dc857f246e178c89c833702e244bc1a78dd5005a23ac21e81899bda1b0c6f24171857212640c485a8826b057401d937b02ba024401d87e10246049409a8e0502e206fc0e28dff1fbe37ea0b8c055024604940b88dfb220a43ec70188e980de1c9486e920b068d05c602a803525a504d6048815d00761f8400584ab05960ae424c80311c3605b40e288db040204d41f18ee3246e4b0c77b41359652386c0e282b9059605b4100803b02e223a46238351026a39c472a4171866e0ae4165816d04020574005809100761f842a98123024a05c401681670a6a178c73881c500623afc79280530d8641e42a78f1c82e30ae4165816d04020714018803b023e0d3c1aa8aef189239c472a80fb00ea1d840b84e71838a00c402a87769c3700c40ae809100761f8425584a10932129c70d91bd00aa4a8c7384e1b82ba024401d87e10956048c24c8125220a0f8c7c481d3024a048c8828c17024a048c88281bf1c363afa7c4c15d0062024401d87e1001601547c487b10e5a01bc0db81bf09561284200840324ae3e048a4c6ab1dbd3e260ae809100761f8402a8125024644140188f89229244548b291db1d75452609281231fbf441470d4f8980aa47f270dc3b522152ca60ae800b012200ec3f081f116521c8c89d8e1b1ce312ac2508499094e46f402a8f8903a21f2473887dd1d613e2688a8e8e9c37079c255812309421264092910507c6309e91b8400982f0ed46014b2980762ca402a92f0965300c403647e18956048c08f8499024a383c6ec8f2f1e2200c41c7833100aa305c3f081f11d4644141f183b71dde2ca44be80871cbe481c86e870b01ea0d123f0ce0f1bb23cbc7888c1700aa0e3c01884ab0246047c24c81250fc23a8c0b2910507c60edc7778b29188e260401681831cbe32fc07d806d22aa0d123f0c055071e00c43f04c1780aa0e3c0188123024a0f4c77791051d461f860e28777a41641e201dc15d0122048c092803b0fc2383c6ec8f2f0eee44147518e5f038a07c46138f4500ea1c9c3bc8231041a438c13082731d063db422c8c16984f0e947a24777812205743f08f2f1bb2383c0928123067200ec0b3802d005e3bbc1cd83d30eee3a0a46dc39b11b617d2519c6270c2923460b381d11c191f860058553007616440e88451051616aa3bbc051082249a403647758eea3bac1cd8f2a8eeb0e7c1d28ee68e2708042f3420b89be4a0a0b9c4a1094e07448f6846e8077057409181250fc236cc6e28e1b0e2605cc6f082130aee23448828dc1007607c411887770eea1d9c3fd820b226d23466e88dc9072e37520b9c713070205740b98583067228cc7ef91388e27386c0ae87e11ba236cc0b9800b0aa60ce425581230932129c0928c270b721c4c0b29105005a0f8c6e485e507a636ec0bd8dd508922342389c00b02e6309c2dc815d0aa612ac16582b90932080438983e30bc9309e3f08dc502ba36cc0b982cb02460ae41608125043e37841098f89220a0eb41008dc103e2) (ReplayFast.packedGroup 6 0x4d4a46dc331009a236c385851922d5236e08491ba909b046420b80671e2a0cc474380631c7a37742d781ff1de601340858f3302420f6c709803125da01e4512884d147a1c940d2870b020e29f220bcddd03fe3bcc08c810b1e66236c71e80e700ca0f6c7098031082d236e74380bd1d9e37742d78119009a042c799806911b603a47098211159b00c4976807901861c8a46dcddd0b5e07fc7798119009a042c79983db1c264abc1f78f728b5f37740e58f6103fe3bcc08c801702163ccc1fc81b705960ae410381c525263a9a0ffc119009a005c0ff85af1bba236c0e581c51ec23a9c2ac8acd021d236e08c85af1bba00dc0338f1503fe013400b82cb0572047c092806f0e4a43743b388db0a1615bc1a38f610796442c7538203226e02e49a948db823216bc0338f1503fe4ad46ee45af9bba00dc2d784179d9e377478a84171e9116be7678ddd037e00dc0ff8119009a042c79982cb0582019471e821d1d0e08440378a5d0e4603a406180791c25105e0df8f891d0d07fe5958ddc8233002c0858f3301d204647b0810b1e660f6c7798543082e3c541f78f7303fe00bc0228ddd1d4e0e840e485af068e0f2c2bc45af82163ccc1ed8ef321ba1fac8e741ff82323d840858f33082e3c541f78f730ad60ce41ed8ef30a86048c08f812501623e0c01683f103ce3b3c0b28e3d1d4e016410b8043037a07fa1edc04707b645ca20bc1191ec2042c799857907b63bcc1c3810b1e6615e41ed8ef3079604647b08ddd0a8615bc01b8417068d15e616582b9023e04940598019008a080a20bc0550f3608ce89d92c4823337740858f3300160fe477980370466105c76781bf02323b3c0df810b1e660fe477982cb05820fc41f78e3d1ee6089c10b8b2b17cd105e119810b1e660b2c1608585036243d411985850366042c799800b07f23bcc78a8389180e071475380450ab2063414085ae846708cc0e88ece8467002c73182331d4e06dc0858f3300a6105c3cd879723a24d747b9441782163ccc1fc8ef30aa247f2119c1b702163ccc1fc8ef3006e048c0928165008a073c0168ecf067204660298f150712483a085cddd240e04940858e1323ca011c08f82cb11b60ae410180b907963a9c0e28b5f1c7a013c01a83371b620464160806f0e4a1c8c39387670f2e1de43dc85791e2a105c7c18ecf043a468c8f882111ec2142c0ca823304620eb40ba823705aa0bec0f48afd0e5212d43a5812a9f07048c092816700ce00b22bcc8db1d4e00d40e28b5f1c7a013c0378723227645c48b5836723763b3c2bc8f7308a63df47c182732011479646d8ea71de615440218b5f1c7a37741cd804f23ca01bc39290dd1cc647f61278f48a3cb236c0e28ea6a2af15440219019a2ae44da0ffc1ff226d2d7e46d810b1c26103416582b90406038c255811f0932049400c80b1008e0f8246dc10b1c26048c0928165008a236c7678b5f203244140168ef306723c546ee803723c540666ee88db1d9e406478a8b5f037e479280cce8700ca38f46ee804d16be236c76782cb058204848fe821d042206fc5ae8be706ee2fac0869018a3fb38f45af88db1d9e06dc0e98f6110261dc48d5806f0066398a5afd2071bb9236e20684ab0942236c0319258959b00dc12e8e631eee47f47f348db8216384c0228165081a12ac09184a1024a00b419c84030216384c0928045081a12642558123220a0f841b5c0e322e5042e042922f1c7a494c9218ddd037e236c6ee922f1c7a103404292691ec2002c018805300de1c8c89d87970e4a057c2558499010a0f9c08f812100ca3c5474383310afa45441b581d3021a042c5af8acd01121c2a934cddd0062014c037872521ba236c9178e3d081a12ac24c808507ce048c092859522f23bcc88290db00ca0eea46dcddd1d4e236c7b083a7039249a47678053209549a69178e3d010a018c00548dba45e38f404288db24873b3c031803a91b73a9c46d8ef324a637740dd9242a4a737740429252a48737740298557006210342558499010a0f9c0378723227649a4921835ca4d30eb488a8f1491b7377401888daa45f377405e840d09560214250922f007649660338402a45f3b3c0df8085245e494e20684ab09320f9c1c783a707363c547b08ef30aae4acc921c017001548be03c804f1d9e3a1c01892ed24171c8c10880c2a40f0e947a440c382be20343cb8199032a030c28b81070e0d47e626f813aa36f3b3c0e18f60a27b0e3c94d50898a7e070c2ce483190624dac7734edf9e6e47447614e219e323a247698f891e9936ce25f82e50d7d323e0df8ede990f4224192490587422412625c067255930ae08f812102b5308e0df81cb1d952bfe25584a1080d29869488e0e90fb21f43a34909871e4b0a3cec6a30b551cce01180250afe38320d6c03b035a36dc6df80651b9a12842538dd508da115c0688ab88e5f084c3ce91d086db079c149818e835b36cc01d804d00f206b46e680671b8a0db492c8dd886db00ec0d68dcd00ce0b0405e82cb043a3714108872f02be36fc6d98079009a005c15c8a6106da154c3998201031a092c24c84a704ba37546dd844b1bca10f4076803912121d063a081028e674a4c3994a618e5e00ec0d68dcd00ce371410882c1017a0b2c10e8db3002e0ae41038ddd252607d4399c8cd17b11cbe01d81ad1b9a019c6e282110582))))) (q (q (q (ReplayFast.packedGroup 6 0x236c42685e108ea106c20c8a9c91b716e4011802505721264466c1af102e1c320d7c4a105820b1c25386150d861b92049c00b0abe00ec01285b922ba162c0118017058e129c0c6818b035e079c04991d9079619dc2f0933d0c291c9e1d38f0907020e842108ee2834f00ec0268233034e0e542b792c10ade0e541198df3237e1c9a2a6c543068d069e741800b1c72383c01d854d213e3d942dc804d046600c40378723101a44ec03c80c30abe01ac0118025057212643ee80691eda162c8ae81a7041a205c386884d8b7212ac25086050bc2100c20c86770cea106c54e80c4902f16e48b641a78a9a0134119803100de1c8c406901a818701ac01d804d046630c43b4806f0e4a1d9c0618f11184e1f6c74b40c3818608cc618806b0ed24d6c01d81d5034e01341198c31001601ac3b4806f0e4644ec392876700463a8c7078e391d06401483c909f0fba3bbc2a78f651eda1e7690a8f688ed3153478883a91e1915361ca83931e89085e71283671d55030e03592650466457c08f8a4114c22f84573808f0836303a035c03b0466019c032806b03aa030c0758a40818700ec033806b03aa0b0403282cb043a013400b823300160fbc1b680c31d963a3c6ff82171d750db61d58c50818700ec02680c31eca3aac70b8ef7042f0e8482540c39862457c01d804d23a21dc48d5806f06da085c5ec854d07423122035c03b00ca019c026800b00d60fbc39b823301861da47208e391c4e47d471547698e4e1c8c8d587970fde1ce440992cd1ec91ce67658ed3239e3aea39bc3ab0841030e119800b0702108487d836d01860e8475d8e7510261dc48d58af081870db487d8e0f1d063b2c47580c286db38e41d08e2a80d700ec033806b00ca01341b687371c720e9c719473784661cdc1d38e7d1c123b0c0188afc8e6f383c7418ecb11d600c4061c07901850db60328067009a08cc1b68e0f1d0638e476588eb15990db6119804d00ce019439984ab09420db420347339c6639f47048ec30e4e00c403c920a86db008c00585b90abe00942c4853b00ca019c026823306da389c7118df30ae200c4037872323561e5c3f791a50b3a391c2a086091c890db6033804d04661c9c392872321ba1cc43cb91a31bfe00c403c91791d76002c2af801706da024c1e5837321b51c9e03792ed1be916be87386be88430f6486d406b80760194033823300d623ac8c3842100ca0dcc1f780eb147910868c383a707de3b0c1088e3280d70b0401d80650596019c10e804d023e048451a8b5d15c203ac20f841b08420dec20690db17ce2fa45f68beb21f612f426c847b09ee1f5c3a684d9097a28d4035872302aa20345f282d705fe04ac99a8089018d08ce00581b704661c9c611873303fe00ec03381b704661c9c39981ff0076308c03185ae8e67072c0e28ea28b5f1c9c25584a10b5e102a393c233036e06b46ec81ff038e37022d7c5b9046606dc16384a71846072c0e28f111c723a0c751833100aa157c0ff803b1c1e009400b803100f245740c6818b04ba079c72f861501da1fc410680c70e6e1ce4398870b0f561c9c5268519258a01b41e58eef0702436a1a5c419080508ce11981b70aa639c2119c233058212842bf86e90b5e0d2c0db855303fe00ec00b818d04ba129c2c192930932112c39985b1065a1c0c37e90ab25ee14241da4733869606dc0ff81ad0466161464745af869606dc0ff81ad0b0a1aac6474233869606dc0ff803b002e154c0c681ad04661ccc2d58281191e105e16582c100c6088c0d741ff808a07fa1a5c1b7119a16141a582331bd90d2e46681b7038a161475a82338aa638da008c011022907fe2af81fd031504661ee91728217048c09285330a6a00b2005cddd1e92042c78a805503fe3bcc0058ea7008604641c084a1094e3a1c2368233038a01c2119c119021607fc1dc8f151de6002c753855100860e0415c84990e4a1c8c86e913b23d60d2428987351eee10cc7be85750aaa182434d91e71ee6191436d90de8217398c0058ea702163ccc08c83af1ec207247a481ff1de60e043b4804f0695002e1198017008a002a119c10b1e6604641198f611bba0ebc78a80550702398c20b81b7039e143c95e8ece882f08cc7b084170ab209740c6441782163ccc08c82331ec237741d78f1500aa07fc7798f490ab20e047bb91eb0f361e9489d872d0a263df42c08e630a1e06dc3ce42339bba07fc779859502ca04641c08123024a08cc78a83391f0600b47a491b7009a1da47314233839615bc02a81ff1de600dc08c838123be01540ff82331de507fe0858f3303fe384c07483da83ff042c79981191bba0ec47b081cb02163ccc08c8ddd00620eac78a805507623d842b783812295046608c841703fe38f403285ae83ff3a1c0ff8ef30232005c0858f33109a377401a80311d4e384c2b28816909b236c0db884d1d9e07fc7798119009a005c0858f331bba29f47098afd80f20844061c0c3248129f61fc88170aca075246dcddd017a213476781ff1de6046400b810b1e660b2c15c82c1043a06fc1088a3501d2081c93c935317b1213620b811900ce16be78a8ddd07263d2220bc1ff1de6046400b810b1e660b2c15c81210b5e377420b806300ce38f478a8e87109a03a41038e1300624bb403c87250e4644ec53e81a111b62ddc5b3822b02aa2e6253ecbdd24f2) (ReplayFast.packedGroup 6 0x44dc1b387dd0a9e3d947b68f9b0f39024e01a805300de1c9439187670f2e44dc8e8850b1eca202c71c80e507fe0eea001c06b0016047c0928003012603140178037006a00cc3d58e5101721a243fe40c58126000c03581a5018a1da419c83631f06011c7c88ee6818b01ac00181a5067208cc0628f83008e01140da40c580d6000c04981a5018a08cc0058123024a0db4882868900e63cdc76185450ec10db675d872b00a60db403746898aba4b7a1b6d1870e7103160058233002e01340338065018a0db40378ebb1ef638aa0d2c093000601ac119800b023e049419f8689034a005c0268065018a0f741f780b903ce07f403791570fc21ce2062c0c51d8506963448093000606943b4c3ef1d86014c11983ef07fe03160628e32834b1a242a1833f0126000c03582330e56461c0d2804f00de1ce639191ab0f2e1fbc93a8738834b389c0d2876180a63f8a395c0bd026a0694072856b1d86014c41846898006024c11992db0d1239648e783ef1ccd1a26119800306723e0c035804525b6024c00580750e4a43743b38a611fce1a242dc83ef00e63cec3ed855b23f51a2616582c10d12088c97a8c4a8d1302f48e781a58956128424c84a7228a390a049c00300d608cc3b08093008e01143b481a507fe06d496d91cf1cce1cac3cc877a836b3a4c2a2925d1ded06960238045067208cc00581a51d2639447158545009e01bc39291ab0ece1fbc0ba859d04a215b42b58efb1dfe204c77b41a5808e011400d82330e5608cc0d2823325b61d9c2a18349086608cc00591a10b4215b434581b51c9239b40ba824b0c3e39a42ad8688836b08cc2d0868b234215b48e787670a860d2421985910672002c7f38799107605d4125823300160ae424c8f510ef606d47ab483b9d563ac475688138b7218242ad915c836b16e42f581b50e191da6119807500d6024c022804700361d84001823323561fbc3b4881323561fbc39290dd067208cc0058ebb0e7239342dc85891fce468476b856d0ab63b6c304853a902708cc8d587ef20491da67498e8f0a8605b62b8859c81271d84001833900d608cc0058123024a3e0c04983cb07be05b441d806f0e4a1c8c86e8797226a3a4c75d8165102600b403287689077048c092804d00a600b40b28e8e82db01ac3b0809300060ce47c1823302da0754475806f009e20ec03748eb80160f7c1e582330e4a46ac86e87ef226a409475d483b824604940268053005a389c071883a8127000c19c8f830ec201ac119811f024a02e48b981e701261f6c3b291ab00de014c02780e31c4d024e0058125023e02e40fe81e706723e0c1198e8f00a615c4397806f1d561c8c8d587970fde204c8d080928ec301ac005811f024a00bc01b8035006639441ef876081270ffc3b4400380d6002c0018093005e00dc01a803311d6103451e83df1ca128f608f8125017207f453e8e9291d7002c08f81250f561d8605c81fd1c91024e51e809311d61d82530c3cb0a9a1eaa3b0c2330016047c0928f0907ba046407280b91c5e079c0fe804f1d2e01bc3b087da947b024c1198a3d0e4a01bc0268055146b013c51a80e31c5d28f6119800b0956047c2508499094e049486e8767153a28f489a83cb0172079c0fe8a60953b10340058a7d8776404a51ec23325dd024e00585b90466005c023804514fa024c1e580a1147a43742a68ee324e23a4a53ec045002e08cc25584a10932129c0f3809f147a1d9c530c7db11d646f251eca350e4a01ba51ac12502420154029804f1d7e38bc10d80e0812701140238233012606963928074812708cc005876701263944749854502ea1794128855b1df5024e86e800b11d639547f38f1d0ab61792001c06b0466024c0b3800311d63c642b581a525b6473a0d2c2330016048c0928ee3066e011c01681a5009a4b8a475c23326b521360f380b88ffb07f403947ab87ba0f7c773400382ce002c0918125005e000c01b803500661eac0d2922d0ed2018c01683371ca10696255811f094212642538125237a069477147ab823e049477b81a51d551da608f81251c5638940d2c3df018707f405c4093812615c4035823301863c640d28727805e45aa0d2c0c300a608cc005811f024a444c1ee8119017203940fe8e411d5600d4062cf7b00dd030e2b880530466084c3fe91d0812701ac119800b1d7e3b4c02a92711d1e157c0fe8045031e097476b8541257501ae119803b009a01ac049806301861da406281a51bfe3afc73980310ade01bc391913b0e6a3b1a0d2c2330076024c03180c300d61da406281a5034f00c46fa41a580760134119806f0e461e5c93a8213007608cc0318e20818b00ec0268e0f1d963d94018915a8187024c1fa803b0126018c03580c501863c447078ecb0062478a061c06b0126031411991c1046601ac04980c5034a002c2dc803b00c601340118025057212640d3856f22d6459487d80310f56157470480c30f72161c40b870d24d610420d3c23300d6024c06281a5001600ec0318ebf1cf246947908587102e3c920d2c03b019e0eec54f40c5a27a3cbc1ca8f088187383c6fc8dff1c3e0e543f2409380d600ec02680250466002c061855f034e3c447178e0500f200c439392ed0e4a1c8c3988797101a468c75f8e79018a031c10682151e3216e42c5915d012606942dc804d0956128425391d90806)) (q (ReplayFast.packedGroup 6 0x2c00185531c0a00c403787230f2e49940318ebf23a23c642dc857f0bc214ec28c850a834300ec1a581a0836b00ec001858300ca00ec01180250016074c7068afe834f01340128f091f06019439940c3a2720f2c01d8023004a01ac00580030aa60b2c16081a70186160c7c18065043a03ac52e91870b72181429d872b2405030e01d804d012208cc06141a7a2720f2c01d804d0122000c11983ad0187381401892d28123030c0d380908187002c001806b012202cc01a803706c612ac25080c31d260f7c35291728187002c001806b012200dc119811f024a07f439c80b901620f7c75d917701c638aa059c035006e047c09283b121f63a4c1ee80c28123015403580030466002c08f8125036a02cc04883b107ba046407280b903ce07f403787232276085c8ab8e2b06ce3bda048c0b301211ce60e781fe816706d41b1800b0006154c11984a10b7202cc2f085e307960f741ef81e703fa029c39c8649043601548ab8dfa84370494090821b00c6038239cc05511d23a4a059c06b036a002c05983630956128407486a48167047c09280b30bbe02c2385c02522d115d62bf85b90a6e14e462985190342142c20f81188a3316e415c8499035e1b6c38641b58076002c001806b06c61ce40da834b00c60154119806f0e4644ec02a91e3237639cc22b8ec6869700ec01185530afe00942dc853b09560b2c25082c10696087430284030832236c2f0434b8076008c2a9857f004a16e429d82c7094e0d2c92b85190c2a18ac313810f22be178a28cc0230aa615fc01285b90a760ae424c86650d3e142c38684190bc10d2e25584a1039e457c1a59236836b0154119806f0e4a0cc425584a10932129c0da916b0a3215d470b8e431d1201e438580ed1ccd1ce6005800306c600ec0d08055046601bc39187970aa606d48478363231a461c83d41b58076018c8f181b48343008c012855305960b042dc857f0a7616b42d4872b0c0a142c1fa81a104391cae25082c1058e129c33286e525961852285c4ab0942142c30246a581c6100a287c34721aa44da285c0dd08050ec61d88c50849b0f2c426418f8b06005c01d82cb058209341ff821c80d7005c00182cb0582063c2c2850f0d4a002c035850f0e56005c01d8045008e00bc11984ab023e1284071840107ba00640f3873900aa01c439287230ece44ec8b2850b0aea44dc75547399dc6395474b92bf1e191cae00b803b008e05fa287c00b0006063c2c2801d11a1063e0c7806b002e00ec0228047005e002c00182330596047c1608ebb1d1e3afc02a83890a1e15fc126821d01aa01bc8ab872503ce437496480188a1f005c01d80471d763afc1c4802f036b3b4c2ba916a831f01ac00b803b008e000c119800b0322014c0bf81b50a1e063c8c3872b0e461e5c8e881990afa3c62395c02f00e1143e00b803b0b7215fc6198603049906d600b803b008e01ac0bf800b0006154c119850f076a16e42bf817103691c9e2be91308a1f00bc029806f0e461e5c89d91d1222a3c620c7c2cb0582087c01d81250242444c07280e080d7005c01d8003001601ac049818e849f038c09a418f80a6160c0228047005e006c00e800b0aa608cc3ba818f049e392403791570e4a1c8c0f390dd0f2e4b1c8e883cb246e399a127c0470eea014c022802f0466002c28787250e4643743cb91d10e4e093c1a38ea11e9a0f2c8ab81e7246d1c9e02282330016142c2a881991d560834126c01b003a154c15c84990b7214ec30288cd036b178405685e2831f1dd4029823300163944749850f1f1a09343918ef71df61e5c2dc853b0c123bfc2bd880b07fe38aa035c0030b06005c00585530596128416084a7031e01ac1d787c721ea16a49a290e280d7000c0c7806b034b129c24c80170076011c2248583003a08cc00582cb023e0b040e888d108a2312c1118abf147e280c07d827f146d01ae03580170076011472480471ca2154401780030466002c255811f094201d439290dd0ece4b1c89b83cb03ce48dc0b98018831f01ac00b803b008a011c01782331d763934747855100ea1c9486e928b1d8d05ce07184068127160c2a983af04e246d2035c06b073e3b1c00183810b06002c0e891b480d7005c01d80471d76005c001838121e6002c2a981728007002c03580030702404c482800300d6002c1c0901301263bba062c0e90231024e1cf8f44800708cc00181b51d96069478880930afa1c9a049c003036a3b2c029806b01263bbc01b8233001603140378ea30e4a157c0fe818f21ba097472f8fe71ed1069600181b51d96014c03580931dde00dc119800b023e04940d2801700ca031471c806f1d461c9439181fd21ba1e5c05c91f10796476a0d2c339000601ac0918125034a3a8c1b6c165008a00b20d2c06b036a000c765823300a6024c777803700de1c9486e8551034a397a0dac00300d6024c7778233036a0ce47c180451cbe3a8c2a880751e8a1c9486e824e836b024c77780370466002c08f81251e2201540da8ea303fa011405c83cb11d106d60498eef1cbe154402a8037046601bc39290dd034b4a2c7a240c581263bbc2a880370466047c092806f22ae1c940f390dd24fe02e2049c2330016048c08f8125066e011c1ef9013017245cc0f381fd1d4600d40498ecb02ce3e0c0168f11009a018c0378e391d061c9439187672276) (q (ReplayFast.packedGroup 6 0xd2423c9230818b09bc154826c8187014c93a40b9898a0f0494640b3824604941b640938ada1a342cf409184a205d202dcfab0331013620c864880331a4c2cf400b8c6a1b32001c00b09560b2c09184a10582049400181ad1baa01346db80191ba2016c0488dcd0672485c6e483970126371410e8211016602e4480802d042e101a05cc0030122373402d81ad0016485c160804d0596024c10e8db71b8a084400c80b31b920ce46ea81230932129c0928dbb089210ec4838373005902ce25584a1031e101a049c00300b602446e683391f0606946dd4091803201341a9405b800600646e8804d1b6e37540d68233001637641d180911b9a0eec02d856f2026459490c8dc88123000c6ea80191ba237641d1804d1b6e06b4119800b023e049419c80911f063714108914d234637243b683df0ef202e40f38230812337546e88dd9074606b424c84a7008e37241de8dbb089210ec6ac4019809a000c6ea81ad0466002c165811f05820f74049821d044602cc6ec80911b9a0ce47c18689005e01146e48911018636ec6e080190876079c9404091800602cc6ec800b1baa06b41c8856f018a011c04840b38016013416582c10126088c2dc821d000606b41ee8dd50466154c39c83f907de48dc2f08dc11b9237340f38043070a4a0421c8188812702cc0498669000601346ea81ad0466002c6ec81191bc215ac09a8dcd0d1237246dd839d235904d625584a1262904660018dd9012602cc0d6800b07ba01346db8dd50466128416085b907de162c3028dcd21e2016c1c8856f22ca1ebc3f783691bca156c2f086c304e61b92049c003009a36dc6ea82330016371402c80931b9a04646ec839122e10466001800b1baa01346db8dc500b2024c6e681ad04660fe46e4838522e1024e6e281ad0d120fbc6e48de10232024c6ec41198a860e747f140b3800606b400580170189013600181ad001602cc00b804d01ca0462026c003016601946e68dd51b7e018c6e2857d009a08cc0058dd1071649cc94287e51bc21ec46f487730b0e41ec10688171bd902ce0018dd5035a08cc0908195230a08340d08dd10166371409a8dcd0716043a059c1a1032a086c05941a1832a000c6ea81ad0466002c08f83dd02320fc41ed8019005e01146e68dc903ce36ec6e08385257d02ce0018de11baa06b4119800b0956128424c84a71ba2100419c8f83005e011c0228dc91b7611246e083970876154494083490166079c86e8de50fd6473c6ec91671bd9065600180e3035905fe0bf8f0d1e120e5c771417f82fe3bac1c58ee682ff0e141c18f2a82171544085417183aa301a087c0610e4d042e021850e8123372404880c3800603a40d640b39fce094438b40918a86002c1ee8233023e046400c802f008a079c6dd8dc100d64a043b28767087e1e8c3f58de50b3e156c3458ded0d86010c2a892c706920f2c21991ca80d7010c2a891368007002c03580910166000c0bf83b126f502ce0358003001612ac16584a105820ce47c180b30076019410e8217080e000c048833900d63e0c059803b00ca002c16082cb043a154c2c183810b5216b40e9829b22be05c461485e681670ce40358f830166019412740b381220e04005901301660fbc3ba40b389561284203800b00d60312048c06b0016000c2a982330596048c1608125018602cc04883390b063e0c1d783f1043a16a41f79187120200b402680c505820b2c10e918711fe240c03787250e461e5c406810b23a24522085c4ab094212642538e171da6390c7bf8e888123002c001806b018602cc1d8809104663b8c085803b009a01bc3918797021e018c75f91d107ea3c62087c4a10122126425584a70016000c03580c307623b8c0858e05016608cc01d804d00de1c943b385f5237a1c8c3cb855303423c648e88ebf0b0a073c0878b69082d042e119800b023e04941ee811901ca02e471781fd009e065474b40c38956128408584010216024400580030186069c39c8e970b0a059c0358553046616e40da8ee3066e0f7c29d85750bc106d60ca804d1469069e061800b00060d2c08580911d7e014c061806b001608cc74b81951dc60f7c1b59264832b00d4037872521ba047c0929157049a4b1a085c0c300d60ce47c183ad049e0ce40358f830216014c0278e2682170b0419c806b1f060b2c10e812502460eb401681650216314c06180030016485c11981a7032a38ac75d8e93042200d448088cf00de0dbc2d387231e061e5c23491f10af63bfa0cac1650006002c90b833900d63e0c119803700de1c9439190dd0f2e06d40ca83cb258e0d1c3f09076832b08cc03583391f06000c005921702ca06d401b806f0e461e5c16082cb043a160c2a9811f024a02e42f081e702e2455c1b787e1119e06640ca85a70af609843438eb0836b047c0928e8f036a09348ab43ad8186000c0059217067201ac7c1823305960b040268065043a085c0d3834b83a607fa10bc0230b060ce42a985b90c0a14ec1b9872b0b51069e10b81a71dce3b7c01b9364842f047c0928eab1dee00d48ab806f03ce1c9405c90dd2591069e08f8125034e079c05c83cb036a47448ea876c836b3a3c75d803526e64b1a0d3c72f1d1e455c75d40c3812201ac0058003046612ac250803b034e030c10b8065036a457c3bb4217846601ac048803b034e030c0268023004a) (ReplayFast.packedGroup 6 0x20a43ab8bd89d5715641024ea79cbe128c8974ea389ce46e2750c2dd097203ec0944e9b8f223a5e17d83249d1f0b9425f874d21163a3a5ecc30d17b11f8618287e09d27206c3e64e8f836a42f435f4e89897e48249844e878e9a04a26d4c04924f909ae08684dd04d64c1409c4257a19e095a6ccc6390a751b0625f82e50d8206d26cac20704063426022929899ff365467f8d089b2b36546d486591b31365632b865d1b2938ce719878e91d717e447540b588160dbc212401f803e005c05a4e8389be0c3409c4e7d85e2190426386d09cf30c348fc43e9898a0fa4251844e9ceb172c6b84e7383c6026c8e14e7186de33de2738cf69cdb17b405e82209cd34c7c1104e678a6214a43434e638852397e1a690e89cb3156c2f14e558b1e1a1a5f5cbeb0dad39460b48167043d39362af85e28bf717ec300853a9c9310a4262834d088d098e18384df075e098c09c4e47844608742c581b28c3318643844e45899a0bbc99b45b38c1216cc3224e43886212b24d2c407080a0f1c96749a3934626940164e4186364c6271ec65108e938e63f5859a85631d6c1584e33904a0eba717d095212138ae26283e09c4f16343414e258b1e1a0a360c7530d81388e24884489c43129424b84489c3f13c48504dd58afe375270bd0a50649384e32c8427055313741544dff8bee37fa707c7f70fd938361b092f7008e0802704c58b0c09381627686e70dca17dc33b4dff8bfa4cf26fdc2ed0c7e176c3654b6996d218126fcc2e5212d34161b884048c5710bc333862b15c129861768a6097d30c3426f8be9263933fe682865519fd37d6301900d0b1e24426f9c4a7094211b26f6c3871f7d37a61ff84709bcb3ec40e08fd496ef0b945bb4db7810a36da0d3c2e5097e069a360c8230d81378606b925e8dbb1a1c36e92e69bbb0f042054dd98952102a6eac5810dd137461b78dcd89ce10026e4c2c5040106f60de8fb0947b139c51e47c789921f1a0d8c58f00c606c26e2c5ab103a16043714dc18b021a0a0ccc4ed035a06643734dbf89ba0c341d6810d17d136ee18592e8957f078455f4db78e3a06d253ec58723b21a0a36cc6510db117be18f8a7c8b9b17bc2e64db1899204c225dc4bb07aa1afa67bd17508d9323e99290e308e106f67d681bd1fa9314e262908c903f13c4190881e98a30b6435e4c4986020c92619c4e7095530c60bc820498531bac8724a7d8bfe17e453e4c2786e20ed2611c601005a03649894a3d947a11b22e0c3c70bee17025f6c36f07691fee850870c8fe719043d345ef8fe61fec2f74beb909a20ba082c36f080904061bb8470800b0414002810097d3421409c4be78926128c1f44a9d82d62a725f2c301214d2f6698e90f923f12e4606f815a96ef422c3a684bf036a1afc04285c325292b363018acc96d31ae40f082d095e319bc5784a61815e29825b3c4ed0dcd035e06d80d696bf10a48cb4b5d897e1afa467c8cf06a5036606e80d89657048c11f909895ff12fc1728129217e4242481c4c512052bf617e82ff16f5035e06b802c903f207c031818895e313b43724ae1848218524efc9df13c614ea566c31f21d92afe1e385c0953b08fc0164a7d85da426485782410a751f76262834d0fba111a530c4cd026129760ff825e8cf7185c12f46778cf619da51ec4a30801244610f8911044528d617f82fb17211f2603187c89223018c0d9490782f2075209bc10d026d1e763ce825e920b011c1b04903869a0f8212cc25905a1240627883210dd123ae2ff853a8cef19dc29d48e98856111a46dc1e10785234620c83e4919f19bc80648cd85f6429a426c71f064920ee84888318c2e113240bc4dd0275204e20c912e901710647f547ab899a1eaa3fec5f907851eae17987aa8fcb0bcc05790ac8fc3043426e81388fbb128c1f047c785da1eae05781308f4f0d34226479d858a08223c3c4e7080d1dee1b784708eef1ac488d4119870e04623bac57121111dce16c93468ed30e4c74d425585b609521c6c56f071904fe2b0813e86db0f041b6454f8ad6492a049c541012502462a780908e8310c467b473980662bc21f5c3a907d51cce1c792aa8e570724938472780a64b82390c04125151c5e02c91f0877f0ccc1df46a586661e1a1fcc2e107f10ebe26f83ae875b0c1c1d641b585ca06d20d6c4ed03591a2602192c68cd3158c9a844b7896e4c3a2fac39f23d5169e0208fe68aeb07048d1451980be1f7206fc4ef01bd143e02492788a17133c99544ab80ce443a234c049229d1196359811f05ee1b442ec85d3095a10bc29d4417904a137c1d7865108dd0fe625e934e87bb12f419290a5269d0f6e86d901304010ec610a931c875f0c3436a43ad89b641c21afc4e506361b9209fc359099a0d7a06fc31d01be04fa1b9c4d709f10db68e683e286d74c9c1a9c70521c90d2e26a84b509f10aa62328138853701e401c874084df0f0426590ab0bbe434c1f382050ac201248818641031909b627c824fa2321b52126c3171f5d08ce27883210dc9086e31d844a842f449c27d407f843e088c03f92b6839f0b648fb41b5897e04aa0d6c5fd0cd61b820d3c12b0ea6208c35f41a580c645fa032c065080d06862ef86ce833317dc29d41958e4204ea032d18500ca10020c7c66b0f4d062619091c4826b156c8c44119806e150c2b780711fee1c9439190dd2276)))) (q (q (ReplayFast.packedGroup 6 0x1ad42f7425b862e096a90cc6a30b611bde17884c30ded485e3c887950e9a422c3c6909b212144061e09100a42b00dc2a48348a41f07cc0e290189a130974684520b89224b9a7decfbd241e3f1a828d20b20a240f41cb9054a41f40f41cf90549f7b3ef47e9838920913ef61c283931f79482e905904907064182905c3630716482a8b1c2610f2e4542242c45709091ffe02992388afb15f48b147f987ae00f43fc87fea41741141c29050a41307cc0355207a0da10fc7f751fd88fe41828fdc477069512562518495088d47e654f840f1551093e26b824ea3eb029c10251f1868211fc82451eba1b213da260c4c12119479e17681790f39479616c91df86e6213642687de8c6f18dc8a54ecf8dd63b3a7a8c6f91ea1476e18f86e2a39b449c62451cb8bfa13b420051c58b4a0eca8e0c4b514210f0e2e983c2a37f176431e86d0a37b0c3497451b785a60c9289ec4d508fa13e27bec2dd025139460d8913c8233015408c47fd85ea3df209bc305026d02460f287fc807f00fc04842cb8596000c2e182b9040d1196267846480ff394403f51b589be4cca3c5c3070f1546b61979224a173018485c45af896616ba70bc2d71c2d3bbe0918eeea293135c8a484f8a3473edc1cc8fcea31b0b8c35e518785c204aa5b2c4d709b22d92701c33b1c0546165f282aea2ff45fc4c48477130945fe23d847f1369385e70b812aa2f7135c26c84d5178d45e624f8402a2e7135c26c8a30a2e342fc157516985fe2042136c4d9061a09b28b3c49f0952101a8b2c4e708d93f5624d8fd4a2bf164429d515b9a6211dc69d464388961124321804706b924161ef890486b72ee41ad4387a0a63edc1c38fcea29f128c24a844aa29b0b84094514b85e21b42127c24f09f5452697e87d4a28b135c9884a57845e295a89ed1f32649444e0b29112a26b133c368513186021dda88dc49f095210026d8c2ef1b6144661d0903e87bb0b841ee510585ae04aa829d105208e0e24829511382d2080a887d1051f6e0e1e1c38fc0a20b0e541d09038a1f712c42578d1e991b12c42578c8c9437286c50c50f9944a3f9c54550f38b86000a11fc431047d193e3278110a1df12c42578aa6a1db07cc0395071895e4cea6cfc6570cba34e25e1c6592001299e52b8a6704562a5a59ac4b5096212bc59a4bb9809241c25dacbb908fa12045da4bb9977211dc5e14d8f896212bc4ce4d7f9b1e11f42408d7e9b1f367c23b8d8ea1cf0bc499e86d0a1ab135c13650cfa0f24d7a85ec2bd04bd42be68a84831a710286050802c847f08fc0784bdf8a3e2f7a59cc4b3096a12c459c4a1b943608bc511509f896612c45565097896612d42578b40a11f349462283f91645422667787e11a7542163a683f8959f08ac567507b8aba0d62482c55d120941e616b82d505b22bea83bc4d921de04e212dc6770dd1096612d8258847b1ad411e924ca0e30bb4023879c943b287451142b7858a0adc12f4d2b85da06142aa8203058a097a5d9cbb31a721204695504b89663142812c7e114f540763c684fa95432a8455984831535406e15e86e8a013073c16c90a6943b286c1158a1ca00b136417f81949fef3fdc697847f1a312326643813a914f22cc45382af11913fde24184811a252ece23e84771a5d2eb65d6848117653f9e26c82ff26693f56251840a9f630b5416c8a549f5f13542304fad8a6e14b43434bd9904a421c0ee831717b13eae24986149f373a847c8d1ef0fc136663148d989f1b0f04053841b220d1dfe263877e9d9f06b42768ecf0ba6447a767c6cf1d9e0acc3724253823603ec1298ea09e2b131c89586cc96bb0b943a6908b036a2d740428f1484af187c12b419f833e035410e47f18fe24c043704f898aa643126c2c5630c8d332e6658d8519b1332e30e8cca9eff132499f4081810209da790cf211efe14ea7c1c4c9089137162ac8dc49eff1c2c01480e09efb176c31986ca9ef718441244f77846e09ae182826a9ee7046c08e8ad89edb131c2234ebf821a3afa7b4c4c905e602a40984f6586f211c27b0c4eb2371332e30d8cca9eaf08dc12b4f5185d6002a7a6c4e7082d1df616c86be84ab1df412a871084cf199c217846a841f083c1334f49886203c416484ac8c1f163430746958ca21a5205ac4e7016a1e1a76dd0c50b723b6a305c60b0c9939d66d18e7518cd068617a81a08f2708dc17d8e970f2609a2784c17b1e113d1617a86270d993cee17a82d09e6f0fd47f54f3386ae0f92797c55f0bc1095e16e82571d413c86013802301c13c762ea85db0ced3c6633691b89b0b187c6c24f158b860812306c60d0c8d3c46276853b0cee17f43744f0d8cfa46e2784c0ad04013bfe74787909df7184c21882489d5b0c441748eac9def195c7194ef3892240725f5c30117d53bbe35b824705a1045e843882517b1044e1698c48801b045c00681129dd718d48554ee39d4242fc25b4e0f9c1e173a76fc3f524bd002e263800a84af03ec12b4edb8a3e181276bc57103353b4e3c7882525d1089e84388251cf24c7405e82269d9f063c763c4cb1d8d089e2f682269d9718243414ec78bb218cc36446cf89961b3c36685d30bb249ba578c5830a751dfe31a86c88e9f0c6c57842538e961d3c394877f04a53b0e37990e49d7f0c1c32e917b07593aee12182d09d6b15640c64eb18c5244b2756c1dd1d1e) (ReplayFast.packedGroup 6 0x10540e58726882b1a2c77687f50d1a10547aa47f5893e0ce40b284970d7212a416785650c1e3d6239bc68b0d1a105477e472786c600640b28eed0a1e159491c90db03ce11a42b485890796322c7a792390ad2166c02990db0796006428781e70fd61fa43fa87970e4e48841b18c930e6e497a645d25d1daa16d470791208f0b1f8c1b18eed003236a412e8784920f1f8c6e5838115e2376c1f58dd30032143c2b282cd05761cdc96b82068fc71f8c578890697bf0e5c7a34af182ca156457849079bb60e7c7a347e387420e746eb476d87523c3a3b5c41f1319197602891b08b4716743f587ef21ba46ac2ba8e530e7239da2bac03724a911a635c86b70672457a0e6c03707a2168a00cc1cd00310da62238295887235620fec6b90d6639342f081fd079636d401e854c800f171400387e283030e446eb40618d6e1ad42c78680803306dc0c080191b8e018475e81971d82046476441979d920ce41d086b909520b3c24f849702ca065c76e860f0ac63b642fa8693247d065e2b686911d3a393a030c0191b8e06040db86b9059a12a416782bb093e0b0c24b8165066e159491c80611d82183c2c48edd043e01d4762873725be081c234825d052a0a3476c868d248101d676483a72472162476a849f066e05942b284970d7212a4167860f1dba1a4496d911080c3012400c8dc70302074c0db836300aa01841dd91e91d89018600c8dc700c200cc7274061803206dc0c08dc71d920e5402a923903a61adc359876900de237476e91ab1da2161c3f783d91daa0da45ef91111db2241c3b64019853e06dc0c08571003201d43f487970aea36e40cb82610ed644ec3f584151bce15046eb80611b9e19741c0839d192a372a32ecde704c21dc46f586070672375c86e815f0d721adc24b86b3094a059432e92390a76372c223855f065e10e46ef87e31b1a17141a1465d84c21dc46f582cd0586162410f8de30cba084c1ba8c8a8ee31adc35a8e2680c31ad4030839123c215f490e8dea8cbb0b3416186b5043e378c1098ca90cba32720cbc19722a2084c9378dce8ed700643b5818080eb00640c080750ed71a2c20a8de708431a4c6eb44158d6e1acc20a4075830206dc2d0801900ea372c0c08571036e0e042cd853f1bbe10846e983eb8746375a03ac019030215c403a8de7036e375c19fc693226501d600c81810ae206dc35b86b304ba495c6c24019830201d400c839500a63a7a00cc0750f2e1fa43b891ab0ed643740c08571036e1adc35980191c360cfc71a825d1b0a1a2c35383eb1e5a49641d3911087d70fac7374e358aca0cdc35c84a9059e127c24b816502da15043c28f1f1eaa0e9c30785a10d223e5200cc0191c37386c02d80531c6a46c4745cefd0d263bb271ac5710b35386e35b86b304ba158c3268d8508661a9c7838e038a860e848ff4019881a1adc35980190a7e1e1412e8d850d1616841c083a908423d2a00cc5710d6e1acc00c825d24a6361200cc5711c061cdc2108f1f1e1e0e0400c4e03992a0e041d587751e2d325624b84a5089611120b6c16d074e16720b6c6b909520b3c24f84971e163cf430791931e7d01d60298181036e01d41d483a1072a05b2649c57523a23ce478583ff1c691e1629f85411ef23cf439b8f1e82db474492c4075830206dc35b86b300ea05b412e8d850d4e3c1c01b857682db06dc029818100ea05b43f791ab2362014c0db818100ea1fa48e885751df238b41ff92451dc905b602d81b702d915de2a186b70d6609742b1864d1b0a10cc3458349219648b203ac181036e15dc03a419b8b3a40543ff407580a647442b283370ae2066c13086b909520b3c24f84970d6a05943c28f8f0c1e3c6c03a8c718e4646ac89d87ef0afa1684229868b0d091e1602991d1234a3a2a3b6c68b1b0915de0c081b700a615dc24380748aef48e42c385891e46469473d441584ba36120c0cfd7053e074c6ed8ecd00a606dc0fd8f31030210547b383ff1e26478c0198e60882b1acc35a8577042647443c2876d06461ee420a84f30dfe3dc20c0c1d3036e376c7668fd703f63cc414f86b9059a12a435b849f0586125c3598165043a38ec8b384031c0608442c492390a763bc42af856303023d8c9278f6b07a2324c64a861d18e107ee02991771e260fbc1f88f671c7615dc8e887711c3646ac0fd5177a4e645dc93f8f669faf074c6ed8ecd00a606dc9408ef1245e00dc1cd8f3107de3d9c8e8877123560fc47eb8e3aa503074c6ed928125073c4c1c98f46a503074c7668ddb036e244c1498468922748e42c48f6703ce244a93fc3f51c7549f635b86b50d021a0c2298261232149e632a8f9ea4eb14247965191a32215f2938c69f1be12bc635c86b706722bc2937c3ff1bc549ae35c84a9059e127c24b8f011dca0ce43075269806200cc6fb525f87e238fa92ecec51d7a3b0439b8ed0a487162491c9242a4b33c3c7768f4f0b1248e292bc68b2266375a8d8c3a123610e2692b8dd71e1e0e247765257a4ae372c1c98ee4a4af0e141cf8dcea49b493477683991e59494e345859aa49b0e741d18ee8a4870fbc774524198d632841158d44a4731ae435b8165066e159429d52319eea473c77a522f9e263bc41c48dda80b7150c2a08efc80b301640e0821100b548b62b8859ea44b2944520822f1521016e2b8805aa3cb0c0425991e48bdf)) (q (ReplayFast.packedGroup 6 0x373a01ec05b03fa3b9478b8dcf003207fc703803d07123c4c2af81810d6e072c34d91cf1e361e8435483cb1d821534398d1550ffd1aa68c4841911a51a6e0c092da871300640ff8e070abe060435c86b307120f2c72681e71b9e1a6c760841922151a6e0df80530ffe1c9439187310f2e29348e88e3107ea3c6a0fec18100321ae435b816506722bc40fe8ef11ec607fc2af8e1108d214ec01e8ecd0ad216247b382131bb6183e0df8053254d07f61f781fc867f4724865833e83fb006416682c303fa0d0c2bbc1c10f8907f60fe805b0302059477a8ef90abe11a49358ebd0e6e209c0298dca83fb0ce40c080190d7212a4167849f092e05940fe9231239e07fc2af8e1908d2183c01e8ed51f1e15dc0498f8a83fb1fac86e854303021a6c2af87a103fa0f2c01b83468d373d2c3cc8e648cc7006416682c3068743d4625418d80b63c2c5788f3102323cf40ae8ee90a86060400c818d1d8a114413082731cfe3cfc303856d0b321fa4403866308b23cb20c6c05b1e16046479e8ee915e23cc42b8815d0a86060434d8e5a82bb1a4c796405b8686016c0c68f3102ba072c6e9418d80b60d8c88d855900321ae435b816503190d0e00c86b90d6e059435483430ab206362bf853b003a063414b881c86870d0c00c88d507a20f4c3b68f6303fe38423b6c76d0d51235602d821b06c606041d98d508edb016c1b184a9093e100c0ae80191f021db43e2c1cb1b8d1db60e0815c86870d0c354c36300b6446a1a1c34300323e0475e815d037e372a1a1c05b06c612a48bc415d82ba0d0a242cf81080505760ae805b0302006435c86b702ca156435484851e02160446c853a8d530d8c35c86b711a614ec326c57f223512162ac80190d721adc0b28345003206040ae85590d6a1a2c610920d0cae19548c88ebc868b23643b68c1c82bb016c10d801902ba12141a18559068a016c00c864d1c421adc35986a90c89193624b84a5089e3cf421f8c10890b0f44607434380b60d8c0c080190766301a0aec05b04361ae4359815d1e5e3cd20aec34500b6086c1b1818100321ae435b81651c4205742b187c5090a10ec60288d50685121635c86b30bc23d2a0aec3451c42016c1b18181003205742ca83b3180a10ec21f8f5482bb0d14710805b04360d8c0c0801902ba241c21f8c0507661e84326415d80320aec24b808507a604c46068ae3087e03ec7bc84851ed605745f84913a2ba446a483c0191ef207fc70e47a18d721acc797464d8ab2060400c86b90d6e05947bc864d0a7616142bf8ed10e6b49cc7ba464d91aa10e47a5451980de1c9486e85f51e9512161b1911a868b016c10d83630302006472d8c1700320f441e98e6503fe37da1a1d1c50a75016e02d81198ac61adc359864c80b71e842b783430a32060402d81191d16167c3f4913b0e6a39da08cc519094a125c22387a106860d141b181810032046424284391bcd1e861a28ef1068614641b1818100323884730843b090b0ee460243438d6e1acc4898343068a241c7788ddb0a3206047b584390bea1e8486684851d090d0e1a289070a32060434587c51ed61a3c1a18f6e920f14641b186b7093e1ad425289070d161a4c34887c51bce3e540e1907f1db11f162b187c4920f241c0e58dca920f1adc35989071227158c326c25d1c421932483c56f0a8606040e58de71b7a1a6e92d85a68ba31adc35a85a58b1e09cc34143439de239842d3879b22760d0c2c791151d990d0e35b86b50d021a0c22982730afa3b32003c5430c0e1a342cc87eb21ba200c70183490686188c0038dde8a333d7c20ac6b30d6a0cb42848700868b1a6c2ac81810ba216943e283451dda3d5472e85a70f3644ec28c8e80868b174420a818108aa144c3d487ad21ba43341a2868f0bea48f47294345882a174434d86510b4a15643e285130f5243740c08efd068a10ec7354345806e48541a2890707960e222d2c5590d721adc0b285a50a76127c1b184a50ca211ac4e8845508be3a022e8c69b082a156400c86b90d6e059448985a50a761c2c00e8eb50d46174476e81bf11b1244e20a818112260d8c35b849f0d6a1294780858120fe2fbc75e49138ab20064915891297df06fc93e4913894a125c2ac87c5088e105400c8f591f2a10e42d58585182206fc76e4907894a125c223849f06c611ac7bc8ef51e96241c03b47c58d6e1acc71086448d371a6c0c08a9e8d37039c3e244158ab210541c4841900321a6c2d84415882a377a3e2c49f06c600642ac91c71bb110562ac83630032127c24b84a51b96152420a8de70f8a16ac2c084471bae11ac6f5890788721a3c22a8d7a8f8b1f149388dea8f8b379c6e5855906c6060435c86b7093e125c25281650ca2111c6eb846b087211546aa89b50edb169429d469b8d5637c220acdcb0ab2060435b86b31b7a38846eb86450d161a6c6f584550f890e2635c86b30bc1060620a8381030211141c4421b803212a424b83e303fe0f820c0c181070200642d884150032086c6d483888437125c252821a8303060420a92831bb5060620a8181072a1db20c0c1811b9d1fd68a18dd3072a3c2a3f1c7e30fea3c3c1c18f2c8feb0e5c1c28f0a8fc73b94774838b1dd9105620a89068f0b07041098bee882b1f8c57884151de21c9e57881650aca11a476680190a1e06fc48944158fc60e041d383a90f0a) (q (ReplayFast.packedGroup 6 0x422c6fc843f21210d0e19b833d24910a4604281a684e710e421d8afe84bb0cdc7818f070a02428210dc33b066e0cf426284471c560f8c30b85c3010a1b020ffc339066e0e941c9903683fb152c90741fb8b7216f411141cd8a3e14a42f2419b8e2e14542e74197809e0e9c037418d80aa00d480c41818852388c973416d840a313208cc545038e0e3201ecda11832165c6b0401d80860d2200cc58d0fcd001e08c801d007a3cb400c80071b52143c24b84a504ba3cf42258e5b25ee10f43d582bb0d66361c14882811822362459e8d2d19f208b41728e971dfe325a08cc01d007a3cb40039239003236a412e8f3d0d261a3c79f85811e610396338846a80eb115c746403d803200f4003805b84ba36a201ec0070aca125c252844b0092440a018c2e5214e36ca00ec007006200f400e8727000e48e42b481811e26395c2bf858500663c6c08c8ec0803b00f400c80070aca36a412e8031081a48e42b4833702ca007478f8e570a82072c0b687ef23561ce473d401d82ca001c2b28469007a072c03a8007247200646d4803d03960974018801d081a15a40c0805301ca01bc8d587ef1c6900f600c80071b520974018850f03ce48e42b2818102ca373c6f38af108d216246ed8dc71bc610840e0838922a500c61b1840d0d72001c19b86b70aca244c0c08007247200f402d801d0ad20064018857f1ec63b340ff81bf24d245aa018c01d003200c47688ed503fe1ccc7004031803a001c91c85650032060435c86b702ca06fc9398f751ece07fc2c0818d1f1e00c485c8345180d016e1b1840d0c9a376a01ec181007a016c6e38de3038249ca02dc59506c6001c91c8593003a00640c086b500aa072c02d819700de00c40c681ff0e69065e391916318e106369398e1880b7007400c8ed11daa07fc4848e00807b007400392390032161c01e81cb00b63b4476e81ff24d21da4764405b803a039402a818100b61ffa072c019006649a40ff8e6480b70604243403d800e48e42c380191b5206046e38deb038209746f39247012500762068007247215a42b28181003212a424f8165003a00f46ed853f00b6373c200858b1b8e0704944405b9bb60b3416184690b12371c6f1821f0f0900f6003840d24722bc4326403788da1a1200ec5c3081a001c91c803d0e4e00741dd803680b3014c0df872e803b15fc00e403d8b86103400392390b2a00dc1b883ba806f001c00c84a9092e129486d844507ce342491a401d881a446a003c165003a00dc234853d00b62bc401e8007030201640e68ef080b3016c01e8007030201642ba87a50e5a46ca02cc007007a072c02d8165003a00dc234853d003211440c082731e0215b42d1403780b60074578803d000e060401b853f01ca3af402c80531c5a3f8c1ff8ef881cb001c02d8181007a007457880370aea43743f587750396065a01bcef11d9a00dc2a483d10e620d1a02dc01d15e200f40c080e51dea3d8c01b854300b63b440afc1c30ae2066a02dc0e502ca1adc35c801d0672057c7ba85890a76158c7bc803d1dea00dc0c080191f02016c71f804f0a31057e072801d00320b3416185ed02be3b44625805b04460354520415f81ca3bd400e8af11ec6150c01e81810ec10466109860e80b70074578803d000e103410d81cb0f423d8a00ec03d000e103410d805b03020064772801d1e260edc08c8f1703fe381c1e981cb1805046602d8ee5003a3c4c2a18007081a00f41db832f0436060400c84a9093e1acc1e885751aa625f4601879b21ba070c3f58ec10232121478f8f1b0b6a15ac30c854e803b00f402d8ee5006e001c206821b03021ae435b81650ab2039478b854907a20d1c3cf87f7003a079c9108f1b0afe14ec1da8980803b016c772800701ca3c5c1e8803d006e06042a483470f36156419780190d721adc0b28fa72526007429d815f04ba3c7a01ec007081a086c02d8165007a15645788ee501ca3c5c1e8911b0d721adc2bf89a90a7500f602d8dcf000e103410d803d0f42377a072c007081a086c3d0403d807a0ce4003818100321ae435b81651bb6378c6e5858907a214ec2b18de70842039492591d50fd903966ed85710ada371c9008dea807b001c6e583d11bb614fc2f68339081a086c0c08019059a0b0c16484a507121fe46488db5008a03c403f400780b6001c01e8ddb15e2373a01ec007031a00f402d8181003203947728f13065e15242ac81191cae3c7c2d3879b02be38dc794415f8ad215fc2c085851e363c8c76085b50c0e057c38440e595e2001c0c6818100320b3416180e5068607ec76640e595e206fc3318ecc800f016c00380e51dca490c77c40e58b2a016c0c080e502323c7c24b84a51e1e0ee41b440e5800e06341f784151f25001e0c681fd0ad600f429f818100320b3416180071b96072c2ce87e90f2e03941a18ebc81cb084c0614007831a07f42b5803d0a7e170c0c080190ff203946da8d091bce001c86e87eb239e16642bb868b0d1a17446f54007865e15ac0c080191bae10e48e48007000237ac7f192011b8d03960c0853f0ff217b42e18019006e072c8e787eb0fde43748d5854d01ca29022a6c18100320b3415d82070cd238742d38df6871308341098c4b1b8d039616682c301ca1ffc0378223009e312c71441fd80b6060477281fd239e1fbc8d58dcf0cba39ea0fec05b0396) (ReplayFast.packedGroup 6 0x27fa30cc007059a0aec101460f883226322e7c14d083a278c12e86b5023e16f42928537066e173c1f990a10a121324322814b0c1e412490388588c1f27b424089be8b9f278c12e86df0a121c122dec17f071a26322d3c5990eee0c3441c40a5899a02922bdc48b0551097612e84f7828a21aa12ec25d13a2134c4f98345137e11dc2bd889b096a13540bf898d06720cdc46185a709ee16de20683b48b4f09744e887d5210e1f84145894a804b103401245a3a3d63a822bdc4d30af627ca200c6eb0e9d00a625a84af111900962768339004a0cec014913f08010e561ca8fb48b2704842c9459d896612c44d74599896a12c444445938d6a387a221cea10f7a110a052c0a507c515ee27685088aef42549af454f8602153a2bac337067a3e0a2b2c2f70261158e30b86948a9f0b4c7698c488a9b08dc32c826a833b15ec0ce454189d611b229fc44d0c8e146619b833d0a2b131c22445098d66047c26790a08a0f4294094450586024352277c65108e1134e269896b00f6053444d44d389de0b6403d84d31d2e0a2c44145038fae422c25b44ef89a60b649af81411185134e14b841d066e0cf43c8908b09de134c4958f83096e26e2269c4ef0f2a1e343c8908b052e134c19e84b318a2185c8cb850109aa26d425b89248a030e2427c44ef80f6226a271c14b1135134e03d83392466134c441814b1091134e12e82d900f60cdc19e84e309a622947c189cb1d2e1e4484584b7052e24da271c07b083a22540a5886289a7135c16c84d2830306044e38481052e27ea269ce970f1e209498884878ca20d1a0c0c337030227ec31d844c83030ce419b847d0302276220ec457083a0e32242c9b1055e23ea22dc0e90075115e0bf898c8873265403d8886886f42dc0e743e99352172c47a43d786720cf48b243d3862245021e7c3112185031e400873b018d05fe19b833902fe0ecc1c085250a5a0f4c2d443b3a0a60e4c1d4839f20750e2e27484ac87070e141c88fb8868b18d41e7417f870214b419c833702fe0d1488783831f9d0d1619c833702fe14b41c08345070a0e741c18fc282ff05fc299852d0a4a14dc1c583b308f6277a1e9c6ab1f790ece1d989bf066e11321e7c337067a3db21d9cfd1068a10fc7d0438b93a20e2c19b8339221e3f3c292852d070216a419c833d09ce0eca1c5c9d10a4a14b41c08339068a0e141ce8fc30b523f1419b833d0716111c24883b38d4611aa1c5c345087226fa1c1d2cb1f790d1e19c833d24ed0d1619b8fb707020ce4292852d1f660e447dc85a90d463eec22a847113a1097627683b284370e747e1407b80f607fc0bfc21b06720cdc1a2825d02fe1034284853f070a3c921a2c21b06720cdc3f1840d0a1214641c28f2884bb0ce419d8337067a0f4c82885050a0212b210dc33906760cdc19e825d081a414428385030fc605fc25641ff80f6086c1a281ff06720cdc1c54345868e01ec1a2838307360ce47e04345868e086c1a28456876f0e846f64345866e12243eb874d21160d141eb81b51b6602142e183e508b50d1e19b821b207e0ce419b903900f60e3c1a3438b876e3ecc1c58fb4876f0e5c1c28fbe868f0cdc7db41ff873e07fa10dc21b08ad0d0e8b883f88437103410d8347076e1f5c3a681b5010a422c6d985c3066e424430b8342876f01ec25f848909f6120c23d84d309ae13bc4e189b50766272a1a3c34700f60e04212434784360cdc1db87d7068e26fa1dbc40d00f612fc24484fb090611ec26984d909ae051424388c686870fa44df427382c2058c388421b881a01ec22b847f09121f5c3a6908b1bf2424421b821b028a106c8458db30e9a06d425f811b0d5e26a446183cf09b21e2210dcee304360a3c497421b80f63b8c42186bb06720cdc14b87051f7901ee4c6821b090a0d0c03d83b709c6145413989be8a2b1414283906089c701ec1db851504e6146429f84e3214114fe79585091eb5146693a8f5e8a2b26fc1a1c3430436115a277c337067a43a21d9c339067a3f7a10dc07b076e263425f84ef0766145424484fb04e6134c26a85190832086a28cc339067a11b44da451589de0ecc4c683370fae1d3484581b51b6602142e188d089df01ec27787d707af1d3484581b507ae36ca277c3b7097e146427d448786720cf429f43b3876e12fc277848709f6134c1d944ef80f60cdc3eb834508b70d1c4ce407b931a248403d43b386720cf427d84d509ae26847ef89b086cf0ce419b86ab077101ee28a83b704ba263419c8337067a411481b807b207e0ecc34f904308aa466c4e7407b86720edc19b90371dce3ba412e84bf024e046c35d86af0a3213ec3ea87d7210e20943a6908b1bf206d48488db3010a170c1f2834709a2428427684e70a8213bc22d87b5079e01ec2db86a5116626c43d48e7906ce4c7222dc42708b622dc1d789ca8a8326844da83cf086e1ed228cc4d309aa146229fc8bb1fbe232a28cd34b13a114561db83370a2a411412e86bb065a1c1228ac9211319121e27d84d313560ce419e929d08da268212ec4870a12141412e4487866e41147748ee707a5121619c833710c6107c1da43b7876e263222bc5330a5a149429b89de87a7140c28390a0876f10341c6c33706720ed21c4c9d108ee26fa1b8d1fb090227521b4c9b508fa270a1a4c2e50e9a422c25d81b4868f422c41d43458e9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17420bfc04321ba1d9c00e862102e901d602e8f29000e3ae42a28f5f072201d47cf84550d220d9400381c71d7101d60038eb9030201747948f5f07221ad40e485d11dc205fc342826100ea46420bfc05d1e523d7c1c8856f08a605fc2be41c9872215bc0038eb90a8a1a2c34e859f1f321fac3b3803f1cdd05fe0038eb90f5e1fbc7f8405d800e3ae402e817f1ee206060e48df082ff017473781b7000e3ae415d8497059212942c191a91f32097c128817f1e0e113c21f8ccc82ff009473780071d723e6412882c90576097c35c86b7092e12942ab853b1ebe112c21e892280bb3d7c02e8f9f093e0b0c16484a502fe3c1c746846f08b212ac770827904ca33cc1cf8df082ff01740bf85910b063e7c7b88ee11d1a1164132876f1cdd05fe02e8f9f000e3ae424f84a502fe3dc42a2818118b21fa43cb8e8d08de46942558ee0830305fc7b883a91be105fe02e86b90d6e127c25285570e1611bc1bf405d8d6e1ad42c68e8d03023dc435185d102fe1a04770845300ba07fc12e8287240909761308f5f000e3ae47838551235a39ba0ffc1811ee21a8c7af858d1be20e7c1d28f07232a3d0a0c0cdf11d1a3d7c0038eb9006a072402883a900e21c8c3cb81810d1617443b88ee104c23b5a0c0cf5f1d1a001c75c80350752072402892f300e105fe35b86b51b8101ee03d8202825f071c0f8887c8143009404b80a0816700942af918880f70094059803a8053107c1de402589ee230c03d841d13c600a427b864d05fe13640bf802509121f54843812f027505fe271864d083a278c03d84b51fce04be05e840b005104b6151832480f710744f1802904ba0f5c1b4807b0aea04b203dc41d13c600a412e83d706d201ec20e89e3005209742928519030104b620e89e300520974448847d113d00a620e89e3005204bc096817f1326120419b8984825b07fc243812c866f07fc09783371efe05fc28c8438825b0ce44fc820b017a04b219cc12f09ee0ce20ffc12f09ee07fc19cc17f116107fe4fc81ff041602f419d812d025e00a420e89e308f611f44c9412d93f210744f1864d09ee18ec988882d0f1a04b419c8489081a101219dc9f9083a278c326812f00520c044c489d50906435419d885e83ff07fc4e8433b883a278c25a869483ff00a4097841d13c619344fc8655132611ec43881ff1fce12d40a5889e83ff27e432a80bd083a278c0978029132611ec0968339080a103424487d5104a0d12097c1ff025e10641c6412f883a278c19b833d025d07fe20e89e30c9a27e427b863b071a103427d87d5104a451432883470c9a10744f189f909ee18ec1c6840d09f61f5441291450fbe1c7c8438029066e0cf419d84fd03fe0da422c8f830b3a22420ffc64d13f213dc20e89e30c760e3420684fb0faa421c4129145067613f429980290e060ce40ff9054868b193420e89e313f200a427b863b0cba27b219dc02913f213dc4638655117500a620e89e309ee18ec19c833706ce1f541a28029096a16dc27d4029868a10744f1833b095e0e2401488588713134c19b833d1f0619a219dc34506ce1f5420e89e309ee18ec096833b09f213ec206889b0aea37441c4434586ce1f540bf841d13c613dc31d8345110e15d44c284af09f6169c280434586ce1f540bf841d13c613dc31d84b500f613e427d8995068a169c8bf436782fe263419c864d083a278c4fc8825228a1944843869309fa11c44e8845908be0ce41b390548d2b052c448469389ee230a334c3451145198e16b8e968cbb1954988464d8a6625aa322c78f26bd183e38187d08b9f12d41b991270b3916f641284ef262116be7f382152291029627286e08053363c01484230149169e0968339067610346e6459d85ae3122205c12d06720cec20545998df20682205c4ed0815028e05182008b271bbc3e0453f8c36463229bc1bd03760724818453382aa21aa292c5250a6e0cdc29f436986d2120423b89d48a5b045c87b45098e321afa242c00721d908ce1668232825f12c4257812f0b31115e20685ed226110ee2a18043038e4a7a052c33b066e02921f9c0e300750fa6922875f24110dc605e808501d508ce003820283ff117c4e8412f9f062672096c5ed0a6614b40bf841d13c616f4206812d025e07fc3028233083e106c4cd89510b3244c2119c41d172107fe20e89e304ba04b41b8812f0e0a16f40bf81ff07ea107c11941ff932a07fc443423393c609740ad832123e608cc05d8fac86e310744f1825d025e04b42de840d07ea0fa40ad8593064247cc263896b0176226c16b83710fbe1c7c74b894a86e312241b8836887d316f40bf876a82870b840fa812a825f04bc2de817f0c1d04be0aa812f0b7a10742128299083a278c12e852d0a4a16ac870412f825a16f42f6814708ae04bc20f8876825f10744f1840d08ae107c2d3412d829a047c2de85cf07e6050c85084c9083a278c28485ed02fe14cc307859d0a4a178420683370e0212144b582d9025a0fa48358ff3209a10ec4e584d70b5d04b62de85cf07e614240bf85330a5a1814307811f02864284097812d0a4a17848564143883a278c2de85cf07e614242f6817f0a66183c2ce85250bc2103415d82cd000e050c3808f87090a080c1f4448592ea44c44ff41438b3a050c30c848509f618ee26b84d9119512163ea87d7104a422c453931d090a) (ReplayFast.packedGroup 6 0x9478e4173804a3c420b8c0250d9d05b601285fa82bf0094475415d804a37fa0a9c025134904d60128198825f00946f04119804a381206cc02501b1035e01280d68217009461140c9804a17ba049c0250ced01fe012807e80ef00940c74075804a4622039c02508c901be012933c80d700949854067804a4bfa02ec02522dd0156012912a80a70094386404f804a14ea016c025005900d602880ed0c9e00d2021c4e90cda1b82020c4b309ae142201ac035242500de24f86b5094a1dc401b403f9ada2ccc6628ee31ab9000602e84150001007625f8e168003007401f8075000e0104021806b000201cc7528ea91b863a640e5805511ba00bc8f44001800e1ad402787f5038e313c5ee81d500a61fac3f4876722761f6c00080350192373a029c1c700a63c2c2b78ff080a7071c08c85a11fe21a2c32985d11e45013e7988f631bb63c4c2a581c5071e0632021c03f0d721acc0218007009e019c0298ea91ec61cac78b405380ce030c023800703e63a9474c81cb00aa47a2020c01d00ea0174003806b0082019c0298ea503e63d8a033c0071b8607cc6ef405380ba01d400e806b0082013c049800703960e9c0298ea90a8a00d40f7815f153e038c1d38c071da2001c75480350a8a017435c82cd0d6a459c71f8e09032e0cb412687252356345c7a58cf50ece1fbc62c879302e9014e02783a70396001c0f98171009e001c359816708d2158475780530d161a342e88eb280a716843f687b90822172c6b3404f890a3cd2020c363000e013c02080731ba6071c2a280350fb61d7c3b387970fd6014c762816708d2158479e815d0b3615b403b4041809e00fc020928f1bad013e049806b000e3a947988f631bb6152c0e28035226e1d7c3b187650f2e1fdc3bc87b9235608d41188323041a013c1e592211ece0ffc2c48e3b0336104c76684f300ce312c08590f0809f011c01f804f1c76038c8c1404f800e3a9401a81c5009e01bc1d28f4682170a248c0409380d600fc254849707ce030c0498f311ec605dc708409380d6024c061800702da0e9c1f540c3800e030c0c08ea8818707cc0f88e1481270d8c00380731e6a374c705854b038e1d1c097875f0ece08343cb87eb00a63b140b380670b22312c8788469051215840dd8f3d0ada464a029c053192501ae01f86b90d66010e2ae85e2807f001c16682bb0402404c119401d80ea001c01f8ea51e623bc400e81e71bb60e6c0e2915700a23a1200ec075007e3bc47988bdf00ea00fc778801d1e8e1ae424b86b3094a178c72c9349052a3daa01fc01d00ba001c35c86b3007e01cc7748043038e01ac79c856b0126493421d83cb0bd2156c79e833f1e59024e0038073038e3ba402181e70fb61d9c3f5924d239d01ae774800700e61ae435986b51ba60e8403581e70bce3b6c72c83cb041a3cf4344879b21ba1e5c3f580c3012601de79f86a1037501ae1d0800700e6010c35c86b302161f6c1e587650bc21e8c2ad8f3d0bea3cb201fc01d000e0b3425482bb092e1acc01f83e30e2500fe0128075003a00fc1cc8543000e1adc359807702a6370c0e3806b1bc604d46b38de702fe108491d406b800e370c0e380430d721acc2b591cf08761fac1e5876700d6079c2f4855b1bce0cfc6eb4153803a00fc0e5805d00ea01dc1cc85c30d720b3416186b30d6a301c54f8d671ad205cc704819f19ea0cb418387011a2e054c0188b2e82e712a424f817280ef0e6400381d500ee3a440e38c0680ef0e640e08c06807f001c74a8545007e3af46e583a7006a057a01fcdcb02ce001c74a81c70e563b94234855b1dfa001c74a83a71d1616843f58767007e394a020c3a71899007603a801d1de249340038e951dea07cc16682bb0406313200ec49709520f8403a805d000e00742a480410ace01dc0e481d100e63cf42428043038e1f6c3b3815d1c7107460e483d1073235420e4c007059a0aec1018ea51e6207cc1e88c5680ef009424b84a907c2001c16682bb04061ae435b85690a7601dc7528f3103e60f44473407782ce15c49268ec507a225fa020c05d00ea007424b84a907c2001c16682bb04061a9c03b80410ada15c492681bb07a2311c0f98eb30ba23a420ddcf3f0ba23b1203bc007059a0aec10180751d4a3cc40f983d117be311a020d24d0a92001c03b807307a201040e58dc28083001c94f80411c9501de2a4804303e64d6200ec0070d663cd47548f63008615440e3839903761a9c03b91a10fd643743b3801d02ea10cc12585ea80ef15b42b880770ba23b420ddc0251ec6001c35c86b70ace3de40dd85690ae214ec0b38ed08377001c7548043067e3d2a0c0c1f51bf901d602e86ab0d661ad419686fc80bb017479480751ee207247af8e6f000e3ae40e88f070aa20e14390879b227637c40038eb90376144c77081811f3d0746012805d1e5201d47b881c9036e155c8f68f9f000e3ae435c86b7093e12947af846b08aa07444c3853b0b0a06e477041c98392074602e8f291ebe0e4c6f841c980ea3dc402e8f290d6a0724229826503fe3b840e88061181649e460441ff804a017479480751ee2072413286b90d6e1ad40ff8f930afe094429d825d132d09963518f9f08aa3d7a12ec4530d6e1ad43409279131d09460038eb90aae154c78383e91f0d07fe02e92731e51072602e8d5f093e129423641818d46)) (q (ReplayFast.packedGroup 6 0x177c952401b91e614d4297816702d205ac0b2802700360ba488982010b86000c015801d021e181419480a30186038c07040c381863fa410890348147055441f401d829a0072015c16902d61ad418a82d0803b27bc0b4816505d2080404291130b86069c44b401b804e23cc0b481650056444c102908105ea0bcc4b3892d010a225c21c80a305fa0074053801a803b225c00e88728147225c0b28917082a12fc0da88fd0ea60a2c41187cd122900ae01388f302d205944b3813d05660be4100808500560f0c43380a3093d04f62e1800302d205ac087802b8056219a087c6b31e7500ae0b281690146225c487822d0741009e0138967041a23cc0b383cf027a0f4c1ff832d00020e040b381b91dc2043c794402787c223ca011c31f05a1006e00d80230056009c70b83d7096a268a1d0c2d713de0e8446b82871291105616b83a087c3219c0b4816501460f8416b889687c30f8445f930d082a27d2051c2f3014510560b3841526bd0ec61d88e78895308dc75f449f912e269c1ebc4bd1c2d04f618883d681c3008c013813d01c1125e25c848781f609e2118c36f0461121623b907688d30b94192446588f60d2a22ac3210cda02ec227cde91201110e30b84c08873055c43344158f1e421c412841287d70b6446686bc87a312cc1b2c2d90aee1f320f9c4b3209607a686b913c8163219c0a58867007602c414f88f7113a0a1c4b682d5129a0bec0a28157118a10ec4f241d59c5e0c92058c0b10a4e14e434581d50526191a0eac28707d607a40f98867016214bc8cf841505260752193c10d06c9075616b83d102ce05940ab81d50b2a10e445e88ab117211f432c8326887310f44e68439128910f616b843a88731964086854d200211f4494441590f2220444782930a9a21fa1f5c68b07d602c2209ce791cda4c721f5c52702ce14e40b282870526192c0ea84c708521124901852f0a724b9c1f5847083d307cc3458867016200ec29381670a7205944718885115a046c17082870526055c49d891d0c9607544b1854d098e13644af84290892104c0f484e924064b9a0f4c93b0d1614bc29c816512f21a0c32b878b03d2409a209c68b0a5e149c2d4852f02ce14e40b293610e061b7423841f3828a219a058c0b103e605140a4886083e70a4c0f9841501620a1c0a28141107a20cc8e08841108e0bec11b866307ba095c3ca885110aa1e3491a913d0852216a0f9c0b1053e051443640b1882a0a7c143829308260f44058886d118a055c0a589e508762272058c3d1016207cc21c814b10cd10e61e884130076056c21e887f115224a448c84d9064a0d7c3ca810d0f1a10e421f8922887b0f4421e88811156251425a83250f221e543a6878d1d4244f421c893e887b08dc21e8879117a095c25a88b5064a131c225879508521e3489e88b8887b08dc2a6843d1126223c26c83250f2a1e3421f888b098e423221fc48103a110f612b8439136e10ee26c84b5064a385c3c78795010a421c3c6813b09f602f420680ea8873131c2258429139a23bc26c84b5064a0f743ca899f0f1a1e9c27c8483130d07ce0a781571082211c41a8833046e153412b885b09822152058c1f3029e055c05841f3882607cc192814b0f222104430887321164c8a1e8c2ff05f622aa0f9c413064a1e4484581f311be21ec85488f883e70c943ca878d0f221d340f989e7114224c425a913d07ba3a844eb89ad18a627120f9c3250f22422c0f9887f2646224a0f9c3250f221d3425f8143006102c600d8165004e20f442380b1106621cc1e882fb03e600c2210c4b309f1107605e80ea882b0a7c01d896d109605144568167003605941438293029624ec0ea891d110a08dc2a6825712be2564214844d246a112c96a920a87c3059c0b4831d07c1104e16982d511bd102e00080b887d713a434143e9899e1592193c697102a1c7c74b935f1155084e719859c80770c9c01d40c3842a084c7f2403b807623cc0aa814d0a4e1acc29a801b004e02c42f180c28373059c0b28ee103723ae2195c4f921b206d20f9c1f503e63f7201dc32b02d205ac168815500750f86069821c8077006c0118027023e02c401d43d782d205ac174911321e60b421e8c86d10e6187442043c38bbe0bd488943a196ba3a6a1c8c63521190e3e2748f18871b1c0c86f4389812644321c2c67904b9088e320908c80eb088c03a821c86ff11441e7436987063eca026c4e706de01321b3c10d0cb20c14849436588f2384a1afcc8702710d1e0f283c2868b106c7f5433f82962a0a19ec60322f90cee02986e4867313540e843378cf219d402742cd896a0dca161c2f7099e4cda057c3c105ee133c2ef90ab015e202c09f90d28577177c3f2429b89ae12bc38c84b6852b19b4313823304b902ce0ee90eb043a42b40598200818f031c2f9427985ae141c2ce4265a10e13f212ec4e90dc1096e31a84c084a3422c84e86bc849b1bb417886cc847b139426186e500a61b9a11ac4b901f6110a119c5fd0bee013a118d175233507fe17a8f450ffa437c2ea804e80a7161c86f85b900a507c6337835e83df16e42c4804e83a312bc27c41c99bf20a6c0da41c7869e02ac1f141bb89da0f1c2fb840683371a1c11e86808333011c48283610ac21b42012c02504b5065e01290e6831f009454e4181804a3c520bfc0251d9d05de0128d9882eb) (q (ReplayFast.packedGroup 6 0xaac1528960855715bc2b684b509b2118c15582a512b50aae2b682ab0c3e14cc49e468d8ada136434586890ade12d42cd857d0d1e151437789db08c61a32347c56d0b363d72346c5451392253c30f827b12691a262b6856f0d121a344b082d705fe10ec42e468d8d1215b423e856f096a15f415682a7227a1f7c38f832512d11a26263856d09b215142b784b50d1211f4231857d0b220a144a746898a8a059c4ed45918dde3d722a2c56f0ada12d408d833506661ac426b934124c620a4344868d0d1e15142c889d320ae0a144a14591866a0ccc2b6856f268220a434783af0ca21d5c98e84d7096a1f5c27d8e79017a17b42c8468f8d12051c0aa88368d0f4c7473c83af0bda1a1a346c29d0d131a04344856d066a0ccc2b7934106021e4440846898ada135c2b784b5066a0ccc9a087d709f61034358811b24c61d5c41488af263a151473c83af0bda2584343c0bd0ca21272340c14510d119de2fb81a68cdf12044e446698ada215c240886e8cbb131c02786c88ca7065c7d582328c9f19c4333803a8c9b106c911463b88523d3230fc56f066a08d22fdc4c70d9a1b2415a85d90ba6024c19b912d02b917d616b810d09ba0d7a2f9c3c11025070e2178ae080ef1ad437381c3056601dc25685bb21bd095e11b82568bdf0bd433c829500d6176c0c2879c8bd30f1c2ea88188bcf013c72445e386aa04622e8c68f0d79049626281248b970dbc1e084191b99160e27685828b6f108c753444f8832240a0c4c44f0311169e20784fa8b23103424ec49d0f0d150e1b786d70daa17b43288542827f0bdc09f859107d102ae04d80ab0059168636d80528b3f25bc240895a8aab15542a984c08a3300b40bbc37b22c9039617b91230d66132408f84290a32039494693490cce05da24ac34d084612541f1401b8852006c8b2459b8b36274c24089b28b3711f423b89c08a8b0cd4199811d22520c342a2459590ba11dc42b459392c211dc4ad4591920a13022c2c4cf02cd160e38286e48afb0cd4199811d09b2498a2bbc6f90dd625ea2bac0d5047915c619080ba8adf22640a588688adb152c4f042ab89aa12bc152c335066613e415587d5054e0a943da41e9896607a43e642ab866a0ccc01582ab055a498a0b3c4ed02cd066617b84cf03320fa2062c1930189110e84584432121112627091b8824b0f049468429024a048c224837b25cd112601683550891159e32090aa87e702e411e80d107e515162a282c188b20eba013c2c10572009a284c31f004d08d630f823485230d3428486170fba12542e18291225d15961b785408aa30d34481804f0bb223a40f7454b82ae21a22a4cbed0aae0eea2a2c11d066a0ccc247875d0271150e9148dd08a7719b48cd4539a10e191229bc7b50c89075616c81d488c70cd4198810d08c61f0c3ae87e085531964182810d055114d63c8852e8a6709fc48f452f85b24d7a293c31b004d096627592e683f307e412c45259cfa190452e43b1a10e20941d8437d87820bdc20582c3023e131c35984ad09a6057c1a3842d0076035c7398ddd06fa00b200dc0e50992047c1b7801a8a330394264811f0852466c00dc001251a0f1c00d451386660cd43c44509898a42444108db723ad111e2628635092a111c715842b0ba600ea283cccb19ae360c3108da687b30f6483d450186020b6419244ab891213ec26b84d917aa12045de44a1857a42c2069c0d304410e862ad81778b7600ea00dc01b02ed02ce00d80b28713006c25541678036059a0b4c01b02d1069e00d81a68423006c108423d803608f219bc01b071107be00d81ee8467006c119429580360cda029c01b00a507fe00d81fe832f006c14a40278036009a050c01b0141006600d8018804b006c01241818036065a0bfc01b030105d600d817e82e7006c0ba4171803605ca0b6c01b02e1057e00d816c82bb006c0af41538036057209ac01b02a504be00d81348233006c09740d98036046206bc01b01b102c600d80d68127006c049407780360e82039c01b00ed01be00d807280d7006c0374067803601aa02ac01b00cd013e00d80548077006c027402d805a006e01d8967016208bc00d40b191ae1284058403b807612860f3801a83870b0425086e6837b14dc0de900b0386408a27ac4b309ea12da18ed1472379043e18e810e82ef05dc5af40e58852139c1bc80e489ef03b402b870689c7015c03c870e89a710ac88044c185ee44d2255c12300d60b2a059c31703ba08740d486b305ea02cc03581231d7502ce17a86b3062e077416591090165127e274866d0dd60c7c372443989d23c3220ac6731d450ede1698792838f13340e34327860a0c9a1c9c4d70cb90e0e1c9838287330e641db419f862e067a1c8c4c70721102e26591be87c30cfc58941f18de207c21e1c5d711b5094e170825287431acc3fd415389ce054a1adc31f1be90cee83d835a8653154c6954173863605ca085c52f02150966003825882330c6c08c416b82d6052c520423d883602e4932812502460dec050802d06aa44e2108c4e9222e0d1c19b41b98782106c3c341a789d20cdc372416b896a2b9a0b4c4e902cf0bac18a86ef0676164a0b2c6eb001504f631a82f722461e9c226901307d1028e25980a31489038618a86f30449030e998840a814712cc25a814b15d100ae42684f8804f1bb411e401d85ea) (ReplayFast.packedGroup 6 0x16e05e84f30dfe1eac1798491013202a411f802d08e20504031829304fe07e47bf8b5f00b63b2c2c083bb037a103451d80a3200a28620fcd1730ca202a4179811f21de16cc35486830a4609041b0825f076a07e420682f909f61a4c3ea46a98a3e16041b083b8892304c4249849108d91a968ac8ac714ea0a6c559469f861a1414511469b8bba175c01d46898d1200b234bc11314b11a566d483b88d27421c412813b0daa28c2348cc97090232821ccc42f21750e568278399072a40da1fec0b108620ff48b246818cce1a64340468f88fe1222327cf610c9e448a346d34307851a2602e91c28c9f176c2ea864e88af45947ea845722e91a0628d84c08cdf19c47b246699faa4592209d087104a0ebc328847108a2104a332c23f07d2026405492b1005919860fb84fa8cbf0b4c74b464b896212bc6b7462589ce135c2799131200a13ec3ea85ed017a105c25180b48c473dfc3d58f6916be1584998835c8c3f0dbc2dc46118262152e04c854a8a170bcc08f81dd062e12ec381850b0fa6178e2ed864a8b7f34b423f8d16854f39c415385428b73139c099847122ca1944251820b236a02f43ea8cf7081a12aa2cfc7df0e3e14ba2cdcd271a3e12dc65845958e06142a2c9d33b19dd164631083ea8afb103c892457789024dc22b7c7fd00e515b62408c5a8acb01cc8ed454b815200b22a2c115002b467400a45378dd60aaa299c23300c914762168e5e8a37176c2ea803a8a2f38cc33145139a7a367c673427784ee184472a451185ba04aa1d5c44d0d6a13c4880842d0642178a19ac335075513de119890089c70b8c15644bb8d6e4422004c00909ed11ae00484e2839300240e4401580120052231c0090e0d110600487ca8757002428e433580121c52199d267085a035a198c5ed17d50cbe74787d6841f1d5c3ac87110f06083a097c4ed025d0ae637587fd025f1b94332812e855b47dc86b843e855706b40ff4263861a1ac408e9087104a098c39442a7905a02f43ad8e78854b0b6483287511d2d069e25f874b1036050c6d940778012187402b90a915fe208407680f70e3a04540da91d30e890026340800880db021470b401388521592007c74b0faa206c0da84bb09f50026460856d09b215bc25a811b066a0ccc00480130d5e0b9424787b30a261d4c41087d72122426c4de400980121abc0094009801215bc08d8333066a15b425a84d90f6620840078617212227c2007c56f0012003c16b82dd05ca25cc1478932801f003c2b7811b06660cd42b684b509b21ecc41085c31b66004e00489f0801f15bc2b684b509b20ccc19a811b091e1d4c0958085229e144c3eb84fb081a1ecc4108009220e003c6d989f0801f15bc2b684b509b20ccc19a811b091e1d4c09585130fae13ec1ea800f12aa0554429400f8ade046c19983350ada12d426c85368013004c0048429098e003c03684e9026a4d240b486cd0c5a069c12e838500ed069e02981ef08d505a627482b305721b9c9a181a6826b13a421484c70d661b2486f863d05660ae40d385bf0dcd003e2a289f702d20bfc0098009001e321c2b684d90ade12d40fb84fb081a004c27482ff001204ec05e91b90db619d421484c7089618f409a41f785fe21320b4c0130012131c036816912d101b62a289f6801f131c2a2856f05ae0b7400786ef044624d2007c4c70446247a004c56f0ada12d400481f700da0a9c16b800e83ef00242b7856d096a0ab417f800f801e15f2036c56d0ade152c0938133001201b4299800f8a8a15b42bb859f0dde003a036c00900da15b426c856f096a0a944b4406d8a8a1bbc0aa8874801315b42b784b500123d742be4009802615b426c856f096a046c19a83330012123c38f806d12d205542a2866901c221d2036d1690add00262b684d90ade12d41978331054e3c14793800909f63d043eb83ab0e9a0f64222812b1f0a3adc0fb806d05ea0684365856106b101b62b688ed08fe2392004c3311e4e004c2b6800900da270423f836f132101b61988f270ada120c240836f1305003e2a2856d0cde27f2004c3311e4e15142b682ab0d16114c2a2851b001e002428b866d1f3a197c407872d1bde0e9403642ab939211fc1b78998802715b400982ab088215b428882ad08c604cc2b781270a9614ce191843b02b51446231856d09b215bc25a811b066a0ccc247871f26be15b400982ab0881118e009856d055615bc16b84418b2605542ca42ab88820aac4f544418ada13642a2856f096a046c19a83331ea21104247871f08c645a44bd44638c6a131c37581650efe0acc226844b0aba126c37286e70b7201ca220c013055615b4220847b0a8a27dc31a84330d76146c00780090a221bac7cb8623100a1cb40368dee888318d42a2832f13b61bac0b2877f1e0a0ad4159855d223a04ba009c2ab0ada15142b784b50afa14cc00984330ade15b425a857d09b213e43ea87bf05561aec2a2851b066a145c288833108c63ebc33088091006188c22089fd0b220a944b744418c6a3d4a009c56f0ada12d42be82a709b213e43eb874d02521eec3ea87bf05561aec2a2851b066a145c198859b08c63ebc33088090e7e200c0098ea1139227042008940802715bc2b684b50a360cbc0098009066a144408186250881166e2a2853393b6274c3758f5c855715b426c856f096a1a2c344859b0d1a)))) (q (q (ReplayFast.packedGroup 6 0x2a0201fc4f30036056c072836f2466026427980df007e01c2072c09909e603940d091f9084a2a7c8fe8ab081cb006c5398ab114223b8c56140bb8782139c3828313099600bc08c4035815a0de434d80e5006900fe273846d0862129c252849308e219b4133866f0036068484b80df00be0ff408c804d1bba33dc17c85ed2316103488187771f7a00fa02fc4930d3602b401a8be71e6e017a031c0b100c500d601a80ba81cb1a6c05683f107fe0f9402fc3c306ae00ea01ac2b324f500be0918e42801b0dbc238867f265e10c491990ff04c20e04229813301be0c6408c802f01ca28f41438e511f4a00d48ca85ab0ab2154c29e805f001a3ea480381fd1ff1017e82a8fed1ffe46b481e400d801a017c23940e58632462c76f83bb050e16aa05ad32f085e129c252849306de11c41c08133016a389485d86831faa160401a83fc816b4cbc21784a3016e0c8476f80ae80e319bc038877b0cda0dbc05a407182664cbc25384a509261dec1b783811faa06941fe86a3006b3e940178453048e4bdc0de80e5006a46ec3d687b1233a1cb4088807101da3e8a01acfed202200d47e340e5a0063ffc7fe90331f5102d68c5860503c21a8c1dd83b91dbe0acc706409d8c6600ea04cc01b09e6056c27984550e021a8417a847106ba46641bc842f0a361a9c36840638d120274016401b8c46006c031831b0cfa14342798583099e0fdc95881fe80471ad40ee802280d30bfc8db40638a1a006c0a0809906de018c53090ef265e11c424984a3085e19e42488293015e01a40cc851b077249442604069881a13a4279870506d61fc403480bd07ea1b9c17c81951452288c5169009145d02be1b780af1ba1018e04c836f0a1a006c17984f3265e11c424980e50832018c0cc81010b420a542aa824680c7026400d8141265e10c41b7847101ca1064877840d0ca210bc25184930702143427981e70e0a0dac1bb84d909f61f5c8458063200a02f405a82330a7a07fc0348191264a06dc0be81f920aa3f4c0c6902083f307e435583b714e907fe179861081cb4cbc217836f147a02be2a482328133006c27484f30132298421281ff0cea19e405784cf01ca146c248818106f641f20ffc4f300360504530842509d2403405784cf01ca0fa4248806506f635aa057ca610a1a2a842b540998a1a2a842798099081a109424480af0fae1c142f5908b0b2a41b204cc50d1542006c27987ab23f2026424487d7211616940cc810106c1026600d900d0a1a2a840a084e909e643bc8fc84890fae422c2d284cf033204041f48099015207fc1fb802d06f611d42519175239602f47908555072a43e21fbc4e9023e10c47a4847526420fdc80d45a58e0a17ac8338595a2b21a921bbca2306ee28ba286c50d0035164628d8abf030115ae27987050a9710948fc90608a1b19b4179874108e20d741bd8610832b13640ca44efa2ea11d21b0c7ab099e1aec36982f309e6079c33a86790b420a5428d853d0aaa091c1b7842523f2417c82e905b0b6a15ac2e64247947a0ee421241ff885e11d41bd802d048e4c82080c5d50a1a1302072c4cf05e6054c2fe84c10a3616840e1401b958a006c08080e50036040421484cf0d66047c2798595251a0f1c027837922c90406548801b0f5604041b081ff02821dec87784ef23f218920ffc4cf0ce21a040ff43618f5643bc548854b06e60d84539454b852e04063d590ef02022a840a0850b8c3e028a0fcca8509022a02080c7ab21de2a4400d84f306e61f7c38f814103f2152c080850b0d2e43bc1b987df0e3e1f5408983b1143d152e28283730cae29d41b0c2d3239907e654887ab21de14143288665003504060898a6880371eac0fc810100362abc552840f06c229e45658ab708fe05048b984f4803704040fc87ab00360d8418084d7213e152c55a8a7715460b4c23f802a8a9716442a582d909ae2f948e684fb081e2a6c25b8a6c8b230b6402dc30123bd006e08084d70f56427c54681f91516103c27d87d72116018c00d805a8a972a9c23f8a9889df289423f8a2883f32b1402d8101152207e43bd4377945228842c88a1e83f319443399145105e1c7c0fc8a770cbe2a1a0fcd145105e1c7c2804101852e016a031ca8f152a12dc535405b8f56016c1b0805b09e61bfc3d5909f154205048b984f90fae1f7c845871f00c6073c08081f904fe45642f5906c82032a4c2978ac680b7016c17984ef09923dfc5af856102620ddc8c7860d02024c842a5437789922d7c248863106ee04042d2806889df1eac0a084ef06de16e2355c481151e2ad41e88a708b7316e434946a58b7a2b1a349cac909022ada2dcc0a3213e16e2277c7ab028245cc27986ff213e13e43ea87d7104a422c03181cf075e1944080835d092217ac277449185e608fc308435d89264a5a0e7ca9715962b240e78ab683f34cec53d8501150d016e3d5805b03f23dfc7b48b5f0ac20dbc1ae41f9817a1eac84f849103f116f653a84b7156513be352906c89230dbc02dc0bd0f56427c02d81f906c33dfc7b4930316bd07e6550814122e613e43ea87d7210e422c0318fe71cf22a5a031ca29144628b40e78a2e80b702f402d80631efe2d7c8c7847080c71eac877814100c6028c277820b152e2b2c56483d114f1028e51484811459018e8b985eb09e61bfc83684f922b21f5454985bd1591) (ReplayFast.packedGroup 6 0xfee20f8e70840f189c01d405d80ce146c103820503c201740c3803a87ef103c6b443f5904a139c8da83af094638f21edca1107f229421e9c1231e910ee618285f4873b131424a437785e21492010d1d900410d86375856e857313b415c433988ee0ce21afc6b709a5036e17f80da866b003455c430f85fe0d7a118c2e5242d05de17d846882331bac0bb4105820a04642c3823085570bf418082ff170109d617e82ff16f909be16a802a84b31d4482b420189660802123c3b10fa9080616c802a83df12d416b802a838320a43ab8686832f0c340cb41b189ce13ba0cbc36f09ce421c412813b017a04148ba85ed0db211d20bbc633032d04968488607036a36cc04680890b8a171c19a410f883e041202fc6eb00bd02c61b7841f06ed00de27383f5244d00868c581ee801b003401b826f051e0a64142829d01620d8401040b186220774174810101620c440ee817722ca0aac723404f8852131c027410180060fdc16540e1945a4cec51040a3829a470201bc0a307fa139c01b8c4b25cd00de13780a3001a0ff412c810109ce0a148dc9331006e0494070410187fa2902070c4f30b6247e42129063038240b2051c3fd04de028c22a800d05d2323c1878c8f189609d40d88470814709bc051825907fa2904006814d2382051c14782010202142c34940a384de0ff40068147029a038487f831509d21b9c1fd845708e60dbc8e0828f07b608041ce932f1b8a0ee412380a3081a043c04284d909f60f4c3eb4457948628fc50184571472095c6fd8a3688e70a3c08044579486291451f8a1914060b9426c82ac88ab13a487f87f087b71a540de43d38e9a2d742888a7682330dbc93281188733436c1ed820282330dbc273810506fe45d408c41bf839606fc818436185560a1423887c9079e0b46872839880430c440ee82e922fa0f4c2c58361051e0a14723845108e200847bd8df305a10e561ca847087ff156c12f439988e20e648b243fd853200321fdc3150ced0cee18784ba834707748608f0903460cec06b43f78b8615e21fac6b307e909d6273847108da19a413a858f094e2da21fac4c725190e2e35a838a87e310a428a43b98aa63aaa1bac3750b0211c2078c2c501e201721d4c3bb076a155c40e439d86de139c1dd8bed1baa487a1cac42f0d050e16273812486ff0dbc863437789ce10142019229078e161c8b643618d6e1a6c30c43599b661afc16f8b0a86773bbc01d431997a236cc56d43138a3e4982155c3ff06fd09be196800c84b30a7400642239ff60812100cfd3037e40ba08cd3430c0902e6103855f040102c62528efb05a102b625a847f0b4501c61d4839d1f69017e11282bd008619b402f40638bfa0e1202fc7fd0ca60aaa006c00d152101666a284811a5900d62798b908037131c111401985f60bf452d400d803613cc0ad80df00b201c4056865109e6006c0068019238209fc01a8703034216cc02f8aa114fa172a02fc50520da2adc564861b159500d603884f3003600340ad8059015a08fc27591c10c5619c401a846d00be02c418c403586f600d403140ad89e6006c0ad800d047e4664238842f06f60de402f806280e313cc00d815b001a016412c80ac80b3016400684f3052e046400d84f3001a056c275842908da0a5c35a80b900e21c120c4c58d0b020eea05ac3590ac20cea02cc26f09e6006c0ad800d016a037c02c40b582b6109405a836f265e1c14381831308e2124c2178edf0cf2164202cc26f003613cc0ad800d00b202d40ad870303121b6c1abc36f1479016613784f30036056c00681e7154247e4830870304fe062440f86db2056417c02c8fc88633115c562425988aa056a00cc15b098a10a409084eb0d1a10a48cc90e9246a006412c41198e061f44214932f023215aa137c2970019036e18082fb172d02de246843e815b15c406d80b7015a08fc03140b78ae208fc058829304de0c843828583016e19e433a823307ea1a6c79940b584fe02d217cc4cb0301091e5098481141d07fe0ae821083fb120401541f997362e0c7508ad2834b12cc25a8b24833312d42578b1a831b34cc65e8ea1164d05f66898b191d4232ba087c2f5092610bc36685e321bd02ee0ee810e81330ad46e440138faa169a006c01b09e600342148013013202ec1b7854102b502ee2738001024a02ec08cca9f09062b0205cc0b707fe15c204cc4f30e061c148c0807102b5013e027844a807f0bd4263842909ce19d433c86db0a3617a401f407185ea131c21484e7024215c425683c707f6240433a86790a3600fe02786d08027003400d84f3007e01c4009815a80e3006c279815b000210a42798121017247e421280bb23322a7c351906307523f3201fc4f3001a006c10c838f0e020bd4327400d803613cc01f809900e2056c1b7854108e210bc218800d0b9601342c3805f0161003600680b480e313cc01f80990e060dbc038840d08e21b6c51e4071803600fc2798099269a1c0c1b7848900e211c204cc01b007e0264080caa1017606842f5906d22b2284c5598a751dc62b1a05dc4f30a9501c6328867d00e10266279801b02b600fc27987031542000400d81890ca21b6c33e867500e2122420691f9147a00d405d40718fae1f643ef874d0e361c7c038809901cb28347508a6a81330264750866314d1026650492d1142501c65478a0f0cc6)) (q (ReplayFast.packedGroup 6 0x11c217cc163040e09a46b84091812217ec2e985d90c5a057419b42b9828a2f220dcc35507c505c61788637071905961e081b8812302442fd865d0c7a17fc19b40d98dd63b1c0b286350efe0ad4159911d0ba601cc01d86e30afe1ab2049c09301b21b140b8421181da03e423541ff868e42cc0d585e7186506e601784e7083606e4324802106f60ae20e1c2110ba617640ff82950c5e070a108c4cb2296024417c863f0bfe084212ec0f50a89054e17884e909961acc1e0841b035e00bc06680d1014200b47f583e306da174c0248153052a097437486c3217906be27484cb0d660f0420d92230c9200bc0dd837b01420f9c1b68233052a10bc0d7838a84d313b406a826886630c7c3758ec7066205b415a835702ba0d1c01d43578dd6189c88e43318a5217fc2b240938ba6176404942b981423faa122c6cd21be156c06c4171881605c412242a3863e13a415186e90bfe17e417c806b0bb2070c0ff42a385ee133c33a86790b4207fc1a3826b8bb20be2134c6030c99081e19183cb0061078615e82c5048201d20c0c145170900c60188d708193034401640319a7e052c0a28031019204b45e48b4f05ae30641178c6704d2340c6df8e971b26104c3c7412d8b0e327a064c14b028a00c40648181033e2f245a78d0305ae0a7c26f812d1b410616235813a83030c040a58c6707ba2d3a096c33102590326018829f029605144ee8bc9169e327c2a58da080ff0bd40ee8203215a0c7c35a8b2b030a01fc2ff85f9019212640c041ad8dd606b20eac4c70da205c40f085c08233107c1b78179075219e408c4179883e0dbc914851480bf107c1ab403f88521252018cd3f028a052c01f805f169e369425e814502963dcc986826b179209d464f8da30546340c0bc8d930062081c6d04031897a0d94804803103aa0f5c66a8d810b86185c042823f085211340ef8bb90a3105e66d186af05ae1f8408687570e9a14941168085183205e466a8237041d0a8e6d1874f1b420d9413f8cd484d705143828bc91b46023c6c98207840e0a5c66a42079dc60e3c6c0408f85160a8a02fc05f1a862c7c1a18c4080bf39d45a785811b4a0dac87284bd0e0216044678d0300be0d0c6d1405f98d22dac630877d0eaa1f8201fcd3f011e081c2b7826b1b4a139c02f803f00c60ae46c08da11a06095c66a8dfb02a61b8433a82950a36447a0a9c5f702a608cc14a81c285730bd409a85d502fd00fe9868d03193e198c3c8874d007e36047508cd50526161a0efc1df0791046633a85ef0a362afa01fc4e7098e10a401f83f10896407c2b086c30c5a0de41198119007509ae2b7808f040e051451a83dd18cd04661e3881880870894336804302320acc35692370d95081e69f820721fe3692103c56f05160514381843904fe2f246c08cd5018b3a848529168811f023c062814b028a2d3c13584791b4a06b63fe82f5035a0ae429b82bd06c2447c10386ca86c3124c2ea851b0d8e0d8430a44799b2605146d08bc91a060c9c2a68d810fa23352135cd9318ce2f2423c8d0282c7319c1158c9e818b023c062874f1b490316047856f1b26031417a8da11b4a036428f85211bf605fc66a84271b0103166338da521ca15e2047c08f0dd63692047c1450e06058c047930d04d62e7c6a08d3519d231fc08686590fc215343ac8cb70f060a4c0628bfa84d7058c0a2814b04d6364c0a28bc905470ee4681426b95b22d145a88b1109ba043432c826b05460c3a047c14b028a023c5cf8c411a6a2c7c67484799f220fe2047c14b028a023c51a83d7169d023e23c8c41011e2c7a23ccb4f011e2dac63083b91871058e2b881630e0634fc98681450ade0b5c292874d0f224d7c19282fd16f5058e38185710ade058c69f4427884e11e411a4163828a4c3404682d702c60a1c2c3c22d1831058e4858b7b1932137417f935f061e1e3c084908708d6205a0b0c16102c61ca22b8c571029605145a7858718822dac17f83d68b0f0b841fc874d0f2234fc9af8bc88b03319c2bccc9f045634fa2b8c56f011e319a2b7c14b169d0c7630e82df063910de180843725d115ae33589108abf3bfc297426997b21912096c4df05fe195c1059311017a20ac41782210f061c7c0c8812d04d1094617282508aab0ec43a5454b897a0c041eb808d0112167413c878f210e209428bcdbb0a2d152626f81968a830b548c2453d9dee044a292c4bd2209145e7418e79075e03b406086570a8914561d48dd08a1b10bc02e450b8cae145a1ffc15f1a09082697b8208873f410482d839f1f950da61c383b306d105e61768179214630c411182c507fd072607681c88a0b18740ea4501823e0bcc01142bf8de20afa0b8c62d0c7a05c227ac1e3005913be8f7908e89d708ac5b640a981520fa20e2c1c5204105ce2ed86c30baa05cc122c24502e1067e0ee819e89a7292c1fc8a0c8983367c32a8cec89770eb456841ed834e0b645f2826303da36ca252c2d90602479428091af0f22209484585d12289096612c8e9680ef42a440d90871d0601dc73c4495898e4d2409a449180d6097a246c42f146511d67be847381ee03cc2354469862e458222bc0cb019e00b222ac2b31d1d043e06a810e880b0354059400f85ca12c4007437f822e3a4a0d8c47f09e9014e1b78309027602f4202837f00a606c2212cac3055e29421fec36f07e9) (q (ReplayFast.packedGroup 6 0x3b401980fd0e7a1d0c08892e5035e164454b933b152514fe55c844f0a7e286c25984af0b15164626c82ff1f6200aa2c7c28f01a114fe26a8a1b09f21f543eb908721161f842c78ce519de33b429f8c368b1f0bfc1008a868a3f0a3c06f827f0b1e43945b2851e8b1f0a3c27987048b1b2ffc2408bf88a430b545ed444f9afe2ed423b847d1b7e33ea0d9c451089e06ca28fca391476290c52382a514890bbe51591bd15890b9e17782e689a733f41d68d9088bb34a41d68ce288830eb41c98a84878b134c54643bf845e294a03ec11d09f21f5484387d7061a452486a8e791d0609cc2da85730cb61174220926300fa0efa0f1c4d522f609a455c40cb9a6e36fc6a44097961a0e5461b408383c6032c1e28097010513d6211912e889f163c23843b397a62e4c99d8bce870f0354026426b8a3e148413543838782113a035c1e500d50da674387d684370e1c1b483b30706086a0dfc1bf1bc907160e28fd288db13d4723439585c212d40944353872a11b20dcc1dd05da3152068c4f306a503360868bc2814313141e080d1019a02840dc802c8b1736446df8cfc88131ad427684088af715ec83b4587a6720fe22c0c66f0b59109684581c087b7003421290bf07b5138e50a84e3141d15fe2bc8d87090635622bcc48108fe35922b8c1c9027115be2408b5489c728142718a128acb0a3c05a454b979e12045db453b8d6a0fca0c4c2e50311128e527848114a511e625a84af15a90d0659e847f165d02d614b80b4835f12cc2578d888327135c5e94171883605c2057c53b083e128c05741199646120458d40b58a7a02d469b822d0526305205ac53d023211e40a580b5032606bc1a0854b0aca120c14983c88acb4cc41168293180d158600083848a970b5c18484d90a6e36ac6c3823122d114de26c8481090635648d783d5a10e04ec1a7c0bd07f50d0626c8b5716aa0b6415682cf89062cf49988b2e835f0c2426c81ef04022d5a0c9c53d09b2351c6a28b2105ca0ab4696819309064cc468b419385ca12cc4b283090313136483b937109f214dc3eb417981860b3c1f9417186de01341da80d1019a0d3a05ac1190a7a11e40a580b502e2006c0c98d8708fe35941b7841f07760ed42ab829302f206242d5419380361204149822d182105c618484d903de08b41498ae682cb12d42578b3c816b046429e84790296351459080b50902006c69640b5896a0c2426c937109f202f43eb874d02ca348c00d83fb07f234b468b8c43068202d468b8d4504fe0a4c6758c8f0b622ff40c985972051059627386b3099606bc0b2411985f22f0417c853d08f2052c27981190e0a2e8417e8bcf15b62f4425a84a517a643fc5c9866320121dcc70b8795176e1e34214817109064cbc5d44171810a170c24483d5176213141a2415381860b3c1c2411985f214f423c814b003605c417e84eb179e2edc56d848102a62ec408c85cf17a504665e7801b176e1204257827f1726198c70b8795010a1e341498489081e04645d4415389e6054a0b8c2f91741054e0a9817089d713ac5d045459a5a10fc6a2453d8a2a31ca29bc74d0391084626c8211087d14d699d8e831cf2015c12e4529821a0c3a292c2ff09b211dc100451985b213648e68420842312d417f84d90faa1f5c843874d04210d3e1a7802c89ff116464d421189fa04ec27f82112209145614b84c1851e1304650451385fe133e26c81ee89830be42608b7d09b212cc267890d19022c0417f82d9235e0ab484384fd027607243a685348393015c0e48128899f052c53144c1851e133a083c4d9210e13f409d8e1704f2041c26044f7881a065a12ec2e1230e021c094803904b9133e26784f7194211f464d44f785f22df426c8a630296320458082ff03dd133e17c8b7d1946006c34884f7099e052c6408ca50b9e2c0227bc01b0d22006c27b8c8d04fe136427c87df0e3e133c0a58c8118ee198c58044f782a6133e006884e898300e423542498c2609221f3c47d07cd0be60a2814705f22a4225ec7d7067112e6857847d08f6346224cc4c10a2512561d68cea88f30cd4427438b88fa0e2a1f8c47708fa2cfa17cc14505f10f9e23b8cce87c708b457343d788fa120459d43c9845a30721d2c22b15ed0e5e2118290868f000411e42f9872e0be452c41718996177c0b842f9872e0d1c0a08b0105f20cd423e834b0fbe1c7c331827f18ed0d1e1a38ca1072f29cc1a382f9001a2ae426a814123820e5c27c87df0e3e08b45208a110cc60e8e13e8a82872f2ae41c6c47d15810e2e32a90d486c312d42578b3e86af08ac52943558d3213da1a3c29714e50cde1168a4085f30c8c42742b99f1a0d7c34d4243848601c615c8071073d0ae61cb83a3074a3ee2121d1a31f91082635980b3201e033c1c4412d825a34fa0b1d07b0411041620f81048063058c10381550061002600492a0840f029c2ef84cb068907fe12192fa82c7058c0aa8d3e83d7108c3ee41638572319c17c81631a06052c5a78da503fe33546df8d930036360425c830105aa3a5c70b878f03d6098a0ffc53d1b4212a46c982d51d2e1e443a68ea1072236020b1c16301be319c0ff827d045e30620ffcbc9040e35c40b182f91b4a319c66a814b169e0b540ff828b1b4107fe26f854f02262fac6c9878f0f2217b484388250e9a39e41d78ea1017a19446c091b903fe) (ReplayFast.packedGroup 6 0x1f8469b42319a7604346774201988a30dc0ce8c3e83cb421c83c91ae83c70c14675419d88fa06720e2cb9517ae0eb45e241c3860a36fc08684851a65001614b8004830b067455940cd85fe41dc08683e0800b00140a5816a808b164c6a5400581be00145b68297008a0014635848118b9011e023856d0199057e186838a808b001457b829709b212d427c87df0e3e45a400282411885001606f800515b60a5c022411987f21d345e987d70599011606f80050a96037c0028479008a09fc1d940458232037c002804502be09fc5c9415f81be0bec0f783dd09aa057c0f18bae82bf070c5d84119800a007e06f82411741001600f8005052e057a083ca17169a0fec5994005852e007c00281071b0e362c285827f19f1041e00f8005030a12046d6810704fe342a083c9e9096a0bfc16a820d020e191200fc01f167a0a5c257801f000a0a3c593811916464cec13f8b0c803f007c69681551561007e14b801f090201640aa8ac0803f001406f801f158205546a2401f896a07140aa8d49061a4cec1c5801e838b136425a84f90fae1d343ea8825210e2b1443282ef0a69007e26c84b509f21f5c3a682e1023a4dc483b805704ba07144bb4005852e007c002815f967a12bc2b7810f85fe0b540af4005852e090400f8b1b003e011414b8005023212040aa8a12800b12bc14b84d909f21f5c3a6800502aa2c8200fc045052e043c17f801f030a361c23e8d79038606f61ee8d6e803f043c17f8045052e13640c2848108ee007c2bc8d9b038635cc1fc83d50e95061617f82e1096a057e26c802a821f0a5c087815f02aa34b20afc1e5151d043e0228c29008a043c0aa84d90a8a1f548438045021e05540af81851a7209fc3f08cec830b055469b827f064e33aa0afc4b50fae1d348a680f5230e022c1fc87d5210e043c0aa84d9041a09fc0e18ce312a60c140c28138821f1364087874d0fae10fc8fd8ab9093e2b02087c297000b001414683c51526070c13f8ab9064e29ea022c10f008a043c57b815f021e06f462e84d90462433a0dec10f14a20554621415f98da043e06f81bd15b606f4087909701be0804137815f0fae0dcc5e9426f81be06f41008a2b01be0d0c1348bb0840306f406f8bd0838b1ac413941bd838a2d5c0e2810f212e2b0c6c4815509b213e43eb874d230e022c8a687d5210e083407a829704de06f4100426f89b213e43ef871f045e307c33182871a1908066a7897101f90716087909709b20714508815516420bfc10041c589b213e43eb815fa1160b8c35f874d0285043e06f81c515b6071406f8bd1038a037c5db80df038a0d0c240847708fe28ac1378bc1175218ac087841f06de057c5f6426f976a2eb41c38baa838b07141688a15168211dc23f8b4b04de2cc2168c2d1038a28440aa8b2106822d6459e8477168e15041c38b3685a30a5c0e284d9037a138a151c3f107ae2d22137c0d507f5071614b81c484db2aa45628a9f08320c342a1426b9a4211dc68f41c5a69a071406a8dab090211f42418d5b07f635f20e2c1c506860904170823f01aa09ac17f85371b0e35cc0b8857884d70fec7fb424182aa07961468004838b0b8426c81c51b0e11dc6cd41c5855a11f46bc41bd82aa03420c5c29702d5057e1dd855702bd05ae14980048263136427c87d7023a1abc17282ad04e60622088c0d116e503f6741846b1cf103360238c6480eb059427c406b896612d457d405188ee11f46c3404788ee11f462f404581be2db2019c4f3035e2ae200fc3230069001613f828f01be13cc173815b000a00cc11f801b003e0114023858d1fee09fc14784f30e060442023c045000a00cc00d80fd147e1204521404581be0a3c13f84f305ce056c0028033047e007c023801b008a29ec0288a9700d634bc99d90fb04d639140c58703038901ae26c81d108261f52028cc0117f241c45ff404581be0a3c13f84f305ce056c0028033047e007c023801b01b601140288a57045e0efc8388a4e80a313640b584f900561f5416a841317c5011602884d902d609bc5ed401f87d20c7c151801f036601d406b8603201a011410f867900d60ada03ac31f1c8e11b411082c503ca01142ff8490808f0a3c06f8a1a80670a3c27980df02b6001413f8ab900661a14098844f1436011c03a81bd1b7e03346a641bd99ca33c4257849904d904c6279860e80670a3c55c83e904fe037c2798033143604c40d7c47d157504c655c8131201a194453d8305021a15ea0cec305021a0aa4245907682632ae4023807580a20bfc26a810d20ee0c3c25782d5149d01461178a48808f011c5f98bff064e2fe2023c4d502d60bfc83b802b021a1482019c31f1cfa19041bb844d058a090402383df0aba460c03a4005851e13cc06f815b185609fc28f858f006636c426480050262014423e819d19da36fc6a6419d88fa0efa098c28f1435014655c84292662030c321400584960a3c27980df02b600cc219858f0dfe147c093827f041a3f4c7f7900300a2001439e8797143604c47bf850f038904c63428ab920de043422f905508a206748174033851e13cc2c786ff0a3e037c0ad82e704fe14fc019811101fa3fda088c4e7265e0dbc249842f05a211c41a981311c4a172c1ba86a9008a06f207ec22f094500ce06f824b051e09fc2c7853f08a613cc37f815b024e3f4c7f7900300a2))))) (q (q (q (ReplayFast.packedGroup 6 0x4212fc005199a144c23f8477000a330c0268cd282cb0b5c0fb410784ba05940838af308ee11fc57a804d15dd041e08382690105041e59e825d02ca097c0e484d9095e13ec206847f08ee0bfc26c80690f1e209408391450dae19442f6849d168d07263ef871f0cbe08bc0e4425f800a2c1423b847f160e0134581416582ca061212ec097000a2e1c0f18bb71d4202dc3a6879116da197c1178b6317260a245e7423589d62df2100cea1185d07ae1fc83951a3e03ec65841e595a62e0c5cd8ee3016e2e940ba8ba283c7025c56d416582ca073617f84d905a600aa0e4c1c9050e0f820e4c26515bd069e0428510825f0484278835f0642069c31c8355025d069e09083aa834b197c544419b8a9e2aaa0c5ca95010e2a1a0c4ca17141228342a78a12830b00145854097828a051c04b412388f63592088cd0d1ea233aa081c7910cbd03b631a81eb069a108c61385d9088d02de750874d0fae120405b8234812f037c4274087875a1d4432f40378e061b3486f855b006d020e1d28b0080d7106c0508047824610b420440338082172403e401f892a2c9a002c2970066092c00282f9003e14541158ba102aa092c00282f9003e28aa019c111003f007c12580050aca011c23e80830a2a052c1ab8d44803f092c0028565008e11f404180330a2a007c229809700d62b041158087164501ae23e806a810f12e41a183971a4901ae1158d4a808f020c019824b000a145402384b300d6052c52a822b152901ae02380830066092c0028515034a08ac035408382aa092c0028565071a053404181552381020e0aa824b000a159428a801f029a00cc219827f061241dc0868a87010621140c440338496001428a801f0aca0a3c019814b010e011c04b822b08fa09fc22984b919da1fcc27787e0812f092c0028565010e011c23e8c6a810f092c019814b051e09fc00285150aca114c25a810304562bac0ce8af8808f092c00f803302960a3c13f80050a2a0c24219856509aa114c9b884f920ee02fc3ea87d7021a421c3a6804704562c3404b9187011603b2023c033029609fc0438aea80670a3c12580050aca1454019822b008e0674549404784fe29ea019c24b000a1594019819d14a500ce13f8a48803f011c125800505f2145400f8033030a052c5678ad2830b00cc00f824b000a0be450e40338496001417c801f008e062a00fc24b000a011c00f814b03361454019822b164100ce1258005008e007c0a5851503360e94576401f849600142b284530066092c00285150aca066c13f801f095e0614540401f861241dc00f810d045629ea0cdc1550496001428a8565008e053413f84530546020c24584af06c20aa45874083861241dc0868a0a808f092c00282f9008e145427581550105011e13f8046831f46f46a24047808e020c12580050aca14540c7847d08ee05541158d2e831f011c12580050a2a0c2404184b50aca4dc41a59077017a1f5c086874d07f2461c115808502aa338c0b5c41b01d5011e12580050aca114c023827f010f092c00285650a2a0c2425a9077021a30ea041c24b000a159426a82f9010e020c08882e1145a28a41568a2e8107021c12580050aca145413f8309096a020c5428d0d028711f4098408784fe092c002856505f214540438a2a8223092c00282f916d9021e25a8309003e020c542838b010e343c265822b02ce29ea043c4b5227a1f5c8428a7e810712d422984f3021a067455d9076803f0c24229804720ee04345244005852e021c06f816b000a052c56d400584fe020c002816b003e021c06f84b502962e4c33187910e9a422c0a183188107001400f84b50646021c06f8b7116de12940884005803e001413f801b1cfa1f4432082f1098e1acc0b5832309e60a4c041418b829a2b6a00fc01f010f0a5c043417788ba34820aec74d0519021e13f8086819f36ac89e8d9c810f021c0bb8293049600140c5814b0866057483c818f019e1e3c3c890870e9a066c1f087e1168d066e0d38d0d077236720c7c087049600140c5814b02ba41e417f8177086601ac63681e5033613f4157818f15f244f457a418f85fe136414691ae82bb05dc14980050316055427986b3098e0bc432087d11cfa020e0418702819f08bc573866317ed020e18f844d0896143c2ae849b094e10ac15b825f02ba1ba473382770bca128404187cf019e063a0cdc7df0e3e45a457b408784fe05dc002818b0296055426c8201020612d4043825d09f613e4137840d09720d0c1488d25227a3482081cb23161a067458e408789e6062c0aa80050fa21c0c73e864105e2131c0bb82010526052c26c808709f212e4226844b0fe6143c253842b039a0adc0cd900c810f1f548438087161a1f8458e40878fae1d343ea908709b210cc12582e1025604a4045808703c603b609d813900ae03b4081873d08c624e4086895c82ef0a4c12580050316052c219801b04fe09cc83c817703920abc0d38265845e2b9a0d3c4b305fe13640d3828d04c90abe3a68791219d07261178c1e82ef41e417f84d9086601ac0f284fd027631b457b8c3b11e20724852817684e7092c002818b0296055400d81a5085213642198c431a8e0b8c139881b1042421c38e8ceb16420c1409c828da10e1abc08e813b02c20722139d18d055e185c91a8d2284df34ec89e8d4a84bb1f54843824199d6) (ReplayFast.packedGroup 6 0x131405f80a1000207fc0238385019633aa035c093096a016400880bd012e00145d08cb9011634b40358a9081173a8405b874b1a8a421c0ba8e791a9101ae265806b0115028620d80a081171acc1c280bd01aa106c05f80f901424dc4216808b0971041626c84b5032a13ec18487d70e9a03b207cc30d06123212076c53d1d4231ea05fc41b0a3a0282049cb2100b3025c279815b00b2004404984d9017a0bfc09d90870f1e45a2058cea11775024e008809701aa08d202cc09700b20862041cb15096e2c3a02cc01101aa020a008c09709e600440ad40338d6211ec019404da00a085489840139992120c65f40118022004c02684d9016201645908c431902348c25a830906860fe46a3874b0e9a421c41287d7027213e427d840f1a2e4cc469b847d0fc211646a28ceb075e10046a440598162004c0088059164203b469b853b0ac2106c0a94059802213141e580b1009a1364009800500b212d427c87d50fae421c3a6908b017e461c04285b700020e1420d834506da34dc2e187e106b233ac6a385d30126136427c87d5104a3524010808b031d02fe26c84b509f21f5c3a6800511c230bc61285111efa0c2401c937120ee002605f80088043499c01091748163013426c80130022016425a80b1188603e4691834307f2351c3a5874d210e20943eb84fb081e345c9988d3708fa351461480c51a9103e60768d371cc60d1a076c47d08f6351468b80ed072e351a07bc47b1a3a36fc67040b180b212d402684d9002613e43eb874d0162036662183f91a4502c61348013009a083402c84b509b213e43eb874d0faa421c0028cb912ca35242888f7d01ee03cc07e408b8c6a48d202cc0131641013604b8ba100270044002804d00b213640458083096a02c461a8c2d002631bc06c8c5701f2318c21c93311876313432f840f042d03e623e83b918d630ec144822d17c1036606c853b18c5036623e847b18d6313406c839718d9004e61684b509b21554882808501f2315c0828c63266218ec0098c4c820b11ec626841f01d503e62f981288163004402680590116020c17f80f9016208ac1ee8c9081631ad4058823d030902c626283b908360f0427681bb0806101c2fe80b108f6041408c40f981f208ac6528c9107f21d2c84388250c7613f427f914481f303e40c28e6301f20d1c0c2c22b193503e623d841b01f2054e1a68383076a00849338e5e81f308ac64440b1869a02c2045c059020e03e402c84d9009a004400284f315ee2c2c59b81c9096213ec2078b2f26622d1c23e8b5501162d6480690e50dd6233c3288f7707c104a60008c4d08f60fcc63140f981f2041c02c41238232366c2418d5e823311f4091411587a2359a083c2d705fe10ea082c28b19e903e61348af700b201340088b590116054c5a3408b88fa36fc5aa83e10512099202cc04d0022025c0028b8716da2b6c02c8bb107f21d343c8822f0cbe2d8c1438b9280b301645e8839700022ea423d808a80b31acc02c808b870a2f0202cc47d08f62f3c0768ba8809b01340088059096a12c459b405980b2025c0028b8703c62db45d8811907f21d343c887d70cbe0d2c5c984391781013602680f900b2022a07cc4b5010502c61c183bd0aa23e22045c04d012e08d2026c011009a016425984b516ae1acc0028b0b04d215d45ac8b470a9e021c5aa828b07c1016626c84f9039a00140b28b0a809b025c56d85cf04d22f4a021ccaf196a065c65e4011802234b4008808b009a03e423f8477020e348c6218d3700b2345c1a180b1020a010c6a340f9809a00440cc80970251013600880971a5a03e423f84771a6e013468b40f98332001408a8d2d09b213e43eb874d000a2c847508cb88117004404b808b030a34b40cc800508ee2c8407c874d0fae2e8426c84fb081a34dc02c81c1264e35220c2c08b0022066404b80051742136427c87d70e9a061458d81eb187906160088199012e022c094cba109b213e43eb874d000a2c8407cc1eb0401022e008808b1a5903d68438825018b0b04741408b8116004404b847f08ee03d407c84d9090211dc10680051972310c02c82db1d423b8c3a58d47210e0cc46a4830d1cf2031474140f997320e1c5ce40f588ee11fc58c83871639022e10680110332025c0028107022a136427c87d50fae421c3a680f51966255c61e85111efa022c079812881eb00440cc8005012e045426c84f90fae1d343ea9087020e08347508c2f12360e548c380f501f204a607e8269031904565cd81f903ca1d3499687d703a1041e0088b20818f12d424340c5904a015c08e86b10dae1b542b980c70e520314131823b0e91031e0ec81db018d031608e86b104c61ca411c81148023097426c8011166a041c09480c518ae3174750874d0fae0ce42be8c6307f63132062c25d0022041c17f81bd020e2cd4062812882571e448b44129800a30d426c800502ca13e427d840d198e33341a183f9045611dc2408cdd0e9a14f46698cdb0382127c66f410795ee2cd40c281cd09b2072427d840d167a0d0423b8e71168d004612e810704be00440628c5c80230974083851304be0044094822b192d04a64dd82d7096a0bfc26c820d26be1e3c3c890870e9a13f409d812908e604aa008c4b507960bfc26c8ea108ee11fc3a5874d210e1e443eb822b09fa04ec32f84fb00ae10443db880d0e86)) (q (ReplayFast.packedGroup 6 0x14ec7c685f3168e170c597835908f604fa0b7cb3d00de12dc5a38821005e1e341a0842082a7051456d807f02522d5c1e88b5516b2054c580829f07c5054e1e88b550966136416991cd09f610340a98b37081e03545978e7102db05cc5a34153881a032c0538b288253051456d807f019604a42588207166d04a617f84d905a6032c09481ad16aa02ac0a9802b059e2d1a094c2ff09b22d640948b01009a081c2068b37081e2cbc0b682a7168d05b616982ff09b214a405583e116aa0a241f1412989b20b4c0ee801d166e473427d840d081e03542028b2f07c239c42948b4680bb049402e407f80fe2c2c0948b5705b205bc087816d021e13640b9c28b0a520f820b7c07f02522d5c25980cb02de2d54252930d16b105be14b8b0a82532c2c0658207166e04a4087829702db2d540ce827f07c104a60658129000608245ac83e11b7e2d1c149823f0036115c59e83e11b7e2d1c25884d908261f540b684fb165e1034738416385ea131c122817305ea075203fc14515b5000e35a831f02522cac03f84570b86176c0f08003213103fe07f8162819f0fdc6bb406180c2033a023c4c5008d03e617f80f88253027c0dc41218496130205dc12101750496333848c8023079c008410f84961592077c0ef049104261258514812b02540ef40fb85fa16ba06cc303041d033e16282768197004406c8a50812f04243a6908b024901de0848124806f3a2403b401181f6036400280970196065c067810f02de00dc55c8011029a0f6c554403788fa00dc09481e9155905be5638343155503ee06c801101f6032c0cb810f02de131c0b384b5158a0c349988ab907162b02067c197096a043c07d816f03364cc420c85f3052202148c3874d0fae033a0cdc0fb098a03640658197096a043c0b784d90022059c99885f3010a461c3a5874d0fae13e455c847d01ea2b220ccc385024505be06c8a9f0196065c06c84d9000a05bc08784b514e62b042418719215105be06c8199158603ec00884c702ce004406580d9032e05bc26c84b51582120c27c87d5104a2b1482b8283150505be07d84c700220bac06c8005262e29cc2d880d900222b040b78a40833303ec0088f5101b22b0a0cbc011029a0364508416f82de165c1969022831f4cc45e040cb81b2032a0c5c2dd017d03ee07d80d9156103ee008814d021e036407d8ac1016e284207dc00514e502fe25780fb017d061653a91bd14f105d656e84bb15ad04a650f803714dd043e14e801081b3055400840bf89b20da427c40af822e49b201bc4d90962161a008c037017e0044528402f89d20dbc13380ae802304a401780d909620b5405f8011021e2b040a9848315624cc454f416d881e1a3a0a9c2ff09b207f209fc13f104102ae26a80aa827f1e34210413d85fa2dfa008c02f096204a4008814b157203641c6810e825302fc14f9224805f00bc05f8aa88217066c53740cd896244f2062cdbf01870a2c54140ab88fa00aa04ecd131a3632bc21284b6813736fc032c28b19d500be0178037817e2a42017c02f017e2942017c011023e01940618065006e00bc06c84d9017e004404b80051572027404d8ab9071a0bfc26c84cd023e13cc27c848909161034560819d081202ac53b8a87236e0c6c3c78583210e1efc328813b08c202f41b191748157047c276835f07820bdc1f4837d081614ca032c02f01b202fc04e84d9158210fc5584037805e036405f8011000a00dc08f80ab018612cc17f84d9018a206c41088230f1a1c7c21084fb00ca13dc55040c589661aec2de84a5039d02ae26c8ab9013a026e1c68420806f004408f80370186036416a8645017e03640178ab9013a004401b84f3210e209406680c5237a11042448ac703fe10341f4809b015608ac53240cd81b202fc55c87e1005e0274008803709e62b245658a89253a0fa40ff840d0136299c055c2c302161c0c17b87d30ba605fa04ec2d503ed00de01780d905aa02fc00884cd023e025c00284f3013a07dc055878f019a2ad41e082f7006d033626c84af03a212ac55084f70d2502ae17f84d9000a0194055843f158102ae0898a70813b0b5455c809d03ee0ce204ecab3156e153c5384065a36e29e2019c28b067d00be0198065071e02fc0178ac3096602fc008800514e62ac431083eb244a0a2419f4065817e03640198011005e2b0c2598ab90a4a2ac4093809709e6019423d80cd119e213a019c02f01b2136416a80bf0796004408f8097013a02ac0618ab9025212cc019806587822a7c20c83830f4e397c2f981c70ab6431424d8064825302fc0178ac28157027401780d9017e0f2c0558ac3157213640028a731562146425b847f1036209413640ab817e00bc04e800501560014539811980de2ac2055ca770516062a04ec0bf158901be2818338805f004409e82f70d6602fc266811915720f04273809d0cde01bc01785d302da1a643bd8471027e0dec05590d28233004409e80d9017e2ac42578477021d036605f80cb812e28aa04ec6b30782133408f84e70cde12b4037842f013901961998064817f052c0084093997632d40ce8caa811734c405b8d4a80d7353c6998ee3197901666598cbd19760c342bb40118126016400880bd012e01ac54880d517421364640830902761d5c3a680d880d7024c02c8011012e00140358ba11972351c7718d2d1522) (q (ReplayFast.packedGroup 6 0x43c00a853d061211f49b880bd033a004c20f80eb096a043c89e87d70e9a0214882812280f3013400a853d061201fc00984b500f202bc65a9331196612041a79370815f0c2405a40798612004c20f807f096a11f489e93710fae02f43a680eb010a441465c404d82aa00540a28ba10a7a05140578b86802b055400a8013009a01e41848013083e01fc05b810701f612d423e913d26e21f5c05e874d034e03aa03cc08902aa01e2044c10700fd01e603f80b7019631ec9988c7d033a07a463a81631905014e40d8821210e1c7409d83710a2100560aa807f0026051405b813100fe02dc026814505ba12d40658015227a1f7c38f807900a62e8203ccb7516f2058c089405385fa02aa00ac07f096a051489e81e9002a2e92026c155002601fc06584f30e0601e4044853d0266043c65c84b505ae337c26c84a5009a337429c840d19a60bd4029413381f201fc09984b5071644f43ef871f032d022603c80f9011202d403f80b7002603ee69693311a6d02d621e807e811301e407c807f096a02241c58d4880f301e40a2853d027e02d407d82ab06162e9a09fc145170d03ee0a2807f096a0e2c5e9408985ba12d40554079811204fc03c830b01f504fe0a282aa811301fc05b801301120514098c18f176d04565e39331177903ee0a28b74811301fc16e84b5071602ac03cc145174d01a625a80cb071601a49988bed0382022c97b8b5c80d334ec4ae8036809f2e242528b8a8027032c009930d0112359403c807f0112013c0aa80690a7a045423e80fa822b0c2425a81311acd01a608a8d16809f055403c8089009e345c03480fb821e330a034c07f096a44f43ef871f01f5013e03f8079011204fc68b8079061201fc16e84d90112004c25a806901561e5401588c90f1a02f427d840d1abe06ec67b8379009e15fa09fc2dd09b212d447f8c7905fe01a43c8830f1c2e23243a68474827b05743c84079811201e2090c30505fe33b2044c01301964c340aa807f096a022409e813f049602d4090847b061241dc0868d451a1609f41e4413f8112351403f813d0112336c09f8dab0b3e3b8c0b784651b0e054c0bc8d9a827f01fc09e84d90112004c25a80cb02ca11fc09f8d0b0cbe081c3ca81532039059609e82ff099e01fa09fc1631b0d04f604480cf828a2f3a044c089049602d4090807f08ca1f7c38f80cf033a03ec091c27f19d503ee8b4807e819f05145d080af828a08b41498b628113120c03f8145011202bc2898cb900fe12d424184d909f21f5c84580ce815f2e845e88275027e2e1a044c48300fe02242898cb900fe120c05780890a26004c03f80b7096a120c26c84f90fb21c6c6758d2d033a34dc27684292372158c07d4089815e051403f80890fbe1c7c0898ba08113120c0658489081e0222089c663172502be00980af022632e403f80cb016e058c696411380fe12d424184d902ca13e2057c145170e004c03f80cb016e058c5db40158fbe1c7c3eb908b215204f48db401382aa004c6b480131aca13cc3818013015e032c0a2807f096a345c5d482d704b212941808cf51ace082400a40af82aa004c6b480131aca004c86484f30e0601fc25a80cb015e0e2c0878015896a0e2c4c58d17198600dc00a8d6703423542057c01300f305145d4401382aa004c6d68013028a01fc2418d490a262f4a009c1550025011626b84b50a59006e26b84b5015d004e009801b00fe135c00084b51a8a0b5c8e684f909f6048c2bf857502a5006e009848309ae032c0a2807f096a4cec27c87d50fae1f7c845871f0036011403c830d17b204c46864079974212945e8401b80fe12d426b80cb028a13e43ef871f0fae1d343ea8825210e4cec1068113061a2f6474191bd1cf2251c67580791a020844656801b19f1044e5d083b3022608245c3401382aa004a07dc4c7089502261038bb0802702246d68089002601fc24181451a9212d415580fb02da04c46d740fb855604fc0f784d917a10226009807f011205146a28001096a2f3c0cd81990a7a03ec09183850afd06660cd8001096a328406380fb0332361a0cdc1530335022626b807f096a120c27c87d50372051429e83b1011106e624184b509ae13e43ef871f0fae422c08980cfa152351a009c0131b5a032c27987030342004c067848309121f7c38f8145032f352403f82d705560c92009c0cb09e61c0c0d0807f002605140a984b5179e35140268ca082a7103c6b9401389ae032c2798703034201fc25a8483028a13e43ea87d7104a1d3404480f920ee4dc48de810f00f2004c65c4079904a421c35884b502360b742888f7d02c201e401c80f3032d022626b84f90fbe1c7c3ea88251742054c1c98565170d005628584b507160b5c26b86b10236044c70b8279061e23243c78089011a03cc02b921b02c200520b6cb8b02da1354087419b89ae12d402684fb0b3e329a009c53d096a013407d840f08f6043c00941978a2e11aa0b9cbd716ee2e2a022c14500fe120c85480451a9e01a45eb40458196051403f84b5022601145ec8ba482db2e9c15581ee82a70aac8db40458226011209fd1b7212a4c8a03fc15500fd032604a80c8825310c4997407f82962c8403f82d3028a2b6c26c812916ae0f445aa8153027e2cdc0b7840f165e00bc0b6416f896613641698660827f0f445aa84b309b2092c06580a702de) (ReplayFast.packedGroup 6 0xb9435784d902361f543eb90870e9a03b46fc81b5061200e40b08139001204ea014c2071a8d004e2df84f88003032c00780a7009e01fc00a80031dd600a400083850836011c6a484d9096a0a2c03684f901ee34da007c04f00fe000c007801300e601a4035802f00ca01fc001800f002a013c14587d700ae1d347508297197101ae14b806a80e7032c001804f035a3524034c013001e013c00a84d900fe12d4034807309f201dc3a58d2d06723a840878cb880ef0ff407a8d3680e71f5441283fd00e5019669683391a6d004e001800f009e005426c807f096a032c21980130516015c27d8d4700421d5c1a48d2280af1f54843802181f61f846754013835a107c010400f809e005426c806500ae003c229810f0112004a007c07f002a1364027806500ae003c84380690481015e02b804f0006032c0d68d4880af0194027801500f2015c229810f00ee10340e0809d2116103c2cd407788a6043c26c8013802632e202bc0790da60194027801509b201fc0018057001e421c4128e83051608c40bb840f0692345425e8d12801f12d43ea800f04d613e202bc079002a0c34032804f09b201fc25a84fb020a093c3bb87d50fae15cc843874d21163a0c02b8d471a46259403b8d3680f30054186804f09b201fc00184b501960bd404484fb049e01e43ea865109ce0fd420b87410cde0dec28640899a46103c68b4079809e005426c807f096a13ec3ea882500d201ce24a8d3680d30a2c001406580fe000c00a804f00d213640398d231a92003c843838f1a6e1f84032407380fe000c00a804f00d2136425a830d1902348c6a389651a2e003c20790870c7613ec0ca824f0eee04e469b87d7018215cc04b400f896a1f5400784fa80db0c343ea87d7210e209409d8139263a02f411885ed1de6499c128400f801e103c68d4069819606b41c88d49013634da029c12902e1013e0448014808f13b4053841b098a3e34023836d0bae028403992230bfa08cc15c82c71d61008617a91230c6a131c226844b06a210b406480208053108c1a6839d09ea0f946138629074100560a28015174100760ee801c802b032c02980d500b2005402980d501964c340a28029009e0fec8bd404f80fe12d406a841f01d60214882875310461d343eb80cb03ba051408d84fb09f2013c5e886af21221df45db8ee3086a170c19c8b87091e42041e692f717da2eba027c07f096a032c986806c8053032c029930d028a064c0658053028a013c00a807f261a12d427d87d70fbe1c7c03480290b3a05ca014c7d70e9a01fc01480b080d301fc25a80cb0006051402784fb080a0a5c5c387df0e3e1f5c3a68ea10cbe2e3a00ac0cb00a6035400a8059814e05aa00ac0cb00a64c340a2800300fe10cc02c84d509ae45ec08a841507220a5c5cb8bd71716005408140598196014c03f80d5261a051425a8059083e03ac04291050e9a1e442ce8bd280b301fc06581dd000612d402784fb0fae005400e8bd080a705145d08003028a2df4116829f16c5013e5d8840f175100a603f81451dc62eda00ac0cb211600545ae401d85ea18d41cc844c802b424486d88308027345c6a381b11a59000e03f84b50196004c00a8003003a107c98680d501d60554042802904fe0a4c73485ed1a8a44143a58825263a36b2014c155003a351403f8003003a05540148121087900a60658013083e005406a80eb013e05549868095003a000c0ee807f062e08740d4802d03fe016465d80b51a9900760aa80cb002a4c3402c8d490196005402782930052004c20f80d51cd217b407580a705da007402c807f0006014c5f488291d1e0fec118404f803a00a402c800309b201fc0658015002612d420f80d501d6029c049804f061a01a202cc07f020e000a029c4b5061a0e2c82b84d919de338c6738413001d013e6a78cf121520c140294029803a01fc00180cb002a077418b827f020e00a40ff804f081a033a027c4d9096a13ec02287d7197a42d46a7402980d600a46598481003500a625a837f011500760658015261a032c00a81dd003a0bd400984f300f2013c3818059012637ec7068293083e0354734881d0051024e03f80af000501660278079000601fc0658015096a082405980bd020e0162027c07901960bd403f8003002a004c27984c70c1e1c0c86f85d502fe013c0839331012502be66f8cb90a1632b203cc07f000602dc0838d2d0026032c00a82f509e6131c38190df0d9a176c2ea862d02fe107c06a83fe809f077418b819f016606ac87e80e70752087a001c155028a2f3c0658015261a032c00a8145009e000c5d280af17060bb403f8ba704fe2e3482b8e8f1051000e0658015028a02bc0278b8309e6000c104932d174e2e3482b882d0f1a183c21f8b9a809f032c00a930d00f201fc05780cb002a051425a804f05da09fc05f8663172e12945ca40bf8f1e1e444128e8f02e6415c5ca40af828a2e8400a80cb261a01e403f80b7019600540a281dd002612d405780bf062e07fc20f80cf81aa03ac10e81a900cd02fe16e80db0a0a2f5c12c8b94815f2ef42528bba80f3032c00a930d0196005403f8145002612d4036c41f01aa101407580db00d900560aa80151a8a01fc03c80af061210f205ac2dd1a5e02fc7508bb30a921d2a057c015194101e600a80ce809b0b74426401582aa01fc25a804d00f2)))) (q (q (ReplayFast.packedGroup 6 0x48438825002a403c0c28a1e80af00140008a79159228c4234819d1511010e0018025829a009402b8ab91582153c548402580ae2ae4125800115922a5c0a0806505a6009402c8a30802b110400a4005800a000c531402180060112002c04300420144185800301960cd48e0838b000a0be45488ac1010e030a030c00100062a5a02ec00116b101460018028808f000455b8a17003300647504043828e0012010c141000b000c002401d803a0a045c6401d970601bc5cd400f800212d42578b42800b28ac00e81090612043c002824b0086008455885670f8e0a5c0074021800200845624043821e0004562810906122aa4258838b008500861238338803b298c5398045005200746df804715060a2c01040478612011c1c58ac10196166477587ab15222ac40638a10808f01948e0402b85a6016a00eca6300ae2ae400e830900562b0414e805715720c240158ac109b22a4416c8529018500ae259800103d20e2c53c401d94c600745618ac100562a447a88057157229cc558847703160534508402b80ae2ae40148dbf045a2a0c1448a4080530004562401d94c600a40518309003900a634580571572000407c8a91004a12c400e402582162aba00ec057157200041c58ac4802b4094511400f805228aa000c00f004a0014566801d000213cc0ad800f000a009435a811f0526403c00a800503ba0c7c00e80d1201a180c2b54015801e001401286b5023e0c7c5958501003a000400682ed052e02a406b8014801f000c0074015a01a180c00a40258006003c14b8024801f003c5394025801e009417c8a2a804b003c17c801d019600940158a7314c20862014cac3158200a4508402b81960cd40158047096212cc6ba402b8196017419a4025819601840078025096a00ac3d58b0a805700ac8e04025866a0034007853d004a0bf4539856700a241dc13f91dc80c3003c065833500c212d42588cc71ae6284413f819d067d018600780cb066a011c02ec7d5210e1f84539804d84fe2a0a015ca610009003e02e80250196003c566806100d200ac035812f0196003c00e8001066a13545548a6305fa013427d834905161e4432f8a8280d7007400080cb066a0464034402b803a00040158a1080d3032c00781ad003a000456140618196003c0d6802b212e04bc59c405d80060174015c0030282032c515800d1572135401282d30a5200cc0074025800601a2007c003001d008e5918d2f01963a8419a80198e9a12f2007cac10006032c012800f00ae2ae403482d30056008c8e080ab02c62b3400c400f8006011423e84d5005601d43ef871f00c200ac06591b705fa008c566800e80c300ac00e8d2d016e2c82015c1410047000c02e8065019600940118057157211f426a806905a6018451384b100560bec0b18a2080c3015c55c82d305fe067405584b102c629fa011c0cb00ae2ae423e84d500d20b4c012805d0c9600ac13a82f7023e008c0ee831f201a180c030821e80d3007454840658f56032a02ec01d0431016617f84b10155015e00680ca809f03945474025803a0004065800d00422ae200ec00301960074566801d019600341748ec3201a180c01283cf020201840114047a27a2b02012c1dd05d20c5435a84ed067a403430180dd079e0f0c0d1835b004a02042ee807a80432b0c0f48ac0803b000c023801d0b0a008400e80cb066a059c263828f07ce28241a587d5210e008417c8b87066a1f841428a828043000c0104047808e0072010c14d142200740108047835a032a010c0030042011619a80ca8043135425a801d02ce131c02884f90fae1d347508ab0803b051c0a680cb003a008414e8003001a2ae429e81e91941008600e80cb0042000c0068ab9008a0a3c5044045800607a414e8a128043032c001800d157228ac184802114e600a4021c297158100a625981428043000c0f4829d158100760018ac2802b0184250401388a613cc0d740119562095c541400f94ca297c2138a0680131f84086811d05a608dc06c400382aa0006065800101aa0164065800101aa4c34004804f002a136403f84b509e6000c3808d49001e107c0758e71010a351c017832a801f032c0ee8089008a003c1598d311a4e346c07f91f08007032c001800101aa4c34004804f002a136403f84b5080a00441c0841f01d60214738802f09f20a5c26c84b50faa1f5c3a685111956070c021401180220a5c0014011802a136403f84b5009e032c0018001011213ec3eb874d0faa101417a930d00120774106812702fa0634186824f008a194415e8011015a32ac0e18cb50cde1d041fa837b00b900463eb874d0faa421c25a89571a3e32cc2888f7d01e6023407e400f83ba136425a84fb008a11543eb400981960004027801500fe10cc98680d50012107c0758085001e06d46a4874b210e2f64010400f809e351c0658001261a013c6a480cb0002101400480030866013c00a81111b7e03ea004c0cb0002035402c80cb0006000498681dd009e005426c807f096a022400e84fb1a921f543eb804517b2421c31d82b31d1e4222000c04f002a136403f84b50022003c1e580010026014c014800909f200be69684771a6d00a603f8015009e004c00080cb001e081c029841b014e12d4641915b061210749b840138196003c00083cb009e005426c807f096a004401480130013) (q (ReplayFast.packedGroup 6 0xe2037c0a70596106c15c869b00dd00e620d80a701d60354018870502f217ac03980011fc2419c7ec8ff5036e00e4037869b0ad20de42f8905880df029c03783e4804b01d40a5841b014e055401584e700a60b2c01885230a560d7c01285eb0e0a01cc2d4907320ce3f641d38044804b01d40a580a702aa00ac35b82cb085e0094333835c80a701d40a5805302aa00aa03ac0a702d603540aa8293000101be22291f4807f00c403740278852130c35984e1004e04d401f84ad0b7605a414a817f014a162480f4001800204b2018c001006101ce0008506807b000401e407180022772037c0011b4501b60008d9280d7000463340698002304a032c00116c101860008bf480bb00045fd405b80022b9202cc0011831015e0008d0280a300046d0404f8002358a023c0011b4901160008d608087000466040418002056466a403b888620a41d78651089100860108a72806b154c80b4033863e41a2015c0011a7e006e0008157003605145a78d93011e2f22014c001165a3b8c6ab40238002055c0a2801b1792364c6d28dbf0516340a00ec0011791006e00080230002006c0ab803119a22d1400e8d968037006c0ab8145000200c40148033006a00ac0008a350a0900d60008a351ee60b545a98ad916221abc30e8367046e09543c04033805200bc019800100620a1c1178c1a8067000485488230e3e45a45e4402f80022d3a015cbcb0a9a341a014c00119a9006e000801b0047055c6d0401da152208c38f9169028a2efa00dc001003600740ab8da2803b008400e802302ae051400090a910461c7c8b48b6b179a14149868afc804700040ab8b4e804300040ab8cd4803f0bfc25f82d722d20c3c09e878e803b000400d8157003a368400083010a9e2d142828d96803b00041808cd1124e335c66c8b090caa136c9748437105220b43a6875b03020b9425f83010ae2082a00dc00102ae00c200cc24300e200641cf839b208d00661d39118802b000469f4013823a0b7c3578237056204da007c00119fd00360008c9e800b053c001cabd0003001406f800100060a3c0194001800629cc0018001001a00a456180cb000a00d47568147145500360098a108003000c000829d00290006001801900a20004010808715050006007800100a2006400280cb0042003401784c70c6a006c05d80ef0895006e53d8dbf14450066001828b002b00041c68020801f0004010847d15250006001800f008e001400080cb004200340ee801506961f544128019003a0c4400d8117009d0076010801506961f544128019075a007200cc01500420d2c3ea8825210e032c00680010032006c68887e1009d006600a802106961f7c38f8018802b008426a800501960774009801f00460c4400a84b309f21f544128117075a051c5684023803e008426a8013004612cc27c87d5104a0eb41f04023964a021c58a401f804213540098001162e2d6c25984f90faa1f7c843871f0fc2197c56e401b800a0cd4174832f069500560098b56801f003c01480150046001418880cb0042077400f834b00361f5441283ad028e288200fcf510042051c00f40238052005401084d70026470427c87d5104a0eb4505801d8b9e29ea00ac0050052003c065802105ea077400e84b506961f5c3a68511010a005414580cb000a00841a587d503ba0bd418b84c7000213cc38186cd21be18b428d81ab044e008c2a780df1459008e00280df14450076142801c803f004c8e08a1302be280200ec021002600041458188803300040d28060802b434416580b90baa0cec01d81ab0c020f3a007c013000a000400790970032005426b84f90faa1f5c3ef88250e9a1c7c00e82dd0042144475083ad010a134c06580410b8616748688ce4803b004c0079097002a135c27c87d721161f54412801901060eb401040198026003c84b801509ae13e43eb874d00323a8416e801f00b6007200fc00501960774009909709ae13e43eb831705d2006c747814717750076009800f212e005426b84f90fae1d3400c80211d420b7484586b1000a098402183cb1a62010485490910a8e008c03e80df0039006600a800f0026425c015801300320a1458d401980260a6c1428b24802b003c0008015004200646c54015802600045a18b5b00de0082007c043001e01140108015010e007c00c8cf8803f021c1f04015800a007c25a801906961f543eb88250e9a0eb42888ce5010a0054065401f89ae015c00f87d480af004c03a401f800a032c0ee845300260004412801f0622045c0a38174808b00140218057006900ce0098218801f0114009800f09aa13e43eb874d0086001406582f503ba177c01990830a21015e17580cb03ba42ac2ef82871b29013e0a381c48087004c59a80430056004c59a804309ae13e43eb874d008e013c14e8005019607740098b3509ae13e43ea8311022e051c0704047850a00d600980350009010e0098047004100ce009805c804b0f0490840158bbe4342009c003002605045158029004236fc01940138006004c012814d0042050400a8065213e2b0423e86550d3e0e2a00ac005019605040ee82f30042047c0008a7915962b2454b805703e60b24003867a8027000c021814d05ee1acc08f8005000213cc065802103ba050415d8057002a1f54009860f14de033453a4013802643bc1b94015800a) (ReplayFast.packedGroup 5 0x43fc01380108013000c54882ff002e00145088009158214142a6842715862a0c55886ed00aa2944427809107ba2aa2004c0051422000c272801703e21bc45418f771f36194455886e500660acc531800b00121abc56140178032007c5628017158200840028a110a16013200fc00302b2053c5488a11004a000c0108159003e005c56084c30dda0bc428490df0c8218bc2938ab115060c9c55c884f0053000c37680630a3500960078ac2803f00640018021004a007c56140258986093200fc01f0005005e01080030dee2b0c00b8a91003f053c0078a1080332a4400bc1590005003e00c82ff001e000c771850515622b0400b8ac509ca3904541865f07721e442218ab8803312fc172802102561d3484581b521221afc04281f50c2e170c528929523ce0cdc531400f8006003c56286f5152204ac001800f158a1bc456084bf0dea2a441b2908b234e2ac42218ab909ba007a007c6bb0006003c37d801715623b8c0108a910032294491281ed07450066176852f0abe1e3c1d88a62802f000c01d80c51571003e3698ac3097e000c37e8ac1001e2ac401d8ab9063a36fc0268040801f0b9477191f70042206c412827b26122a0a003c007001e05540a5802a801f0514003803102960a4c14b827f051e1c1400c800f037e005c06a8000802f16c420f8329002d003e147827f052e0a4c003814b028a006400783292419003e018870500024c34007868520ea072c7ed401980d2016c03280610772017200bc5ab103a3412003c15509ce009404a8031000e005c0228035003203a4102809906264c8401680390446178480b82b30a6207ec1e3932900a600a48dc4039812a156c2ae844d04360dec029402d8aa609c401e401989ce02540758cf7013e0de41bd802d086200e423790130032154c35185a8806b00c40128007002e055427380d501c6081404c831326420324025855d20f6088c2f0901723720acc298802980521c145b38683050e0002014c29f0001005e1b7841f1ce2017c1dd80e3006a0812003c017000e04a420f80c91ce1001e00b80070296139c01280950062436c0228029043600641bd83ed01d2116c01683d3047e10c4990835d01e20ad405c80428053074c2ac803c802f001c00b8183030e05ec024802917da00f400c8044807b16042d84029871205540a584e7004a00c4073841f00520de41f683ef0b5a010c8dc835d0c1600f414581b30442000201ec073007a1c14839404388ce134422686090d3a191a014c4e708e24b9c90c821b009e00a4021405380ce00b410283d9009500e6218932101e20ad4101402580a601d40a581550056139c012806f0cde))) (q (ReplayFast.packedGroup 4 0x34c035800f003900360038603001300440044007801a005c003802105260a3c000400780320a6400a822b000d0066125800302aa0a8200bc00d053e016411480068023011c01f800300ae051400e8011053a0a3c028802102a23a240174011808e005401f82d9028a007426f800300ae0c1c152832500a21e3c14f8412801700fc001805702aa05140a58015003a00bc00480170022002c0234017802a0644001805721c6323c23882930ca20edc010401180120554018836a8013051400e8155002a000c02b806d07720022007c2ed0abd002e0f68007800e01aa001c003050a0054005804700e20074002803f04fe0a2c01080510296008c0178453006d002e00582850029002e0028031064609fc145870521fe052c00d400382920514001400782ae001a004c157029600ba002c0051456052400140058006056400b80031522002456280051422002c560854f0426125c55c865108922ac2005c00b158600145088009158a1ac454882ff002e000c1458a8309522ae412d8ab11eae185c007930714a1003e11b825280170014508800f1521002600b800309ca002455c800b15820afc336814f1422213c0088ac31dc646e4558401180061bc411282b3057a130c092802921bd002e0048ab915220bfc00b8003000a28442828ac30dda) (q (ReplayFast.packedGroup 1 0x3400586af000e034c1108009003a02f418f8305043e075c3948013103601b4854932700a100060a5800d00160a4c147801500b200bc01f8001045e) (ReplayFast.packedGroup 0 0xa055c002800300ae00040108237007e052c01782e50236)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35976 : (runProg 6 (evenMask 217) (s35976,get4 s35976 0) p35976).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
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
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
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
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h56 h64 h76 h80 h92 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35976 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3825,(R (R Z7381 u75 75) u108 108),(R u1 Z3 1)⟩,⟨(R Z1142 u88 88),(R Z4751 u8 8),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2024 103),Z5372,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u103 Z2832 103),Z6052,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u65 Z232 65),Z4142,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u92 Z1443 92),(R Z4842 u8 8),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2254,(R (R Z5538 u56 56) u120 120),Z2254,Z2254⟩,⟨Z3046,(R (R Z6268 u75 75) u108 108),Z3046,Z3046⟩⟩,⟨⟨(R Z482 u12 12),Z4382,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u29 Z1557 29),(R (R Z5111 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u80 Z2470 80),(R (R Z5694 u56 56) u120 120),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3314 u120 120),Z6564,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z924,Z4556,Z924,Z924⟩,⟨Z1818,Z5234,Z1818,Z1818⟩,⟨(R u113 Z2603 113),(R (R Z5843 u56 56) u120 120),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3574,Z6684,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3878,(R (R Z7551 u64 64) u108 108),(R u65 Z25 65)⟩,⟨(R Z1197 u88 88),(R Z4772 u8 8),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2065 103),(R (R Z5414 u56 56) u120 120),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2965,(R Z6098 u64 64),Z2965,Z2965⟩⟩,⟨⟨Z286,Z4182,Z286,Z286⟩,⟨(R u92 Z1461 92),(R Z4865 u8 8),(R u92 Z1461 92),(R u92 Z1461 92)⟩,⟨(R u109 Z2321 109),(R (R Z5581 u56 56) u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u92 Z3085 92),(R Z6374 u108 108),(R u92 Z3085 92),(R u92 Z3085 92)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4432,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1595 93),(R (R Z5144 u56 56) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2507 113),Z5719,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3341,Z6594,Z3341,Z3341⟩⟩,⟨⟨Z968,Z4600,Z968,Z968⟩,⟨Z1834,(R (R Z5264 u56 56) u120 120),Z1834,Z1834⟩,⟨(R Z2653 u56 56),(R (R Z5863 u56 56) u120 120),(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3637,(R (R (R Z6757 u68 68) u74 74) u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3998 u8 8),Z7742,(R u1 Z44 1)⟩,⟨(R u93 Z1287 93),(R (R (R Z4795 u8 8) u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2157,Z5459,Z2157,Z2157⟩,⟨Z2991,Z6154,Z2991,Z2991⟩⟩,⟨⟨Z317,(R (R Z4239 u56 56) u120 120),Z317,Z317⟩,⟨(R u93 Z1491 93),(R (R (R Z4898 u8 8) u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2356 109),Z5612,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3183,Z6416,Z3183,Z3183⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4487,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1723,Z5176,Z1723,Z1723⟩,⟨(R u49 Z2524 49),Z5744,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3417,(R Z6627 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u24 Z996 24),Z4663,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5299 u56 56) u120 120),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2731,(R Z5974 u68 68),Z2731,Z2731⟩,⟨Z3719,(R (R Z6849 u68 68) u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4030 u8 8),(R (R Z7802 u64 64) u108 108),(R u1 Z104 1)⟩,⟨Z1360,(R Z4820 u8 8),Z1360,Z1360⟩,⟨Z2210,Z5494,Z2210,Z2210⟩,⟨Z3021,(R Z6212 u74 74),Z3021,Z3021⟩⟩,⟨⟨Z347,Z4325,Z347,Z347⟩,⟨(R u29 Z1508 29),Z5074,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2409 109),Z5653,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3258,(R Z6448 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4531,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1763,Z5203,Z1763,Z1763⟩,⟨(R u113 Z2556 113),(R (R Z5779 u56 56) u120 120),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3489,Z6654,Z3489,Z3489⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4695 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1971,(R (R Z5323 u56 56) u120 120),Z1971,Z1971⟩,⟨(R Z2781 u120 120),(R Z6014 u68 68),(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3765,(R Z7035 u64 64),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3852,Z7493,(R u1 Z7 1)⟩,⟨Z1146,(R Z4755 u8 8),Z1146,Z1146⟩,⟨(R u103 Z2028 103),Z5379,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u113 Z2921 113),Z6070,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z256,Z4156,Z256,Z256⟩,⟨(R u92 Z1448 92),(R Z4848 u8 8),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u45 Z2297 45),(R (R Z5547 u56 56) u120 120),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3050,(R Z6278 u75 75),Z3050,Z3050⟩⟩,⟨⟨Z525,Z4395,Z525,Z525⟩,⟨(R u29 Z1567 29),Z5122,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u80 Z2481 80),Z5701,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3318,Z6570,Z3318,Z3318⟩⟩,⟨⟨Z931,Z4568,Z931,Z931⟩,⟨Z1822,Z5245,Z1822,Z1822⟩,⟨(R u113 Z2613 113),(R (R Z5848 u56 56) u120 120),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3595,Z6690,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3882,Z7591,(R u65 Z30 65)⟩,⟨(R u24 Z1202 24),(R Z4777 u8 8),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u109 Z2110 109),Z5422,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2975,Z6120,Z2975,Z2975⟩⟩,⟨⟨Z290,Z4202,Z290,Z290⟩,⟨(R u29 Z1473 29),(R (R (R Z4872 u8 8) u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2325 109),Z5585,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u92 Z3093 92),Z6384,(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R Z694 u16 16),Z4450,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u80 Z1642 80),Z5148,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2511 113),Z5724,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3355,(R Z6600 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z979,(R (R Z4608 u56 56) u120 120),Z979,Z979⟩,⟨Z1838,(R (R Z5273 u56 56) u120 120),Z1838,Z1838⟩,⟨(R Z2675 u120 120),Z5867,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3644,(R (R (R Z6778 u64 64) u68 68) u75 75),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4004 u8 8),(R (R Z7753 u64 64) u108 108),(R u65 Z71 65)⟩,⟨Z1304,(R Z4801 u8 8),Z1304,Z1304⟩,⟨(R (R Z2184 u74 74) u108 108),Z5466,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z2995,(R Z6178 u74 74),Z2995,Z2995⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4248,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u93 Z1495 93),(R Z4902 u8 8),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2362 109),Z5622,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3205,(R Z6424 u108 108),Z3205,Z3205⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4498 u56 56) u120 120),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1736,Z5180,Z1736,Z1736⟩,⟨(R u49 Z2528 49),(R (R Z5749 u56 56) u120 120),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3430,(R Z6634 u108 108),Z3430,Z3430⟩⟩,⟨⟨Z1005,Z4671,Z1005,Z1005⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5303 u56 56) u120 120),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2752,(R Z5990 u68 68),Z2752,Z2752⟩,⟨Z3732,(R (R Z6856 u68 68) u108 108),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),(R (R (R Z4035 u8 8) u56 56) u120 120),(R Z7825 u108 108),(R (R Z139 u68 68) u75 75)⟩,⟨(R Z1382 u28 28),(R Z4826 u8 8),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2232,Z5501,Z2232,Z2232⟩,⟨Z3029,(R Z6222 u74 74),Z3029,Z3029⟩⟩,⟨⟨(R u80 Z394 80),Z4336,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u93 Z1528 93),Z5086,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2420 109),Z5658,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3263,Z6540,Z3263,Z3263⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4539 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1788 u39 39),Z5213,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2575,(R (R Z5785 u56 56) u120 120),Z2575,Z2575⟩,⟨Z3498,Z6662,Z3498,Z3498⟩⟩,⟨⟨(R u24 Z1096 24),(R (R Z4709 u56 56) u120 120),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1975,Z5331,Z1975,Z1975⟩,⟨Z2785,(R Z6022 u68 68),Z2785,Z2785⟩,⟨Z3793,(R Z7169 u64 64),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3860,(R Z7538 u64 64),(R u1 Z12 1)⟩,⟨(R u24 Z1154 24),(R (R (R Z4764 u8 8) u56 56) u120 120),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R Z5399 u56 56) u120 120),(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨(R u113 Z2934 113),Z6080,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z268 u8 8),Z4168,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u92 Z1452 92),(R (R (R Z4855 u8 8) u56 56) u120 120),(R u92 Z1452 92),(R u92 Z1452 92)⟩,⟨(R u109 Z2313 109),(R (R Z5555 u56 56) u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3060,Z6352,Z3060,Z3060⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4407 u56 56) u120 120),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1581 93),Z5133,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2493 49),Z5707,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3323,Z6578,Z3323,Z3323⟩⟩,⟨⟨Z936,Z4579,Z936,Z936⟩,⟨Z1826,Z5253,Z1826,Z1826⟩,⟨(R u113 Z2617 113),Z5852,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3615,(R Z6698 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3922,(R Z7622 u64 64),(R u1 Z36 1)⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),(R Z4783 u8 8),(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨(R u109 Z2122 109),Z5434,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2982,Z6136,Z2982,Z2982⟩⟩,⟨⟨Z294,Z4216,Z294,Z294⟩,⟨(R u29 Z1483 29),(R (R (R Z4885 u8 8) u56 56) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2331 45),Z5599,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6394,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z722 u74 74),Z4462,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5155,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2515 113),Z5736,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3373,Z6608,Z3373,Z3373⟩⟩,⟨⟨Z985,Z4620,Z985,Z985⟩,⟨Z1856,(R (R Z5281 u56 56) u120 120),Z1856,Z1856⟩,⟨(R Z2679 u120 120),Z5935,(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3651,(R (R Z6817 u64 64) u68 68),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4014 u8 8),(R Z7775 u64 64),(R u1 Z90 1)⟩,⟨Z1327,(R (R (R Z4809 u8 8) u56 56) u120 120),Z1327,Z1327⟩,⟨(R (R Z2188 u74 74) u108 108),Z5474,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z2999,(R Z6194 u74 74),Z2999,Z2999⟩⟩,⟨⟨(R u103 Z333 103),Z4261,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 Z1499 93),Z5061,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2381,Z5638,Z2381,Z2381⟩,⟨Z3209,Z6432,Z3209,Z3209⟩⟩,⟨⟨(R u80 Z817 80),Z4516,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨Z1753,Z5184,Z1753,Z1753⟩,⟨(R u49 Z2532 49),(R (R Z5757 u56 56) u120 120),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3456,(R Z6642 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u92 Z1024 92),(R (R Z4680 u56 56) u120 120),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1936,(R (R Z5308 u56 56) u120 120),Z1936,Z1936⟩,⟨(R Z2758 u56 56),(R Z5998 u68 68),(R Z2758 u56 56),(R Z2758 u56 56)⟩,⟨Z3741,(R (R Z6866 u68 68) u108 108),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4040 u8 8),Z7835,(R Z165 u12 12)⟩,⟨(R u92 Z1391 92),(R Z4831 u8 8),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R (R Z2239 u75 75) u108 108),Z5512,(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨Z3033,(R Z6238 u75 75),Z3033,Z3033⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R (R Z4353 u56 56) u120 120),(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u93 Z1533 93),Z5093,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2424 109),Z5662,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3296,Z6548,Z3296,Z3296⟩⟩,⟨⟨Z904,Z4545,Z904,Z904⟩,⟨(R u103 Z1797 103),Z5220,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2579 49),(R (R Z5807 u56 56) u120 120),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3505,(R Z6672 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R u24 Z1107 24),(R (R Z4715 u56 56) u120 120),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u103 Z2010 103),Z5343,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2809 u56 56),(R (R Z6028 u64 64) u68 68),(R Z2809 u56 56),(R Z2809 u56 56)⟩,⟨Z3800,(R Z7285 u74 74),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,Z7542,(R u65 Z20 65)⟩,⟨Z1186,(R Z4768 u8 8),Z1186,Z1186⟩,⟨(R u103 Z2057 103),(R (R Z5408 u56 56) u120 120),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2947,Z6088,Z2947,Z2947⟩⟩,⟨⟨Z281,(R (R Z4175 u56 56) u120 120),Z281,Z281⟩,⟨(R u92 (R u76 Z1456 76) 92),(R Z4859 u8 8),(R u92 (R u76 Z1456 76) 92),(R u92 (R u76 Z1456 76) 92)⟩,⟨(R u109 Z2317 109),Z5572,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3079,Z6368,Z3079,Z3079⟩⟩,⟨⟨Z618,Z4422,Z618,Z618⟩,⟨(R u93 Z1591 93),Z5138,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2498 49),Z5714,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3331,Z6586,Z3331,Z3331⟩⟩,⟨⟨Z959,Z4587,Z959,Z959⟩,⟨Z1830,Z5258,Z1830,Z1830⟩,⟨(R Z2649 u56 56),Z5856,(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3620,(R Z6708 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3984 u8 8),(R Z7734 u108 108),(R u1 Z40 1)⟩,⟨(R u29 Z1260 29),(R Z4787 u8 8),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2150,Z5449,Z2150,Z2150⟩,⟨Z2986,Z6146,Z2986,Z2986⟩⟩,⟨⟨Z298,Z4230,Z298,Z298⟩,⟨(R u93 Z1487 93),(R (R (R Z4890 u8 8) u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2336 45),(R (R Z5604 u56 56) u120 120),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6400 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z747 u16 16),Z4469,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5163,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2519 113),Z5740,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3385,Z6616,Z3385,Z3385⟩⟩,⟨⟨(R u24 Z990 24),Z4656,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R (R Z1868 u68 68) u108 108),Z5295,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u113 Z2708 113),(R Z5960 u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3691,(R Z6842 u68 68),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4024 u8 8),(R Z7795 u64 64),(R u1 Z100 1)⟩,⟨(R u92 Z1335 92),(R Z4813 u8 8),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2199,Z5478,Z2199,Z2199⟩,⟨Z3009,(R Z6202 u74 74),Z3009,Z3009⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4300 u56 56) u120 120),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1504 29),Z5068,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2386 45),Z5645,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3237,Z6440,Z3237,Z3237⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4526,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1759,(R (R Z5189 u56 56) u120 120),Z1759,Z1759⟩,⟨(R u113 Z2552 113),(R (R Z5770 u56 56) u120 120),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3463,(R Z6648 u108 108),Z3463,Z3463⟩⟩,⟨⟨(R u29 Z1050 29),Z4688,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1962,Z5313,Z1962,Z1962⟩,⟨Z2777,(R Z6006 u68 68),Z2777,Z2777⟩,⟨Z3760,(R (R Z6882 u64 64) u68 68),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4122,Z7846,(R u1 Z195 1)⟩,⟨(R Z1412 u75 75),(R Z4837 u8 8),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2245,Z5532,Z2245,Z2245⟩,⟨Z3042,(R Z6258 u75 75),Z3042,Z3042⟩⟩,⟨⟨Z477,Z4362,Z477,Z477⟩,⟨Z1553,Z5099,Z1553,Z1553⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5689 u56 56) u120 120),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3303,Z6556,Z3303,Z3303⟩⟩,⟨⟨Z920,Z4550,Z920,Z920⟩,⟨(R u103 Z1808 103),Z5228,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2589 49),(R (R Z5839 u56 56) u120 120),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3547,Z6680,Z3547,Z3547⟩⟩,⟨⟨Z1127,(R (R Z4720 u56 56) u120 120),Z1127,Z1127⟩,⟨(R u103 Z2016 103),Z5366,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2828,(R Z6038 u75 75),Z2828,Z2828⟩,⟨Z3816,(R (R Z7319 u64 64) u75 75),Z3816,Z3816⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3843,(R (R (R Z7382 u64 64) u75 75) u108 108),(R u1 Z4 1)⟩,⟨(R Z1143 u88 88),(R Z4752 u8 8),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2025 103),Z5373,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u103 Z2833 103),Z6062,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z244,Z4144,Z244,Z244⟩,⟨(R u92 Z1444 92),(R (R (R Z4845 u8 8) u56 56) u120 120),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨Z2259,Z5540,Z2259,Z2259⟩,⟨Z3047,(R Z6270 u75 75),Z3047,Z3047⟩⟩,⟨⟨(R Z483 u12 12),Z4383,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1564 29),Z5117,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u80 Z2471 80),(R (R Z5698 u56 56) u120 120),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R Z3315 u120 120),(R Z6566 u64 64),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z926,Z4563,Z926,Z926⟩,⟨Z1819,Z5236,Z1819,Z1819⟩,⟨(R u113 Z2604 113),Z5844,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3575,(R Z6686 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3879,(R Z7556 u64 64),(R u65 Z26 65)⟩,⟨(R Z1198 u88 88),(R Z4773 u8 8),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2069,Z5419,Z2069,Z2069⟩,⟨Z2967,(R Z6106 u75 75),Z2967,Z2967⟩⟩,⟨⟨Z287,Z4184,Z287,Z287⟩,⟨(R u29 Z1469 29),(R Z4866 u8 8),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2322 109),(R (R Z5582 u56 56) u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u92 Z3087 92),Z6378,(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4442,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1606,Z5145,Z1606,Z1606⟩,⟨(R u113 Z2508 113),(R (R Z5721 u56 56) u120 120),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3351,Z6596,Z3351,Z3351⟩⟩,⟨⟨Z969,Z4602,Z969,Z969⟩,⟨Z1835,Z5265,Z1835,Z1835⟩,⟨(R Z2654 u56 56),(R (R Z5864 u56 56) u120 120),(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3639,(R (R (R Z6763 u64 64) u68 68) u74 74),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4000 u8 8),Z7746,(R u1 Z45 1)⟩,⟨(R u93 Z1292 93),(R Z4796 u8 8),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2159,(R (R Z5460 u56 56) u120 120),Z2159,Z2159⟩,⟨Z2992,Z6156,Z2992,Z2992⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4240 u56 56) u120 120),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1492 93),(R (R (R Z4899 u8 8) u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2358 109),(R (R Z5613 u56 56) u120 120),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3195,Z6418,Z3195,Z3195⟩⟩,⟨⟨(R u80 Z806 80),Z4491,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1733,Z5177,Z1733,Z1733⟩,⟨(R u49 Z2525 49),Z5745,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3422,(R Z6628 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z999,Z4664,Z999,Z999⟩,⟨(R u109 Z1905 109),Z5300,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2734,(R Z5976 u68 68),Z2734,Z2734⟩,⟨Z3724,(R Z6850 u68 68),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4032 u8 8),(R Z7807 u64 64),(R u65 Z126 65)⟩,⟨Z1376,(R (R (R Z4822 u8 8) u56 56) u120 120),Z1376,Z1376⟩,⟨Z2211,(R (R Z5495 u56 56) u120 120),Z2211,Z2211⟩,⟨Z3023,(R Z6214 u74 74),Z3023,Z3023⟩⟩,⟨⟨(R u80 Z381 80),Z4326,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u29 Z1509 29),Z5079,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5654,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3259,Z6534,Z3259,Z3259⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4534,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1765,(R (R Z5204 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u113 Z2557 113),Z5781,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3491,Z6656,Z3491,Z3491⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4696 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1972,Z5326,Z1972,Z1972⟩,⟨(R Z2782 u120 120),(R Z6016 u68 68),(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3767,Z7087,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3854,(R Z7500 u64 64),(R u1 Z8 1)⟩,⟨(R Z1147 u88 88),(R Z4756 u8 8),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2029 103),Z5381,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u113 Z2927 113),Z6072,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z264,Z4162,Z264,Z264⟩,⟨(R u92 (R u76 Z1449 76) 92),(R Z4849 u8 8),(R u92 (R u76 Z1449 76) 92),(R u92 (R u76 Z1449 76) 92)⟩,⟨(R u45 Z2298 45),Z5548,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3052,(R Z6280 u75 75),Z3052,Z3052⟩⟩,⟨⟨Z528,Z4401,Z528,Z528⟩,⟨(R u29 Z1568 29),(R (R Z5123 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2490 49),(R (R Z5702 u56 56) u120 120),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3319,Z6572,Z3319,Z3319⟩⟩,⟨⟨Z932,(R (R Z4573 u56 56) u120 120),Z932,Z932⟩,⟨Z1823,Z5246,Z1823,Z1823⟩,⟨(R u113 Z2614 113),(R (R Z5849 u56 56) u120 120),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3596,Z6692,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,(R Z7605 u108 108),(R u65 Z31 65)⟩,⟨(R u24 Z1203 24),(R (R (R Z4780 u8 8) u56 56) u120 120),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2115 109),Z5425,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2976,Z6130,Z2976,Z2976⟩⟩,⟨⟨Z291,Z4206,Z291,Z291⟩,⟨(R u29 Z1475 29),(R Z4873 u8 8),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2326 109),Z5587,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u92 Z3096 92),Z6386,(R u92 Z3096 92),(R u92 Z3096 92)⟩⟩,⟨⟨(R Z695 u16 16),Z4452,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u92 (R u80 Z1644 80) 92),Z5150,(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,⟨(R u113 Z2512 113),Z5732,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3357,(R Z6602 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z980,Z4612,Z980,Z980⟩,⟨Z1845,Z5274,Z1845,Z1845⟩,⟨(R Z2676 u120 120),(R (R Z5869 u56 56) u120 120),(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3645,(R Z6798 u68 68),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R Z4006 u8 8),Z7761,(R (R Z87 u68 68) u74 74)⟩,⟨Z1307,(R Z4802 u8 8),Z1307,Z1307⟩,⟨(R (R Z2185 u74 74) u108 108),Z5467,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z2996,(R Z6180 u74 74),Z2996,Z2996⟩⟩,⟨⟨Z329,Z4252,Z329,Z329⟩,⟨(R u93 Z1496 93),(R Z4903 u8 8),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2363 109),Z5633,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3206,Z6426,Z3206,Z3206⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R (R Z4500 u56 56) u120 120),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨Z1737,Z5181,Z1737,Z1737⟩,⟨(R u49 Z2529 49),Z5750,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3451,(R Z6636 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u24 Z1008 24),Z4672,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1924,Z5305,Z1924,Z1924⟩,⟨Z2754,(R Z5992 u68 68),Z2754,Z2754⟩,⟨Z3733,(R Z6857 u68 68),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R (R (R Z4036 u8 8) u56 56) u120 120),(R (R Z7826 u64 64) u108 108),(R (R Z162 u8 8) u12 12)⟩,⟨(R Z1383 u28 28),(R Z4827 u8 8),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R Z2236 u108 108),(R (R Z5503 u56 56) u120 120),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3030,(R Z6224 u74 74),Z3030,Z3030⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z4342,(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨(R u93 Z1530 93),Z5090,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2421 109),(R (R Z5659 u56 56) u120 120),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3291,(R Z6542 u108 108),Z3291,Z3291⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4540 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1789,Z5217,Z1789,Z1789⟩,⟨(R u49 Z2576 49),Z5787,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3500,Z6664,Z3500,Z3500⟩⟩,⟨⟨(R u24 Z1098 24),(R (R Z4711 u56 56) u120 120),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1976,Z5334,Z1976,Z1976⟩,⟨(R Z2786 u120 120),(R Z6024 u68 68),(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z3794,(R Z7207 u74 74),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3861,(R Z7539 u108 108),(R u1 Z16 1)⟩,⟨(R u24 Z1155 24),(R Z4765 u8 8),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),Z5403,(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,⟨(R u113 Z2939 113),Z6082,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z270 u8 8),Z4170,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u92 (R u76 Z1453 76) 92),(R Z4856 u8 8),(R u92 (R u76 Z1453 76) 92),(R u92 (R u76 Z1453 76) 92)⟩,⟨(R u109 Z2314 109),Z5556,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3066,Z6362,Z3066,Z3066⟩⟩,⟨⟨(R Z535 u12 12),(R (R Z4408 u56 56) u120 120),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1582 93),(R (R Z5134 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2494 49),Z5710,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3324,Z6580,Z3324,Z3324⟩⟩,⟨⟨Z941,Z4580,Z941,Z941⟩,⟨Z1827,(R (R Z5254 u56 56) u120 120),Z1827,Z1827⟩,⟨Z2626,(R (R Z5853 u56 56) u120 120),Z2626,Z2626⟩,⟨Z3616,(R Z6700 u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3978 u8 8),Z7625,(R u1 Z37 1)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),(R Z4784 u8 8),(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨Z2136,Z5436,Z2136,Z2136⟩,⟨Z2983,Z6138,Z2983,Z2983⟩⟩,⟨⟨Z295,Z4220,Z295,Z295⟩,⟨(R u93 Z1484 93),(R Z4886 u8 8),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2332 45),Z5601,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6396,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z724,Z4463,Z724,Z724⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5156,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2516 113),Z5737,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3375,Z6610,Z3375,Z3375⟩⟩,⟨⟨Z986,Z4651,Z986,Z986⟩,⟨(R Z1865 u108 108),Z5282,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2680 u120 120),(R Z5954 u68 68),(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3663,(R Z6839 u68 68),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4015 u8 8),(R Z7776 u108 108),(R u1 Z91 1)⟩,⟨(R Z1328 u28 28),(R Z4810 u8 8),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2189,Z5475,Z2189,Z2189⟩,⟨Z3004,(R Z6196 u74 74),Z3004,Z3004⟩⟩,⟨⟨Z334,Z4276,Z334,Z334⟩,⟨(R u29 Z1501 29),Z5062,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2382,(R (R Z5639 u56 56) u120 120),Z2382,Z2382⟩,⟨Z3211,Z6434,Z3211,Z3211⟩⟩,⟨⟨(R u80 Z818 80),Z4517,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨Z1754,Z5185,Z1754,Z1754⟩,⟨(R u113 Z2549 113),Z5759,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3458,(R Z6643 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u92 Z1030 92),Z4683,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1937,(R (R Z5309 u56 56) u120 120),Z1937,Z1937⟩,⟨Z2768,(R Z6000 u68 68),Z2768,Z2768⟩,⟨Z3756,(R (R (R Z6868 u64 64) u68 68) u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R Z4042 u8 8),(R Z7841 u64 64),(R (R Z166 u8 8) u12 12)⟩,⟨(R u92 Z1395 92),(R (R (R Z4834 u8 8) u56 56) u120 120),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R (R Z2240 u75 75) u108 108),(R (R Z5517 u56 56) u120 120),(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨Z3035,(R Z6242 u75 75),Z3035,Z3035⟩⟩,⟨⟨Z465,(R (R Z4354 u56 56) u120 120),Z465,Z465⟩,⟨(R u93 Z1534 93),Z5095,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2435,Z5666,Z2435,Z2435⟩,⟨Z3297,Z6550,Z3297,Z3297⟩⟩,⟨⟨Z906,Z4547,Z906,Z906⟩,⟨(R u103 Z1798 103),Z5221,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2586 49),(R (R Z5811 u56 56) u120 120),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3506,Z6674,Z3506,Z3506⟩⟩,⟨⟨(R u24 Z1108 24),(R (R Z4716 u56 56) u120 120),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u103 Z2011 103),Z5352,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6030,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,⟨Z3810,(R (R Z7286 u64 64) u74 74),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3873,Z7543,(R u65 Z22 65)⟩,⟨Z1193,(R Z4769 u8 8),Z1193,Z1193⟩,⟨(R u103 Z2060 103),Z5410,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2958,Z6090,Z2958,Z2958⟩⟩,⟨⟨Z282,(R (R Z4176 u56 56) u120 120),Z282,Z282⟩,⟨(R u92 Z1457 92),(R Z4861 u8 8),(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u109 Z2318 109),(R (R Z5573 u56 56) u120 120),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3080,Z6370,Z3080,Z3080⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4425,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1592 93),Z5141,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2502 49),Z5715,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3333,Z6588,Z3333,Z3333⟩⟩,⟨⟨Z960,Z4588,Z960,Z960⟩,⟨Z1831,Z5261,Z1831,Z1831⟩,⟨(R Z2650 u56 56),(R (R Z5857 u56 56) u120 120),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3632,(R Z6710 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3986 u8 8),Z7735,(R u1 Z41 1)⟩,⟨(R u29 Z1261 29),(R Z4788 u8 8),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2151,(R (R Z5450 u56 56) u120 120),Z2151,Z2151⟩,⟨Z2988,Z6148,Z2988,Z2988⟩⟩,⟨⟨Z299,Z4232,Z299,Z299⟩,⟨(R u93 Z1488 93),(R Z4891 u8 8),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2337 45),Z5605,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3158,Z6410,Z3158,Z3158⟩⟩,⟨⟨(R Z748 u16 16),Z4470,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5172,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2521 113),Z5741,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3390,Z6618,Z3390,Z3390⟩⟩,⟨⟨Z992,(R (R Z4657 u56 56) u120 120),Z992,Z992⟩,⟨(R (R Z1869 u68 68) u108 108),Z5296,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u113 Z2713 113),(R (R Z5962 u68 68) u74 74),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3708,(R Z6846 u68 68),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4026 u8 8),(R Z7797 u108 108),(R u1 Z101 1)⟩,⟨(R u92 Z1344 92),(R Z4814 u8 8),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2203,Z5488,Z2203,Z2203⟩,⟨Z3011,(R Z6204 u74 74),Z3011,Z3011⟩⟩,⟨⟨(R u103 Z344 103),Z4314,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1505 29),(R (R Z5069 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2394 45),(R (R Z5647 u56 56) u120 120),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3242,Z6442,Z3242,Z3242⟩⟩,⟨⟨(R u80 Z827 80),Z4527,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨Z1760,Z5192,Z1760,Z1760⟩,⟨(R u113 Z2553 113),Z5772,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3465,(R (R Z6650 u64 64) u108 108),Z3465,Z3465⟩⟩,⟨⟨(R u29 Z1051 29),Z4691,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1963,Z5315,Z1963,Z1963⟩,⟨Z2778,(R Z6008 u68 68),Z2778,Z2778⟩,⟨Z3762,(R (R Z6883 u64 64) u68 68),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4130,(R Z7848 u64 64),(R u1 Z201 1)⟩,⟨(R u92 Z1440 92),(R Z4838 u8 8),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨Z2247,Z5535,Z2247,Z2247⟩,⟨Z3043,(R Z6260 u75 75),Z3043,Z3043⟩⟩,⟨⟨Z478,Z4368,Z478,Z478⟩,⟨(R u29 Z1554 29),Z5100,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5690,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3309,Z6558,Z3309,Z3309⟩⟩,⟨⟨Z921,Z4551,Z921,Z921⟩,⟨(R u103 Z1809 103),Z5230,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2590 49),Z5840,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3550,Z6681,Z3550,Z3550⟩⟩,⟨⟨Z1131,Z4724,Z1131,Z1131⟩,⟨(R u103 Z2019 103),Z5368,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2829 103),Z6046,(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3818,(R Z7323 u75 75),Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3849,(R Z7390 u75 75),(R u1 Z5 1)⟩,⟨(R Z1144 u88 88),(R Z4753 u8 8),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2026 103),Z5375,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R Z2835 u120 120),Z6066,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z247,Z4146,Z247,Z247⟩,⟨(R u92 (R u76 Z1445 76) 92),(R Z4846 u8 8),(R u92 (R u76 Z1445 76) 92),(R u92 (R u76 Z1445 76) 92)⟩,⟨(R Z2266 u12 12),Z5541,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3048,(R Z6272 u75 75),Z3048,Z3048⟩⟩,⟨⟨(R Z485 u12 12),Z4388,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u29 Z1565 29),Z5120,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u80 Z2476 80),Z5699,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3316 u120 120),(R Z6567 u64 64),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z927,Z4564,Z927,Z927⟩,⟨Z1820,Z5242,Z1820,Z1820⟩,⟨(R u113 Z2605 113),Z5845,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3589,(R Z6687 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3880,Z7559,(R u65 Z27 65)⟩,⟨(R Z1199 u88 88),(R Z4774 u8 8),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2082 u120 120),Z5420,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2968,Z6114,Z2968,Z2968⟩⟩,⟨⟨Z288,Z4188,Z288,Z288⟩,⟨(R u29 Z1471 29),(R Z4867 u8 8),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2323 109),(R (R Z5583 u56 56) u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3089,Z6380,Z3089,Z3089⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4448,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5146,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2509 113),Z5722,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3352,(R Z6598 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z970,Z4604,Z970,Z970⟩,⟨Z1836,Z5266,Z1836,Z1836⟩,⟨Z2662,(R (R Z5865 u56 56) u120 120),Z2662,Z2662⟩,⟨Z3641,(R (R Z6766 u68 68) u75 75),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4001 u8 8),(R Z7747 u64 64),(R u65 Z67 65)⟩,⟨(R u93 Z1293 93),(R Z4797 u8 8),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2179,Z5461,Z2179,Z2179⟩,⟨Z2993,Z6158,Z2993,Z2993⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4242,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u93 Z1493 93),(R (R (R Z4900 u8 8) u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2360 109),Z5616,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3199,Z6420,Z3199,Z3199⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4494,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1734,Z5178,Z1734,Z1734⟩,⟨(R u49 Z2526 49),(R (R Z5747 u56 56) u120 120),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3424,(R Z6630 u108 108),Z3424,Z3424⟩⟩,⟨⟨(R u24 Z1001 24),Z4666,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u109 Z1906 109),Z5301,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2742,(R Z5978 u68 68),Z2742,Z2742⟩,⟨Z3726,(R Z6853 u68 68),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4033 u8 8) u56 56) u120 120),Z7810,(R u65 Z127 65)⟩,⟨Z1380,(R Z4823 u8 8),Z1380,Z1380⟩,⟨Z2212,Z5496,Z2212,Z2212⟩,⟨Z3026,(R Z6216 u74 74),Z3026,Z3026⟩⟩,⟨⟨Z383,Z4331,Z383,Z383⟩,⟨(R u29 Z1510 29),Z5083,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2411 109),Z5656,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3260,Z6536,Z3260,Z3260⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4537 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1786 u39 39),Z5207,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2558 113),(R (R Z5783 u56 56) u120 120),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3495,Z6658,Z3495,Z3495⟩⟩,⟨⟨(R u93 Z1083 93),Z4698,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1973,Z5329,Z1973,Z1973⟩,⟨(R Z2783 u120 120),(R Z6018 u68 68),(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3769,(R Z7106 u64 64),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3855,Z7523,(R u1 Z9 1)⟩,⟨Z1148,(R Z4757 u8 8),Z1148,Z1148⟩,⟨Z2030,Z5383,Z2030,Z2030⟩,⟨(R u113 Z2928 113),(R Z6074 u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z265,Z4164,Z265,Z265⟩,⟨(R u92 Z1450 92),(R Z4850 u8 8),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u45 Z2302 45),Z5552,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3054,(R (R Z6292 u64 64) u75 75),Z3054,Z3054⟩⟩,⟨⟨Z531,(R (R Z4405 u56 56) u120 120),Z531,Z531⟩,⟨(R u29 Z1569 29),Z5127,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2491 49),(R (R Z5703 u56 56) u120 120),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3320,(R Z6574 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z933,(R (R Z4576 u56 56) u120 120),Z933,Z933⟩,⟨Z1824,Z5247,Z1824,Z1824⟩,⟨(R u113 Z2615 113),Z5850,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3613,Z6694,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R Z7611 u64 64),(R u65 Z34 65)⟩,⟨(R u24 Z1206 24),(R Z4781 u8 8),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 Z2116 109),(R (R Z5427 u56 56) u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2978,Z6132,Z2978,Z2978⟩⟩,⟨⟨Z292,Z4210,Z292,Z292⟩,⟨(R u29 Z1476 29),(R Z4874 u8 8),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2328 109),(R (R Z5594 u56 56) u120 120),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3099 u108 108),Z6390,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4454 u56 56) u120 120),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u92 (R u80 Z1651 80) 92),Z5152,(R u92 (R u80 Z1651 80) 92),(R u92 (R u80 Z1651 80) 92)⟩,⟨(R u113 Z2513 113),(R (R Z5734 u56 56) u120 120),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3359,(R Z6604 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z981,Z4614,Z981,Z981⟩,⟨Z1847,Z5278,Z1847,Z1847⟩,⟨(R Z2677 u120 120),(R (R Z5870 u56 56) u120 120),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3647,(R (R Z6805 u64 64) u68 68),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z88,(R Z4009 u8 8),(R Z7762 u64 64),Z88⟩,⟨Z1315,(R Z4804 u8 8),Z1315,Z1315⟩,⟨(R (R Z2186 u74 74) u108 108),(R (R Z5469 u56 56) u120 120),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z2997,(R Z6182 u74 74),Z2997,Z2997⟩⟩,⟨⟨(R u103 Z330 103),Z4254,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 Z1497 93),Z5057,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2364 109),(R (R Z5634 u56 56) u120 120),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3207,Z6428,Z3207,Z3207⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4502,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1749,Z5182,Z1749,Z1749⟩,⟨(R u49 Z2530 49),Z5751,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3452,(R Z6638 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u92 Z1017 92),Z4674,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1927,Z5306,Z1927,Z1927⟩,⟨(R Z2756 u56 56),(R Z5994 u68 68),(R Z2756 u56 56),(R Z2756 u56 56)⟩,⟨Z3735,(R (R Z6862 u64 64) u68 68),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z4038 u8 8),(R (R Z7831 u64 64) u108 108),(R (R Z163 u8 8) u12 12)⟩,⟨(R Z1384 u28 28),(R Z4828 u8 8),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R (R Z2237 u75 75) u108 108),(R (R Z5504 u56 56) u120 120),(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨Z3031,(R Z6226 u74 74),Z3031,Z3031⟩⟩,⟨⟨(R u1 Z408 1),Z4343,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1531 93),Z5091,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5660,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3293,(R Z6544 u108 108),Z3293,Z3293⟩⟩,⟨⟨Z883,Z4542,Z883,Z883⟩,⟨(R Z1791 u39 39),(R (R Z5218 u56 56) u120 120),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2577 49),Z5788,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3501,Z6666,Z3501,Z3501⟩⟩,⟨⟨(R u24 Z1099 24),(R (R Z4712 u56 56) u120 120),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u103 Z2004 103),Z5335,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2787,(R (R Z6026 u64 64) u68 68),Z2787,Z2787⟩,⟨Z3795,(R (R Z7264 u64 64) u74 74),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3864,Z7540,(R u1 Z18 1)⟩,⟨(R u24 Z1158 24),(R Z4766 u8 8),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R Z5404 u56 56) u120 120),(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨Z2942,Z6084,Z2942,Z2942⟩⟩,⟨⟨Z276,Z4172,Z276,Z276⟩,⟨(R u92 Z1454 92),(R Z4857 u8 8),(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R u109 Z2315 109),Z5557,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3075 u28 28) u64 64),Z6364,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R Z536 u12 12),Z4410,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1583 93),Z5136,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2495 49),Z5711,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3325,Z6582,Z3325,Z3325⟩⟩,⟨⟨Z957,Z4584,Z957,Z957⟩,⟨Z1828,Z5256,Z1828,Z1828⟩,⟨Z2628,Z5854,Z2628,Z2628⟩,⟨Z3618,Z6704,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3982 u8 8),(R Z7629 u64 64),(R u1 Z38 1)⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),(R Z4785 u8 8),(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,⟨Z2139,(R (R Z5439 u56 56) u120 120),Z2139,Z2139⟩,⟨Z2984,Z6140,Z2984,Z2984⟩⟩,⟨⟨Z296,Z4226,Z296,Z296⟩,⟨(R u93 Z1485 93),(R Z4887 u8 8),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2333 45),Z5602,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6398 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z741,Z4467,Z741,Z741⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5158,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2517 113),Z5738,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3382,Z6612,Z3382,Z3382⟩⟩,⟨⟨Z988,Z4652,Z988,Z988⟩,⟨(R (R Z1866 u68 68) u108 108),Z5292,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u49 Z2682 49),(R Z5956 u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3665,(R Z6840 u68 68),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4022 u8 8),(R (R Z7781 u64 64) u108 108),(R u1 Z92 1)⟩,⟨(R Z1329 u28 28),(R Z4811 u8 8),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2197,Z5476,Z2197,Z2197⟩,⟨Z3005,(R Z6198 u74 74),Z3005,Z3005⟩⟩,⟨⟨(R u103 Z336 103),Z4288,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u29 Z1502 29),Z5066,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2383 45),(R (R Z5643 u56 56) u120 120),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3234 u64 64),Z6436,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4519,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1756,(R (R Z5187 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u113 Z2550 113),Z5768,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3460,(R Z6644 u108 108),Z3460,Z3460⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z4684,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1940,Z5311,Z1940,Z1940⟩,⟨Z2769,(R (R Z6002 u68 68) u108 108),Z2769,Z2769⟩,⟨Z3758,(R (R Z6873 u64 64) u68 68),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),(R Z4047 u8 8),(R Z7842 u64 64),(R (R Z167 u8 8) u12 12)⟩,⟨Z1401,(R Z4835 u8 8),Z1401,Z1401⟩,⟨(R Z2241 u75 75),Z5521,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3037,(R Z6254 u75 75),Z3037,Z3037⟩⟩,⟨⟨Z466,(R (R Z4356 u56 56) u120 120),Z466,Z466⟩,⟨(R u93 Z1535 93),Z5096,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2456 u64 64),(R (R Z5668 u56 56) u120 120),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3300,Z6552,Z3300,Z3300⟩⟩,⟨⟨Z907,Z4548,Z907,Z907⟩,⟨Z1799,Z5224,Z1799,Z1799⟩,⟨(R u49 Z2587 49),(R (R Z5812 u56 56) u120 120),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3545,Z6676,Z3545,Z3545⟩⟩,⟨⟨(R u24 Z1111 24),(R (R Z4718 u56 56) u120 120),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u103 Z2013 103),Z5358,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R (R Z2812 u39 39) u56 56),(R Z6034 u74 74),(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩,⟨Z3811,(R (R Z7291 u64 64) u74 74),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3874,Z7544,(R u65 Z23 65)⟩,⟨(R Z1195 u88 88),(R Z4770 u8 8),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2061 103),(R (R Z5412 u56 56) u120 120),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2959,Z6092,Z2959,Z2959⟩⟩,⟨⟨Z283,Z4178,Z283,Z283⟩,⟨(R u92 (R u76 Z1458 76) 92),(R Z4862 u8 8),(R u92 (R u76 Z1458 76) 92),(R u92 (R u76 Z1458 76) 92)⟩,⟨(R u109 Z2319 109),Z5574,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u92 Z3082 92),Z6371,(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4426,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1593 93),Z5142,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2505 49),Z5716,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3337,Z6590,Z3337,Z3337⟩⟩,⟨⟨Z962,Z4596,Z962,Z962⟩,⟨Z1832,Z5262,Z1832,Z1832⟩,⟨(R Z2651 u56 56),(R (R Z5858 u56 56) u120 120),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3633,(R Z6711 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3990 u8 8),(R Z7740 u64 64),(R u1 Z42 1)⟩,⟨(R u93 Z1281 93),(R Z4789 u8 8),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2152,Z5457,Z2152,Z2152⟩,⟨Z2989,Z6150,Z2989,Z2989⟩⟩,⟨⟨Z300,Z4234,Z300,Z300⟩,⟨(R u93 Z1489 93),(R (R (R Z4894 u8 8) u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2338 45),Z5607,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3181 u64 64),Z6412,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u80 Z758 80),Z4471,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5174 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2522,Z5742,Z2522,Z2522⟩,⟨Z3412,Z6620,Z3412,Z3412⟩⟩,⟨⟨Z993,(R (R Z4659 u56 56) u120 120),Z993,Z993⟩,⟨(R (R Z1870 u68 68) u108 108),Z5297,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u113 Z2714 113),(R (R Z5964 u68 68) u74 74),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3715,(R (R Z6847 u64 64) u68 68),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4027 u8 8),(R Z7798 u108 108),(R u1 Z102 1)⟩,⟨(R u92 Z1348 92),(R Z4816 u8 8),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2205,(R (R Z5490 u56 56) u120 120),Z2205,Z2205⟩,⟨Z3018,(R (R Z6208 u74 74) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u103 Z345 103),Z4316,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1506 29),Z5072,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2395 45),(R (R Z5648 u56 56) u120 120),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3243,Z6444,Z3243,Z3243⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4529,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1761,Z5194,Z1761,Z1761⟩,⟨(R u113 Z2554 113),Z5773,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3467,(R (R Z6651 u64 64) u108 108),Z3467,Z3467⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4693 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1966,Z5317,Z1966,Z1966⟩,⟨Z2779,(R Z6010 u68 68),Z2779,Z2779⟩,⟨Z3763,Z6956,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4136,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u92 Z1441 92),(R Z4839 u8 8),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨Z2248,Z5536,Z2248,Z2248⟩,⟨Z3044,(R Z6262 u75 75),Z3044,Z3044⟩⟩,⟨⟨(R Z480 u12 12),Z4374,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u29 Z1555 29),Z5105,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5691,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3312 u120 120),Z6560,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z922,Z4553,Z922,Z922⟩,⟨(R u103 Z1810 103),(R (R Z5231 u56 56) u120 120),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2591 49),Z5841,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3564,Z6682,Z3564,Z3564⟩⟩,⟨⟨Z1140,Z4727,Z1140,Z1140⟩,⟨(R u103 Z2021 103),(R (R Z5369 u56 56) u120 120),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2830 103),Z6048,(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3821,(R (R Z7331 u64 64) u75 75),Z3821,Z3821⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3850,(R (R Z7391 u64 64) u75 75),(R u1 Z6 1)⟩,⟨(R Z1145 u88 88),(R Z4754 u8 8),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2027 103),(R (R Z5378 u56 56) u120 120),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u49 Z2895 49),Z6068,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z255,Z4152,Z255,Z255⟩,⟨(R u92 (R u76 Z1447 76) 92),(R Z4847 u8 8),(R u92 (R u76 Z1447 76) 92),(R u92 (R u76 Z1447 76) 92)⟩,⟨(R Z2267 u12 12),Z5545,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3049,(R Z6274 u75 75),Z3049,Z3049⟩⟩,⟨⟨Z524,Z4394,Z524,Z524⟩,⟨(R u29 Z1566 29),Z5121,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u80 Z2477 80),Z5700,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3317,(R Z6568 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z928,Z4566,Z928,Z928⟩,⟨Z1821,(R (R Z5243 u56 56) u120 120),Z1821,Z1821⟩,⟨(R u113 Z2612 113),(R (R Z5847 u56 56) u120 120),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3591,(R Z6688 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,(R Z7566 u64 64),(R u65 Z29 65)⟩,⟨Z1200,(R Z4775 u8 8),Z1200,Z1200⟩,⟨(R u45 Z2084 45),Z5421,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2973,Z6118,Z2973,Z2973⟩⟩,⟨⟨Z289,Z4196,Z289,Z289⟩,⟨(R u29 Z1472 29),(R Z4869 u8 8),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2324 109),Z5584,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u92 Z3091 92),Z6382,(R u92 Z3091 92),(R u92 Z3091 92)⟩⟩,⟨⟨Z671,Z4449,Z671,Z671⟩,⟨(R u92 (R u80 Z1638 80) 92),Z5147,(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,⟨(R u113 Z2510 113),Z5723,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3353,(R Z6599 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z972,(R (R Z4606 u56 56) u120 120),Z972,Z972⟩,⟨Z1837,Z5267,Z1837,Z1837⟩,⟨Z2674,Z5866,Z2674,Z2674⟩,⟨Z3642,(R (R Z6770 u68 68) u75 75),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4002 u8 8),(R Z7748 u108 108),(R u65 Z68 65)⟩,⟨(R u93 Z1299 93),(R Z4798 u8 8),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2183 u108 108),Z5464,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2994,Z6162,Z2994,Z2994⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4244,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1494 93),(R Z4901 u8 8),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2361 109),(R (R Z5621 u56 56) u120 120),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3201,(R Z6422 u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z4497 u56 56) u120 120),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1735,(R (R Z5179 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u49 Z2527 49),(R (R Z5748 u56 56) u120 120),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3427,(R Z6632 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u24 Z1002 24),Z4668,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5302,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2751,(R Z5980 u68 68),Z2751,Z2751⟩,⟨Z3729,(R (R Z6855 u64 64) u68 68),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4034 u8 8) u56 56) u120 120),(R Z7816 u64 64),(R u65 Z130 65)⟩,⟨(R Z1381 u28 28),(R Z4825 u8 8),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2229,(R (R Z5499 u56 56) u120 120),Z2229,Z2229⟩,⟨Z3028,(R Z6218 u74 74),Z3028,Z3028⟩⟩,⟨⟨(R u80 Z388 80),Z4334,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u93 Z1527 93),(R (R Z5084 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5657,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3261,Z6538,Z3261,Z3261⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4538 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1787 u39 39),Z5212,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2574,(R (R Z5784 u56 56) u120 120),Z2574,Z2574⟩,⟨Z3496,Z6660,Z3496,Z3496⟩⟩,⟨⟨Z1095,Z4702,Z1095,Z1095⟩,⟨Z1974,Z5330,Z1974,Z1974⟩,⟨(R Z2784 u120 120),(R Z6020 u68 68),(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3773,Z7165,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3857,Z7531,(R u1 Z11 1)⟩,⟨(R u24 Z1149 24),(R Z4761 u8 8),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2041,(R (R Z5386 u56 56) u120 120),Z2041,Z2041⟩,⟨(R u113 Z2933 113),Z6078,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z267,Z4166,Z267,Z267⟩,⟨(R u92 (R u76 Z1451 76) 92),(R Z4852 u8 8),(R u92 (R u76 Z1451 76) 92),(R u92 (R u76 Z1451 76) 92)⟩,⟨(R u45 Z2312 45),Z5553,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3055,Z6350,Z3055,Z3055⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4406 u56 56) u120 120),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1580 93),Z5131,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2492 49),(R (R Z5704 u56 56) u120 120),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3321,(R Z6576 u108 108),Z3321,Z3321⟩⟩,⟨⟨Z934,Z4578,Z934,Z934⟩,⟨Z1825,Z5251,Z1825,Z1825⟩,⟨(R u113 Z2616 113),Z5851,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3614,Z6696,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z35,Z3886,(R (R Z7617 u64 64) u108 108),Z35⟩,⟨(R u24 Z1212 24),(R Z4782 u8 8),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u109 Z2121 109),Z5432,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2979,Z6134,Z2979,Z2979⟩⟩,⟨⟨Z293,Z4211,Z293,Z293⟩,⟨(R u29 Z1477 29),(R Z4875 u8 8),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2330 45),Z5598,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6392,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 Z713 80),(R (R Z4456 u56 56) u120 120),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5153 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2514 113),Z5735,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3372,Z6606,Z3372,Z3372⟩⟩,⟨⟨Z984,Z4616,Z984,Z984⟩,⟨Z1850,Z5279,Z1850,Z1850⟩,⟨Z2678,(R (R Z5871 u56 56) u120 120),Z2678,Z2678⟩,⟨Z3649,(R Z6809 u68 68),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4012 u8 8),Z7770,(R u1 Z89 1)⟩,⟨Z1324,(R Z4806 u8 8),Z1324,Z1324⟩,⟨(R Z2187 u74 74),Z5472,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2998,(R Z6184 u74 74),Z2998,Z2998⟩⟩,⟨⟨Z332,Z4258,Z332,Z332⟩,⟨(R u93 Z1498 93),Z5058,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2365 109),Z5635,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3208,Z6430,Z3208,Z3208⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4511,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1751,(R (R Z5183 u56 56) u120 120),Z1751,Z1751⟩,⟨(R u49 Z2531 49),Z5752,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3454,(R Z6640 u108 108),Z3454,Z3454⟩⟩,⟨⟨Z1019,Z4676,Z1019,Z1019⟩,⟨Z1934,(R (R Z5307 u56 56) u120 120),Z1934,Z1934⟩,⟨(R Z2757 u56 56),(R Z5996 u68 68),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3739,(R (R Z6863 u68 68) u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4039 u8 8),(R (R Z7832 u64 64) u108 108),(R Z164 u8 8)⟩,⟨(R Z1385 u28 28),(R Z4829 u8 8),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R (R Z2238 u75 75) u108 108),(R (R Z5505 u56 56) u120 120),(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨Z3032,(R (R Z6232 u64 64) u74 74),Z3032,Z3032⟩⟩,⟨⟨(R u65 Z452 65),Z4346,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1532 93),Z5092,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5661,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3294,Z6546,Z3294,Z3294⟩⟩,⟨⟨Z894,Z4543,Z894,Z894⟩,⟨(R u103 Z1796 103),Z5219,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2578 49),(R (R Z5798 u56 56) u120 120),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3503,Z6668,Z3503,Z3503⟩⟩,⟨⟨(R u24 Z1106 24),(R (R Z4714 u56 56) u120 120),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u103 Z2009 103),(R (R Z5336 u56 56) u120 120),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R (R Z2808 u39 39) u56 56),(R (R Z6027 u64 64) u68 68),(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩,⟨Z3799,(R (R (R Z7277 u64 64) u74 74) u108 108),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,Z7541,(R u65 Z19 65)⟩,⟨Z1167,(R Z4767 u8 8),Z1167,Z1167⟩,⟨(R (R Z2056 u8 8) u56 56),Z5405,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z2946,Z6086,Z2946,Z2946⟩⟩,⟨⟨Z277,(R (R Z4174 u56 56) u120 120),Z277,Z277⟩,⟨(R u92 (R u76 Z1455 76) 92),(R Z4858 u8 8),(R u92 (R u76 Z1455 76) 92),(R u92 (R u76 Z1455 76) 92)⟩,⟨(R u109 Z2316 109),(R (R Z5568 u56 56) u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3077 u28 28) u64 64),Z6366,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R Z537 u12 12),Z4414,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1590 93),Z5137,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2497 49),(R (R Z5713 u56 56) u120 120),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3328,Z6584,Z3328,Z3328⟩⟩,⟨⟨Z958,Z4586,Z958,Z958⟩,⟨Z1829,Z5257,Z1829,Z1829⟩,⟨Z2648,Z5855,Z2648,Z2648⟩,⟨Z3619,(R Z6707 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3983 u8 8),Z7733,(R u1 Z39 1)⟩,⟨(R u29 Z1255 29),(R Z4786 u8 8),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2146,Z5443,Z2146,Z2146⟩,⟨Z2985,(R Z6142 u108 108),Z2985,Z2985⟩⟩,⟨⟨Z297,Z4228,Z297,Z297⟩,⟨(R u93 Z1486 93),(R Z4888 u8 8),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2335 45),Z5603,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6399 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z745 u16 16),Z4468,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5161 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2518 113),(R (R Z5739 u56 56) u120 120),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3384,Z6614,Z3384,Z3384⟩⟩,⟨⟨Z989,Z4654,Z989,Z989⟩,⟨(R Z1867 u68 68),(R (R Z5294 u56 56) u120 120),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u49 Z2687 49),(R Z5958 u68 68),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3689,(R (R Z6841 u68 68) u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4023 u8 8),Z7789,(R u1 Z99 1)⟩,⟨(R Z1330 u28 28),(R Z4812 u8 8),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2198,(R (R Z5477 u56 56) u120 120),Z2198,Z2198⟩,⟨Z3006,(R Z6200 u74 74),Z3006,Z3006⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4298 u56 56) u120 120),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 Z1503 29),Z5067,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2385 45),Z5644,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3235 u64 64),Z6438,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4525,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1757,(R (R Z5188 u56 56) u120 120),Z1757,Z1757⟩,⟨(R u113 Z2551 113),Z5769,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3462,(R Z6646 u108 108),Z3462,Z3462⟩⟩,⟨⟨Z1042,Z4686,Z1042,Z1042⟩,⟨Z1943,Z5312,Z1943,Z1943⟩,⟨Z2770,(R (R Z6004 u68 68) u108 108),Z2770,Z2770⟩,⟨Z3759,(R Z6876 u68 68),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z194,(R Z4048 u8 8),Z7844,Z194⟩,⟨Z1404,(R Z4836 u8 8),Z1404,Z1404⟩,⟨Z2243,(R (R Z5528 u56 56) u120 120),Z2243,Z2243⟩,⟨Z3038,(R Z6256 u75 75),Z3038,Z3038⟩⟩,⟨⟨Z476,Z4358,Z476,Z476⟩,⟨(R u93 Z1536 93),(R (R Z5098 u56 56) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R Z2457 u16 16),Z5669,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3302,Z6554,Z3302,Z3302⟩⟩,⟨⟨Z908,Z4549,Z908,Z908⟩,⟨Z1800,Z5225,Z1800,Z1800⟩,⟨(R u49 Z2588 49),(R (R Z5813 u56 56) u120 120),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3546,Z6678,Z3546,Z3546⟩⟩,⟨⟨Z1114,(R (R Z4719 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u103 Z2015 103),(R (R Z5359 u56 56) u120 120),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2827 103),(R Z6036 u74 74),(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3813,(R Z7312 u75 75),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R Z7545 u64 64),(R u65 Z24 65)⟩,⟨(R Z1196 u88 88),(R Z4771 u8 8),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2063 103),(R (R Z5413 u56 56) u120 120),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2962,Z6094,Z2962,Z2962⟩⟩,⟨⟨Z285,Z4180,Z285,Z285⟩,⟨(R u92 (R u76 Z1459 76) 92),(R (R (R Z4864 u8 8) u56 56) u120 120),(R u92 (R u76 Z1459 76) 92),(R u92 (R u76 Z1459 76) 92)⟩,⟨(R u109 Z2320 109),(R (R Z5577 u56 56) u120 120),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3083,Z6372,Z3083,Z3083⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4427,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1594 93),Z5143,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2506 113),Z5718,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3339,Z6592,Z3339,Z3339⟩⟩,⟨⟨Z967,Z4598,Z967,Z967⟩,⟨Z1833,Z5263,Z1833,Z1833⟩,⟨Z2652,Z5861,Z2652,Z2652⟩,⟨Z3635,(R Z6712 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3994 u8 8),(R Z7741 u108 108),(R u1 Z43 1)⟩,⟨(R u93 Z1286 93),(R Z4792 u8 8),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2156,Z5458,Z2156,Z2156⟩,⟨Z2990,Z6152,Z2990,Z2990⟩⟩,⟨⟨Z314,(R (R Z4238 u56 56) u120 120),Z314,Z314⟩,⟨(R u93 Z1490 93),(R Z4895 u8 8),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2339 45),Z5608,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3182 u64 64),Z6414,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z776 u75 75),Z4486,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1712,Z5175,Z1712,Z1712⟩,⟨(R u49 Z2523 49),(R (R Z5743 u56 56) u120 120),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3413,Z6624,Z3413,Z3413⟩⟩,⟨⟨(R u24 Z995 24),(R (R Z4660 u56 56) u120 120),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1894 u39 39),Z5298,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2719 113),(R (R Z5966 u68 68) u75 75),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3716,(R Z6848 u68 68),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4028 u8 8),(R Z7799 u108 108),(R u1 Z103 1)⟩,⟨(R Z1358 u74 74),(R Z4819 u8 8),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2209,Z5491,Z2209,Z2209⟩,⟨Z3020,(R Z6210 u74 74),Z3020,Z3020⟩⟩,⟨⟨(R u103 Z346 103),Z4318,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1507 29),Z5073,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2398 45),(R (R Z5649 u56 56) u120 120),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3245,(R Z6446 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4530,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1762,Z5199,Z1762,Z1762⟩,⟨(R u113 Z2555 113),(R (R Z5775 u56 56) u120 120),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3488,(R (R Z6652 u64 64) u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4694 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1969,Z5318,Z1969,Z1969⟩,⟨Z2780,(R Z6012 u68 68),Z2780,Z2780⟩,⟨Z3764,Z7029,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4138,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u92 (R u76 Z1442 76) 92),(R Z4840 u8 8),(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨Z2253,Z5537,Z2253,Z2253⟩,⟨Z3045,(R Z6264 u75 75),Z3045,Z3045⟩⟩,⟨⟨(R Z481 u12 12),Z4381,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u29 Z1556 29),Z5109,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5693,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3313,Z6562,Z3313,Z3313⟩⟩,⟨⟨Z923,Z4554,Z923,Z923⟩,⟨Z1815,Z5233,Z1815,Z1815⟩,⟨(R u113 Z2602 113),Z5842,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3566,Z6683,Z3566,Z3566⟩⟩,⟨⟨Z1141,Z4732,Z1141,Z1141⟩,⟨(R u103 Z2022 103),Z5370,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2831,Z6050,Z2831,Z2831⟩,⟨Z3823,(R (R Z7369 u64 64) u75 75),Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35976 ok35976)
