import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s34554 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105557613084688) (lf 1130534364192292972) (lf 57349)) (node (lf 11142328850567594852366) (lf 756691601501437968) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62127843418129) (lf 9298023791147809767454) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007157) (lf 1144019866924728384) (lf 2007157) (lf 2007157))) (node (node (lf 42332338626571) (lf 878297595452440606) (lf 1107999865461932040) (lf 42332338626571)) (node (lf 31339772698647) (lf 918839882200645648) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510338079) (lf 918826688598081576) (lf 6510338079) (lf 6510338079)) (node (lf 8523751521) (lf 1144046255204073556) (lf 8523751521) (lf 8523751521))) (node (node (lf 12684861581) (lf 95668451000366) (lf 936826793187803150) (lf 12684861581)) (node (lf 16980091037) (lf 783720903631814700) (lf 16980091037) (lf 16980091037)) (node (lf 7986798663) (lf 7084360467899201519662) (lf 7986798663) (lf 7986798663)) (node (lf 3359023) (lf 96766552924174) (lf 3359023) (lf 3359023))) (node (node (lf 57727112241189) (lf 1135019269370642508) (lf 9076861023945032040484) (lf 57727112241189)) (node (lf 12101424440460528091144) (lf 10469687374) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 9298240007368016167116) (lf 8855355988668131672116) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3359067) (lf 11811618843) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597587) (lf 131954482479120) (lf 96766552817672) (lf 1597587)) (node (lf 8781505959783715618958) (lf 819747494782369808) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12544200348022960848916) (lf 1144001175227056158) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 69826975031351) (lf 112156629106760) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7527046286980775231620) (lf 1134993975837745182) (lf 738667308461096972) (lf 7527046286980775231620)) (node (lf 1107989974220161190) (lf 112156629106704) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 942183) (lf 9372080988917983051816) (lf 942183) (lf 942183)) (node (lf 3350935) (lf 85221680726024) (lf 3350935) (lf 3350935))) (node (node (lf 303139) (lf 1144013272338382900) (lf 891820483057057812) (lf 303139)) (node (lf 17114341567) (lf 95667981238318) (lf 17114341567) (lf 17114341567)) (node (lf 62129453998121) (lf 864786790799114286) (lf 62129453998121) (lf 62129453998121)) (node (lf 3277113) (lf 1098963530759962638) (lf 3277113) (lf 3277113))) (node (node (lf 1044931881915957412) (lf 13086933076) (lf 9076861025044543668262) (lf 1044931881915957412)) (node (lf 100344827939109294114947140) (lf 1135039057962696816) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203907735787) (lf 864791188845625398) (lf 140203907735787) (lf 140203907735787)) (node (lf 3178857) (lf 134152231018612) (lf 3178857) (lf 3178857)))) (node (node (node (lf 107763146522757) (lf 107214061928494) (lf 1044925280483049480) (lf 107763146522757)) (node (lf 1080969475564863656) (lf 1080958476085461008) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 778315) (lf 774711500119310376) (lf 778315) (lf 778315)) (node (lf 2056315) (lf 1144052852273938504) (lf 2056315) (lf 2056315))) (node (node (lf 86871016292486) (lf 918841537642201128) (lf 9076861010750892507148) (lf 86871016292486)) (node (lf 1564861) (lf 138546787303440) (lf 1564861) (lf 1564861)) (node (lf 1990851) (lf 819749696624312364) (lf 1990851) (lf 1990851)) (node (lf 3408145) (lf 127553751547912) (lf 3408145) (lf 3408145))) (node (node (lf 99517413499013) (lf 105558753960000) (lf 891820483057057814) (lf 99517413499013)) (node (lf 680003) (lf 864791194482769974) (lf 680003) (lf 680003)) (node (lf 15906726091) (lf 95663954706478) (lf 15906726091) (lf 15906726091)) (node (lf 3227973) (lf 138001863180310) (lf 3227973) (lf 3227973))) (node (node (lf 59926403964965) (lf 131948912312387) (lf 1062963873080770640) (lf 59926403964965)) (node (lf 8707800064226900869260) (lf 774706003769131038) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856946257) (lf 8855355989767643299894) (lf 62129856946257) (lf 62129856946257)) (node (lf 3252619) (lf 891820483057057819) (lf 3252619) (lf 3252619)))) (node (node (node (lf 22541129293831) (lf 10940022880) (lf 108856349229064) (lf 22541129293831)) (node (lf 64325255864357) (lf 98961281417232) (lf 64325255864357) (lf 64325255864357)) (node (lf 9224371956932425629850) (lf 819747497601056808) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9335178535360133824700) (lf 9372026965513663807564) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 46732801122323) (lf 918841537910636588) (lf 7674584203072756809742) (lf 46732801122323)) (node (lf 1548349) (lf 86871888216094) (lf 1548349) (lf 1548349)) (node (lf 15638241477) (lf 94563771990060) (lf 15638241477) (lf 15638241477)) (node (lf 3195173) (lf 138000521592844) (lf 3195173) (lf 3195173))) (node (node (lf 100617059377319) (lf 13086867528) (lf 1062946280089419812) (lf 100617059377319)) (node (lf 98531217821732469624815622) (lf 1135012669683630144) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 110016824881924623227781164) (lf 7084369478396991160372) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3359055) (lf 1130534359360454692) (lf 3359055) (lf 3359055))) (node (node (lf 103915728511117) (lf 86871887822864) (lf 8707800059272789360708) (lf 103915728511117)) (node (lf 100949364644900102929432590) (lf 8855247890182446678046) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057856689) (lf 105558351347776) (lf 132507057856689) (lf 132507057856689)) (node (lf 3178881) (lf 1130537660177088582) (lf 3178881) (lf 3178881))))) (node (node (node (node (lf 1106053) (lf 112155286855696) (lf 1108015261108060268) (lf 1106053)) (node (lf 131403519221931) (lf 819741997224149008) (lf 131403519221931) (lf 131403519221931)) (node (lf 62128917192721) (lf 86867861635102) (lf 62128917192721) (lf 62128917192721)) (node (lf 13724904574675183108148) (lf 1144019866924777536) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 9887797105876965343236) (lf 878307491057238046) (lf 1108015258624950280) (lf 9887797105876965343236)) (node (lf 65424633159703) (lf 105559559241744) (lf 65424633159703) (lf 65424633159703)) (node (lf 8523604047) (lf 9371864816135868874792) (lf 8523604047) (lf 8523604047)) (node (lf 8389533761) (lf 139646433230934) (lf 8389533761) (lf 8389533761))) (node (node (lf 10551816850382935736334) (lf 95663954616366) (lf 1098956382189060110) (lf 10551816850382935736334)) (node (lf 4362592303) (lf 918828892453175340) (lf 4362592303) (lf 4362592303)) (node (lf 16577798375) (lf 810743596881182766) (lf 16577798375) (lf 16577798375)) (node (lf 3506479) (lf 85221681070094) (lf 3506479) (lf 3506479))) (node (node (lf 31338833158153) (lf 5772001347) (lf 1044931881714122790) (lf 31338833158153)) (node (lf 5302214667) (lf 139648446742606) (lf 5302214667) (lf 5302214667)) (node (lf 9298226494919463764140) (lf 1144013269854961716) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3539291) (lf 107763951951940) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1409359877) (lf 139648916504592) (lf 1044913185854963720) (lf 1409359877)) (node (lf 132503030849709) (lf 92364211552272) (lf 132503030849709) (lf 132503030849709)) (node (lf 65427317907479) (lf 86867861749790) (lf 65427317907479) (lf 65427317907479)) (node (lf 16577880247) (lf 6443089992) (lf 16577880247) (lf 16577880247))) (node (node (lf 25840603766799) (lf 1144001175226966046) (lf 96766418944012) (lf 25840603766799)) (node (lf 35737953542185) (lf 5637783568) (lf 35737953542185) (lf 35737953542185)) (node (lf 1892581) (lf 783720899605282860) (lf 1892581) (lf 1892581)) (node (lf 3547567) (lf 90170355646472) (lf 3547567) (lf 3547567))) (node (node (lf 1368227) (lf 107214598111286) (lf 891802890870751254) (lf 1368227)) (node (lf 12819226783) (lf 1080959578550435886) (lf 12819226783) (lf 12819226783)) (node (lf 13282128667113555558440) (lf 864786791738638382) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3473723) (lf 16844783636) (lf 3473723) (lf 3473723))) (node (node (lf 1400875) (lf 138546787287107) (lf 127555160834104) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 6420223629252828135454) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 140203907735727) (lf 864791189785149494) (lf 140203907735727) (lf 140203907735727)) (node (lf 3342697) (lf 138001863180344) (lf 3342697) (lf 3342697)))) (node (node (node (lf 2617319431) (lf 105564056289344) (lf 891803990382395400) (lf 2617319431)) (node (lf 7717953587) (lf 864786790262095888) (lf 7717953587) (lf 7717953587)) (node (lf 1827037) (lf 783718699374067752) (lf 1827037) (lf 1827037)) (node (lf 1007723) (lf 1135019264605536332) (lf 1007723) (lf 1007723))) (node (node (lf 783713206178758790) (lf 107213658783784) (lf 747675606019391502) (lf 783713206178758790)) (node (lf 2056381) (lf 139646433230864) (lf 2056381) (lf 2056381)) (node (lf 7315726437) (lf 864785691690139692) (lf 7315726437) (lf 7315726437)) (node (lf 3522833) (lf 130852286480392) (lf 3522833) (lf 3522833))) (node (node (lf 8412490009117514285188) (lf 105559559266368) (lf 1071965570347876374) (lf 8412490009117514285188)) (node (lf 1728707) (lf 100066027814966) (lf 1728707) (lf 1728707)) (node (lf 1941613) (lf 95663954755630) (lf 1941613) (lf 1941613)) (node (lf 3211591) (lf 129752774836246) (lf 3211591) (lf 3211591))) (node (node (lf 11068532865973856059428) (lf 138551552344160) (lf 891820483057057848) (lf 11068532865973856059428)) (node (lf 44535523139655) (lf 6715398556030482104350) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584194665) (lf 1135007169977630774) (lf 7584194665) (lf 7584194665)) (node (lf 3449251) (lf 1130517868833275972) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9740205138888510980100) (lf 131952335356016) (lf 891820483057057800) (lf 9740205138888510980100)) (node (lf 93091568025198314593337380) (lf 1135006070465789968) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8389402717) (lf 864783492666884136) (lf 8389402717) (lf 8389402717)) (node (lf 140204310388959) (lf 131948912230478) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 47830836371475) (lf 94564442988588) (lf 7674593210272011567118) (lf 47830836371475)) (node (lf 4094074925) (lf 1080950782457413662) (lf 4094074925) (lf 4094074925)) (node (lf 15906676901) (lf 94564443127852) (lf 15906676901) (lf 15906676901)) (node (lf 3211559) (lf 936833944040112140) (lf 3211559) (lf 3211559))) (node (node (lf 127005875314855) (lf 138551552344136) (lf 891802890870915108) (lf 127005875314855)) (node (lf 126457193447558) (lf 10469670984) (lf 126457193447558) (lf 126457193447558)) (node (lf 139104127639757) (lf 864790089736650804) (lf 139104127639757) (lf 139104127639757)) (node (lf 3178833) (lf 91269867438118) (lf 3178833) (lf 3178833))) (node (node (lf 8707709976289488486564) (lf 98966515908624) (lf 8707800060372300988486) (lf 8707709976289488486564)) (node (lf 53331750412365) (lf 7527091324072197799966) (lf 53331750412365) (lf 53331750412365)) (node (lf 1085498367919587504) (lf 1144019866924679232) (lf 1085498367919587504) (lf 1085498367919587504)) (node (lf 13087506448) (lf 1062963871671484496) (lf 13087506448) (lf 13087506448))))) (node (node (node (node (lf 1597573) (lf 13086867472) (lf 1130538762373087342) (lf 1597573)) (node (lf 131403519221903) (lf 86866653331472) (lf 131403519221903) (lf 131403519221903)) (node (lf 16107839692) (lf 918821191174160414) (lf 16107839692) (lf 16107839692)) (node (lf 16980549861) (lf 1144019866924793920) (lf 16980549861) (lf 16980549861))) (node (node (lf 95118293049477) (lf 107212987547678) (lf 792711609138135052) (lf 95118293049477)) (node (lf 93696104730988573316399126) (lf 112155286896656) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 17047478430) (lf 1134999473396285480) (lf 17047478430) (lf 17047478430)) (node (lf 1729451534465237056) (lf 1135039055815114848) (lf 1729451534465237056) (lf 1729451534465237056))) (node (node (lf 86441664369572064459407374) (lf 1135014320159031342) (lf 8560226076996030562318) (lf 86441664369572064459407374)) (node (lf 4228309023) (lf 94568469757996) (lf 4228309023) (lf 4228309023)) (node (lf 16040911047) (lf 7084369475098456277038) (lf 16040911047) (lf 16040911047)) (node (lf 3424565) (lf 1130512367651176462) (lf 3424565) (lf 3424565))) (node (node (lf 10920724715757726105608) (lf 13087014990) (lf 882796790993584166) (lf 10920724715757726105608)) (node (lf 1053954476615417994) (lf 139648446742612) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 69826572574767) (lf 1135006070466068532) (lf 69826572574767) (lf 69826572574767)) (node (lf 3473761) (lf 114361021718608) (lf 3473761) (lf 3473761)))) (node (node (node (lf 2483134469) (lf 86871888125982) (lf 91262015422472) (lf 2483134469)) (node (lf 106114751766697) (lf 1134999473395925008) (lf 106114751766697) (lf 106114751766697)) (node (lf 12618104422856248672278) (lf 1080950779504492574) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140204310421687) (lf 6443139144) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 43433863536651) (lf 810740302842593320) (lf 1044931879969292300) (lf 43433863536651)) (node (lf 499763) (lf 138546787237904) (lf 499763) (lf 499763)) (node (lf 1876131) (lf 810742496161595436) (lf 1876131) (lf 1876131)) (node (lf 3260681) (lf 16845766664) (lf 3260681) (lf 3260681))) (node (node (lf 29140078370853) (lf 1080963977066709046) (lf 936839987327189014) (lf 29140078370853)) (node (lf 1581121) (lf 864790094971142196) (lf 1581121) (lf 1581121)) (node (lf 132506789404841) (lf 9371810776238875213870) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408193) (lf 129752774836244) (lf 3408193) (lf 3408193))) (node (node (lf 7181033515) (lf 6443155523) (lf 135251742343224) (lf 7181033515)) (node (lf 114912724033677) (lf 756691604051656734) (lf 114912724033677) (lf 114912724033677)) (node (lf 9372026984762366017710) (lf 9371810780636921724982) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3211631) (lf 127553751547960) (lf 3211631) (lf 3211631)))) (node (node (node (lf 4764852231) (lf 112161126056012) (lf 107763951239176) (lf 4764852231)) (node (lf 12282388627) (lf 95663954444304) (lf 12282388627) (lf 12282388627)) (node (lf 1810587) (lf 7527082322370501181480) (lf 1810587) (lf 1810587)) (node (lf 2056427) (lf 1144026463994544204) (lf 2056427) (lf 2056427))) (node (node (lf 44531361882121) (lf 1144006675268616232) (lf 936826793187524622) (lf 44531361882121)) (node (lf 2056383) (lf 756691609286148126) (lf 2056383) (lf 2056383)) (node (lf 7852630117) (lf 8855301941074556616748) (lf 7852630117) (lf 7852630117)) (node (lf 3326231) (lf 698136016963354636) (lf 3326231) (lf 3326231))) (node (node (lf 30239724216359) (lf 1080971125838446656) (lf 747687701855387684) (lf 30239724216359)) (node (lf 97926681115941660810297348) (lf 1144014371380248630) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 59930564993069) (lf 1135002771931185198) (lf 59930564993069) (lf 59930564993069)) (node (lf 3424585) (lf 747687708499165220) (lf 3424585) (lf 3424585))) (node (node (lf 97318390292645) (lf 1135039058432458864) (lf 1062977062656868408) (lf 97318390292645)) (node (lf 61028331806735) (lf 783713203023888414) (lf 61028331806735) (lf 61028331806735)) (node (lf 13577312605488510992464) (lf 1135007169977696310) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3391869) (lf 1130534361507938372) (lf 3391869) (lf 3391869)))) (node (node (node (lf 9740205152083120300036) (lf 138548935098435) (lf 1107993268392067080) (lf 9740205152083120300036)) (node (lf 1098981675319574692) (lf 918834384642424848) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16980353229) (lf 9371810772940340330536) (lf 16980353229) (lf 16980353229)) (node (lf 1148555360443678942) (lf 138546787385422) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10256632915856606773254) (lf 1135001675037114412) (lf 96766553161742) (lf 10256632915856606773254)) (node (lf 12953559213) (lf 864783497901375528) (lf 12953559213) (lf 12953559213)) (node (lf 1892455) (lf 1144008871808516140) (lf 1892455) (lf 1892455)) (node (lf 3424553) (lf 1130533258238197772) (lf 3424553) (lf 3424553))) (node (node (lf 6715398561535624495238) (lf 112163272900684) (lf 7674728330355460833316) (lf 6715398561535624495238)) (node (lf 40136939708425) (lf 138548935098440) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507057823917) (lf 9371810779537410097204) (lf 132507057823917) (lf 132507057823917)) (node (lf 3391829) (lf 1130517866820010022) (lf 3391829) (lf 3391829))) (node (node (lf 1433647) (lf 112160655638544) (lf 9076861042636729712710) (lf 1433647)) (node (lf 44535523123217) (lf 9297978755151535980574) (lf 44535523123217) (lf 44535523123217)) (node (lf 1085497268139327664) (lf 918839883542921280) (lf 1085497268139327664) (lf 1085497268139327664)) (node (lf 107213658325008) (lf 1130538760359821392) (lf 107213658325008) (lf 107213658325008))))) (node (node (node (node (lf 1597575) (lf 6442999824) (lf 96766418583560) (lf 1597575)) (node (lf 7010555477762724118670) (lf 1080950779503951888) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5839151123) (lf 86867190595614) (lf 5839151123) (lf 5839151123)) (node (lf 1135041812513980596) (lf 9298239982621621616704) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 774704907278172292) (lf 86867861594142) (lf 9076437672385918910476) (lf 774704907278172292)) (node (lf 1107989974220161190) (lf 138546787188752) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 876645) (lf 1080956277062631464) (lf 876645) (lf 876645)) (node (lf 3219847) (lf 129752774959212) (lf 3219847) (lf 3219847))) (node (node (lf 12953313437) (lf 864790088998453300) (lf 96768029392916) (lf 12953313437)) (node (lf 8523341855) (lf 810743600907714606) (lf 8523341855) (lf 8523341855)) (node (lf 15503777959) (lf 819750796135940142) (lf 15503777959) (lf 15503777959)) (node (lf 3473719) (lf 1130531059349127182) (lf 3473719) (lf 3473719))) (node (node (lf 128104984289447) (lf 138546787237955) (lf 1071947978161717286) (lf 128104984289447)) (node (lf 59928820162629) (lf 139648446742614) (lf 59928820162629) (lf 59928820162629)) (node (lf 61029808201775) (lf 1144013269855109172) (lf 61029808201775) (lf 61029808201775)) (node (lf 3162467) (lf 129754184507500) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4630814725) (lf 94568940011564) (lf 96768029392904) (lf 4630814725)) (node (lf 864788446912544936) (lf 94563234840592) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 761939) (lf 9372026940224896368670) (lf 761939) (lf 761939)) (node (lf 2023669) (lf 138546787385416) (lf 2023669) (lf 2023669))) (node (node (lf 81605370723237347941498886) (lf 878307491728326696) (lf 1044912086343680012) (lf 81605370723237347941498886)) (node (lf 1007679) (lf 138546787287056) (lf 1007679) (lf 1007679)) (node (lf 1892515) (lf 9371756731943835041836) (lf 1892515) (lf 1892515)) (node (lf 3162383) (lf 138001863180296) (lf 3162383) (lf 3162383))) (node (node (lf 88255274414891845003001860) (lf 918839882200670272) (lf 114361021104150) (lf 88255274414891845003001860)) (node (lf 106115624304816) (lf 98966516269108) (lf 106115624304816) (lf 106115624304816)) (node (lf 16175145129) (lf 918829987938271278) (lf 16175145129) (lf 16175145129)) (node (lf 3522881) (lf 137999849668630) (lf 3522881) (lf 3522881))) (node (node (lf 15772016811) (lf 138546787303491) (lf 936857585956028486) (lf 15772016811)) (node (lf 130305886822541) (lf 6715389548831227346974) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144045712696983726) (lf 1135007169977581622) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3482023) (lf 130852286480440) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208351879) (lf 13087506510) (lf 129754184122376) (lf 11208351879)) (node (lf 31339638579237) (lf 819754091852234768) (lf 31339638579237) (lf 31339638579237)) (node (lf 1826971) (lf 7084369471799921393704) (lf 1826971) (lf 1826971)) (node (lf 1139548161054703836) (lf 1080976068271931468) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1225023080250851336) (lf 864785697394393132) (lf 6125057700878335901710) (lf 1225023080250851336)) (node (lf 1400987) (lf 819742004069449758) (lf 1400987) (lf 1400987)) (node (lf 7852564517) (lf 1135001672419442732) (lf 7852564517) (lf 7852564517)) (node (lf 3473695) (lf 738667307118845964) (lf 3473695) (lf 3473695))) (node (node (lf 88858040197222780681601030) (lf 1144019866924638272) (lf 882802294994272292) (lf 88858040197222780681601030)) (node (lf 125357547602052) (lf 105563585937472) (lf 125357547602052) (lf 125357547602052)) (node (lf 68726792429613) (lf 1144009971320225838) (lf 68726792429613) (lf 68726792429613)) (node (lf 3391821) (lf 137999715598372) (lf 3391821) (lf 3391821))) (node (node (lf 130303739125901) (lf 1144046259834699888) (lf 8781541999571487998020) (lf 130303739125901)) (node (lf 61028197523471) (lf 7084360459103108497438) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192074449) (lf 1144014369366736950) (lf 132507192074449) (lf 132507192074449)) (node (lf 3539325) (lf 1130531063107223622) (lf 3539325) (lf 3539325)))) (node (node (node (lf 13624254603) (lf 139651064234110) (lf 1098987168514752520) (lf 13624254603)) (node (lf 134153036538020) (lf 100062001020944) (lf 134153036538020) (lf 134153036538020)) (node (lf 1826911) (lf 92365419773992) (lf 1826911) (lf 1826911)) (node (lf 9408965512754617893054) (lf 6443155540) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1286299) (lf 864786796906020910) (lf 1044931880103510030) (lf 1286299)) (node (lf 12685058205) (lf 92369446502440) (lf 12685058205) (lf 12685058205)) (node (lf 7047274535) (lf 9298239971626505338924) (lf 7047274535) (lf 7047274535)) (node (lf 3440941) (lf 738668412469018638) (lf 3440941) (lf 3440941))) (node (node (lf 8486322024707295297670) (lf 112163273048140) (lf 8781587017975575740452) (lf 8486322024707295297670)) (node (lf 57729796874309) (lf 112160655802444) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104127590605) (lf 98962489540660) (lf 139104127590605) (lf 139104127590605)) (node (lf 3408215) (lf 1130533259983028262) (lf 3408215) (lf 3408215))) (node (node (lf 61026049777679) (lf 10469769232) (lf 9076897092324469669996) (lf 61026049777679)) (node (lf 53331750395977) (lf 864777995511398430) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662515) (lf 105558888267840) (lf 16443662515) (lf 16443662515)) (node (lf 107214061027344) (lf 1130534363923857512) (lf 107214061027344) (lf 107214061027344)))))) (node (node (node (node (node (lf 286727) (lf 107215269134352) (lf 1099008061853302892) (lf 286727)) (node (lf 11142328850567594819598) (lf 774706000279355408) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62128917192777) (lf 9371810767442782191646) (lf 62128917192777) (lf 62128917192777)) (node (lf 64329148440629) (lf 105559559405632) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 24740152582149) (lf 819744752982736926) (lf 1062977062656868360) (lf 24740152582149)) (node (lf 65424767508519) (lf 105558351282192) (lf 65424767508519) (lf 65424767508519)) (node (lf 6376054863) (lf 918826689403387944) (lf 6376054863) (lf 6376054863)) (node (lf 8523751489) (lf 1144052852273938516) (lf 8523751489) (lf 8523751489))) (node (node (lf 14832345229) (lf 107214061289518) (lf 1044913185855307790) (lf 14832345229)) (node (lf 9298023808193998979228) (lf 810742501396086828) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7986798631) (lf 7527082325669036064814) (lf 7986798631) (lf 7986798631)) (node (lf 3408175) (lf 96767426281486) (lf 3408175) (lf 3408175))) (node (node (lf 31338833174537) (lf 1144026466477916236) (lf 96768163774502) (lf 31338833174537)) (node (lf 1663051) (lf 10469769294) (lf 1663051) (lf 1663051)) (node (lf 9298240007368016167084) (lf 9298077846437966217268) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3391835) (lf 11812429880) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7158066364012550996100) (lf 138549404860432) (lf 78069083783176) (lf 7158066364012550996100)) (node (lf 8781505959233624260750) (lf 864783491727163408) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544308438262509879316) (lf 86867861733406) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13798732086116386390070) (lf 1080976068271767624) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 918828892453707908) (lf 1134996726899245086) (lf 8707601870102859120652) (lf 918828892453707908)) (node (lf 35737953558581) (lf 1080976068271767568) (lf 35737953558581) (lf 35737953558581)) (node (lf 843843) (lf 6715398563727063498796) (lf 843843) (lf 843843)) (node (lf 3449251) (lf 137998238859272) (lf 3449251) (lf 3449251))) (node (node (lf 319523) (lf 864791194952532022) (lf 1044943972181000212) (lf 319523)) (node (lf 12819292335) (lf 95667981287470) (lf 12819292335) (lf 12819292335)) (node (lf 13282160193960349040712) (lf 7527136368864564609070) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3359035) (lf 137999849668628) (lf 3359035) (lf 3359035))) (node (node (lf 127554691580068) (lf 6443139139) (lf 107763951239224) (lf 127554691580068)) (node (lf 100344237589254090412032012) (lf 1144046257217454192) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507192090799) (lf 7527136373262611120182) (lf 132507192090799) (lf 132507192090799)) (node (lf 3211625) (lf 138005085290612) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1105927) (lf 98966986522676) (lf 1062939679260966920) (lf 1105927)) (node (lf 1466419) (lf 1135001672419213328) (lf 1466419) (lf 1466419)) (node (lf 1007711) (lf 774711501327269928) (lf 1007711) (lf 1007711)) (node (lf 1024123) (lf 112155958034508) (lf 1024123) (lf 1024123))) (node (node (lf 95667109314694) (lf 92369916117032) (lf 96766552866830) (lf 95667109314694)) (node (lf 1548467) (lf 139646433148944) (lf 1548467) (lf 1548467)) (node (lf 1990819) (lf 9297978762848117375020) (lf 1990819) (lf 1990819)) (node (lf 3440913) (lf 138004279394312) (lf 3440913) (lf 3440913))) (node (node (lf 125906229502117) (lf 105558888177728) (lf 936857579513495574) (lf 125906229502117)) (node (lf 1614019) (lf 100066027700278) (lf 1614019) (lf 1614019)) (node (lf 16040943819) (lf 1080959575597367342) (lf 16040943819) (lf 16040943819)) (node (lf 3260741) (lf 138001997414422) (lf 3260741) (lf 3260741))) (node (node (lf 59926403964941) (lf 131954482479200) (lf 1107999869354557520) (lf 59926403964941)) (node (lf 8707854109071898132620) (lf 9297933719155262193694) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584211049) (lf 9298077847537477845046) (lf 7584211049) (lf 7584211049)) (node (lf 3277175) (lf 891820486613844036) (lf 3277175) (lf 3277175)))) (node (node (node (lf 40133315338247) (lf 10469769283) (lf 114354578456584) (lf 40133315338247)) (node (lf 64325255864341) (lf 98961818288144) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810525) (lf 9297978760649094119464) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 9372081008709192351820) (lf 2089087) (lf 2089087))) (node (node (lf 46732801122309) (lf 94568939372588) (lf 8560027918612425900046) (lf 46732801122309)) (node (lf 4362575925) (lf 86871888265246) (lf 4362575925) (lf 4362575925)) (node (lf 15638241445) (lf 94564443078700) (lf 15638241445) (lf 15638241445)) (node (lf 3309861) (lf 137998104985612) (lf 3309861) (lf 3309861))) (node (node (lf 96218610196615) (lf 13086933064) (lf 1071953479344177188) (lf 96218610196615)) (node (lf 15436669122) (lf 1144019868938387520) (lf 15436669122) (lf 15436669122)) (node (lf 139104396091627) (lf 819754094670823476) (lf 139104396091627) (lf 139104396091627)) (node (lf 3408207) (lf 96768164585510) (lf 3408207) (lf 3408207))) (node (node (lf 130304007577741) (lf 92369446043664) (lf 8781695121958818873412) (lf 130304007577741)) (node (lf 100949364644899552838074382) (lf 9297969747952281223198) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057660081) (lf 105559559307328) (lf 132507057660081) (lf 132507057660081)) (node (lf 3211649) (lf 1130538759688732742) (lf 3211649) (lf 3211649))))) (node (node (node (node (lf 1138821) (lf 112163272884240) (lf 1108015258960576620) (lf 1138821)) (node (lf 105015240155303) (lf 864777994168942608) (lf 105015240155303) (lf 105015240155303)) (node (lf 101553901283135817486237712) (lf 1134993975838048286) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16980549875) (lf 105559559422016) (lf 16980549875) (lf 16980549875))) (node (node (lf 81000834017446539126980612) (lf 107212987498526) (lf 639588114377064460) (lf 81000834017446539126980612)) (node (lf 93694038668630720082395158) (lf 1080969471201902608) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6375989279) (lf 92365419823144) (lf 6375989279) (lf 6375989279)) (node (lf 8389402689) (lf 1135039055815114838) (lf 8389402689) (lf 8389402689))) (node (node (lf 10551960965571011592206) (lf 107214061436974) (lf 7674728318260832927758) (lf 10551960965571011592206)) (node (lf 4362592287) (lf 94568469610540) (lf 4362592287) (lf 4362592287)) (node (lf 15638257863) (lf 8855247898978539700270) (lf 15638257863) (lf 15638257863)) (node (lf 3522863) (lf 137998239203342) (lf 3522863) (lf 3522863))) (node (node (lf 57728185999397) (lf 13086933070) (lf 1062946280223637542) (lf 57728185999397)) (node (lf 99740291179273090748661770) (lf 10469769300) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9298240007367613317292) (lf 1135006070466052148) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3318163) (lf 138001864065092) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 139646432993296) (lf 1062927584632881160) (lf 2483101701)) (node (lf 106114751783081) (lf 92364614205456) (lf 106114751783081) (lf 106114751783081)) (node (lf 65426780905495) (lf 1080950779504410654) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783975) (lf 131948912164936) (lf 17114783975) (lf 17114783975))) (node (node (lf 43432789811215) (lf 1144021518340046878) (lf 882802293383659532) (lf 43432789811215)) (node (lf 1405154423445291048) (lf 5772001296) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1925349) (lf 9371729710346070769708) (lf 1925349) (lf 1925349)) (node (lf 3383707) (lf 91269867290632) (lf 3383707) (lf 3383707))) (node (node (lf 1400995) (lf 107214598225974) (lf 936838887815544854) (lf 1400995)) (node (lf 17114325167) (lf 1135002774078980142) (lf 17114325167) (lf 17114325167)) (node (lf 13282160193960348811304) (lf 864786792409727022) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3506491) (lf 138001863180308) (lf 3506491) (lf 3506491))) (node (node (lf 3154485291) (lf 138551552344148) (lf 129754184122424) (lf 3154485291)) (node (lf 100344827939109294114897932) (lf 6715371534432717832222) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203773485231) (lf 864791190456238134) (lf 140203773485231) (lf 140203773485231)) (node (lf 3195245) (lf 138001997414456) (lf 3195245) (lf 3195245)))) (node (node (node (lf 4764803079) (lf 105563585798208) (lf 936839987327189000) (lf 4764803079)) (node (lf 12282405043) (lf 918829986595848208) (lf 12282405043) (lf 12282405043)) (node (lf 1810643) (lf 783718700582027304) (lf 1810643) (lf 1810643)) (node (lf 2072827) (lf 1144026463994495052) (lf 2072827) (lf 2072827))) (node (node (lf 9346855575561) (lf 1080956280485314600) (lf 96766552883214) (lf 9346855575561)) (node (lf 1564851) (lf 1135039055815114768) (lf 1564851) (lf 1564851)) (node (lf 7852597349) (lf 864785692092792876) (lf 7852597349) (lf 7852597349)) (node (lf 3277077) (lf 138004682096648) (lf 3277077) (lf 3277077))) (node (node (lf 8412526037914533249156) (lf 107215269396544) (lf 1107994367903711254) (lf 8412526037914533249156)) (node (lf 1613893) (lf 100066027896886) (lf 1613893) (lf 1613893)) (node (lf 68727060930667) (lf 1135002771931168814) (lf 68727060930667) (lf 68727060930667)) (node (lf 3227975) (lf 138004547862550) (lf 3227975) (lf 3227975))) (node (node (lf 11068532857727317475340) (lf 139648916504672) (lf 936856480001851448) (lf 11068532857727317475340)) (node (lf 61028331806795) (lf 7084333437505344225310) (lf 61028331806795) (lf 61028331806795)) (node (lf 62129722695761) (lf 100062001266742) (lf 62129722695761) (lf 62129722695761)) (node (lf 3187075) (lf 1130531062973005892) (lf 3187075) (lf 3187075)))) (node (node (node (lf 79791760605864921497911300) (lf 131951865233475) (lf 936856480001851400) (lf 79791760605864921497911300)) (node (lf 134702322573477) (lf 1144013269854748688) (lf 134702322573477) (lf 134702322573477)) (node (lf 6241820749) (lf 864783493874843688) (lf 6241820749) (lf 6241820749)) (node (lf 140204310388927) (lf 138546787303502) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 47832446984211) (lf 107213927219244) (lf 8560036925811680657422) (lf 47832446984211)) (node (lf 8389107765) (lf 1134993977985957918) (lf 8389107765) (lf 8389107765)) (node (lf 16443547845) (lf 1144008871808499756) (lf 16443547845) (lf 16443547845)) (node (lf 3260711) (lf 1130517865075179532) (lf 3260711) (lf 3260711))) (node (node (lf 100617059360903) (lf 139651063988296) (lf 936838887815708708) (lf 100617059360903)) (node (lf 126457193447558) (lf 10469687368) (lf 126457193447558) (lf 126457193447558)) (node (lf 139104127639725) (lf 864790090944610356) (lf 139104127639725) (lf 139104127639725)) (node (lf 3211601) (lf 137999849816102) (lf 3211601) (lf 3211601))) (node (node (lf 8707709976289488486540) (lf 100066027552784) (lf 8781695123058330501190) (lf 8707709976289488486540)) (node (lf 62127843434573) (lf 819741998834958366) (lf 62127843434573) (lf 62127843434573)) (node (lf 8892402629997261095088) (lf 918839882334961728) (lf 8892402629997261095088) (lf 8892402629997261095088)) (node (lf 89620801110032) (lf 1130533262801600592) (lf 89620801110032) (lf 89620801110032))))) (node (node (node (node (lf 1138823) (lf 5771911184) (lf 1130538762775740532) (lf 1138823)) (node (lf 96218744414351) (lf 86867055984656) (lf 96218744414351) (lf 96218744414351)) (node (lf 1966289) (lf 918821191845249054) (lf 1966289) (lf 1966289)) (node (lf 16980549813) (lf 1080969471202164800) (lf 16980549813) (lf 16980549813))) (node (node (lf 112710479093893) (lf 86867190505502) (lf 639588116658765836) (lf 112710479093893)) (node (lf 135801968418983) (lf 5235081232) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321745) (lf 92365419888680) (lf 6510321745) (lf 6510321745)) (node (lf 3162371) (lf 1144046255204073568) (lf 3162371) (lf 3162371))) (node (node (lf 12819095695) (lf 1144009973803499566) (lf 9002947934765865107470) (lf 12819095695)) (node (lf 8523341879) (lf 1080958479038808108) (lf 8523341879) (lf 8523341879)) (node (lf 16040911015) (lf 7527091332868290822190) (lf 16040911015) (lf 16040911015)) (node (lf 3359031) (lf 936833944174329870) (lf 3359031) (lf 3359031))) (node (node (lf 10920940888539839889416) (lf 131948912164931) (lf 936839987327336486) (lf 10920940888539839889416)) (node (lf 1679437) (lf 10469769302) (lf 1679437) (lf 1679437)) (node (lf 62129856700463) (lf 1144013269855027252) (lf 62129856700463) (lf 62129856700463)) (node (lf 3490145) (lf 138002669371472) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630618117) (lf 107212988186654) (lf 108856348950536) (lf 4630618117)) (node (lf 132503030833321) (lf 810742494416699408) (lf 132503030833321) (lf 132503030833321)) (node (lf 12618104422856248573974) (lf 1134993975838244894) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140204310323383) (lf 6443155528) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 43433863667727) (lf 819747502097350696) (lf 1062946278478807052) (lf 43433863667727)) (node (lf 499755) (lf 139646433083408) (lf 499755) (lf 499755)) (node (lf 1925351) (lf 810742496698466348) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 10402332680) (lf 3293449) (lf 3293449))) (node (node (lf 55528357437477) (lf 1135007172595253302) (lf 1062940778772611094) (lf 55528357437477)) (node (lf 1441187619047702584) (lf 918833290499686452) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638257833) (lf 95663954657326) (lf 15638257833) (lf 15638257833)) (node (lf 3440961) (lf 138004547862548) (lf 3440961) (lf 3440961))) (node (node (lf 11745468587) (lf 13087014998) (lf 891820490170613828) (lf 11745468587)) (node (lf 130306960662733) (lf 756691605259616286) (lf 130306960662733) (lf 130306960662733)) (node (lf 1080995317913796782) (lf 100061330079798) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3285391) (lf 138004279394360) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617434119) (lf 112163273539660) (lf 108863462883336) (lf 2617434119)) (node (lf 16308953267) (lf 1080959575597105168) (lf 16308953267) (lf 16308953267)) (node (lf 1827027) (lf 810740298346299432) (lf 1827027) (lf 1827027)) (node (lf 2072701) (lf 112156629188684) (lf 2072701) (lf 2072701))) (node (node (lf 1224988445433233416) (lf 1144021519011135528) (lf 1044913185855029262) (lf 1224988445433233416)) (node (lf 1466539) (lf 774706007795662878) (lf 1466539) (lf 1466539)) (node (lf 7315693637) (lf 9298023798844391161900) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 1130481581190922252) (lf 3359007) (lf 3359007))) (node (node (lf 25841275035655) (lf 1135012670153392192) (lf 7674593222366639472676) (lf 25841275035655)) (node (lf 125358017388738) (lf 105563585839168) (lf 125358017388738) (lf 125358017388738)) (node (lf 68727060930637) (lf 1144009971320143918) (lf 68727060930637) (lf 68727060930637)) (node (lf 3457353) (lf 1130494776941264932) (lf 3457353) (lf 3457353))) (node (node (lf 97318390292621) (lf 1135039060579942512) (lf 1108015258624950328) (lf 97318390292621)) (node (lf 61028197556295) (lf 8855220868584682405918) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507192107241) (lf 1144014369366655030) (lf 132507192107241) (lf 132507192107241)) (node (lf 3416479) (lf 1130537660042870852) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1138699) (lf 139648446742563) (lf 936857579513495560) (lf 1138699)) (node (lf 134153036538034) (lf 100060793061392) (lf 134153036538034) (lf 134153036538034)) (node (lf 14832738461) (lf 918826688061177896) (lf 14832738461) (lf 14832738461)) (node (lf 1148555360443678910) (lf 139646433230926) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10256777044238822162438) (lf 1135014320024813612) (lf 882802293517877262) (lf 10256777044238822162438)) (node (lf 12953559197) (lf 92369446305832) (lf 12953559197) (lf 12953559197)) (node (lf 7449944167) (lf 1080958476085887020) (lf 7449944167) (lf 7449944167)) (node (lf 3457321) (lf 1130537656284774412) (lf 3457321) (lf 3457321))) (node (node (lf 8486322024707362447522) (lf 112155823800387) (lf 7674737337554715590692) (lf 8486322024707362447522)) (node (lf 57729796874311) (lf 139648446742600) (lf 57729796874311) (lf 57729796874311)) (node (lf 139104396091597) (lf 98961281581108) (lf 139104396091597) (lf 139104396091597)) (node (lf 3424597) (lf 1044926383417786406) (lf 3424597) (lf 3424597))) (node (node (lf 61026049810471) (lf 10469621776) (lf 9076861048134287851600) (lf 61026049810471)) (node (lf 62128917192783) (lf 864777994706092062) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986913395) (lf 8855355995265201438784) (lf 7986913395) (lf 7986913395)) (node (lf 94568939094032) (lf 1062977065811017832) (lf 94568939094032) (lf 94568939094032))))) (node (node (node (node (lf 1204363) (lf 13087014928) (lf 78066802081800) (lf 1204363)) (node (lf 8781505959783715651750) (lf 1134993975837704208) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 133055068520594) (lf 86867861684254) (lf 133055068520594) (lf 133055068520594)) (node (lf 2023543) (lf 9372026958916594040896) (lf 2023543) (lf 2023543))) (node (node (lf 918820095354028164) (lf 107212987695134) (lf 936825693675880460) (lf 918820095354028164)) (node (lf 135252682399922) (lf 139646433034256) (lf 135252682399922) (lf 135252682399922)) (node (lf 942181) (lf 1134999473396383784) (lf 942181) (lf 942181)) (node (lf 3227907) (lf 138005084799003) (lf 3227907) (lf 3227907))) (node (node (lf 1581215) (lf 98962489376803) (lf 936838887815544852) (lf 1581215)) (node (lf 12953575607) (lf 819750800162471982) (lf 12953575607) (lf 12953575607)) (node (lf 9076870068535266164902) (lf 8855256906177794457646) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522871) (lf 1062934733740933134) (lf 3522871) (lf 3522871))) (node (node (lf 128104984289445) (lf 138551552344142) (lf 1098969576328593446) (lf 128104984289445)) (node (lf 44535388872717) (lf 131951865233504) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438094895) (lf 9298239976024551850036) (lf 69826438094895) (lf 69826438094895)) (node (lf 3195235) (lf 138004548419692) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11074117765) (lf 94568469520428) (lf 90163711868936) (lf 11074117765)) (node (lf 1080961229026328744) (lf 94563637493776) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 761931) (lf 9372080983420424912926) (lf 761931) (lf 761931)) (node (lf 2023657) (lf 139646433230920) (lf 2023657) (lf 2023657))) (node (node (lf 96217938911371) (lf 92369916067880) (lf 1071933684510556172) (lf 96217938911371)) (node (lf 417835) (lf 139646433132560) (lf 417835) (lf 417835)) (node (lf 1990891) (lf 7084369473998944649260) (lf 1990891) (lf 1990891)) (node (lf 3211535) (lf 138001997414408) (lf 3211535) (lf 3211535))) (node (node (lf 99517413531813) (lf 918841539252813888) (lf 135251742343190) (lf 99517413531813)) (node (lf 565315) (lf 1080962877085319220) (lf 565315) (lf 565315)) (node (lf 1080992019110461608) (lf 9298077843139431333934) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3547567) (lf 11812429846) (lf 3547567) (lf 3547567))) (node (node (lf 8633859947400709554314) (lf 138551552344150) (lf 1044943977013116998) (lf 8633859947400709554314)) (node (lf 130306960629901) (lf 7084324430306089467934) (lf 130306960629901) (lf 130306960629901)) (node (lf 1974385) (lf 1144014369366540342) (lf 1974385) (lf 1974385)) (node (lf 3424627) (lf 138004682096696) (lf 3424627) (lf 3424627)))) (node (node (node (lf 13355835527) (lf 10469670979) (lf 130853695766536) (lf 13355835527)) (node (lf 31339638579221) (lf 864790088797028368) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728667) (lf 819747495990444072) (lf 1728667) (lf 1728667)) (node (lf 1139548161054703804) (lf 1135019264605683788) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1225023080250834952) (lf 878307491996762156) (lf 792723703900438542) (lf 1225023080250834952)) (node (lf 2056363) (lf 864778000343236638) (lf 2056363) (lf 2056363)) (node (lf 6778560549) (lf 1144008871808401452) (lf 6778560549) (lf 6778560549)) (node (lf 3490079) (lf 1130493675819008012) (lf 3490079) (lf 3490079))) (node (node (lf 88859811084653856798556166) (lf 1144021520621748288) (lf 891809494249029668) (lf 88859811084653856798556166)) (node (lf 47834058006599) (lf 105563585953856) (lf 47834058006599) (lf 47834058006599)) (node (lf 68726792233005) (lf 9298239972726016966702) (lf 68726792233005) (lf 68726792233005)) (node (lf 3457357) (lf 1130517866685792292) (lf 3457357) (lf 3457357))) (node (node (lf 103915728511141) (lf 1144052854756982908) (lf 9002902928456405270596) (lf 103915728511141)) (node (lf 100949364644900102929465414) (lf 7527082316872943042590) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192074417) (lf 9298239977124063477814) (lf 132507192074417) (lf 132507192074417)) (node (lf 3383707) (lf 1062958374113345606) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11476787339) (lf 756694358199435294) (lf 1107994367903711240) (lf 11476787339)) (node (lf 1499191) (lf 1080963973643681808) (lf 1499191) (lf 1499191)) (node (lf 6510338135) (lf 1080956277062434856) (lf 6510338135) (lf 6510338135)) (node (lf 8523849841) (lf 138546787385428) (lf 8523849841) (lf 8523849841))) (node (node (lf 1302683) (lf 864786790463569966) (lf 1071953477867782158) (lf 1302683)) (node (lf 16980091061) (lf 1080956280015552552) (lf 16980091061) (lf 16980091061)) (node (lf 7986864231) (lf 9372026947921477763116) (lf 7986864231) (lf 7986864231)) (node (lf 3457325) (lf 1130493675953225742) (lf 3457325) (lf 3457325))) (node (node (lf 1384489) (lf 1080976071694614604) (lf 9002947946860493013028) (lf 1384489)) (node (lf 44535120437257) (lf 1080976071224852556) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127590573) (lf 918833285265195060) (lf 139104127590573) (lf 139104127590573)) (node (lf 3424599) (lf 1130534359494672422) (lf 3424599) (lf 3424599))) (node (node (lf 11142112669538808283150) (lf 131951865233424) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 44535388905489) (lf 864777995645616158) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577880275) (lf 105559559356480) (lf 16577880275) (lf 16577880275)) (node (lf 98966985670672) (lf 1130537662458789992) (lf 98966985670672) (lf 98966985670672)))))) (node (node (node (node (node (lf 548871) (lf 4832124944) (lf 1130537662727225452) (lf 548871)) (node (lf 91277957943849737030778894) (lf 783713199668314128) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53331750363153) (lf 918821190503039006) (lf 53331750363153) (lf 53331750363153)) (node (lf 68727329169461) (lf 1080969471202066496) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 42332338626565) (lf 864780749256523806) (lf 1071984262045827080) (lf 42332338626565)) (node (lf 65424767508503) (lf 105558753935376) (lf 65424767508503) (lf 65424767508503)) (node (lf 8523604055) (lf 8855355982071061905448) (lf 8523604055) (lf 8523604055)) (node (lf 8523620417) (lf 131948912312406) (lf 8523620417) (lf 8523620417))) (node (node (lf 990895282651873420) (lf 95663283527726) (lf 1062927584633225230) (lf 990895282651873420)) (node (lf 1564735) (lf 819749700650844204) (lf 1564735) (lf 1564735)) (node (lf 6912794663) (lf 810743595673223214) (lf 6912794663) (lf 6912794663)) (node (lf 3440943) (lf 96766553710606) (lf 3440943) (lf 3440943))) (node (node (lf 57728185999399) (lf 1144026463994478659) (lf 891809494383247398) (lf 57728185999399)) (node (lf 5302231115) (lf 131951865233486) (lf 5302231115) (lf 5302231115)) (node (lf 8855504637150434525356) (lf 98962489589812) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3440987) (lf 11812167736) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1089541) (lf 138546787147792) (lf 882783596853706760) (lf 1089541)) (node (lf 97318524526761) (lf 92363808899088) (lf 97318524526761) (lf 97318524526761)) (node (lf 102762974726246480931749908) (lf 1134993975838146590) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13798700558169410289718) (lf 1135019264605519944) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1171471) (lf 1134993975838007326) (lf 792724803277864972) (lf 1171471)) (node (lf 31339772813353) (lf 1135019264605519888) (lf 31339772813353) (lf 31339772813353)) (node (lf 843811) (lf 7084333445201925619756) (lf 843811) (lf 843811)) (node (lf 3482023) (lf 16844488712) (lf 3482023) (lf 3482023))) (node (node (lf 352291) (lf 864791188510081078) (lf 1108015258624950292) (lf 352291)) (node (lf 12819292319) (lf 95667981303854) (lf 12819292319) (lf 12819292319)) (node (lf 13282160193960349040680) (lf 864786791201767470) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3391803) (lf 11812429844) (lf 3391803) (lf 3391803))) (node (node (lf 127555161366694) (lf 13087014996) (lf 108863462883384) (lf 127555161366694)) (node (lf 100344827885064449117683724) (lf 1144052854287220860) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 140203907735783) (lf 864791189248278582) (lf 140203907735783) (lf 140203907735783)) (node (lf 3260777) (lf 135251742646390) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1006706695) (lf 100066498150454) (lf 96768163627016) (lf 1006706695)) (node (lf 3691421747) (lf 1144008871808172048) (lf 3691421747) (lf 3691421747)) (node (lf 680011) (lf 7084333443002902364200) (lf 680011) (lf 680011)) (node (lf 1040507) (lf 112156629123148) (lf 1040507) (lf 1040507))) (node (node (lf 95668115988618) (lf 107213658636328) (lf 936826793187508238) (lf 95668115988618)) (node (lf 1548459) (lf 131948912312336) (lf 1548459) (lf 1548459)) (node (lf 8929278100447367282850) (lf 864785691287486508) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457297) (lf 129752774836232) (lf 3457297) (lf 3457297))) (node (node (lf 6641602578041397330052) (lf 105559559241763) (lf 1044943972181000214) (lf 6641602578041397330052)) (node (lf 1630403) (lf 918834390011314230) (lf 1630403) (lf 1630403)) (node (lf 16040943787) (lf 1135002771931119662) (lf 16040943787) (lf 16040943787)) (node (lf 3342661) (lf 138002668584982) (lf 3342661) (lf 3342661))) (node (node (lf 59926403915789) (lf 138549404860512) (lf 1071984266475061352) (lf 59926403915789)) (node (lf 8707854107422429315212) (lf 9371720695450234617886) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856913489) (lf 100062001217590) (lf 62129856913489) (lf 62129856913489)) (node (lf 3309943) (lf 1130512371275055172) (lf 3309943) (lf 3309943)))) (node (node (node (lf 40134926016521) (lf 13087506528) (lf 127550328602632) (lf 40134926016521)) (node (lf 64324987297813) (lf 98962489376784) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510321749) (lf 9371765736944066543656) (lf 6510321749) (lf 6510321749)) (node (lf 8523800687) (lf 6443139150) (lf 8523800687) (lf 8523800687))) (node (node (lf 1243022085866012676) (lf 107213927071788) (lf 792724803412082702) (lf 1243022085866012676)) (node (lf 4362575917) (lf 86871888281630) (lf 4362575917) (lf 4362575917)) (node (lf 16443613413) (lf 1135001672419491884) (lf 16443613413) (lf 16443613413)) (node (lf 3326245) (lf 1130511268005314572) (lf 3326245) (lf 3326245))) (node (node (lf 127005338443943) (lf 13087014984) (lf 1098975077108449316) (lf 127005338443943)) (node (lf 13356253318) (lf 112160655638600) (lf 13356253318) (lf 13356253318)) (node (lf 132507057873101) (lf 9297978767246163886132) (lf 132507057873101) (lf 132507057873101)) (node (lf 3457359) (lf 138000521805862) (lf 3457359) (lf 3457359))) (node (node (lf 130303739076749) (lf 94568469331984) (lf 9076861041537218084932) (lf 130303739076749)) (node (lf 1712209) (lf 9371756724247253647390) (lf 1712209) (lf 1712209)) (node (lf 132506789224625) (lf 1080969471201968192) (lf 132506789224625) (lf 132506789224625)) (node (lf 10940022800) (lf 1044949473161969744) (lf 10940022800) (lf 10940022800))))) (node (node (node (node (lf 1204357) (lf 10939383824) (lf 1130538762238869612) (lf 1204357)) (node (lf 97318524477583) (lf 86866250678288) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712332) (lf 918821190637289502) (lf 1712332) (lf 1712332)) (node (lf 16443662517) (lf 1080969471202082880) (lf 16443662517) (lf 16443662517))) (node (node (lf 95118293049483) (lf 918821190502998046) (lf 6051171644292049518604) (lf 95118293049483)) (node (lf 93696104730989123407855654) (lf 1135012667535654928) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8523603999) (lf 1080956277062484008) (lf 8523603999) (lf 8523603999)) (node (lf 7584096321) (lf 1144046255204073558) (lf 7584096321) (lf 7584096321))) (node (node (lf 10551960982613777399830) (lf 1080959579020197934) (lf 7674737325460087685134) (lf 10551960982613777399830)) (node (lf 8523358271) (lf 94568469659692) (lf 8523358271) (lf 8523358271)) (node (lf 15638257831) (lf 9297969756748374245422) (lf 15638257831) (lf 15638257831)) (node (lf 3375413) (lf 1130511268139532302) (lf 3375413) (lf 3375413))) (node (node (lf 57727112224777) (lf 10939531342) (lf 1098975077242667046) (lf 57727112224777)) (node (lf 15772262603) (lf 131951865233492) (lf 15772262603) (lf 15772262603)) (node (lf 1957999) (lf 1144013269855010868) (lf 1957999) (lf 1957999)) (node (lf 3375457) (lf 108863463579718) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630585349) (lf 139651063988240) (lf 1098956382188716040) (lf 4630585349)) (node (lf 132503030849705) (lf 92365419511824) (lf 132503030849705) (lf 132503030849705)) (node (lf 12618104422856248672326) (lf 1134993975838162974) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17114783927) (lf 138546787237960) (lf 17114783927) (lf 17114783927))) (node (node (lf 43433863553039) (lf 774711505823563816) (lf 891809492638416908) (lf 43433863553039)) (node (lf 1405158271937331240) (lf 6443089936) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1990885) (lf 7084360466799689891884) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 137999849668616) (lf 3178761) (lf 3178761))) (node (node (lf 1466531) (lf 100066497658934) (lf 96768163627030) (lf 1466531)) (node (lf 17114325151) (lf 1144009973333737518) (lf 17114325151) (lf 17114325151)) (node (lf 13282160193960214593576) (lf 8855301942174068244526) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3350935) (lf 138002668584980) (lf 3350935) (lf 3350935))) (node (node (lf 7181017131) (lf 139646433132611) (lf 130853695766584) (lf 7181017131)) (node (lf 130305886871693) (lf 7084306415907579953182) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203773452463) (lf 8855301946572114755638) (lf 140203773452463) (lf 140203773452463)) (node (lf 3244397) (lf 114359611818040) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1543626759) (lf 107215269888064) (lf 1044926379994693640) (lf 1543626759)) (node (lf 12148170899) (lf 95662746484752) (lf 12148170899) (lf 12148170899)) (node (lf 1810635) (lf 9297942731852075089960) (lf 1810635) (lf 1810635)) (node (lf 2089211) (lf 1080976068271833164) (lf 2089211) (lf 2089211))) (node (node (lf 44531361898509) (lf 1134999476013858856) (lf 78069083848718) (lf 44531361898509)) (node (lf 1564843) (lf 1144046255204073488) (lf 1564843) (lf 1564843)) (node (lf 7047258181) (lf 864785692227010604) (lf 7047258181) (lf 7047258181)) (node (lf 3162391) (lf 138005084798984) (lf 3162391) (lf 3162391))) (node (node (lf 8412526040113556504708) (lf 1080969474624847936) (lf 1108015258624950294) (lf 8412526040113556504708)) (node (lf 46734412161093) (lf 1080963976596946998) (lf 46734412161093) (lf 46734412161093)) (node (lf 68726792478797) (lf 95663954772014) (lf 68726792478797) (lf 68726792478797)) (node (lf 3293511) (lf 138004682096662) (lf 3293511) (lf 3293511))) (node (node (lf 11068532865973856059404) (lf 139646433230915) (lf 1044942872669356088) (lf 11068532865973856059404)) (node (lf 61028331806791) (lf 783713201815928862) (lf 61028331806791) (lf 61028331806791)) (node (lf 7584194641) (lf 1135007169977679926) (lf 7584194641) (lf 7584194641)) (node (lf 3219847) (lf 1062957274601717828) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740205152082650513412) (lf 131954482839664) (lf 1044942872669356040) (lf 9740205152082650513412)) (node (lf 134702859460773) (lf 864791188308672528) (lf 134702859460773) (lf 134702859460773)) (node (lf 8389369941) (lf 8855301938875533361192) (lf 8389369941) (lf 8389369941)) (node (lf 140204310257855) (lf 139646433149006) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 47832447049751) (lf 1080958479508570156) (lf 8707610878401625505806) (lf 47832447049751)) (node (lf 8389107757) (lf 1144001177240715294) (lf 8389107757) (lf 8389107757)) (node (lf 16443547813) (lf 94564443144236) (lf 16443547813) (lf 16443547813)) (node (lf 3309863) (lf 1130531059214909452) (lf 3309863) (lf 3309863))) (node (node (lf 127005875364007) (lf 112161125417036) (lf 1044925280483213348) (lf 127005875364007)) (node (lf 44535120453701) (lf 10469769288) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104396091621) (lf 8855301945472603127860) (lf 139104396091621) (lf 139104396091621)) (node (lf 3244369) (lf 1130511269750145062) (lf 3244369) (lf 3244369))) (node (node (lf 8707709974640019669132) (lf 105563585773584) (lf 9003056051943247773766) (lf 8707709974640019669132)) (node (lf 44535523155985) (lf 819742000042917918) (lf 44535523155985) (lf 44535523155985)) (node (lf 1085498367919390896) (lf 918839882737614912) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 107212987154448) (lf 1130534362313244752) (lf 107212987154448) (lf 107212987154448))))) (node (node (node (node (lf 1204359) (lf 13086933008) (lf 639588113840177160) (lf 1204359)) (node (lf 131403384971407) (lf 86867190202384) (lf 131403384971407) (lf 131403384971407)) (node (lf 16107839692) (lf 9298077834343338311710) (lf 16107839692) (lf 16107839692)) (node (lf 16443547829) (lf 1135012667535917120) (lf 16443547829) (lf 16443547829))) (node (node (lf 112711552835717) (lf 107212987613214) (lf 7305550241306580729868) (lf 112711552835717)) (node (lf 135802505322663) (lf 6443040784) (lf 135802505322663) (lf 135802505322663)) (node (lf 1585320401457348688) (lf 1134999473396301864) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3187075) (lf 1144052852273938528) (lf 3187075) (lf 3187075))) (node (node (lf 999903581552459918) (lf 819754099167117364) (lf 9076734911060837531662) (lf 999903581552459918)) (node (lf 4228243487) (lf 1135001674567352364) (lf 4228243487) (lf 4228243487)) (node (lf 16577781959) (lf 819750794927980590) (lf 16577781959) (lf 16577781959)) (node (lf 3408183) (lf 1130517865209397262) (lf 3408183) (lf 3408183))) (node (node (lf 97318121824421) (lf 131954482479182) (lf 1044926379994841126) (lf 97318121824421)) (node (lf 59928551710789) (lf 131951865233494) (lf 59928551710789) (lf 59928551710789)) (node (lf 61030076637231) (lf 1080962874132398132) (lf 61030076637231) (lf 61030076637231)) (node (lf 3514795) (lf 127555161251944) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 92369916756008) (lf 114354578178056) (lf 2483200005)) (node (lf 132504104607917) (lf 819749693805658128) (lf 132504104607917) (lf 132504104607917)) (node (lf 103367511432038389123694614) (lf 1144001175227203614) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1144050111280365750) (lf 139646433149000) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 81604190059559036492267526) (lf 878301994170105896) (lf 1107982274752593932) (lf 81604190059559036492267526)) (node (lf 516147) (lf 6443139088) (lf 516147) (lf 516147)) (node (lf 1990887) (lf 810742497369554988) (lf 1990887) (lf 1990887)) (node (lf 3326217) (lf 16844783624) (lf 3326217) (lf 3326217))) (node (node (lf 88253503491431971867082756) (lf 1144014371850010678) (lf 11811618838) (lf 88253503491431971867082756)) (node (lf 12953575601) (lf 98966516121652) (lf 12953575601) (lf 12953575601)) (node (lf 16175145189) (lf 1135002771931070510) (lf 16175145189) (lf 16175145189)) (node (lf 3473729) (lf 138005084798996) (lf 3473729) (lf 3473729))) (node (node (lf 11611234443) (lf 131948912230467) (lf 936856486444400708) (lf 11611234443)) (node (lf 130306155323533) (lf 9297915704756752678942) (lf 130306155323533) (lf 130306155323533)) (node (lf 1144046262788374702) (lf 100062001168438) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3309935) (lf 129752774836280) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4764917767) (lf 10940022862) (lf 114361021104136) (lf 4764917767)) (node (lf 8929043885775664726162) (lf 1135002771930857488) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1827019) (lf 9297969753449839362088) (lf 1827019) (lf 1827019)) (node (lf 8389566573) (lf 1135019264605601868) (lf 8389566573) (lf 8389566573))) (node (node (lf 10035389073414974177288) (lf 783720904101576748) (lf 1071934784021905422) (lf 10035389073414974177288)) (node (lf 1466523) (lf 783713207050420254) (lf 1466523) (lf 1466523)) (node (lf 7315693605) (lf 9371810775139363586092) (lf 7315693605) (lf 7315693605)) (node (lf 3408159) (lf 137998104690700) (lf 3408159) (lf 3408159))) (node (node (lf 56628003282983) (lf 1135014321366990912) (lf 8560036937906308562980) (lf 56628003282983)) (node (lf 112163408068740) (lf 918839887569453120) (lf 112163408068740) (lf 112163408068740)) (node (lf 68727060930605) (lf 1080959575597514798) (lf 68727060930605) (lf 68727060930605)) (node (lf 3244363) (lf 96768030367780) (lf 3244363) (lf 3244363))) (node (node (lf 130304007577771) (lf 1144046257687216240) (lf 7674737355146901635140) (lf 130304007577771)) (node (lf 43435743043599) (lf 9297942726354516951070) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192107217) (lf 1080963973644025910) (lf 132507192107217) (lf 132507192107217)) (node (lf 3441021) (lf 1130538759554515012) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1006739467) (lf 139648916750462) (lf 1044943972181000200) (lf 1006739467)) (node (lf 134152566751396) (lf 100061195714576) (lf 134152566751396) (lf 134152566751396)) (node (lf 16980353181) (lf 92364211814440) (lf 16980353181) (lf 16980353181)) (node (lf 1148555360443547838) (lf 1135039055815114830) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1269787) (lf 1144008874291871788) (lf 891809492772634638) (lf 1269787)) (node (lf 16980123837) (lf 92369446354984) (lf 16980123837) (lf 16980123837)) (node (lf 7986815079) (lf 1135001672419639340) (lf 7986815079) (lf 7986815079)) (node (lf 3375405) (lf 137998238924814) (lf 3375405) (lf 3375405))) (node (node (lf 8486285992611741450374) (lf 112155958018115) (lf 8560226089090658467876) (lf 8486285992611741450374)) (node (lf 44535120453641) (lf 112160655704140) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104396091565) (lf 98961684234292) (lf 139104396091565) (lf 139104396091565)) (node (lf 3473749) (lf 1130531060959739942) (lf 3473749) (lf 3473749))) (node (node (lf 61026049810447) (lf 10469670928) (lf 9076861061328427384936) (lf 61026049810447)) (node (lf 53331750412305) (lf 7527136360068471586846) (lf 53331750412305) (lf 53331750412305)) (node (lf 111830139851395719213236274) (lf 9298077853035035983936) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 107213926793232) (lf 1130533264412213352) (lf 107213926793232) (lf 107213926793232))))) (node (node (node (node (lf 1335435) (lf 131952334995472) (lf 738668406630367240) (lf 1335435)) (node (lf 8781442908838841073806) (lf 1144001175226662928) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 64327135043605) (lf 1080950779504345118) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826975260727) (lf 9372081002112122585152) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 918828891447050372) (lf 1080953531370700830) (lf 6125057699778824273932) (lf 918828891447050372)) (node (lf 135252212596902) (lf 112155421147152) (lf 135252212596902) (lf 135252212596902)) (node (lf 827459) (lf 1144006672785342504) (lf 827459) (lf 827459)) (node (lf 3285391) (lf 85221546491912) (lf 3285391) (lf 3285391))) (node (node (lf 1581213) (lf 98962489499700) (lf 91263223513108) (lf 1581213)) (node (lf 12953575599) (lf 864786796436258862) (lf 12953575599) (lf 12953575599)) (node (lf 1908841) (lf 9297978763947629002798) (lf 1908841) (lf 1908841)) (node (lf 3178809) (lf 1130533258372415502) (lf 3178809) (lf 3178809))) (node (node (lf 96768366002340) (lf 139651063988302) (lf 7305793449980110340134) (lf 96768366002340)) (node (lf 59928820162573) (lf 138548935098464) (lf 59928820162573) (lf 59928820162573)) (node (lf 110621361578709332567834702) (lf 9372026952319524274228) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (node (lf 3309923) (lf 130853696135278) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13221601413) (lf 95668451639342) (lf 891802890870751240) (lf 13221601413)) (node (lf 1080969475564880044) (lf 94563771711504) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1007709) (lf 774711499716657192) (lf 1007709) (lf 1007709)) (node (lf 2007273) (lf 1135039055815114824) (lf 2007273) (lf 2007273))) (node (node (lf 96217938911367) (lf 107213658587176) (lf 7674728317161321299980) (lf 96217938911367)) (node (lf 352283) (lf 6443155472) (lf 352283) (lf 352283)) (node (lf 1925315) (lf 819749695416352812) (lf 1925315) (lf 1925315)) (node (lf 3244303) (lf 114359611817992) (lf 3244303) (lf 3244303))) (node (node (lf 125905692598437) (lf 105564055650368) (lf 108856349229078) (lf 125905692598437)) (node (lf 581699) (lf 1135006072613863476) (lf 581699) (lf 581699)) (node (lf 7449976939) (lf 9371864819434403758126) (lf 7449976939) (lf 7449976939)) (node (lf 3178821) (lf 16845766678) (lf 3178821) (lf 3178821))) (node (node (lf 1417261) (lf 139651063988310) (lf 1107994371796418630) (lf 1417261)) (node (lf 8707854109071898132676) (lf 7527046288075924013086) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856946281) (lf 918834384776822838) (lf 62129856946281) (lf 62129856946281)) (node (lf 3195253) (lf 138005084799032) (lf 3195253) (lf 3195253)))) (node (node (node (lf 13356032135) (lf 10469687363) (lf 134152230699016) (lf 13356032135)) (node (lf 64324987412517) (lf 98960878764048) (lf 64324987412517) (lf 64324987412517)) (node (lf 2056395) (lf 7527091329569755938856) (lf 2056395) (lf 2056395)) (node (lf 1139548161054572732) (lf 1144026463994642508) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1543675923) (lf 107213927022636) (lf 738668407972724750) (lf 1543675923)) (node (lf 2056347) (lf 86871888166942) (lf 2056347) (lf 2056347)) (node (lf 15906709733) (lf 918828888426643500) (lf 15906709733) (lf 15906709733)) (node (lf 3522847) (lf 1130494775330652172) (lf 3522847) (lf 3522847))) (node (node (lf 88859811120682653817520134) (lf 112161125400648) (lf 936845490522816548) (lf 88859811120682653817520134)) (node (lf 98530627489893313900199942) (lf 105563586035776) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 110016382146554406048989228) (lf 9372026949020989390894) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3490125) (lf 1044925283906158628) (lf 3490125) (lf 3490125))) (node (node (lf 97318390243469) (lf 1144052852273938499) (lf 9076689904751377694788) (lf 97318390243469)) (node (lf 100948774286038799349235726) (lf 810734799580200990) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507191877809) (lf 9372026953419035902006) (lf 132507191877809) (lf 132507191877809)) (node (lf 3473791) (lf 1130533262130511942) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1155085) (lf 774708756708950046) (lf 1044949469739221000) (lf 1155085)) (node (lf 31339772796967) (lf 1135007169977434128) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510338127) (lf 1134999473396187176) (lf 6510338127) (lf 6510338127)) (node (lf 8523849825) (lf 139646433230932) (lf 8523849825) (lf 8523849825))) (node (node (lf 1269907) (lf 878307492130979886) (lf 882783596854050830) (lf 1269907)) (node (lf 12684992669) (lf 1134999475544096808) (lf 12684992669) (lf 12684992669)) (node (lf 7449927751) (lf 9372080991117006307372) (lf 7449927751) (lf 7449927751)) (node (lf 3506477) (lf 747682759824424974) (lf 3506477) (lf 3506477))) (node (node (lf 31338833174565) (lf 1080976073842098252) (lf 9076734923155465437220) (lf 31338833174565)) (node (lf 57729259970569) (lf 1135019266753396812) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307497500845) (lf 918833285667848244) (lf 130307497500845) (lf 130307497500845)) (node (lf 3473751) (lf 1130537658029604902) (lf 3473751) (lf 3473751))) (node (node (lf 11142328850567594852390) (lf 138548935098384) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 62128917192781) (lf 864777996316704798) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577880243) (lf 1080969471202017344) (lf 16577880243) (lf 16577880243)) (node (lf 100066497314832) (lf 1130538761970434152) (lf 100066497314832) (lf 100066497314832)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 13086818320) (lf 1108015258624950299) (lf 77978150488493595035746308)) (node (lf 97318524510351) (lf 810734797835190288) (lf 97318524510351) (lf 97318524510351)) (node (lf 62127843385361) (lf 86866653675550) (lf 62127843385361) (lf 62127843385361)) (node (lf 64328208916533) (lf 1135012667535818816) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 42334217707533) (lf 864777994370547742) (lf 1108013059601661960) (lf 42334217707533)) (node (lf 30239992635415) (lf 105558888153104) (lf 30239992635415) (lf 30239992635415)) (node (lf 6376054815) (lf 9298077839840896450600) (lf 6376054815) (lf 6376054815)) (node (lf 8389533793) (lf 138546787385430) (lf 8389533793) (lf 8389533793))) (node (node (lf 1302559) (lf 95668451147822) (lf 1071934784022183950) (lf 1302559)) (node (lf 4362592311) (lf 864785696924631084) (lf 4362592311) (lf 4362592311)) (node (lf 16040927463) (lf 810743596210094126) (lf 16040927463) (lf 16040927463)) (node (lf 3457327) (lf 78069083889678) (lf 3457327) (lf 3457327))) (node (node (lf 57727112241161) (lf 1144026468625399884) (lf 936845490657034278) (lf 57727112241161)) (node (lf 5167996939) (lf 138548935098446) (lf 5167996939) (lf 5167996939)) (node (lf 9298240007368015970476) (lf 1135006070466002996) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3473755) (lf 16845766712) (lf 3473755) (lf 3473755)))) (node (node (node (lf 872488965) (lf 138551552344080) (lf 936826793187459080) (lf 872488965)) (node (lf 106114751783085) (lf 918826688060915728) (lf 106114751783085) (lf 106114751783085)) (node (lf 65426781003799) (lf 1144001175227105310) (lf 65426781003799) (lf 65426781003799)) (node (lf 17114783987) (lf 1144026463994478664) (lf 17114783987) (lf 17114783987))) (node (node (lf 17043571204107) (lf 1135014319085289502) (lf 747674507715854348) (lf 17043571204107)) (node (lf 35737953558569) (lf 1144026463994478608) (lf 35737953558569) (lf 35737953558569)) (node (lf 106994141370981130044981282) (lf 783720898934194220) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3514795) (lf 16844505096) (lf 3514795) (lf 3514795))) (node (node (lf 1351843) (lf 878307492667850806) (lf 96768029392918) (lf 1351843)) (node (lf 17114325175) (lf 95667981385774) (lf 17114325175) (lf 17114325175)) (node (lf 108807456308923179341512744) (lf 864786791604420654) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3440955) (lf 16845766676) (lf 3440955) (lf 3440955))) (node (node (lf 127555161366692) (lf 131948912214083) (lf 114361021104184) (lf 127555161366692)) (node (lf 100344827939109294114947084) (lf 6346436652957855711262) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507192058031) (lf 864791189650931766) (lf 132507192058031) (lf 132507192058031)) (node (lf 3309929) (lf 138005219508342) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1543577607) (lf 100066027659318) (lf 91263223513096) (lf 1543577607)) (node (lf 3557187603) (lf 819750793317302288) (lf 3557187603) (lf 3557187603)) (node (lf 104576584825608356753915930) (lf 783718698971414568) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1007731) (lf 1080976068271784012) (lf 1007731) (lf 1007731))) (node (node (lf 95668115988614) (lf 92369916264488) (lf 738668406630432782) (lf 95668115988614)) (node (lf 1548443) (lf 138546787385360) (lf 1548443) (lf 1548443)) (node (lf 1876069) (lf 7527136367765052981292) (lf 1876069) (lf 1876069)) (node (lf 3490065) (lf 138004547862536) (lf 3490065) (lf 3490065))) (node (node (lf 8412526040113757855906) (lf 105564055797824) (lf 1062958370958917654) (lf 8412526040113757855906)) (node (lf 1663171) (lf 100066027749430) (lf 1663171) (lf 1663171)) (node (lf 9224444023324234301610) (lf 1144009971320078382) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162439) (lf 138004279394326) (lf 3162439) (lf 3162439))) (node (node (lf 11068316684945203691532) (lf 138546787385411) (lf 1108015262517346412) (lf 11068316684945203691532)) (node (lf 8707854109071898083468) (lf 6641611579735509680158) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584211025) (lf 1080963973643878454) (lf 7584211025) (lf 7584211025)) (node (lf 3342711) (lf 936856485035114564) (lf 3342711) (lf 3342711)))) (node (node (node (lf 9740061023700435124228) (lf 131951865233443) (lf 129749620293640) (lf 9740061023700435124228)) (node (lf 93089501971846011145191444) (lf 1080962874132037648) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510321741) (lf 864783492264230952) (lf 6510321741) (lf 6510321741)) (node (lf 115457101795695841518534718) (lf 6443155534) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 30238650327059) (lf 94568939520044) (lf 747675607227482126) (lf 30238650327059)) (node (lf 8389140541) (lf 86871888363550) (lf 8389140541) (lf 8389140541)) (node (lf 15906676933) (lf 1144008871808450604) (lf 15906676933) (lf 15906676933)) (node (lf 3162407) (lf 1130512367516958732) (lf 3162407) (lf 3162407))) (node (node (lf 100616656707719) (lf 131954482479176) (lf 1107982276363206692) (lf 100616656707719)) (node (lf 126457193447558) (lf 10469621832) (lf 126457193447558) (lf 126457193447558)) (node (lf 132507057873069) (lf 7527136372163099492404) (lf 132507057873069) (lf 132507057873069)) (node (lf 3539279) (lf 91263223513115) (lf 3539279) (lf 3539279))) (node (node (lf 6936768500368374268044) (lf 95667980976144) (lf 8560226107782356140102) (lf 6936768500368374268044)) (node (lf 44535523156041) (lf 7084369466302363254814) (lf 44535523156041) (lf 44535523156041)) (node (lf 1085498367919587536) (lf 1135012667535720512) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 10469531664) (lf 1130531063778312272) (lf 10469531664) (lf 10469531664))))) (node (node (node (node (lf 1335429) (lf 5235040272) (lf 1130537662861443182) (lf 1335429)) (node (lf 131403519221927) (lf 918821190502694928) (lf 131403519221927) (lf 131403519221927)) (node (lf 16107839692) (lf 918821191039942686) (lf 16107839692) (lf 16107839692)) (node (lf 139104664576181) (lf 1135012667535835200) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 112710479093899) (lf 89620801503262) (lf 6124958620587021942796) (lf 112710479093899)) (node (lf 93696104730989123407855638) (lf 1144019866924613648) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 17114587295) (lf 1134999473396236328) (lf 17114587295) (lf 17114587295)) (node (lf 1729451534465237088) (lf 1144052852273938518) (lf 1729451534465237088) (lf 1729451534465237088))) (node (node (lf 10551960982613777399822) (lf 1135002774548742190) (lf 8781541969884674048014) (lf 10551960982613777399822)) (node (lf 4228309039) (lf 94568469676076) (lf 4228309039) (lf 4228309039)) (node (lf 16577847527) (lf 9371756733043346669614) (lf 16577847527) (lf 16577847527)) (node (lf 3391797) (lf 891790796242771982) (lf 3391797) (lf 3391797))) (node (node (lf 57728185999369) (lf 6443089987) (lf 1107982276497424422) (lf 57728185999369)) (node (lf 13758980235) (lf 138548935098452) (lf 13758980235) (lf 13758980235)) (node (lf 69826572574799) (lf 98962489655348) (lf 69826572574799) (lf 69826572574799)) (node (lf 3408225) (lf 138001998282822) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1409392645) (lf 89620802142238) (lf 108856348934152) (lf 1409392645)) (node (lf 132504104607919) (lf 1080956277062172688) (lf 132504104607919) (lf 132504104607919)) (node (lf 12617996332616565440534) (lf 1144001175227121694) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577781943) (lf 139646433083464) (lf 16577781943) (lf 16577781943))) (node (node (lf 25840603750411) (lf 878296496611885096) (lf 936845488912203788) (lf 25840603750411)) (node (lf 1405158271937314856) (lf 131948912164880) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 1876163) (lf 7527082324569524437036) (lf 1876163) (lf 1876163)) (node (lf 3211529) (lf 11812429832) (lf 3211529) (lf 3211529))) (node (node (lf 1351717) (lf 107214598307894) (lf 891803990382395414) (lf 1351717)) (node (lf 9371810785588483047582) (lf 819754098697355316) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16175145191) (lf 9298023799943902789678) (lf 16175145191) (lf 16175145191)) (node (lf 3375425) (lf 138004279394324) (lf 3375425) (lf 3375425))) (node (node (lf 3154468875) (lf 139651063988308) (lf 134152230699064) (lf 3154468875)) (node (lf 130306155323589) (lf 756691603649003550) (lf 130306155323589) (lf 130306155323589)) (node (lf 1144046262788374758) (lf 9298023804341949300790) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3162479) (lf 138002668585016) (lf 3162479) (lf 3162479)))) (node (node (node (lf 2617368583) (lf 13087506504) (lf 11811618824) (lf 2617368583)) (node (lf 16308936883) (lf 95663283355664) (lf 16308936883) (lf 16308936883)) (node (lf 2056413) (lf 810740296735686696) (lf 2056413) (lf 2056413)) (node (lf 2056435) (lf 1135019264605585484) (lf 2056435) (lf 2056435))) (node (node (lf 44531361898505) (lf 1135014319756378152) (lf 891790796242731022) (lf 44531361898505)) (node (lf 1564827) (lf 1144052852273938448) (lf 1564827) (lf 1564827)) (node (lf 7047258149) (lf 864785692898099244) (lf 7047258149) (lf 7047258149)) (node (lf 3277079) (lf 138005219033096) (lf 3277079) (lf 3277079))) (node (node (lf 1368103) (lf 1080969471201927232) (lf 792724804888477732) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 1135007172125491254) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68726792478765) (lf 1080959575597432878) (lf 68726792478765) (lf 68726792478765)) (node (lf 3342663) (lf 138005219033110) (lf 3342663) (lf 3342663))) (node (node (lf 11068532865973856010252) (lf 139651063988320) (lf 1044943972181000248) (lf 11068532865973856010252)) (node (lf 44535523106831) (lf 783713202352799774) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584161873) (lf 100062001283126) (lf 7584161873) (lf 7584161873)) (node (lf 3375485) (lf 1130533261996294212) (lf 3375485) (lf 3375485)))) (node (node (node (lf 9740205152083120300038) (lf 138549405122684) (lf 1071964470836232200) (lf 9740205152083120300038)) (node (lf 103366241173668) (lf 100060390408208) (lf 103366241173668) (lf 103366241173668)) (node (lf 8389369933) (lf 9298023796645367906344) (lf 8389369933) (lf 8389369933)) (node (lf 140203773386943) (lf 131948912312398) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 47832446984199) (lf 1080971124496269356) (lf 8781397854696597929998) (lf 47832446984199)) (node (lf 12953559221) (lf 783718704608559144) (lf 12953559221) (lf 12953559221)) (node (lf 15369543845) (lf 1135001672419557420) (lf 15369543845) (lf 15369543845)) (node (lf 3326247) (lf 1062934733606715404) (lf 3326247) (lf 3326247))) (node (node (lf 127005875298439) (lf 112155421147203) (lf 1062939679261130788) (lf 127005875298439)) (node (lf 57729259987013) (lf 131951865233480) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507057823949) (lf 9298023803242437673012) (lf 132507057823949) (lf 132507057823949)) (node (lf 3375445) (lf 1130512369261789222) (lf 3375445) (lf 3375445))) (node (node (lf 8707709976289488437388) (lf 10469572624) (lf 9076843028238220197958) (lf 8707709976289488437388)) (node (lf 53331750412361) (lf 8855256897381701435422) (lf 53331750412361) (lf 53331750412361)) (node (lf 1085498367650955440) (lf 918839882871832640) (lf 1085498367650955440) (lf 1085498367650955440)) (node (lf 92369915805712) (lf 1130537660848177232) (lf 92369915805712) (lf 92369915805712))))) (node (node (node (node (lf 1335431) (lf 10939531280) (lf 747674506507681800) (lf 1335431)) (node (lf 131403384938639) (lf 86867861291024) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 9371864810638310735902) (lf 5839167571) (lf 5839167571)) (node (lf 139104664461493) (lf 1144019866924875840) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 112711552966797) (lf 89620801650718) (lf 8559928838321111941132) (lf 112711552966797)) (node (lf 104465887019174) (lf 131948912115728) (lf 104465887019174) (lf 104465887019174)) (node (lf 843877) (lf 1144006672785260584) (lf 843877) (lf 843877)) (node (lf 3195139) (lf 9372081028500401651824) (lf 3195139) (lf 3195139))) (node (node (lf 1302685) (lf 864790095440904244) (lf 9076861011850404134926) (lf 1302685)) (node (lf 8523341871) (lf 1144008873822109740) (lf 8523341871) (lf 8523341871)) (node (lf 16577781927) (lf 819750795464851502) (lf 16577781927) (lf 16577781927)) (node (lf 3424567) (lf 1044920335231418382) (lf 3424567) (lf 3424567))) (node (node (lf 128104447402149) (lf 138549404860494) (lf 1062940778772758566) (lf 128104447402149)) (node (lf 59928551710733) (lf 138548935098454) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826438291503) (lf 1135006070466150452) (lf 69826438291503) (lf 69826438291503)) (node (lf 3539297) (lf 138004279984232) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4630683653) (lf 107213659275304) (lf 747687700647411720) (lf 4630683653)) (node (lf 132504104607913) (lf 864785690750451728) (lf 132504104607913) (lf 132504104607913)) (node (lf 778333) (lf 9298239963929923944478) (lf 778333) (lf 778333)) (node (lf 16577896681) (lf 131948912312392) (lf 16577896681) (lf 16577896681))) (node (node (lf 81605370651179753903570950) (lf 864783498371137576) (lf 936825693676175372) (lf 81605370651179753903570950)) (node (lf 516139) (lf 131948912214032) (lf 516139) (lf 516139)) (node (lf 1892547) (lf 9297969755648862617644) (lf 1892547) (lf 1892547)) (node (lf 3195149) (lf 107762541953032) (lf 3195149) (lf 3195149))) (node (node (lf 88255274378863047984037892) (lf 107215269199936) (lf 108863462883350) (lf 88255274378863047984037892)) (node (lf 12953559217) (lf 98966516187188) (lf 12953559217) (lf 12953559217)) (node (lf 15638241449) (lf 918829987132964910) (lf 15638241449) (lf 15638241449)) (node (lf 3506497) (lf 138005219033108) (lf 3506497) (lf 3506497))) (node (node (lf 15772000427) (lf 131954482479190) (lf 1044942877501489220) (lf 15772000427)) (node (lf 130306960629957) (lf 6641602572536254922782) (lf 130306960629957) (lf 130306960629957)) (node (lf 1144046262788341934) (lf 1080963973643829302) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3457393) (lf 138004547862584) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4765048839) (lf 10469621827) (lf 127555160834056) (lf 4765048839)) (node (lf 1482805) (lf 1144009971319816208) (lf 1482805) (lf 1482805)) (node (lf 2056415) (lf 9371756729744811786280) (lf 2056415) (lf 2056415)) (node (lf 114852565098911132447113276) (lf 1144026463994560588) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1225023080250851340) (lf 878297596391964716) (lf 1107963581577740302) (lf 1225023080250851340)) (node (lf 2056371) (lf 810734804814692382) (lf 2056371) (lf 2056371)) (node (lf 7852564549) (lf 94564443029548) (lf 7852564549) (lf 7852564549)) (node (lf 3440927) (lf 137998104707084) (lf 3440927) (lf 3440927))) (node (node (lf 56628540203047) (lf 1144019869408149568) (lf 96768029556772) (lf 56628540203047)) (node (lf 1026932878448541828) (lf 105563585888320) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129722466349) (lf 1135002771931267118) (lf 62129722466349) (lf 62129722466349)) (node (lf 3375437) (lf 90170355810340) (lf 3375437) (lf 3375437))) (node (node (lf 95119232770189) (lf 1144046255204073539) (lf 8560181070686570725444) (lf 95119232770189)) (node (lf 61029271330887) (lf 9371729702649489375262) (lf 61029271330887) (lf 61029271330887)) (node (lf 132507192107185) (lf 1135007169977778230) (lf 132507192107185) (lf 132507192107185)) (node (lf 3473789) (lf 1130517868967493702) (lf 3473789) (lf 3473789)))) (node (node (node (lf 9597722763) (lf 139648446742595) (lf 1071965570347876360) (lf 9597722763)) (node (lf 1098981675319574692) (lf 100061329932304) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 138553297830044) (lf 92364614467624) (lf 138553297830044) (lf 138553297830044)) (node (lf 1148555359906676926) (lf 1144052852273938510) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 253979) (lf 1144021519279570988) (lf 936845489046421518) (lf 253979)) (node (lf 12685058221) (lf 92369446420520) (lf 12685058221) (lf 12685058221)) (node (lf 7047274567) (lf 1144008871808598060) (lf 7047274567) (lf 7047274567)) (node (lf 3391789) (lf 738675560569667598) (lf 3391789) (lf 3391789))) (node (node (lf 8486322021408760414342) (lf 112156629106755) (lf 8707800041680603316260) (lf 8486322021408760414342)) (node (lf 57729259986953) (lf 112160655720524) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507057627309) (lf 98961818452020) (lf 132507057627309) (lf 132507057627309)) (node (lf 3359063) (lf 1062940781927301158) (lf 3359063) (lf 3359063))) (node (node (lf 61027123585063) (lf 10469687312) (lf 9076870070726705397868) (lf 61027123585063)) (node (lf 62127843434513) (lf 864777995108745246) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577896691) (lf 9371864829330008408128) (lf 16577896691) (lf 16577896691)) (node (lf 95668450738192) (lf 1071984265065775208) (lf 95668450738192) (lf 95668450738192))))) (node (node (node (node (lf 1597579) (lf 131948912074768) (lf 747675606019325960) (lf 1597579)) (node (lf 8781505959783715651726) (lf 810740295393411088) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12544308438262509879364) (lf 1134993975838097438) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 65428660084791) (lf 112155421147208) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 918828892453707914) (lf 1080971123556745246) (lf 792723703766220812) (lf 918828892453707914)) (node (lf 135252682399910) (lf 112155823800336) (lf 135252682399910) (lf 135252682399910)) (node (lf 827427) (lf 9372026945722454507560) (lf 827427) (lf 827427)) (node (lf 3293443) (lf 137998104625160) (lf 3293443) (lf 3293443))) (node (node (lf 12886196380) (lf 107214464090164) (lf 134148203675668) (lf 12886196380)) (node (lf 12953575583) (lf 918829991964803118) (lf 12953575583) (lf 12953575583)) (node (lf 57731139051561) (lf 9371765740242601426990) (lf 57731139051561) (lf 57731139051561)) (node (lf 3211577) (lf 1130534357884059662) (lf 3211577) (lf 3211577))) (node (node (lf 1044931881915957412) (lf 5772050499) (lf 8560181054193896308774) (lf 1044931881915957412)) (node (lf 59928551661581) (lf 139648446742624) (lf 59928551661581) (lf 59928551661581)) (node (lf 110620845065368920025317422) (lf 9372080995515052818484) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3342691) (lf 138004682637422) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13221798021) (lf 95667981148206) (lf 936838887815544840) (lf 13221798021)) (node (lf 1080969475564880040) (lf 94564442800144) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 778323) (lf 7527046293573482151976) (lf 778323) (lf 778323)) (node (lf 16510779624) (lf 1144046255204073544) (lf 16510779624) (lf 16510779624))) (node (node (lf 783713206178758790) (lf 918826688060915747) (lf 8707800028486463782924) (lf 783713206178758790)) (node (lf 94905178124558540946620442) (lf 131948912230416) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1925283) (lf 819749695953223724) (lf 1925283) (lf 1925283)) (node (lf 3375377) (lf 138002668584968) (lf 3375377) (lf 3375377))) (node (node (lf 125906229469349) (lf 107215269249088) (lf 134148203675670) (lf 125906229469349)) (node (lf 614467) (lf 1144013271868620852) (lf 614467) (lf 614467)) (node (lf 16040960235) (lf 95663283617838) (lf 16040960235) (lf 16040960235)) (node (lf 3195205) (lf 16844783638) (lf 3195205) (lf 3195205))) (node (node (lf 24741897609229) (lf 131952334995552) (lf 1044949474571255888) (lf 24741897609229)) (node (lf 8117504253868195217548) (lf 774706003098042398) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584211053) (lf 918834385984782390) (lf 7584211053) (lf 7584211053)) (node (lf 3162487) (lf 138005219033144) (lf 3162487) (lf 3162487)))) (node (node (node (lf 108862792384647) (lf 10469769251) (lf 107756703383560) (lf 108862792384647)) (node (lf 31339638464533) (lf 918833285130780688) (lf 31339638464533) (lf 31339638464533)) (node (lf 1663131) (lf 819747496795750440) (lf 1663131) (lf 1663131)) (node (lf 1139548160517701820) (lf 9298239989218691383372) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 14161436819) (lf 918828892922937388) (lf 7305649321597894688782) (lf 14161436819)) (node (lf 9224227824150015983770) (lf 918821195871780894) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16443580645) (lf 9371864818334892130348) (lf 16443580645) (lf 16443580645)) (node (lf 3178789) (lf 96767426265100) (lf 3178789) (lf 3178789))) (node (node (lf 88859811120685952352403462) (lf 112163272884296) (lf 1044931881579905060) (lf 88859811120685952352403462)) (node (lf 98531217785703672605851654) (lf 1080969474155085888) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110016824881924623630434348) (lf 9372080992216517935150) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3539277) (lf 1062939682415673380) (lf 3539277) (lf 3539277))) (node (node (lf 130304007577765) (lf 1144052856904466556) (lf 8560226106682844512324) (lf 130304007577765)) (node (lf 100949364644900102929465358) (lf 810734800788160542) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057856721) (lf 9372080996614564446262) (lf 132507057856721) (lf 132507057856721)) (node (lf 3506559) (lf 1130534361642156102) (lf 3506559) (lf 3506559)))) (node (node (node (lf 24740152582155) (lf 783715955963707422) (lf 1062963868517138440) (lf 24740152582155)) (node (lf 31339772796951) (lf 105557948629008) (lf 31339772796951) (lf 31339772796951)) (node (lf 8523620447) (lf 1144006672785145896) (lf 8523620447) (lf 8523620447)) (node (lf 8523849793) (lf 1135039055815114836) (lf 8523849793) (lf 8523849793))) (node (node (lf 1269899) (lf 918829992434565166) (lf 891790796243009550) (lf 1269899)) (node (lf 16980091053) (lf 1144006674798854184) (lf 16980091053) (lf 16980091053)) (node (lf 7449927719) (lf 6715425586424339398702) (lf 7449927719) (lf 7449927719)) (node (lf 3522861) (lf 1130494775464869902) (lf 3522861) (lf 3522861))) (node (node (lf 22542605918217) (lf 1135019267223158860) (lf 8707908128071660404772) (lf 22542605918217)) (node (lf 57729796874249) (lf 1144026466008154188) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104127393965) (lf 918833286473154612) (lf 139104127393965) (lf 139104127393965)) (node (lf 3539287) (lf 1130538757541249062) (lf 3539287) (lf 3539287))) (node (node (lf 11142328842320922066958) (lf 139648446742544) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 53331750395921) (lf 8855301933377975222302) (lf 53331750395921) (lf 53331750395921)) (node (lf 9224480056519836713138) (lf 1135012667535769664) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 105564055535632) (lf 1071986464089030764) (lf 105564055535632) (lf 105564055535632)))))))
set_option maxRecDepth 524288 in
private def p34554 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4abe19182969c8b0fdc20484011c894ab60438b78a5571cb43d44137824200c40e28136a55301dc05f52a780ee0272952d22305be17f412a47178f921c5a0f7c1e903de06d404d52a380ee026a950c0ff01f2026a3dec7cd0f794a7e03b80c0a513012c944529d8506057294dc01709894a662829297867a0d7a94ac33d00ae0d82949c24b05bd4a46094851309894a3e2db86aca51b01ac370c6e10f9a1aba945c5b70f414a2619e835f00d64a1e3a387cb0d5947ee00a91faa50b0dfc1b98ebaa5070fcc2048a288ee71f243b945fb898a193c2fd8460a5033a1455f83f51cd10d3e19d834ea4ff1f2c3a3527d88a2117c1df527b824204da93cc33b099a0de41a7403584be133c01a81388cef0aac37387cb0e39028e247832d0ced027e04f800b014549de1ff80d6a4eb03dc18a80b3021d0eae3c987950e6d0e961d2843b075549ce32683210ced49c621892370dad452e61a867b186145268a38e171c2619ec70a5147a28e3a4c33f8e90a28f1a0c3448e948cbf11c432f51438c96197432f85f709ca131289ec22f0bd11a663578697800e1a6434b51378c9a189c33a84530bfd44a6195867895e713841a9472189c6065c29d40638cca31fa002c4cf026d000e030804715e6012c0218049225e44dc02290cf041a494c8a28129000a45242898175032a44a42678001000603448a185dd0b6614fc8a381c5026e1b8434c87a300c617242964005808e2bcc0258043009244bc89b8045219e0834929914509e61634094806100c600140ba81710a2e452c3328c7f0d3b0c9c9174005808e2bcc0258043009244bc89b8045219e0834929914501a2450c002806100c6000c0008195225244f426785290f461e9434c869d0dc21c8409b82ad037a0714198823d0bc6451a937c51106d549b62ee80c6a4a704a4286819902e91efe27985c30a55084e03d8213017d1a5638e87210d2a1a743df87a50c4a126c29451fb8036030289cc25305bd44ce2088473023d2ebe372871e8cf3193433c41798f661c82002c27b01a2018403180470092012c0228043000600040028af32286433c8a09137225e0834094817902e212a425984f10a1a06548a29129099e14a43d186990dc204dc0de81c5175e451a898c343024e00fc011426d84d609b416f4baf875e178c2c243b789ce0edc1a947af8f961eba207c4ef007e0d5a002c40f04f6018403180470092012c0218af3226e44bc094817902e2144c286819522924514002912895e7010c1b246e58f9a1b82351c50b06d5001627984cd000600040028529010e1ea409b86a18d421b92207c40f01a2011c0248045175e49b2207c6a300c2018c023804900960114021926f15e6103c1b585e3045a1464899839f18e543560438b1295e7433c106912e8d4703440238049008a1a8c5798baf22710d961a28364975f4344106913095e7045c0308063008e012402580430826494c1168af28d471a8c068807d069609ec024804b008a010c08f847324de2ebc1df838f018244348748519025243540bb4baf823e11cc1a5806100c6011c02580450826178c11683c518f2319c63a8baf070647ec23e8b66a1ab0e4c0308063008e0114107820d0332434c00290d4a4df011c024804b0086494a936c047227149ae33e8cd8a4d348ac781526784d613b4932c5f90c314966240848b19c5494e89b912d24a30d1492d4b6b863a0ce2369d2510da52d9e1ee8765a4721b62352c31d247d1a8e08d925301a2018403186a3008a012c0239259063a04745b6867d06720bd45b846a3863a011c0258045023a2dcc56e8b6d01ee042424086d70db21a8c352877b0eca2d9c1ee83e1088a1634917861b086a2daa931c43b092949863268676a4b308ac1179259023a2be43408afaa4b308ac18e811d15a22be457f80f70902042436b86d915ea1a8c352877b0eca0f741f084450b1a48bc30d843515ed494e031925306220c1c92c8bf2a4bf1a1c600525d8c9a05e428985170cf1496e28c8366a4b3045c5a95257825205e292ac2f104620ce2929c11b023a0c4456e47618ec249463ed878ca49f123c32680fb0cee084408a524d822e2c72925c1b3043d49261ee86ab8ec21aac3c6849486d70d141b552478182432a922c4690929490e08d8ae6a48304a428c8178a47f0bc419c400589e6001291ec7db0ec11b2e3d986ca8f5b1f043d6523b8c96197a39fc7cd0e7d1dde3ed8776a4731a943b246f78fa61bda91bc6a30ef548c69188c03023a2bb291ac22b067148ce23883c4a463046c08b8b62a45f19343394005800a0004266834f0a5248b639f87cd0f4548ae07d80ff018148a629f85828fab1c443e487d4a44f06cc10d5225895212ac2d747b78d4a1eda911c12b025a0b7a910c1b303d5487e0528222a43b0b1410d521b8c960bfc2bf8660a4170c1c90546c78d4a1b1406b46a78d4e1b1a90cc13b05ee079a90bc7310e1f1f4c3875215868e0d242305213882e10c2908c24b241f06cc17b82dea41b0bdc0f681eb027608fa905c245051d1ce636f85b78f961b9a2dac07d01ad031e2da84b30b6d03160628013018d1aa635487388e171aa438547998d2a1e6425352098402481e3ee87078f721c1a380c7db0e011f463e987d0a40b1cbc901c7db0da548063ef86db8f2a1b6a8ffc2c3053147f617b81e8a3f703dc240830b0219) (ReplayFast.packedGroup 6 0x1d4e3dc87528de71ee437946c58f721b122fac7c90be91d463e487508e231f2438846f18f921bc2394c7d30e511a6e3e9869a8eb31f4c3ac472b8fb61caa389c7db0e251e163d987c287171f041c5476d8f821db235bc7cd0d6d1a4e3e586928beb1eec2fa44a78f3e129a3c1c79d094d111e3c484468f031e1422347558f0e111a395c781088d1ca63c1844687171d541c542bf8e560afa393c727057d1c9639482be8d371c9415f40078d36001a349c693000d1a7e34f8006a483141402b83cf252d486e2888362a4230144978517d80ae4bb213cc34504f145ce09392b0826f135409b517180ae4a6232fc64b0cbd2bce2459274806b062c01a43b786860eda390c34315e519d628687208427016410945ff8c9e17fa0ddc12b037519c632686708cbb193433a4175825205d20b9c12902e50e461a38390820b03e4082414d824e05320a5c1270295051e09381468293049c0a44171825205c21aac34306a9151e32885468cb7192c32e46598c96196a20dc64b0cb10956096825486930d2420d4145824e051208ac0fb02291986325866086af0d0c1ab435386860d4a8b5c05925d5028e32680a2a2bb0174920440f8686103a8a9c471243544ae1d88356a2370b4c16682988d2b008c25b817482bb13e4091869502b940fe2de85228773139c1dc4c5786464842377c72d0ddd12760c2849c81e717cc215828901e51f1e94585268da3143c29f84c48c4b061496040f381e618943e386d08ef7111c3bd84308d6706140378695a51614a2214c4f7050a10ac34a82ac86d34b5c293406180c240fc972903f25f21acc030903f06ee45cc8b5911b06fa45c4895915d068614741b484f10a2a14648be829d22a6068c1428c57257e109c2148c6118be119424a841f25d31e3c3b8c7d30ee14b76016806ca4b7041c08f435186760d428bbc5c30a4d1ace35992f9207d1ace8b586b322ee40fa359d03f25f21aca3d4c12302b91ace359878b0dda1ea41a28061225612748a9805d24b5127609184f909394aae09192f103f24ba23d4c7a922e545ee28792f4a2f3032c03547a9a07e012c8bb903f22560184025833d0d6a1cb43a787a9259e45f495a84cb0c7245ea8bac02900d94576030805d25c6454c960917a8ef71dec3e487849eb7132c95a4d77a45a4ad23dac6b52556149a3d8d28f00cd1e6e25387b10f9a1e6a281c053257d01868ba80610a160d8a1b3c1830092140c3da43598a16082e1a2805d06cd018681f820b001200648b9806122ea0dc48b884e106b1315e13187228f571f343d5420ba2e645d431d863d207e45ec8be916b0096446c13a826322ba1c8c10591528e47060c339c2830cee01ba105d17d00c245d47ad92e724a606648bc820b0cca19cc62b806514d51ae63e586b88d9f012c06e828908561b3c97641e18fb61c8c15f4061a2ea01846bb805d22a640fc021916b0306078431d806d22fa1acc96e806e9aef35dc8ba5301820e031235ec3d90d7a4bc297fc4dd0a7e174c2c252f189fa0f6494b50e1897616ca6bbd12b22e645ac31e917b223609d4131863b22fa10ac6bb47c585024bb2030c061207d1ed603785f30c4a1f1c377474b85e2079a3a3c34306b11af605c86bd0e951b3625585b286bf1f2c3664061a2ea01841af449f893e125c24ec28102b90ee61a183b882ef127424d849708564b3c142874d0f6a1892030c74722d645740c1915302f60184978850d025205dc13d92e722f2494c87084fd0e9a1e2c3e2863b0c7a45f48bd86650be6188a037c12300dd1d1e978863b0e8d4bf629e855ca5f719942ce52f9808e44aa978c6a322e54bae1069252a53b12dc25c80228e8f45f4025929d0e8e1f2c35681e1009601b294ec33d25d50ee601e83b906ad45de0f0806ca1c34b9c870917909fa4a5a14ac62709890a4e149829505bd0d7e8ba929d06be45ac26e817b0306454c8ae850d0bc214ea3e3c72d0f8d1ed63c587c48b3f04a40bb435f8d4645dc8b5917300960cf40bd818322a64574094850d02ea4b9c87081f122f214f427e835f0e9a1e2c3da85bf0b3d4a768ba86a325e101c6091804900df140c94e400180de000403852f7867600b41a852f58a7e16ca979c5d30a0e16ca978d17522e6012c19e81e10c7601ac8be86b50e5a1d3c97552ef83720b7a870d2e7041a45e41ec90e0a5db048c282815ca5d74b3c89546e782460a040ae86e70f961ab403752e98e9a4b740ad52e7841e494a972c18f22d54b4696886eea5830a04131867725814b8e004801909d60d62970c7470f964b7e356806c83c300a488d41d383c2074c16f52dd8f161bb296dc45507794b662648528a5af49fc3d0525180ba494296ac5f709d61312969c28925814b4639687a90a494b3e280842b06c14b3695a804b25971e9c964c06d053f1e2c359429d853a0b2c14f4035824200d2960c12325814b1e0918283030a0574945852aa58b19d42dc46bd8f821af2961c1230306056c947806ca58313e4029815c86c70d141b152bf82460374140815d0d9f03cc37587b30d9d09e602d836684eb09e41618274a57b4af4345868519414af664d867f19394aee2278449064e19d295cc62d0d392ea6093803b0289162e05580ad1751161e2c584ab0b0d4ade3eb86fb8f721bea37fc73b0dfd4ad627b8528a56706ac10052b189de053285fc087217d)) (q (ReplayFast.packedGroup 6 0x13dc94b83cf23e6177493685b3064e12ac2a281490296076c94943518d5e1b948e980352249022e3d8900b06a2430404590890f4e0a7c000908901160d44860900b264d1ec68fb808b20161ec48fa93232302133c2799176a2f3009c0229178a64747dc3d891f50b864ca414f87a726454ca680583512182022c84493290003000c0005329a01642241a890c1004e022c0365323a01647dc3d891f509e6022c29387d3098e4c8a993c02725951ed601384f301a217143da806aa5c348b41a7500ba1124534023835121821ec48fa837723e2402c013808b00ce0d9435685b70f6247d48fb908900ba016c8d09319222d402e84480cb222e0f5e02d836486a31ec48fa908906a20dfc1be91f307ae47921a8d08926261ec48fa83512302133c80391f709e6022c844806d053e1e9c8bb4351a00e022c8448351222e01140368351222e402c8e34351a00e0d448f887b123ea022c8448077263a01b435685b725c14c769899088a5c3016c84480c306d607c428c92e0a0174224022803b0f6247d48fb86ad053e16dc3d3900b23424c660fc92cca5c34b348d0500ba3ee1ec48fa84f3011607740ca8149098e14a2803d1f921110d4684491f906a2479480383d723e5401e844804b23ee1ec48fa84f301160f34970929687af0ec4206436989e617141e6836886a347dc3d891f509e6022c266835107a71cfc3d1917686a31ec48fa84cd2112012c03e91f709e6022c803900b00da1ab493f929706c20f4c1eb83cd06a11ec63d891c68eab00f43c9435186a20d3c2358417074e1d6c3aa5313808e4532985c6ad00cd47e6014912489b3098426c47b1811647dc844931d2616430401391f90332468427f93192626445c06581f90f62056a989d327262647c2993d08906ea4c348f95319a3ee4c648fc528789b60d3a1acc4ff004e032c1ac51f981164c2c98690c1211247cc06892872302009c98e912523a6097c033863d0d5e47e437284d989b204e2992c6b500d9497626d925ca50f4a1c271930b2182022c844932525ae47cc0688a24a64b4a1c045850d261e4682943c4e3250e4c8e8f29321807e1d1a1c6c38d0a8d4a1e844837b06e24a1a98fc24b05352ebe5d782aaa63b42240248045234245ac88b530ba6164c362f28412a61742248f9930b23ee4c3498cc199234213fc84480490336460401591d301164c62986d1f321124c748d0916b222e033c986808b14494c76045930d261d4c6603686ad262b16dc983914c8f8b07c43e2531380b61a8a987c14f23a6453414e828118b54c36844930b86f6479401e92ed89c21d1a929c4e123c91af627f8049019e0d660fc806b251e056a045d1f72112022c1ac91f524a61af4860803b261d494e004800d001642248e392ed23ca0dec92985e523e54bb68449131261d494e0bd908906e247c4285853b23a6138c0c491808d7b471c1ac91f500124224989908922d6494c88b81f1008a01d406586bd0d4647c21acd3192111022e8fb908926164304045931b06b246040bd9089201a40248e98183238e4684976867500ba17948f8837523e54a1e8f891f30a164b5a1acd30d2111022e8448027250e47c498a9117008a032c03486af0d6e4c6c84480cb00ea022c8c0817f06b24682045c50b2112009c0bd84e3029206f4045839306ae47941cd91f30a7617948e35315a1124c7498a91f4a63b016c0bd9089030e46848e3820d262f14640ba5287a1124a1c88b9317263747d498cc18f23a54c5e8449315a38e45ac989d1a12623060c8e95287804e032c943530ba1124c2c987d181261b06248e95287808a4a1a985d1d302f642240c791c723ea07749785287a4224a1c034436986d24a5a984c03704be04e2983c05305021ea2982c4ed02954c0e125832305354be6254836aa5e3138c0a452ed8a1a138c975c59f02ea052c62b8148a5cb13bc0a552d78bca14ea96ac4ef02914b3e0ee8148944f0e6c51352cd89f2061c0ad43c78e2a0a3a1e0c3c1089a0f1a6bbc4cd1aee1f2a963c2170a26495a3e0c2170f8147fe8ff87ca81e30374078520b8c1613123b5c31b06711da6019839b08161dac3b4873f24fe482a961c24b04dd4b060dc84c4a503102494052bf873249e2295d2790a56102a958c4c90b96148a24ec05309394aae0748696a533132c29447cb80661f2a26bc4d706a135d6131841d1ae914b653d80ed157d14ae3b68740892f14b424b852aa51728a41f78a2ca4eb123c08a525d87360d3a905c34f092e4a5a8ffd22d0fa544ae3e984cd006e1e8c39f83508fb713dc94b47d3899a149a3e6d1ff06711f2e1cd92788f8b1f148b847c98a6e18ec31e85ff09891f163a786ef02b51f0e10787c18a2605d23ddc0af0d2d1ee627c92c68f670124961479f86ee4b32373c1830dcd1ace27c86b28f3b13f4955472380921c8a0bbc05502ed1e56094925c8f270d0c895436785060d9a24fc053093d1e2e1a192d48f130cf4967478780ae1f12002c1210009042607b8108821f03dc08746578c86195a09ac121026904e609081388e770a8c905411181ee0442086c0f70219042e07b810a82bf048c0af4159824605621b0c33d06c1056e091815a8ccf1914333435d867a0d7238dc73b0e351b7639d86dc8d931cec364475d8f2a1e4a396c7950eb91ad639686b48d3f1e2c34f474d8f161d323adc7b90eb5) (ReplayFast.packedGroup 6 0x3abc012817b00011b2e1be837126e23e52072ceaf058e0b54072837d1f2a18f413940e584ae3c94012834f0e861b2c07280dd1e754dce228845f06960f1476f8f99073e0b1c16c81eb01f22c229b8c6a31f19235e023806691ab030410f48539d6e00fc75446df90a61b7c16382d903d6117c07e82cf08a203fc07d8f991dbe3e747aa88d7038a0f141a180230252086c7b188d503f2238e0648f028dbf0b1c16c81eb08be03f422880ff01f63e6476f88531eaa071446b83c3078a0d0c0118129097221f47b1937102f60dac09b8f8d0dbe141402b85b702b607c406488e301663c0a9b8c1291ec612e425888ad030247dc7ca48d79eaa071407e80ff11ae0e7c7c48343004612c41ab48539dbe3e6422f80fd01f2114407f81272262008c1e28f89073e214a46fc3711d5d235e07e80ff11be238401148d581fa03fc46b88d500454dbe0b081a48adf15942b784c4a6db0c0423a93552476182c9b1536b8e2e1cca9b4c6510a8611829b3c12b025208629b2c46725cd4d8e2b6856309894d86307861709894d7e2b983c4a6bb1b243cb535b80ca036a9acc4eb0e8e073e04981048397073c15981caa3bf104c1e0507da3be41f41b891e6a6af058410e53558602196a989c47526254d4e172931aa6a313b40a6422182c6067210ec221059a08729a7c57307794d3620b872aa697058414e53498b524d1e1959260a68b02cc9a1c59b04014d063ad86d8a413166c9048666a67f13b40a4533d8a2e05ca99dc2f52475480624683190c42480299cc05902e14cde0d580b304014cd63888268a66701f40e3533189d20522997c2010e160f7a900c0ed0cce4804088532d83c21bd40e4532ba6460802994c4e9028d4c9e316865ca6471b6c384532182a207ea3eac7d504d14c7627684e90cc14c6e0d581cca62b156c2378656a6270c0491d53118e221be2987c5a925714c0629c81a6a5cf0e141d352df8c26196a963c69f0f054aae2b88567098949de09d826ea3f3092c13951f589ce1d1a8f9c385074147c614791e58e2e1b5a8e9c51302e5471e2d4832b0436016410f51a182fe46228c0c151051945de1c283dea29b0164011512f84061c1c38c51258aea48ea3b3c76507bd1c9612281510e4a1c1c0fe47638a2a0d8a213c0b3091619142cd83df0ec61d9c91c87290dba1f7408884270ccd445e24580ed06b62d9c0885089859a07a2818c441074d1dce3b9841ea00f105c2164baf829e086a385c70b0ecd1366276814686bf058410c435189c6051a102c147028a12a4004817483b7021c054810f24ee04d636286d880a704d4029805700aa40c2029c1352092014c8194135808e0124025912e824b138429d408b89b209845d74073a24a474c1a88205200e022c0ed900923e24c7488b908904be01b435786ad0d621b942db8179026a04940de82af066201cc11e91c680e701cc8bb808a86a3022c0ed900923e201cc844837523e61764209420580e60d448c0819b238d049698e911703b6022c0f88217234203c6282815a80e74224989807323e2022c288827903b501ce84491f9211247d41bb81db0116479435685b706be453403992cd2342085c074827b03b6449498080f080e742248fa837723ca1ab48a685b7222e076c045807304f603a48d0878723a503a602c92c680e742248fa837723ca1ab493f84f7229a16dc1b0929706be1abc19e911703b6022c2c6917d2342016403980f1224901ce0f880a5020e2bcc074831501921b6403987070d2e04941025293882e107a8f2d11700da4222002c4cf00561abc35686e50b6e001409c92cd05d206ac8f2526d8dc60a7c000c00100d9479627c8049259a1ea4122830f040219de383872486a3022c0ed900906a2422433b91810056022c0ed87c12342012488b91e525bd494e196848f0cb947968f8808b03b61f048d08505222e4c548e9435183b6022c844900923e20ddc1a891f4a013016c93743518116141c844837520120d4233bc08b211219dc8f2926f23e20ddc1ba91f523e6141c27191f78bb214ea26bc41d09ad09b6005807b04da052a33bc1db00b647c4844867723ea0ddc8f2475589de1d528f2c08b03b61f048d09117261d19de04581db0f82468402d91f1229a002488b84e30296095c8e98787050219da8bbc5db238d445e0ed808b02f61f0488b91a08f8301643e05117a6224222870c4b521c1403601d814883b7445c844804503b64684892802923a6060c80691f3019e019c8a687bb8d5a0d7c2db86af02464c1c14080dd094605643dd80f0a1831334294479389de1e4a09ac25f02694036209808b0bba471a805c4ef264140262ec91f28f630b7c366c5f904a912963bc842c83b7076c8e3420b85860a6a0edc08b2112082c0ed85db26350d762a281ba83b7022c10785130d9a022c107851302f605d4004817302f64224045900d2012474c0c491810292052c0ed81d104960b7c19380c6816f4a5c1ae80b7094a4aaa105c08b041e144c88b820b23ea4b9c0cc85db00ba05cc8f883510f621ac40bc91d304f60ab4198823e86a342241b892530a75082e0458513222e42241a887b106ee082c8f847b1a11201148bc90c10f624604015806c8f6342240ca81dd0076052427792dd23c90d46045820f0a26422488b8045201a4024356927f06a246040ca817502e6002402e91f106ee))) (q (q (ReplayFast.packedGroup 6 0x3d427fc1891f6903d626d8039251a49ea072c0891ebe001477783e501fe03ec7cc80b7037a03d402d80e5017e3f340f88211041a00e426d8fff1eee13fc762817f0092128e39c927a81eb02247af922b1d8a01647bb817f1f3203ec07a81598422031207acfdb0a0a015c762837501f63ffc1e687c5018903960028eef007a0d0c1f28f99016e02247af80fd01fe03ec02d80bf00460d64108820d045208947ff8f77024a3fcc0c085c5119502de22f80f908a203fc04f8099007a0ef2044c0051dde00ec07c80ff1f32077404c400580fa022478d8005016e05647bb4005800a3b141f2845f08a201f41e1837b0d7502de7628693000a3b1406880891e360f9422f845100fa0f0c07e80ff016e3fcc07a80e52262066c5138fcc81eb01240a7805b0dcd02de76280d1004e012403586af0e7e00141f2845f08a201f41e187cb0d750016762802701a2022474c80f51ebe02dc7f9837f031a133c2518f7700921ed4002806a8947022478d807d02b303fc07d805901ca083405f40b9841a3c9205bcf5f016e3f341f2845f08a201f478140b79d8a009c06880891e360dec92e8f990e8a45ac35a8f77009205fc03540899d8a033403e80f902b20224020805d1f1a3f6a044c159004e0114066807507ca117c228807d07863ed405b8fff07a2128c05c86b70d72103c7e6839b01111aee2078fcc8d7303e47af818915e9128e0ca81991ebe3adc7f940b79f6a056401380cd00ea01f4251806902f606540cc91791ebe3fcc35786e5006a3cc2034c20f008a3b447ed8f49067a0f3c03486af0d5a49fc35c80b681731d2435d804507a202e40f88ed11fb60dd490841599eee0564349c1831f69056603e84a322f24a3c0ac44a387ca117c22883c306fe0dec7f987211f99056603a80451eee3d24091802722f21abc0ac87a909461a5c06e8f3082b30a047da40b582461ae42db815b02b202d425180e70d253e361e789f29f1312340874f839eee061c7f94f558a2a0daa79dc4c9030e149a792c0ff01f601640644f138a4648b43e54ee9a57a31aa76fc459059e4982768c05d262d3ade1bf84cf031a1ed2757ceaf1d6e032c0668ebc9d6f3a740678ee89d5f3a8476880d11e25363607c80fb023d1b9e7bb8f491fb63ed47f4850506ea1b9a4c1c273029925b626e853a91ff2f3c0568c1891c714fc97948df8c1617fa46bc60b0cb51f2616382d5032e0d4430982728e731ce40ad47478a0e16ba3a1c74306fa0dfc7e347439d7a0de475b46df858e03e416780fb0672047a000c02700010d86025836084ef14fc94841378a7e4982020c1371f2a01043a38eae808304dc7ca804101ca09dc757837d06fe3e247c883af06a509de09b8f9504ee009476f8eaf00023e0c14f87a70d5e1b9436f8f89099a14a427984f71f3a49bc7c646df807e3d5401a8f24808309dc07284e709d2010213bc277026e039407f80fd0e861b7c0114747831e3e0a3a1c1371f2a049c7aa81291ec6060407c81a110691b7e7ca86a31f120d147c684cd1dbe00cc7578f83031e1e7a351c4e7075e0d5a13bc1371f2a039416c80fd058e03fc13b8023024e04a425884bf03ce3d547b184f9030247d47c88edf08be11447c483bf06f247fc2dd858484ef3e4409b8f951dbe117c22883431f120efc1bc839b12bd04de76f80e508be03f422880ff026e1a8c0118343068a3e247c686df1f220efc1b68eaf01a2012c3a185d304ee3e723a1c4bd09ba0b1c22886cf0b011b7e07f80fd026e1a8c01180e50bbe0d147c683431f1212f426e82d9058e0b3c22882d50c7a18ec32d8fa51f06160c0f3867511be3d8c14c828312511a8e07284dd05b20b1c2288127097e079c35185df0b061b3e31e865a8d470b1c16c812703ce12fc094813701ca137476f845f08b20b3c2288f910e8e3e241df839b0b0a174c7ce821b24c223fc4c1859b12d90d6607e80ff253909de1e685c70ed104de75781371f12039413b83591f220dec76f839b01a249f4548445b8cca389a1acc17b09ba177c29d8f830a1a060c7b14277826e3e2476f82d9059e09dc283850d0a163e747b1821b1f1a3abc02b80ff01f60dc41ac88e284ef039422d81371f3a3c947c482c708b20b3c16a863d0c763e849308fa51f0609cc20e866504c6363209bc02501ca3b7c16c82c7007e079c7aa8eaf0e8604dc3678f9101a21a8c7b1845b04ee18f429c8fa10b3e3e0c13d808a84ef3e747928f55058e116416782d50c7a3e8413b863b04ca49847d285c70cca367222dc00f0022137416a845b0ba614fc3e4853a8d471a8c7c6850506ea4a241e792688d9f0b1c22885df075e18f432d8586826f3c94757850d0a1614247b186cf1f19039636f80e51f1200fc7aa8eaf026e1d0e0c48f82826f1b7c7cc8edf01ca3e2401f802511ae3e547aa81370dc60a7c7578f3b0e863e341bb86ca8e8709e43a14f3b9f2a3d5409b86e50f46135475784f11e760ddc7c6926f1f3a49b62de85249e773d543658eae91af00fc76f82c705b207ac46b46cf9f4a1b3c79d4f0387861c8246bcf551f32071479282c708a20b5431e86611f4209dc1328655196d1d0e79d8f030196235a365d26d026d039676f8f990dbe0b1c16c81eb08be11441a584d3073e0f149b981c51eaa3c94757802501f20394365834f0e8a1ad43a1814709da3e8420e8b748e87) (ReplayFast.packedGroup 6 0x412762c11718693b06119813b034d3ade75b81fa9d7b0bdc1148143036607a275bc0ad1ce509b62d185a7098903fe07f826c9d670c4488b41db862a076a3b4c36d0ed1088611682208f6b0c743da42d586e60b52365c4f91e7500c601886ca9aef0dcc6bb4eab86f247fa402c4eb10093aa623d921289c313cc27040af809602ba74ec3e926c93a66238935e9b670be4139464780924c622fac6470be90e2e19f838a94530894514474385f61d0a078c05701e1135e01b84d698930bb498a478980aa1e22349c4e90d252ec601f92d4968711d49aa4a6f807e45ca368c32124e61b4432e4a29865616b40b292268773103c1dc81e6944f0584957485385ca0cca402c35308e64d623e4c7c9098a193c127920e8f9305942d392268f8f16a405147c5a4e204323ddc10f026b04d406c47b5845e487419c435f86460d7a3cec38508d6111a3c9c325052d1d0e30986588e730b4c161813b03d11b9e10d821f00ee4532371c40101ad1b8606b86bf0d82480c3ac9031021d15fe2bf865e8d770cac2d4922e852b18ac14a46b9865a123c051865d0b4a0a5235bc32d24e91ab615d830704fa0cca350c30703560ccc15f827d84fa07ea349c03b03ca05322c3c4e504ed14ae089832b0189133e01584cf0f3d13fe02492cc89c3132481f44a3a1b643940bf902087a70c5c10043698a2216ba1acc0ff01f602fc75742d580ae0da20adc7c702b50b3e140815c858f0ebc2c0412580ae1e72073c577013502e602c929e816b006494d408b81164b24371408b89b64c22044c5f7098901d6266834e80bf0ebc2074005800a1b7a01ac03b00bd001601a800480d3175c073403582f60b1c16a806909d2077c0a382730c7a01d405c803480eb022c7608eab030a3aca01ac45f016a1144034817b006a00fc01d83bf001204bc3e1807501120b3c0928fad031e3f92167cfb9031e3fda092c16707a204920b3cf17031e3c22092ceaf01f227ca044ceaf004a3af44298ea11d3a3b241cd83d11d8217143a1852a80eb077c2f087c90b0d01a60bd80e500ea3acc04480691d8103960728ea91d5605f475940f58b8a38aa073c513041e4bd205ac5e30825022e04580b480eb05ec03a806901cb03940c481831ea103967b4817f1ead01d603a8fb1031a3d5a03ac18f00e902d67d881871ed1022e0c781831ee502260c5818f1d5101d676081891eb901a62f0850d12d9017e27481e5029101162f084dd0b0900f628785b2806b077c9984005806a00240348fcd0112001478d805b1fb63b141bb92ed1fe500167a480691f9a00d400480051fd200f4762802b004e3d7c3c98eee807b01a47e680051fd2017c01e80451ddd017e0028fe900d23f3401e8eef00ea017c0bd808b1eee00d40218ec51f32039435680b503f23ffc2ee841281cb00d4021806680bf3b140348fcd000a3fa402f80cb007a3bba02fc08b006a029402f80691f9a00147f48f9901ca3e0c28585e50249039604580351eee01a47e68043000a3fa401e8eef00ea039405a930a81cb03ec50080b31451022e04480691f9a00d40028fe900ba3f6c76283771fe61384286808b25ae3e62045c1991f31022601a808b00ba3f6c19e8f4900b23c6c762808900d23f3402180051fd203ec01e8eef004e032c8bc8075141a201451286af02ce1a5c0738a6e8117022c7bb40899d8a05ec0348fcd000a3fa416782d501123fcc2708f9925ae143428585091eee3f6c03982a11e9210ac1448db28113063c7da40698dbe3b147da80e51eee00147f48069031e06247f98f5f0bca19d2034c03501ca3ddc02e8fdb00b23c6c01680051fd201a41a58043001203e407f806d0d5e1ab4372927f24223ffc2ee841523be026404481dd1ebd0396034808b829e03e416782d51f6a0a5c7a48281168501a601a800900323b141be8371005a3fcc7ed84ff1eee3d240348f5f02fe18f47da90030502022a034c50b000a3fa47cc804f89c617940cd853a806b01a47f980351f9a03940278eef24563c6c07c8ec5019627ba072c37d1d8901160658ec4806b013c77780ff01fa44c47af803100d23fcc7628f3124563c6c0658045031a3ed403386e1006902de2758352809f01a47f980051fd203e407d803d1f9a13340728fdb24de3ffc027802500763b147af837d031a03d41a78393013e02dc20a8235023d03d627980051fd200f47e684cd07a5013e0348ff3000a3fa40728fdb24de3ffc2798345007a3f3426680fd01f203fc1ac809909fe008c13c81bd1eee049c78d8f5f009e07e401c8181094503960348ff3000a3fa401e8fcd099a03e407f8f9901ea03941c98693013206f40ee8f5f00724a1c3a286a124f60634762469381ea00147f4803d1f9a1334012803b069e3b147af87450096063499240e5800a10347f4403d807a039207ac3771d8903961d892a0816f0b6416380f901fe026c04f803b03d102be1b892968113136c9848f3080d33e64002930d1fd100167da80b706860014777803d00d213fc7bb8ec501ea039478d8045019e02247af802b1e923cc43dd806680d33ed47628fdb06ea039478d83cf1f32033c0448f5f005603ec0c4928909ee13f42828ff31ffe3ddc0cc820f17623124057806889ff03f407f812900ba008a07ac08909fe3d7a05bc3e51f9a039478d80891ebe001477780b7037a3b14067837b008a)) (q (ReplayFast.packedGroup 6 0x4abc26280b512ca226c4c8925707e2122c9cf87bb00ca23229b9d10727024dcc485832d05ee193407d9223091e16942d092c526660a529d7c0a502294eb609d819ca6e70cb417b864d01f6488c24780e9222e16942d082e726e61cbc19992af273e4a3c9d65373865a0bdc32680fb2446123c07491170b4a16842c68701040206a416f824f258a4e7c30d9373275b4ccc2625373925e4d9446453338286185413a5107a572441a90ec72f0e621cd490187590d8a4eb2887c2f7049606d2883c0a31fee443c051911705ce48748838d1919822fb40d580f726661b549b9533385f2190c37b869b1f3a090c6df914d84de11cc09793330209441e17c80a3222e441c9d7922f0ce20b2c224847904de0414097807d229a34cc5e88d41021e4ece1f886c78d8e1b628a6c2e70c86453436a86d90db61d643628707274e035c07b86a119ae0fc4671514d821e45346048c1b03560fc40e380d727631a9c37e53afa20e028c88b872f24064ebc5e8810f08f219c29d7c7350d8a1cc43ac872f24060be49d6d3a5274d441e05191170c36441c9d68d3317a23534076848702121b6436b9239246e4ea46a053ad8c56186c17c93ab85ce190c06283631e1e1afc3ab93a701ee4e9436c86d70db61c1c91c92370d42335c676925919c603b49d4d3a306b6111421a53a798122f0460d83f126aa035c609926980fa49a2787c2e70c86480c38093a50d5a2f049cc81ab1e1e0782883c0a3222e1cbc901910717a23ffc6a651078c561cc439787130e02480c051911705ce190c0628363220e4e945e0939903563c3c13e869aa74b3e545798e66a733302460d835b1851441e30d91071e0e4e6434d82430c7236ca9d1c3f106b60f729bfc5e90bde15dc206510fa21e028c9178671059611249bf811e9b6b36d45f68c611b8a4e8603283f10f754dfe17b810504de025c0f281dd081a17b2887c0a31fee443a984d2050219443e760862b0c36028c88b82e7243a4c2417b911726fe1afc397910f1b6a2fb46e78c6100ca121c3dd80d307f601f49348dbea21f0b9c1998643054e4e745d98c930db21b5c36d80f701da1c1c38b938d0d5a0afc0f98c9318f203141b18c8b06b6443a9bfd203273a4d945f68f951b9d3b0629c8ec0a6cb1c4c3808151054e4dfa984cd1917a2353498480ed26ca0cca9cfc539046604ec0cf539d97663e54649539b95ce3e545c95399857607cc1465397862a043a9cac0ad1bf54e4e17686f7039a3e745ae807d1be24e4617c9268a71f092c7058487064e34ac0548315021e1b64383862d0532053c10185931bf503f607e824d241d4e2e9c58dfaa71b07ec15d8290a71702a418882f707ee164c57992750db206a436287070f6e035c101807d029e0544635813b03da068c2a4851d0ba14b3e05e92cea713050413a536f820a021c2398df0a3eb43c499c9182a253092c07c82f91b6609bc27691f5029244a401d936ea70f07ec9c2c14f052d4c5636a86f70d36071c121812f04dd3e5605483151f291f663c9931502e906d6193864d01f61e4c16f86b7036a0164061471b8e361f629c1c6db0e0e1cbc3505381814a1ada9bfd181057607ea9bec0a30b42219443086b8a6f7156c04390b2a35f46ac32a91ae83af0bdc0eb826ea6f3030c35b5377815a3bba9bacfcd17054dce5f68dc509162fb48bd810ea6e34a7c9b7c44902094d969028108a6bf08b49b7533f85f236cc082826f01264cfa9acc24b0b520cac32682290366483c81f91c7245545365e0914d19c54d56237855b1f494cc635d862b0b524ae43e3832b036640fc8ff91c7253e4862992c30906162f4298cc53f03d14c5e0548c308f2b1e5498ac0590d6d4c366aa8c311baa3a140548ffea617164c60d40e981d20452984cc4b054e3462979d2751cdd4bb66e282a719154b9e1539182a5af0b4c16282d923bd4b561fb80d8a59f02ec01152cd99c602ac5e052c9849e17fa960c9bf13861312957c24f0c1a44da7c1ce6f1f0630c2950c46d17154a76946811ea53711bc5bc5297849a008a947c92f054e2322946c2f71ea311cc7a8528981f2047a943c6150c7d49f617b920f2446093c262527b82a2439293acaf3062a4caa938c1ab05da11bc2ad80871f3a1bf43969270850f07ec1438108a4e33e846fd526f8eb21b02934c4730209497603e8104a49716a42f7479b8c661e6a90ec0a3023d484e3538736a3ff086c898821ea3eb0cac32686330c62477e91192c105bd45ee6e280ab17d945e6185830717d945ce01d92f0a22f0c2488b514d86163e0a898c0590b3d445e1838d18a07f0cac9255031849e0b7a801c0a9021d3ffe07681089fef3fdc6a080ab17a13fde05480ad1835162e2c58c8a9fe7312c6418c8b19260e1405683ed09060f7a7f4d20506653f96929917b01453f6e72c809717353f36055848b021d3f1e929803d01453ee62c68fb5891e0cb433c4fb18b5a13123cdc631098916763cd859c9f5b02b41f680d89f4b021c7d0c3ed25cd3e762ad8f169f33021c06b4f95890e043a7c8c2fd012e07aa7c6c5ab07193e0e055810e9eef16a411485e89ee706dc2a34f5f80764b3a7aec0ad04013d5e076848702193d4604b81049e9305940cf4f3b845a09b42f44f31898a3c6c792c16d05313c6e314862f09893c5e04381cc9e071cb437e4eef84021c043974ec985f2) (q (ReplayFast.packedGroup 6 0x326c1539398a7bb4ccc4e489c51bae0b4c16681b704de0a5409d81d10cf2326c8e9822125cd3f965cf93d70e864f747f2811e826f09d413984e9059604dc2c253dda7ae184c17d865b0892112c3a1856d0ac64f6e4328861052a19c431f92c90a0e13129c1c44327061b627aecd5719ea06ac38084431866028c2c68f5ca7b3185409f8274a7af03a45ce53d5a6661ae605185a10d714f4e7e693a51a814c2e5e8930b18614f461fb93cca79f0fb473753cd9f9a4f2e05586c6a793105c07687c4a6b70fec9ad53598e5e480c08b93588dc3100423586e0a78f031487853c58aea4c4a9dfc85308861cba9cccd5704424efc3978333056607ec38486db27314f0e08b8c328887480c05482870886043a9ced39d1895450e90a91429f6b0cac2d6821b0a2e3ed23cac32d091e1e529e0c3f701ad4efe901939995e639c2998d20326614d6661993319f9a39c2894c5730cbd3d766ab8cf51ce220160d58f5c8443326c0a88d5681d303a4402912901f20be4110824b1b6609bc27683230496194c3449149255e270c32692b90b5a477a110d12905f20884402868919e6375471b83071cde0fc408b8c311f9a02ac36a86d90eb21b149aa80d724d23962976c30b1f9944a690e88058cfe4cc411080e9100a045c17c91291c7633dc61a8e7307e20c2c0558fcd0daa1b643ac86c525da16d40825129849616a4513824b1b660be413784ed225200440a4480581d20884998811710094c261a690aaa5db11cc72e8e7d0ab6021c6dac3fb069a0e92402d17905f20b9c40282f91b6a38ec67b8c351ce60fc40558fcd0daa1b643ac86c526aa035c9348e5c9b6b08b417c80f90c9a0cac2d486bb268e488c22481050ec636d44c88539255e18ac2f785e90ade10326dac07d1b6a02ac7e686d90d8a035c1f285390bdd36d6604939907e214e48dc85e9076a1032402d1791b6a38ec6ec8c351ce632741f880ab100936d68bc85a9268e112423c810500fa4d646da8dc525da399c19980ed261136d68bc80ab1f9a36d436c92030d8a1cbc06b833307e20a9c63c5359a2f22fb45d99359054e1b1439a8332a7771cbc90193b99f9a39ca9accc091766306c1f8935aa66303a433f811f0f8e2e7a8a6c793023d3ace29c85e8844303a432982f70d1208848a48e370c9a39bc1f8914d01f2045c62b8f511862375472c80ab070a3acc742514d8d122e6c110c67f01d206cc17b8229229a4cc49ac813b24320884137808d012204b494b53598cfe4d649dc533184524cc44e7535981f20bdc125832326b2315c6d9826f1396273c327865109da3cc29dcc67f27720bdc7a88229221e38ec72e8dd907f60a9c20691a6a21f08a40d9910ea77308a49988c9ca29b03a433f93b9229a047c11481b305ee04ec0f486df0ae2159c19487c71396273c3e453b985ee092c9ac89cb139e4bcc9db811ea29b08a40d98b9f221f0cac2d486bb23fe145c9134eb7854e24b209ac64d1b1a315a074c65301d2452407482e7221e092c09a867f1ab233dc18481ab1d6e1bd45cf8f9d05f2453472e4eb79ab2480c38093b9186a1e4c0a78eb6826b443c12580e90ca60bdc9dd8db31ea209bc2768127027619fc95e89cf1ab238ec72e806507f64edc61a80a9026a4ee29dec67f1ab14eee074867f173d4ee67ca8e88a76f03ec192829b1e364dce32881b705bd4bce17b81430c2a09c2887c0e905ce190c88b910f0cfe35646ec8e3b19ee06ac5cf82f9022e30d405482870d7e1bd47ce8e5d08e6041403e80d707e239ca143c0f724061c0414381e0a4270d3439683a4a0071234801510fa22e03a417382f70cfe35646ec8e3b173e3d4472e83fb022e30d405488051d823272402c2a700ca0ccc90980d881d303a4402910f0d123554679862d257206ac929858d18624c5c979510f81d22014173911726e61a246aa8c3119e603dc0d58b9b221e1b54986510f85f2190c37b869b1f3a090c8a68e58900b03a4402910f1fee443c992824b064e1a2495c8d5518623a14316858d1f2a0a6436c814f275f1c1c10153aba7362c9a98bd3171aa94e9e57380a9164d4e7e1408332900b03a49c880e9222e4dcc7fb80c508260bdc9cf858d023e1a2471b8e6f1862122c1f88af30f7643dc36c823f247204ec1f0827506e22014885539fa6e603147fb80e908260bdc08f86891c6e39bc61883f115e643dc36c823f0d8a04ec06b826f00fa0b2c082844924c14e463448d54a6e703a408b921ca51f18e413a521d8d122e6a074c0e9220f0c9c0ebc24b036b18b414d40e9836a445c0748ff703ae32a46998bd11a82122c1f8810f0daa1b643ac86c526aa035c5938d391e1f01f49c841d7a20e06d40748ff7222e16942c6811f05f2075c0628ff705ce0d8c90e833327563c3c14186bf0eae080c9d387090db64e920ebcdc517da33040d5927481d3123c19693af022e2c9c883832d091e045c07481b50b1a4df408b911705ce185429a81d7066609d409f8b4b054e2be20ebc72f0e02080c1008b4b02a206ac621813f034506d617b928f049606d4193824b05ee193408f80f905be18b40eb92bb02094a3e17b91070b4a16849b9811f01f24a3c483890b26661314127860d04e54a3e0628ff7222e0bdc2d285a126664e7c165826f04e6049c09d860d23a61314497928f11924ed60a890e6a73f3fdc17b864d2446) (ReplayFast.packedGroup 6 0x43bc6aa8d191a9a2f4424383111a823fdc1fb87bb00ca34ca877d0ef221237545f68dcf062a02a47ca86d90e0e080c2c98dc4a2130c3c884930d01da3a1405493d31cce1b642c993aea61b3fdc61880c518360fdc20990e8a21303147fb90c8a1df193417b81511baa2fb46e780a91f2a1b6436287b7018a37142c9927507ee06a406c8187030605fc2e88f0921ba195416f826b221138ee9fe902d02a238ec61a80a91d26031c0628e730b2643ba71dc30f0cf64c5c6188f890db21c1c96f8e6e8b8f40b49fe830f02a24c3433d85c700ca38ea986c30f262e4c347498e8518621b6436b862101da1c1c38b938c8b8f19ec7448c351f2a121c05486d90f761c1c2e38202a05b40b46aa54079dfe3bf416f53fda7fa3752a02d3d52716500e08e8af8a7f74fec64c54018cf6273a9ffc11b27a940b633d8d58a05740b432a902aa7fb19ec6ec53fb8cf632729fcd01b219a063c86953f3a7c236aa9ead35927164f545fe8c6b1a56047c054831526b20bdc7a893f31be14fde0768e0aa7e74fcc9fac0651bc54fce6f183fb0f76122c6fd53d5a6b234ac9c593d504961e4c14d814f0c36145c3ec8e17062e4fc69038dfaa7ab4d649c58c6b1a5636ac11f935902a24f5470b935927df37ec18792070c42382a9ead359128e252c9ea53eb8a3a064a903c59b09124b7c9038666a71f4bcc78d538ba6b208c41198d2b1c264fac0a793ef17fa0c549eb8e17271e4e2a9f7d3eb046208cc8a492530c5a1e529f5d359046208cc7098d2b22924fac5fe93ed27174e2c6d553ed849618b414c53eb846208cc8a4813b24a64fa631d81a2a7cf163493053e586924da29f1c2990c36199a9f0c24b052d4f7e9ac8e15023a2e729c1c2211d2230cc6eb93831aad4f5e05490030b224ebc36c538381520c449eb86d90e0e4e0c10153d79f2a3a1a9e6c0c521cd4ede36f8c56a733116416f527da3a64cf491745a39d7a168c2d3826d0c9e49f23e4d1e50521159e75e85670f914e0e2c98e70a6b30cc401546e586561b92998c62d24a53af62b88ebca5bf166c96f532b815a39c2984c58d04014b7e0568202a427092c9798c570c9e4f7a110c2211bad03a6052814f043900ae015813901d114c611681650a62069285dc6fb0db119862c8932a876f0bec330402b80560edc2b050b988e239ee17d92de876f03a48d180e9005639ec90992e7013e0bec5bc8b1117162d2c04386130e86196c85c822d076e4c245b650b98e8615b42a48b1110c221941868af91eba0a9c121824f10a642a4136872f0e62178485d87130dee42e433281cb03020a32973c2fb2251484e73d80e905f644a45938b7916222e2c04387430a924d4c5b686fd07f6484a8d1c24b1eb939ee074802b0abe15863418b9a8abf15d43a144998ac212642af40e980560c3407489c513924f5c07c82f91cf633d417292e72346092c6d9826f0c2a183409793311aae0c8c79886510966477a998c1ab27321bd40e351a381d200ac9eb8e7b19ea0be497389c9138a0c3433191a327b2452429c9359045a045c61993310dea4f329accdd719ea0b9418686451aae06ac08b8c3301ee400c0549382a34703a46eb802b27ae39ec67a830d19360a9c9ac88529cf74f5c99980e905f203e44e489c500560c3432291a304964edc6d98e7b1866183407b848d27be355c80186dd1ea2396c9f084171d0d4f863ce8e70a7bf092c62b83230ca23cc28d1c0e927ae00ac33191491bae4ccc17c8f511cb627244e28ec119360a9c9ef81b304524f84137840f1cf6468c1a68e38a7c30b2c127826d235a086c8ff86650a2e46c29efcdd719360a9c1868d570442045c619900301521b6490187070e5e07ec9eec2b306654f6e20685e6a79b4f343068f3b0a92072c09781a6a79b09d4139812f049e072c9cfc5491e754e669018701200630cc3c9814f03fa166c73841d78a1e18d209bc61b0b1a199a015c02b03ae184c5a181368cc311d413a810503ca198209bcb9f05f6184c3a1865b089211c49a385a9026e184c17d865b08924d1c2d5844b0e862d0c2bd93da83af00ac0748e950656075c0748e950056375c18393d705f24e6467a92e71ce24e7c74883f7022e4f34619539f9ce216a43e386bb268e30cc30d8e8708f23f340768e7b0dae105c91b8430a7334f5c17c80e91bae0c1c74a802b1ea2045c72d8c331ce23f34055838507da122c36c86c52472035c1ef807d0b1a04142249346a41b028c92985ab27b20a527f2d333065603ec05186e58b5a16ac93e402b81d200ac12586e51ebb184c17d82728fc718b495d865a8dcb3a54347c327036913562c692b880573f9401581398c262d0a015cfe505f2445c0748e951bae355c9068cf505ca06ac973802b1d22045c61980a908861afc37a80d70b9a4c6a015c2f919ea4b9c6ab81ab05ca3a5412b85bb1eba045c35f86f50e5e30cc42980a9054e1a3c3f186e501a607340e3802b09aa04e2973c07d010e04142398e5aa41b03a46ab8dd705f2445c7a893331cb6045c61980a927323a4490685490b0212cc29f8e7b0dc201f4082844924c20b2c137813b03be326c110817325cd483607482f91ea2396c6ab8117186602a49cc8e910802375c88b8e7b241a01f406b86e10d7e1b142df92030e021cd4100810904060acc9cf520d85f20414906844927b94e666eb91171d82))))) (q (q (q (ReplayFast.packedGroup 6 0x168e063851a8a4314848af91a120ad14862d18187031a453a1dbc3110f75079690290028113148404441b18c260eda044c08900b2192c9db81b10056022402c81e51b56251c4a5864b01fa06cc309855f22a60edc9c48e131be2047c967840101f6087c10c920f18ae144c705824f0822385c31a86212385079604481b100b20bdc165832903c938ee169826b03d11b0e32592530146123c287914281131b0c0d88059005631ac695808927c236ac0a886130abe454c7098df1080210448c341e5823e11d4082826f03ca4c4a39cc0cb209d1b9605491f48d870164165861305ee09ca2fad0890671168e81c81812089167618e82270671162e25b84bd0b5d159e28985b0836306c4290c0590c261d0c0ef82748a3f05cc8e9850d20b646b40c791c4887f1004363432f8aea17a2159c15127ad06c602c82f70c26064e19c816f859609ca0a0cb9b0b222c9a05dcff71e41016602c80bb063a0ca408f805901764d6418e8dfb27be016405d831d26b20ca49468df108de0cac70b8bfd091a03dc18286431f9a0e1436a87291c06105c7054135815637ea05dc05905960bdc93b935900b202ec1908c6b065a047c9ac805901760c843318de31a560c9c6d5815127ea0cb45fe80a91292251418282cb05ee4a346d98df104de18041fd812f0f76036421f848b0d7e1b0c90187010de2042410181fb0322064c142827f09e606c4290851f0bea167205dc0bb26b234ac09a814f1c2e01640a0832527de36aa0a0c05905964d6405d8d2b026a053c70b830527be190c5fe811f01ee02a42469003251a36cc36a86d90dba37c43008e030ee21f443838e0b08de105c0fd84470566195c1ca841e826b050405d81350466452209ad3590176385c6958059060a31ac09a8325022636ac0a88dfb015a481c8738285219104d605d805905960cbc08f81351b65050605d935900b205041928dab022638ec6954141a6b202ec695805905960bdc5fe80a904de04ec63580c51e4104d631c829c81ff3f6c05ec67b173d02ee02c82cb05ee49dc02c831b017a053c05d81732672143418d831f023a3fdc94b8af8817b02ec9d68059063602f408e8b4a817b016418f80bb280603fc05e816e81ff054408e8b26817b016418f80c481770cd402cc13501fe02f432693b70b164d6407f80bb026a02f40a08bfd1b560c4402c858d0b52384c6fd80ab09160fdc7e686d924720f7c1c2929d1be101669ac80ff0b1602ec09a80bd028206cc10f8059245e4a7c28b921923fd0506326894b01f6315c907824f0e72028c9998276817b04d405d93590b16251c4a580ff017a05b47da8ebd229102f69ac858b1b56385c05e8bfd091a0c647058e030c424f2205ec58b26b2251c4a580ff01f6484c07d858b26b204d405d8947129603fc0d980bd0ace168c8ff850d26fd02f62c5914881774d642c5894b01fe06cc09a92270432163405280bb17fa02f470991490c9a3d8c6fd848b07ee4f846d5831124561b6491c83df070a37c494690590dbe1b9205ed227128e252c94485a2817703fc0d981350432489c9ac858b128e252c17b80fb017a02ec7f2864d0dca050c0f484e502813f969ac858b1296251c07f8135244e03ec2d19148826b162c07f935904523f946d5813522913f962c593591fca2ff407f82291c2608946358311271d3f9607f93590b164e644a58fe4a733162c07f822922914e3e91586d90d8a4fd46fd92d581564b52915cfcd1bf53f963268fe48acf06cc17b813b03d21b7c2b34fb5a76e193c32884c498af03ec0d9864d1f6a315c898d1310d6d43961b79072a0b3002400982f7028607a40f3857d01353d8e0d982f70c9a0304915929f003e079c0a186e48b1703fc113938e82df3fdc8724167a0ba195482c40e781ce079a07fd35902ce4e642c58089027609d431e81a6811334ac4a3894b05ee31ac7b1824b275e2ff408f80a901f236cc9b9826f028603fc0b78089053503fe0ba850d262e03fc87c53af849634ac0a793af00b21adc14d8dfb1c2e186c9e3c317240d4ebe12592f382ea145c14d4f639a5631ac0b993390a1a4e5487c458ba6b24e649f98167275a4d649cc8c6b1a5605440b391831ec60c3c4a3894b05ee4f1c30d93af26e64bcc14a858aa78f463c142912ca75f4d64635894712964f7c12791890c6e14248c6865523164aac4b65189a30646240c790449c7737ec0568e3aa733059c9c7c2f706714e2e810909101a243da87cd02121f243c298bceb11f0e063c7cb530da04240640669054a52f40848fa90f9831e43e2877d04521ca032c8525029a0523e1a07fc0ff017d40a67b281831d6140767fb93c68cf3142433c4f21a1ca40840c190f082830bdc13a827302824a5a71dd0f121960a04872458ba7e2385a2aec7ad0ab9059e9ef938b27aa08d471d812921de092c2c593ff0536145c0ba801900b218b40b34ea1a03a408c0c5902882cf059c12582f71d4218dc9b98005205a452c32a80a91e41059e12582f702ce4dcc750c24b271d059e816914b0152059c75051098a2e01640ba458b8496053c11a82f718963264884858b17660c5433d8c9d0c9a4e7436c8707040607ec2c681a9273249ca884c235193219ec64e80a30f821ada877d38b1c764f5411a93df23a64cf49ff90ef245e171a877d22f27f538ee9f093ff27aa08d49ef94051c76) (ReplayFast.packedGroup 6 0x3e6c8d582df03524e4c0e4932d0daa1bec13f87d7032604320e0d3ad273e408c12782d3025a4fdc9d693e7027e00ac08b894b0aca07042d481ce838304fc6d58bfd0622016466785a9038211e49a34565a75a00ac6d593e7022e2ff41888059199e408c12782d3025a4fdc09f8e17091a07042b2858d1bf602ac373d2011c1515964a581cf843609348ff93d9039d09362978c56839f13148ff85390bd217bc2b2840c8383093412782d3048604b4135860101ee0bb44a586430c2a380c136846d043e029408786d50fa21a6c62486571be207040e181cf0dce427a811d3ad20464e7e0158e14a0474f9c9d693f7273e0be407c864d244604fc97792af005636cc4a59022a73f4eb49f38117273d50264a3867f139550164a5867f139d4e7e09f8059005636ac5fe8e1706224e7a9fbd3ad27ce04fc165830506520cac0158bfd229200ac70a80591c2e04fc9cfd3f70daa1f449cf53f7891a36ac9fb810ca73f36cc701846d199e0bb43008947129631249cf8df1267f11cc99f5403825604a410d53ffa3ca0a2a05cc21f0172086a9b3c0c126cd4fe613792f302914fce0b281a4a7e312343dd53ef89d2160a9f3d3ad24314f863108666a7ab0b1413953d3849618543068f30a5df194497753c981560fdc3639398a76f4e645c153b3a73239ba9d7c0ab17054e7e29c86010c2a18349cf8656a75b04fc9d5c2ef16d54e661888fcca063193c818538f843e0864289859e8777196c1dd809ea7174ab4588435d8cfe2d7203dc07b06b94e1e91186c2a61b4c349c580cb019e42ba361c47501f24c4c361853f01454d66238865f0ad21b0a0e7c47305f2073a938cdab0cfe37628a9ccf70cfe333a875c701270d403604386e082af4bcc806826e827f04fc17c80f922a6193493884752626055c19680a3244614fc361415782ae4d6401580591a56333c7098bfd035602a48758dfaa6ff11d4764535982ae00ac938813f2626158c17c91290a9211d48a9815701f201644a38d2b199e380c6f886c308d6021c5fe8dfb15e64d0e9a08fa0a4e3055c0159270a64f1a246795315864e4c9a979c26f09da09ca938c1571c2a01646678d2b027e4e549388de31be2045c23982f9020a2ff4695807d1bf64ecc5795153a2a604e409f52c3a42637ea8a9d153022e04fa909c317015a166c24483ed070a4cba8a9c05902ae04fc909905b2586454c979802b17f94bce07b81ab005636cc70a8e170486190c17692e1a486400a909c1572425454e0ab860122a54b0e6678cf50cfe33da8a9c13f05f201640158e151a56333c70b864305da06ac18b91531be211cc08b810517fa01f407b931520054a866ea90eb1b894a360d590ea9f330fb47cc46618152198480152438db60afa903c489241110de043855b039509c60a781a4832710dc32b4157823a04fe90c8b2700b22c4494682fb02ae196432d8b8b0a9211242388b79010e064c5cd9243064249cc19c853f0476161409f827104962d2c1879206a4874a340ab82fb0cb611c45bc81931736016458880870cb215245c58b27173e0c5c903d2b72485468638091a08327055c94682fb0cb6112432c92a1251a055c17d8659164e2e7c0c982370bc22be4139824b1696054431f83170c36481c5c14193a51a055c17d8192a56f02a437052a19c66175c939528da51a486294ec14f05314a5e2749228a51b0bbc5ce864300b22c441768b270356055c08d8b8315ce2bcc07b83150daa1a6c1218272a513400c36c8707234346845c152778356071a915c483247a1ddc1ef84450861055e0ab921980562d72909c02b1a55483e69593bd1aad47166678d2b035637ec8d0c317015a4d0a8a9c2ed18924adc7ce5105861e0c5c6ec41578c26055a87ecb9b170643ae2c992749e0b0c549018701021e080423c93e688870cd485441578236055c782832121d62b9c5938f05173a0c5405481ab08864eac36c870727da053c0fd444385da0c540d5860116962e6c22185550f9e4a8432b46998d3201b2790c67b17353c165ce80bd817a2e6a13eccf70cf633ca0abc15705de08dc719876b02ae2c9c062823704f93c0629c85f084fb2d2c9d390eb1e0243c47828b9d0356416c1768f210daa1b6434d870704f943ae02c8b109c670c8419c41578236055c17792c31c65422681090f10312436a82dc315062e30d2719c0c51c65416606c904d80ca2db281bd047206e062c8264e3382ae3fdc5938b4b15f240940b9850d1d424fe40328e3301da3022812c1511fb6407a811c615098a0a547f2c5a5245d3f6e0a890e703124362790cae720062e7a0abc11b02ae13b402c81490016002401d8fdb04d64bcc9f0415780b213b40a4803b0016002405f8025176205c4790823b0b76408c2f185e1164e4e9c5a58fe520b2055c0a89103212643f47559100a04705c4790823b0b762c9c9d38b4b204a416488291032126408c87e90e7099213e41be8523073e4b82812c1711e4208ec2f29025212644040689022a0b32be40a890eb031e407a812c1711e4208ec2f283c11fee3f9457c818302a240548139025073636fa7f2d08f21d2034480f4fdb86360c7c0b880bf066a3c8659390ef1e42054457c4f2198c22fb40548f209f6b123c90a46798a0e19e27b1c3ed1d7b02b406b4c578a2e18fa3e2c4170113121c3e24059811204ec02c861304e9)) (q (ReplayFast.packedGroup 6 0x4fc1228b27061e05448c087190e2e1c1c399820306664e52790c02b027e358c68481511af2464c8ca837923213ba633b8b9c8b8f08fc5ce811f065a00ac09f81d5241e49c417582450b8d183e0b984b5095218622e3c1510c86047c089832d060a3d9c873860f0b8e466233bc35d173d183e0fa87270d361c5c39891810666199470b45c782a217748c980cf208d07566cc867f1ad503fe04a811f03aa2be4015813f01fe452493e9253230618dc26fd1a9030e413a07fc0fb005604fc7c392231f023e1430080ff24fa028c92991830b4216942fb82210b8e24bc26284ed09be14822e3c13f02a234244858d2b05d60914955911706660ee439781a903c103fe015813f241e03fc8c1822102a249c207fd20f220a05cc99c91d30a1a03fc2f441d5812a047c300802b059a0c14196811307723ba407fc549241e45242bb80ff173904fe09f8d63055236aa09fc2a5054e35aa07fc643253602ec17586570f9e2d2c0a882a5048a43c47c091830a3e07d40f040bb80562ce204ac59d0236025204dc01b002a4de204ac0950672026c57c81a9046a02ec93e9383035208d459380ff17da02a495040ff83aa07440d48235018a0544187864301fe0bac1528f6721ce1c94054930a81ff05440158bdf1b2a02a47828fdb21da1afc2e680d8817703fc9fe902d20b60544573864301ee02a41ac81fb05d6091433b409b812a0ce411a80bb013607b457c84e50a9200ac002813f0c9a117e93282de827f00ac07f93fd027e05c48168151229602a41ac82a51ed6439c16f80bf00361b321acc02b1b3219ec6ca413f8056005436682df0c9e186204dcaf90176026c93e807d005604fc1ac92a9013649f45a581510c7a40dc7fb8fda86b334645e88d552792350209fc64d002a1b3407281d28137026c2e380fe817700ac0ee9305007e077c005800d001205c405f86cd027e02ec32682df08a2117c1e2413f82e202ec32682df08220d6205dc09b017603fe6ab8e95062e183a05dd3fd205a0544a0380a92295025601582cd060a0c8418f8335012a026c1dc80bb0726183c9fe813f01fe079a09fc035260a002c0048171017e43bc09f8151054a3422307cd5704423a5461993d71d210ee60f581e900764c1205dc3b90016002405f81710176026a1dcc09b00564c140f392a30c1d026e9fd8c9a812b00ac04d857703d607a404a9304813700ac04d81e703d64c14005800902e202fc877813f261a177c57c81850306415a04dc09b001200ec0b8863d1e41026e01592a301364c14009817107723c862908af8877307a42ef83b91fee422481090f321ee0dec63c4739803a003c04d460f9fee4222298c1650445101e85b9063019644020dfc2e5039104fe854873921e1034e2d58fb080b30b940e6402b80b2483408b840700562ff44a3894b01a64dfc09f93131686183c2988f21037e36aa790ce1300fa0422298c53126c50166203802b00b2034c17d920d022e4dfc7908dab00fa2ff490c81091c254866203802b01a6380c17d91291be211ac90693130a92045c9bf807d17fa36ac6fd9343273148362039218a0471044722809f271642ba7c4c0c1004643c444d80ab1321391672293cf1cb13e0e18e92349e63007c00880989e43092c0ab4e2986323e22203c4070236034c02c82fb0c2609cc125811d0cb611c49c58b4b15ce2e6c9e48b829b6730c42468f82880f04fc18e80d305f608bc19c4193832639bc2038e2883270fdc0c9427d86221592084d3c91bf5034e9ef810904fa034c99894091b660be490c4db3827e092c07d832325de04fc191824b005609cc4a593d284fb04fc06983230496042408f8db3005603e417c894b128e4bbc9e94109823a04fc084822b045e034c1778323049609cc811813f0646092c02c827d1e624bbc79085550cf6001464e4f219e423a4a798c60d0c2a0c8c1258f310cf6272c4e793d29e630c8c4e189bf1e61408e9f68c57841e4ae23ebc30706650ede04e810481a70edc0158059128e252c0698109027e315c3eb8241241a452262bc3b7005636ac02c8ccf01a6042408f8bfd05f2315c7098dfb279201f49b74c57805604fc3ebc22d27ea31aa1dbc0d3021204fc08e822b209a2be2069c7d7005636ac09f80d31bc6315c7098407076e045c5ae43b7805636ac5fe8dfb09160eda62bc7c70b522ff49a384791bf60fc41dbc0ab076d034e3eb802b1b56385c6fd802b09122d7417c811717fa4e6405586d9076e1b141f680d324d237c23ebc11b021204fc117811d0df72b9c5a583110aca1b643628b9b25aa2e0a2b2d3991eae399a13fcdfb0cfe39ca0e0c48b01560fdc1db4109a75a4e7c9d6802b27ce4eb4084813f00b2333c17c832301f2092c97781bf25e609bc99f93f90b1237c401d937a837f092c5134109a75a04249cf419387e238da084c19303824fdc9d693e7027e01640158117199e384c2aa810904ea378c203827f252e06fa13fcde305a6086c70592511bf6073e209835b2371042602c802b199e384c2aa82ed05a6090c321813f04d645246f18407021216ac0e781bf88264702084cdab17fa0c4407b821f1c1602940768109224e1b5436c869b0d8a06fc06b41cf89ca160a0c9c13f27ce0be49fb80f925de190c0e093ad00b200ac08b8db3199e36ac5fe8e130c024bcc13782ed01ee0c442aa8583025e) (q (ReplayFast.packedGroup 6 0x2b9c593831503564a245cf40bd95f23ee488e80bd065600ac59c8ae70f9a2d2c1888b11173615541758b831726159437d848b01560fdc9e480ed0daa1b6436b80830fa248e43db9237227e186c917858d07be0f842e8843b0f3e132c32b513fa7522db23e6cb9b0f9a1a245ae47cd973619ec5cf816104561f32897c22b1c520294882d10506bd447658890fd95ce2c9c9d381ab21f92ebe0d48baf05211f3618d862d0f99445e2c685490bd144161698a26a1f308dc2cb50ed846e0c6c19c82c3144d3ee67dc8b9ca1d717f48764fb9823643ac7dc50ef83560c240fd869b029e090c3c950eb96ba00ac59c90eb05462d2c9988676a1d72c445ae86770f8e2c9c05181ab061241665c1858d26ee214a826c657204b18147014fdb8612214a7dcc11b0ae13ec6108823c9f0f1a0c5cf4f69860e214a2bec57d1b553d9e9c88d2a80f7085403d4259857609640e34f5795f206d608d81b49e4306cc9108e2183d217be01d820389c6052a0dacb9d0bde080c04a81b5017a33a631692b9041e0a720dac5ef012a0c6c19c82c3012a2e6c33d81b5173d199e333908896d73f3473745ef84060254987822f063600ac59c8ae7173e123418c833905e22c4409886e50db21b6c36286f30fbe4ebc826831b045e0ce416180d907ca40842f7858d042e4f8a2f7c22f0f6a17bc0a793ea8dcb0c649ba466786a243e2101c11b04050f4e242866684072e741e98095173619ec5cf8b2727364e9c31692b90b1a1b6438386e503ff080c15b81fe8f17104c88046e5829e0a722cbc31b06720b0c0da43d3973a1b9411a80950636046c321802b16722c9c431885f16224e9c57382eb026206ac07b831507a62e7c782939b17061bd436a86d924ea071c0e4869b0e0e16542cc808300fe156412482470f1607ea1e9c31501ee06ac09882eb0c86400c36a86d90dee1a6c38381c70392092412383d303f6020c03f85590a9e165c3c5c153258d1cce0c490e28dcb2e7408d802b16720bac3728095164e2b9c18a93a7162206ac0158b3902620c6c19c82c321d61bd40e48549164e0c5458881ab21d61afc0da8b9f20b2400c1f286d90bda1c1c98446e5812a1b3618d923e812b2be404a8b9c8afb1a246ea4571a43a2d72110c57d0e75025604a802b0ae20c0c1108b5d0cee1a248878b9a8ae32e7404a833705e200ac59c8b4b16220a94098915709b24ca48d74221812a0b840158571023e04fc3668d971aae375c1108e15061e0914199872f0e021c4c8c0861b1ce202b496f82031f723a52366c095005615c409f811f05c22ce45938b4b16ba0c3c12283330e5e1c4c8c0861b24a619da2bed36b066515c65ce809505e20cdc0158b39164e2d2c588830f02a20a940d591f523063e047ed8795274d147e9cc8c8a84ff4ecc618426586223d5a07fc0ab1b09025657c8b9d0056099409f811f01fe025413f8fb1235e4ca47908d6b03aa1a243e38d9484ff099408f80ff012a1ccc13f445f8d062d7213fc1b3065203ec015813f1f0e46bc91182df04fe452405192530b56189c12a8021001a005414a938f0afa13a495181e684ff46bc887857704fe10348d383f107da3882132c0ff0c1e046c5a58ae717362e0c82681c083eb4f246c240ff973a2d2c01580ff027e02540fa823904ca2c9a0fac02b01fe04fc08f809503ea08fc593815108be1e54051919b0bae19548cb445f81fe3ba21acc03f25c907d609f91af03ea09960a886cd230507d6483890b1a56483c3448d550ae21ae207fcb9d1696099404a81f5066a03fc7b480ff017608ec1ac8b270c0a08ec8128151061e3d9c7ed81ab19d10d663c59025233507d619c83050642117c05d8f81164e05447ed91f5230607d428f4265969602545b5811b08be0d6430286e5066a08d4132927d1a9205447fb93cca05b03b4243828f23ca0432132d02d02a21b3432a919703be4544132911c8dcb0ce4190831f21de40b48a581510dc943be6a4815123064096126817286b300ac6848151204a08d419a811b06b143b6006825486b300ac684815117be02a41ac927d27994096684833923ea0c7c0548bde96d7025422f8b6b02362f446a680ed227d2dae0a8919b0d9b4cf40b9850d0c7d025657c80951695183e1178b6a812b00ac04a84d90c1e1804366811f027e40946cb8cf51c2a091409882e9060e411e199921704d14096015813f01763c847d8c5c70ced3c868ab813122a6333c3e393268d9b2e74300831d067208bc05d82a5048a0bac05e85c716222b9c5c1813106223f3413487110dad183e04a802b15f21b3411c813f0c1e460c3c58b4a8d9b3c8419a80ff0d9a3da693e811b018a2c9c7fb90e702a22d2a366cf21066a03fc08d809500562d2c30780bb173a00ac59381511ed63da47d886cd05be06a47b3905b1fb70bac32182450e4e1c9438b91810cca2e7a7d8c01b001a00540a280bf204a02a457340ff805603fc5a54f218056183c5a5845f23061e2e0a88b2688bf00ac07fc2a51671025604a811f01fe1ccc015878b18a6318463582a308bd1e2e015813f08be1cce11491490b8f0ca4927445f865206cc07d83b91f0e139422f40ff95f200ac04a860f01fe08fc08f80fb027e171c774864d0146494c911858d0b4217742ed85a50c361e2c3998d971aae375c110932b061e0914897828c8e673c845a582eb0056) (ReplayFast.packedGroup 6 0x4b546fd530b85fa3d42984cc13178206ac9098c1aa5cb06ac174869a9f2315dc7c852d58b36465a954c2eb0cad403627481a68cc302048f892a907ee385c5fe831926262d0c272860b0cc240341808475020a487e03e8108a01b380c5a18bfd128e252c98984e502c20c8c89f900d241315ac904500d9be2384c2a48ccf0b0a403429f81b9243d198618c8e13128e252c695866127ae06ac0a78ccf0ad6131429992d4a5bf124423052d5834a077c0d152a9822e0202944c53302d206928f8c3f72291097637b869b04ba07228e3c6d50db21a6c3838243253a07ea1fbc11d0103020457c41cf805636146ca8d8f07ee073c6bc4081a512020408f48d785fe235a366c2e322f239c461986e31f9a15f61518fe88a6f007400b936684430cac51482250366186c3168627017a16a48e38539207e03047bb801f28064aaa05ed1790d1200ac6ca8c311cde3a142be8fcd048a0a8c07691f0810300ac05e86cd010214dc326832b01f64a6c05185ab24a628a40d993310c4e088490e84c4a537488c17f89c4a43b2724907857185fe0b7a29bc6cd24a6028c04087c7017a14dc2b84221844a088229bc689137e270c29b4571817a1b3404080a324a64a244a589470a6f16ac1128295044304f429b81a681032be4944811f017a020494486cd05fe0884119857084432d7417f921c810b0a8c1104081a512047c05e92a90afe2c9c04286cd26624a6c04052a9a512021436680bd023e15c62b8929ba6624df429c87951f0304f40cf46e38afa375a1aac4e90b0102169448085023d03ae00e8017017d021694d80bd04661b3459393310afe0206366928900562ce45ae8f8116962e6c5bc840105c60c2419987350d8a1cbc389870110c6217c19680fb0c9a028c9298b930b1a186c3138b8b0e7603bc07586b7014a1b8c06c8201010a020434c81a9069a0b7c20a8255239600341aa52a38ad615ec3cd52a180360054061529b817a08cc9448570a43b48745ce45718ae22e7294bc2a3066548fe190923ea5131b3419080bd24aa2be2938c2f1046238ca934d3d1170549962c681fe8d9b1b345cf524f890e3a22366c6cd15f13ba62ba83b90cb11a9611386a48d9b1b34774811ea46b091413446e78dce2ff290cc22502c20c8c91352178c3218fa907c4c100420952904cf1b26951b3636680bd05e23e0a366caf9173e1b3490480bd023e2b9c9d382ff04621dac5a592170a720cbc2c6920ea42f0504907505b890a4f8237dd3b918691b365cf802b1672482405e8b270d9a047c82d8231173a2d2c57393a7200619ec36a8b9b0fa214e4907858d0bd215242bb929b0df5483e9008b928d9b1b3408f5209a4122be2823c2450546411a906c11b16b948267748b9ea3eb0bfc2bf4ee9a4123ba405e82ff0afe47d42ba920b8a7210342f85209817a08cc8fac11b0ced09c613881fe9dd3046c77451e5824e04a40cf51a1a81227120eac1d51b2d465e1c283ed07bd1b3611886cca1fb030c08a4f9984a20a6a05ec0bd16213e1e2b9841a88bf0c1c1868dd883c3480c3e640bd95f243f40f080bd08be047a372c2a31ed1117e5ae802b16723e1c22f919716960a8c372938b013e42a2372c86110ca11c42b9841b0af214e43058f3a88bf3e1c5ae802b167221844328b9b0dca2d2c18382a310a61cd4362845f173e028c9298b830b561adc0528f9916f215e414a46e597362d7443081610d062e7c37290229f0f2d741168b9b0b8e3e1a8cdd3350e4d3a661a183471e623a620fac02b17be07d46ca410997fa384c0848daa8af311c42bc5199854637528cbc161232314e40d25153826a2ff289fd13f144d452e6b586831b2944fe9a582c3225f18bc82c511d92961a0c4e150fd83c202f417a8f8315f1147e901851ea1df152499d50ed846e38ca0f0c1e116213e1617a865a83c307847c2811e8af315e4848c61108354166238865f0cb615a42bc920a9f0b078405e82f51f0a44a49c5809f1fee0314848823715f13e160f090fc8cc30c54330450b8a1613120f0c1e116211b9607d879305864d620f0c11b0056078459c8b2716ba06ac18486e51f02416405146e5835600ac59c8b9f0dca2d2c1518f851ed11b9618481ab017a0c945c180ad0912484c90486e516f13e168d0872e8dcb44a430d820a83c3046c015823d0dca2ce45938b5d03c23e061519331169507865ae8309035600ac59c82e91f023e14429872f0e621c040f0824516964e048774fb98012030a5d7cd6b1b2a1a0c6cc46e582362e7c33bc45f1735159618483171c2d0d762a485570cbe2de213ed20504c902f605e8b9c826f0c64246822b063a058489786db0fbe0ce416182c5053204dc10d40bd9f722be40158ae716722c4405e856516ba0c2c1ae8677261e2d2c15188530e5e480c13e435d95ce2d741858b1100562ce41758b27274e06ac1ae8b9f0dca2d2c15193be8f9b1cbc42946e5962206ac5738b832572163493a456580562ce41758ae701ee2c4432182370aca0c7437285a9245e43b430d8b4b17260c44122827d01da1b5436b869b0e2e2eba372cb110aca2e7c8768b4b0dca2b9a37dc2eb0cae18145c546e58dca1b5c91b86d924724ebc5c18b93091a03b4310913e8acb00ac59c82eb15ce03dc3218b27274e06ac18a856506422e0c57986d50db21a6c3838243048a07ec9c28b4a8acb)))) (q (q (ReplayFast.packedGroup 6 0x5ec7ab8227023647d437a8ff7018a104472280610312409a37ac0c509bd1b862bd86110cb1137e7fb84111c8a4402034d1f50282089c31692b925764cec7fb80c50822391403481df220201840be90e8836b04c48ab40bb8176047c04080bb005606d409f817b0482050492980a30a1e44c4040802b02f6460c33b915706a2137a33bc17f209d06d605d81b5023d17468529019030e42c20dac14124a618cc0518327017602040bd81b50ba2195c16187d90f26085c35b465781f6193491193588ba302040bd8241204502ee0a08321036a0bd419c8141010205ec11d8321036a0bd432680bb245e1974104844908b24cec32d92230cae0b7a05dc0bb0c361744040811b15ce2e4c5a5866186220a94122902c8ba3050419081b505ea0ce40a0808102f608ec0da82f5064219342e8869d0cba4aec10784592676196c14c92230caf13942fc886501a517463168140836b06d408f80958ba2025499881408ba305ec04045cd8bfa09522bfc24509130c4481641b5810205ec0da4443891202b496a42bb826231aa0dfc0f715cd059698881ca828300ac0b281411b32327415d8c35037e385c171830b05524eec19941bf823a06fa15dc117037f2e7c0a0c02b02822ebc08e80ba828305940a08331061a0b8c3418c9905520ccc39792030dea19da0a0c1bf057605048a482ff16ba11d408b844317f91596989847505fe195a21fc79d1bf50c4e189905a828304740a042b381521eea0a0c1bf0aca050417883f702360ce4182831d056505060df81410ac90ace0408b2716960acc5734141844e0bc408d857f010219142e68b7902822c9c5c58ae717264e6c21f840108d60c5c20b80f7091a4f5c36c86dd088e061c3db83970ba110fe5bc8b27274e10fc9cd45cd96f22c9c57393a708020c5c9f84561862e400a15dc2bb1c250d763b29196857704745cd41bf80560d74198914b06ba0b8c186833102ca1a0c8a48c9919e604c415483330e621bdc387856116864c4c300854904d20aec0df43bb89b24ca432c435d86ba0eec08e9149022e2ff418084750887497418c93d11bf50eee1ae811d1c250d7605d8b9b0cf60594221866116ba2c4417a8081005604c41748b4b048a0a941ae92ad08e2196c30082690e1a480c08d93b715cd0d76152824505ea0d7417481310b9a072c99486f90e2209a430083bb2141198633080808887110c5cd86e116ba2c4408d86fa8b9b0bd432f8659013e136485185cd137f104403046fb85ea21944308ae70df64ab4897905902da0a7237dc31924d11b865cd867b01020594330c1b51c29159604081650369110e0158b3902ca2e6c33d823b01022e74906811f07ee110c1528b4a88870bd419c80810056110c32f932922ae04c45884443a716027c22143f785ea1daa13fc2f5067105960bd816483cb0c2c9dc416587ee020401581e51b32273c4e58165054637648a38b4326261844305827f0ad6131478d933484ff0c0473e93130a923a4c4e589cf066233dc13f8d59047a159494490591cba021c4df427f99ee39f498985491686184474989cb139e0584191913f0b0a397429f81b9010e088c0528117186a0c2c370416587ee07940158d9905c6272c4e7808123e22d0c98986010c22182c13f86fb1ab219842b584c50a660594944845f1bb2411c09781a08cc30c049898b430056366417189cb139e198430586110c96396494490588df70c0473e93130a9211d4749802b1b320b8c198856506661cc437b86fb23ea3974082807d137f045c95b8c348df74c4c2a4830108ea33dc92e931a84ff00ac6cc82e304fe198622f83330e5e480c08b86fa84ff00ac13f822519ee4c4c2a48d9905c6272c4e789bf056e198489f875f1cba1bfc78b49bf805609fc6cc82e306661cc43ac8661844a33dc73e93130a92272c4e78e73227e39742358fa484ff4c4c1808475066219820f2c3f7005607944df808103ca0fdc3418dd500563654171830d06661cbc901811704fd07960f283f7010247c434189c29b670b8c1728cb493872d0c3058611064603e4325830124464c4c4e1913f1b66482472cc32302c24a240d292d725fe086a6d9ce59064605841128cf30b0a021c29f81b90446029408b8c311c521b6436293cf01ad1bd608b8db283cb0fdc01586f503ca26fe34189be83cb02041fb8683061a00ac0f28d949aab34241518d18937f46646ca46f587ee0cc404091f10dce2d0c305861126260cc488e86831aaa1bd42b5928925811bd64df93130a920c04186928919e6416472c808726a61bd49019003022e30c20f2c11705c6355461881e506651b9e989830108ea198611e865783c604121fbc66107ee47140408539128e252c961822d0cae4fcc9b646579c2e36ac32b858d022e454c37346578a724b0c11685e9005635ac70a90251b56045c5fe8549005635ac1758dfb27321b543e8865708da380a961ce171a564b0c695802b1ad636ac1228e170626191470a82eb2672045c5fe80f7091a02a480186d50db24b9434d9239199e06a47c89326a67300ac6b58e1505d634ac6d58245062619141198ccf0356045c5fe80f725c117ee28a85faa5870c0498991290aea37c466781ab25854cd60b4829ca38b19848e2932b8a724d7a8e2c3f71c2e020469585651c16121408b8bfd0152400c36c87072472471498593279be2) (ReplayFast.packedGroup 6 0x3e40a0864d203a06cc16f80bb095611d40849312817706cc03482fd007a1edc0fa80bb03a212b4344921f03cd05660fa87b7017a05ac0c9813f00d2021417e80f9028205642b280bb8f6e07d437180bb03a21a245fe915301da43320c9c141257218b435f81f50f6e00f405e864d00d203e404282fd2446064c0d980ff05be094412981990382034c00f80111296247c1548f88833306cc79083b90c7d064e0fa80c5033105ae7098c311b2a39bc17182a90616037e7f48fcc817b021401e87b703ea01a40a08c9918d62ecc62982e3061602f463082a30666147c39740bd98d6232432680f905fa488c05e939d0d121b6464d9239262647d4951869d0b1a3fca05ecc6b1192193491181b305be1a2495c825319361b84069408580d2021418081cf007a1edc0b580bd0f6e04fc01e824103ea037c0e886890aaa35ac8d581312652455a05ec14100d207d401e87b70482073c042830102d60b0c31692b9042a0a6405e87c1042505ae6358689193503fe0b5829c810b05040fa803d0f6e09040e98207027e0824326806901f2488c0e780850b5616b407f8215017a084c0c98b430c7e07444b691ae81ff1edc0fa80690282193430d866901fe074405d86e30d122ff42bf8d6a810b193491791ad0c3618ac31385bf0b8602148ff91ab2352137496b4209840e04fc80e420798d62ecc6298c4318c2322c8bc82a303c24e620e9c1cf007a1edc0fa8069028218b495d820703ea1edc01e8241028218b410a80bd257208240e98212817b454c05e92cd036b0aa40da421589b20d4431f4213807a1edc1208666841300f43db824103ea03147fb8666840f31ac5d98c8b061649749e841cf807a1edc0fa8e13193230c46ca8cf306160aa4429872f24062daa0acc64d018a056410391fb254a48ba0e0c4dd09ca18fa07fc0f901fd064e8fd82150f6103fe23a9142817b03fc5ef408b86e200b404540b584260a4a04ac0eb0e1a1312040c4c50022053201ec1f500d2050401e808103820cac29b809502722d0c308860b017a48bc2d585ad01a602d400f80110042252c48f8f8901820a8c10b892e817b01a404a8639168502560e081410656025491785ad00d200f40408209042e07d405e841303260d8c8bd9153234e0a8c0e7421782c2446c1af4209828207041958095245e01a401e8081042e082420981932386469c8c382830dc50826195922f03a7085c14e409580560504316861b03820cac0f88069007a02040bd81f501f2193437180bb012a074417e81b304420b7c5fe91530b9a03b400d8015248d07060fa80c5007a06667fb80bc82131a4c08240df999e1a2467a40bd8826064c87b408185e638ca01ec141007a0cac35f8069005602f4917820901020cac07c864d06022d0c308860b24460b7c90780d2810300f40a0832b017a48bc108820f0d7e1edc0fa86e303a2171c2098193010102f60158141007a0cac11281f10d7e1edc0bd81f500d2193430d86270c56021404a80f9060211d45a18611244641648ef85cd003600341db4085913623ac4a5892f1366247c18580ed05d2021204ac02b0dc6074408480bb017a25144a48e13199e2ff48a98d6b1bf601fc0418311090e03b4132824503821b6436b8489000648e438b923705224ea43d986990a0a106421a4081a22a15ec880403d83ea3fdc3db803d0dce01a201ec52b007a1edc35f81f50dc602ec0e98198807b07d47fb814100d203e40fa86bf0f6e08f417e802b010219343158669018a19ac01e92f50a8a150c9b980950b9a037c0f69369032a066c7a8913309be391431c90c521a243a48898625222114ae0fa80c481031edc11e806902820204917852b0aca07d47fb87b70d7e1b8c05d81d1033203b45fe84cf8d1230c20ccc17b219a435c14190c9033206548ae90d32036431c26790ce8af70a0c87440818f6e08f403485650d7e1edc0fa86e3017602040e9c0ed0fb22ff2040c0690f6e08f417e8f510c3600ac35f81f50dc615ec04080bb03a61a245fe8d6b1be23e54175855308de1b543e8904c8fb330c43448c328d7f050467480690f6e08f417e81f502823fdc95c81590c5a4aec01581051ea201f40f181dd09be3914208931301ae0184862857b0d7e097c90193a517bd1ede08e80688cef04fc6308c53054631aa2bdcf671aad118619680f90c9a0c049c341f5822e01a20e9cd971aae385418482e3010902067098e9105ce0202081d2a10b9902ee7428e0b0d123a1a04ac0f90206074c23080df0b9902067098d95060e0212034c57b023e050405192530a1e0cb407d808102f615ec034802b01761934998813f2262025432982ff0dc24a6c0fa85f9a30619dc8ab400b80163ee22bdc069017648fc0a044ab8a6e06cc329864d03d2079c2a4857b0ad602e400285ad05be487426285fd0bf21974224865a83eb12ac0fa8294895b12b491084e90296002c00480c0895b00ec94f814b002a12b412a44ab89564dcc875814a8e6746540bf90648e1b02d400f80be8deb3a840c787328d9b4374881818d1d41171e8a98689186202ac73741f58022052a034c141010205ec034823f0b8e047a0e8c02b1b2e1b3470a41098dc604240fa80bd0d9901a608d80bb05e20504190808102f600ac3268f5700d21b8437a81df03a2052c99d8659001a114430586fb84aa0b7a37ac0bb0102)) (q (ReplayFast.packedGroup 6 0x17742eb8f711ef20dfc26485270f4e0a7c092408186d213d402480710f7216dc1be83770f421494263808106af095c39140818ca2193c093835714de02042888fd0804b0da4037849d099200947bc449d89ea14943d085b7093201c424e8f7a89331264281c0490d65126679c82851b6d0da627a85bb00de12647bc8f391ef6132424e85290f4249fc3c48368893b0ddc1b4c3691edd12662dd802480df19443258498804b012403785b70f421bb414f84f50e46095c24e86b300da000496c84c7004a05340ef81dd1de11276024806f0dda0a7c156837706ae0da48058fd086d31944326836886af402c7e242cf83363b0c7568ea709f20b3c281849d1d96144475d842b06ad140e0bd92d30b6e1e8427c8525099a12868058eb8893b194432585bb0b7a3b1c24cc1df27dd0b3e0bd92d30b6e1e8427c86510c9e19340938e591d7213343de85251d7616ec1a284c509d23b1c2de85af1d9501de1b3819b05ae0b4414b817b0c9e193403b82cf07623b3a167c64f0c9a0b3c7bf83b18a2a18d2167c04902ba14547fe8f4f093a1bb414f82ad20163f52156c37d25b9057602483450ca2193c32681271cb21314263815d055a18d41678f4e855b193c32682ac82bb193c326815d055b18d47fe415d8c9e19341be82ac80ef0d9c0cd82d705a20a5c0bd864f0c9a01dc72c815d0c6a3a120fbc37706fa3f120aec053093207dc7618ead1d720a04266815c83ef12641d881f68933193c32686351e9d0ec61d88787093a3f621d8c64f0c9a1bb414f806d005a0ab631a8fd483ef3dd47b78f6d099a00b43cf407780a60d9c0cd817b09e201dc7ba8ead1ede3dfc1bb81f7053e1e9c94c86391ef907de1bb812580da00a4791407780a60d9c0cd817b00ee143c7fe8ecf1e9e3f8c1bb849d0dda0a7c03680291e6d01de029836703360b5c168829702f6146c0fb82811d4e3d1c7a18f4d06ee049477a82ad0f421e9c2db927f053e03c43ed83cd0b263d1424c8f41007e000476b807703ba0ec404e449986ee12821abc17b1d4e140c75241f782f613c43d485b70f421bac0bc86e90f5612a40cd86510c960d5c0fb81f1044a08b42c1849912563b0c7658ec70a671324936449989e205ec24c8ec325b23b1a24cc4a909e21ecc29982aa86af12a40bd8fd91fbe0aac12b87bf1d764a141be8fd71f8a00fc53786a306ae18e40de8fdd07263f842de8655093107de0bd84f10f5216dc3d086ed053e1bac0bc84a9033607dc2dd8233125224ac76187bd06e6149475c8ebf099200fc3518ec6925705ec1bb82ab1c9e095c537492982f6125c76182ab00da14ce12b802502990ab67538f471e9a0ddc3df41f78c9a192c29981f71d963fe41bb82ad1b7219fc6dd41f78c9a192c0fc81f303ee24a46ef8ddd0d120ab2494c591240e371a299c64d0c96346c68e867b1a3d0d9e0d28533024e0b5c1688297034a138c31d86510c9e396426283450c7a24a47378e851f1e24ac1b88f411f523f4c215836692573ad47538283085624aa742cecf1fc60dc47ea4e6f9d5a3dbc1b88f6c92530b5c16882970c9a24a44b1896b0c423efc7bf82811e9d3966328864f024e0d0c27784c49c9f3f647e583711d85391626684cb1fa51ef6266836f25691c7e27c8528828f138c0cd81df028d056e27c815a8e3b02cc94644a1805a063c27b92cb0fa5127e14082ab0e3a12842db849e89431c7c38e87bd0b6e1282459c8c71d6e251a458c8b3116e0a8c4584e3b83ba45ca304c5052529128630484a1260d389601e8ac69b3b1a146ce4deda4a20a5a69bd04b02fa418a0a0c141159117d617885f499e70d6c8034ce985ea196264cc68513fd322e17a912898a711944fa4c45865648ba37ac56907191b3637a86cc8f631ec41be8377236530c60a28147001212a42cf46c386021b0a197c235065d1b8617f86e0975f0c447ff4b9b83723e32350c7090d411c961878724884f0c6421340f380ae03ca5c7c2c105351a56094869496d741540bf9186953f11fc240847b185d273e8da905506e246e24e5c47f090228721afc35f1409270e0549396928b004c00480988fb3146426247b7a0be0dbc83047b1a36e0dc48dd4733a39a0dc48e7470da0ae41441b790528037006c006809c8d7f049c35f46e787fe10145b246e387f2201a35fc12b03d11a4e23384651bd919ae23384651a6d199e23484651355195e27485888b8f2a9c1fc8a9a8af7119c2328a9e8a87103c1a984eb04e914de23484651c0d14ae233846516e9147e17b8e3a89bf11cc1de44ad824e04a40d1419d824e0672255c315188910d625884bf0b110d7e5238265149d0a4e234846716f909462348465171d08866d782651c1d0676094819c842f139c1a942158da60432109c08715bd08261048215042606040c69036842b08240c78185206d084e81d818722a10826104873302fa062481b4209a2da45540c19040840f13cc29341f5a31207d482b8185209d07d60c38183235104263bb810883a711a42338c1483a311a42338df4839f1014712419980ca03620c9c30f230105ae234846708ca393a0acc777085904fe17282e71485042623d842c817b0cb432b40bb861a0c2c61a406988a243bc002403d805600f43db81f5028201a4193832b047e19dc80e40858b2643ea034c15903ea1edc05e816b032604fc034808505fa) (q (ReplayFast.packedGroup 6 0x1944325803509d216047768393006605dc036834e82ef013c7d981771e8d01b6027873d24fe01b213cc27907ae3f4424e900100ce3e7a24ec4cd0a02013c2e485230f4249fc3c48f4c89371944326820f0acd0f5e280804f0ca2193406385af03e2144c1eb87a109363db426685230b923de40338f648937140402782a10a464ad42e4840f830e03ce0798ec68543133426482a087af013c93f878907ae13347a043d7809e49fc3c485b71e72015c35984ff1d6909e613c85c3009e19343328e3e86b33edc0c78ec684f3051c332804f0c9a3e5c0338ff50b7e38fa038c18300e1051e1ac8147004a138c1d8804f05b60b4432682790cea086c8148c7f18f616446234279804a138c02786510c9e049c13c83d70a1a40a21ebc4e3009e194432782c905a2192c3268127098a25a44b583390cfe24da1acc02509c60ec40a38f9e84f322f40afc52f0989051e2f28147082903ce0338eb0809f00940af835909c603cc207863b1d0a09e41eb83b1009e127476584a11d8e126c31e8ecc8943194432585df0b01126e332849a893b03cc207827906b2057c1eb804f004a138c1d8863b1d0a194432583711fa2199424e8fd3094216047e7849b8b7e126a250c5bb0bbe126c7e7449d8c7a0d6224dc64b0c9a19542978e9687af0f5c1ba83711f910f5e75f836d1d71013e079840f04f20d6402783d71d6109e6079840f02be0d6401284e30c763a14328864f0c9619340938ebb1f8a0dec7eb83b11fbe199424d850d098a18f413c89df1fc219547ee449b81e6103c0af8359004a138c31d8e851d763f141bd8fd707623f7c332864d1cde3e3c03385e51fba3eac2df8183193d0ec628391f6828f1264012845d089e019c71d83c481e70d640af900b004a138c31d863d1d0a194422e864f0592113c16b812704e6080c2f7801107620f142628675028e13c47378f8f07ae3a947538ecd01ba03ca24cc02508ba113c1df803507790f5e1b88f8a8763009422e844f07622ec41df85df07890ec616d845d0592113c2bb83c30bca07aa1acc35902be402c727435982be402c0fbc1f71d760dbc75c42798bbe14ea0afc27902be04941a280250ca2117416e8457089e049c1d88fcb09de0d6416a85fb1eea3ff412b87231f650ec60af837f06ce063c0c383b1024e13bc16a8f6a86cf402c7e48367076349447b64367829e13e4024813d1fa20d9c3d085b70f5209ec0148f4105123f521b3c53305433f3c0338f8a84f312840afc36706fa049c0af82d51d5a193c3288345098a14447658457089e117416e85fb1d9e009416882d71d4e0a84144827906d3061475a42798c9a1994632415f86ce0de41be8ebf008713b427484a9099a0cec16882d704f24be4021805d1d4e3ab47638ecd1d4613e409e8ecb0a7a07e40af8ecf052e00a20afc1230be60a2425386ef02bd0d9e09280811d85049609384e3024904f6328864d0a2204f42ee85ae81033ecc16882d71e8e49447ba8297050200a47fe80810306192c0128c630e46095c62f93050c0a3fea014c64f0c9a0ec2012c02524a200a20cac047055900a60148025032a3e3a1b2c02d257d0d5e2748f9a85ab194432783450fb10b3e4af84c48053009401481951d610b1e3d1873f09ae3a920cbc7a124fe1e2475340cb9ffa01b63c48f46805300940ca81971f2e00940ca817b0ca2193c27b837700520d0c277929100da4b6424b85bb019619443258f9b058e3e4a065c5c51f3d01b601280291cb2145c1bb81950f4249fc7d387891e7900a601484cd005a05ec3cf402986ee012c0bd80cb0e9e1ad403680291e55032e0658fd306ee3d043c486391fa9032e01281951f1605ec1bb804b01963d6a155c36f09ad066e916871e827b194416d82d10c9a144480482190b7101be2eb806e824b194432783450a1501de01d81dd254d019e2f1806e807f4b44038402582f60d9c0cd80251d6a3dac7d9804909f2019c7df8077007e3ea486080cb8f4e0a7c156403f9d6a066c7d98077009205ec328845d05ba115c2278127068613bc72c85fb0a1e3eac7dd803f0f421e9c93f829f0fb60f340008faf0eaa3b8a01fce590a1e3eec22b81270686113c328845d05ba13bc2fd8fab007e3ad40cd8fb300ee05ec06586391f79032e27c84cb05aa149c7d785bd0d463eda03bc37d06ee3ea47d585151cb1019e0128eb51ed6012479f836703363ecc0bd92d30dda0a7c03b837d00cd01de8ba8f2880cf402c7d4405f873e0d3a012c367033605ec328864f024e01dc30d82cf004a3dd402480710dda0a7c0338fcb005a01b472783450e46095c04080cb027a017c26240cb829a12a41b1408180120d92033c17b03363dd403886ed053e186c72c805f06ae29ba02fc19b1eea01240bd864d046607741128eed004e019c0658f1907ae168a012c36700ee0b3c16b82d1052e009402f806f01023de426485bd09320df48058f6c8103017c03784f5059e05ec02480710dda16dc14f87a10a661c8c12b8081055a3f3a040c06f02f629bc0ee8ef100020dfc2098fea80bf13d4167817b0b7608cc04084970a4a0dfc1be849b0992017c14180710dd61e14332862280bf3dc47b6805f1ef102063d087a50f4e16dc0bc829f00e23ce4023828505560ab412b8a6f1ed9009603b84f506ce0b3c16b82d1052e05ec1b480250466020479c8f7b008e) (ReplayFast.packedGroup 6 0x144c10c40cb80de017c0258499009e00942dd80cb019a00d40a38eed01e63b4c07ac0250f823d9401b81871d61033606585bb00de017c01b804b0932013c328864d0be2077c06680f301ea01dc76e81871d3d03d677f81871d4503ce26684f7093a03c2066c0250c963fd4776803b03ba3d7c95384ed1e323fec1e786551c91032e2dd806f00be012c02786510c9a033407a85f101e63fd478c84d30066084439e927f0b72143c06540f380be013c07941df841e144c2dc40f580be16ec0258499009e051c7cb80f389ee133478940cd80a20f3c066876880df012c24c806f01e640040a38f9e81e701bc025805f006e126402783991d9603cc70f83cf1e3e3e7c8b58f7b03063eea079cecb1ff2063c7dd406f8096126402f80f3079a077c027806f04f203d47fa42798ca2192c1aa41df83be017c0128035009612640a3827905570e6c7704279879a012c24c804f1c3d077e025849900be03cc2f34143873625c2079c3cd009e1944327812709c603cc4b084c481e7138c1e6804f004a1944325852f0b0201bc7cd8f5f1de20e6c70f406f87321704723405f8096126402786510c9e192c32681271f92050c7e584e300be3f3c2c085d31fa20f344b084c50a1203cc7ea405f82863f2c0258fc90ca2193402f85bb0b821d1c7e8405f80963f2402f8fd1079a01ba02fc54902863f2c271804b1f921264012865105b6193c16481270a0e1314008814900be3b940f5839d0bb625f202fc02502863f2c271805e80df050c7e584e300963f2424c804f004a01bc70f4197933619f44ce4177873a033420541478ca2192c27481df0b11050e01b82791f5103ce3328e2e81e301441e787da806f012c01b84990ca2192c0788fcf09d216240ef8f8a81e3012c01b8fc90932013c01286510c9e192c32681270a9203cc7e584f70992172c29387a1117a31f46398c7b0ab60e7461e8ee503ba17ac0a180f125223f540a38f6c8287013c012864b09da050c0cb8fd2828f49fc2db833d024645f4304861f0c421e64650854d191103ce01b804b009e009409384e31f92194432788bd098a141c7e883cd18e901be1ce8ee500bf3d7c7c5403780961264027802500de05dc01b806f0096013c012863d00be3fba01bc06f01e600dc0258499009e0094325814709da0ab427b82ab1fde10746488c810aa644aa155d2bf245a0aaa156cfe71ff60e6420e8c80828f01bc26980f3006e012c24c833d009e0094328864f0c9619340938147055a3f9c1cc8c87118222fc644834f190a152c262873d0b8213c42db8ff90f324a442878f751ffa18748be42ad828e01bc0258499004a0ab41cc85cb19090ab603784d30096013c01282a11ebe3bac019873f0f461ef2150c04b1f25051e2dd806f0a9203cc01b804b0932013c01285f11ebe051c7f38177873231ca0a3c4d309ee149c3d1873f257e00cc775406f80961264328864b00de3fac274858903be3e4a037c0f300961264027802502ee01bc0a382a1083a31da0a3c0250736320420e81471ff501be025849902ee03cc01284f7055a0e6c7558c810b8a10747d1900f00de4012156c0f3009612640bb84f7009e0094150841d190244ac2008a2a82ef0094276863d055a35dc1b081771de10d8601286510c9600d42c481df1dc10ab6328864b1fea16240ef8f96855713dc2e587d28543009480280351de505de7af8f9a80bf192c32a8c7c806700cc02f41479f7a009446086510c9e0b4416b812709c61314286850905323df4809828318b903ce02584991e5a03cc01281470c7a3cbc6bb8ed51ebe3c9a0a3c04f004a0b2432582d71e6a09cc0cb40f3804a0b2432582d709d213b49798f331e6a0e646408c870c0a3142036d2bd02ed012e02780250c9619340258c7d094231fa025c2a1009601b40a380f31f52132c27b804f262e019c7db85c90a461e8c39f82ab1e5103ce26584f7009e0094325864d031e061498b8ead01e63b3c32a85c91c8238f471c85230bba1a143d08ecb1bce49fc908822f22123a8a150c04b028e3f2c0278fb30c020b2416b82731aea3cba025c04b028e3fec03686391ff902be0338f9680970a84036804f0c8213bc3d187a10f4e1cfc93f829f00963ef474d8fd3098e3b3427b802d25ee06541b080af069e105c241838508d61dea025c06d009e13d41568f2b1d72012c8ba40f1a4fe16dc328864f0c9a22f463f84c50a2e143c7b68fd122e2166c07842ad8c720ab476744ef89ee013c27784f50a510ab602582ac89eb01b427a86391f7d13d60c786391d9d13be0278fbd0a52131e0c78ecc894f391427b849d8e9a1e9c291419798fa31dc3028c4e82ef1274638406d828e05dc03681971f2e013c012864d0bba018c7fc4197828e4c5c2ee8ff9028e19947d9861b05a2193416b8f47053610ac1428dd282ef05dc03685bb0a02013c26684a7032e148c3d0927f0f123cfa0cbc5bb0a02013c0c781970a45129e02780250c9a31fc02780250c9631f4250c67d18f11276635867d18dd05de036814702ee19947e885dd1f1505de7e58fa904f2013c012817684f3063c75c41778c9a31fa036c14704f23f2c03681771f2d0f5e0c18fb282ef3fd4027864b0c9a05dc1eb8e410d0238e21ebc04f08ba113c326867b0aaa154c66d8e2703ba0f120bbc04f0c96193471f8e3d0cfa38da036c04f004a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16dc021839d1dca3d7c03b84a91e1a191c2dc8fd0808700a41f28499009e0094639403f805200d42e58033009e0d9439f87a30d9600fc0c78f6a807f013c01980350052172c1b2873f0f46125a01ac037024a0d14019802907ca126402786510c9e049c01f80351f9e3fd4016839b1de2010c8008511098a13b4802805d1ef2061c0248f9b00ee3c74067804a80bb00d401b80432002009402e87c31f35012e03586af0e7e135c7994043806a00dc02192511ef1010e01a8029007e3f3c1cd8ef1006e04947fa8033005a0f9424c804f030e1af478e80771f3500d601f802907ca12640128035028e0aac01483e50932010a01fc02907ca126401f8fcf0087051c7c5403f806e049401483e50932010c019802d006e00a41f28499009e133493c87450e7e1ad43d1803f00be09e402585bb040d017e01f805f006500fe019802907ca126401f818f028e3eda01fc037024a00cc0938f971f36061c27482d51ec900de01483e5093200dc01f8fdd028e3e3a01fc0371f8a00fc7ec802907ca00cc24c804f004a0e64639818f1f5500fe01980371f8a00b401483e50932013c09384e300de3f742698399069e1d043d6803f037a01c403a8fde80e3170497e403f806e3f14014806f1fba0e64019802d009e134c1a7873d0b6e138c01286510c9e049c9788011098a14242868fe31ede01c47d54033806e00fc01940758ca2193c28382ce80df00dc0928fc509c600a41f28499009e0094328864f0c9a049c01a80cb1dce3f7c1cd895f098a142422d8fe2806700dc0198eba80cf0f44788403380520f9424c80331d8e051c758404b868a00a41f284990ca2193c09384e9028e13142888f9e80873fd40a38f96806700cc2a4834500520f9424c804f004a194432781271d863b2c75c85cb0a220e6426284ed1d9a010c16392b080873b0c27c8ead00ba1f0c98b85f1190900ce014804f004a17047618eb909e63ac40218e9f1d561f2c3a0876d00663a8c1b48ead041a3b42019c5c10065010e0148eb907320f9424c804f00ee3a8c1e88e1e80670f440bb4029806e00cc0148ec3007f049475d4029806600fc01b80431fb2138c0148037009e009409386510c9e193431d83b11fc63f7c33285bf12d6057c71f4043806604940404033806600fc02180371d76012c7654043806600fc0218067006e3eac0c78fdf00de17747c7406f809e009463d40678b9200a2031c1870092056a021c033007e00a4264804b0a3a013c01282d105ae3eec0c7804324a20a5c7a68f7b18b60a140ae40438a3214547bd8503202100ce01f80290992147402785bd09e600cc7c58eb1262e149c3d3829f032a3cf2019c03f00ce13cc01485bd009e0094325864d008601bc39f8033031e31f463f8c7b06ce00b403a855b187a08d433f8c66806700a4264804f004a0b2416b8fa90066018c771406f89e616f4264804f0f46149c365818f24a23daa021c0290992013c02187a30a45010e75c80290992013c012873f00663a7c0218f5e80cf00a401b8fc51f1e3aec27985bd0992013c01282c905ae3eac0c787d30f461cfc0198ee700c707740ab8ba8805300dc0148fdd00ce3e3a014c125005202bc7fa40298052012e928813c8053013c01282d105ae012c033900100de018c0398ded0051018e326806280df019c1ac404b824e012c037835705a901be2078f6480bf06547a5404b868a013c012865108ba0b7422b844f0c9a049c7cf8f9b09d217ec0318fa6807f126401f80c71fd500fe0258fc9006e3f5c0928fe7099a013c01f8fed09c21e8c39f803301e63baa01fcfaf006e3f5c0928fe700963f24266804f0ca2193428880cd007e16ec2d88f9303ba083c7758f71033600ca01fc0371fae04947f38faf019a00fc7f78fc9009e125c3d1873f09ae3cb201fc0371fae04947f383451f92194422e864f05ba115c227812709da0b542fd84c509e214447f685bd1fe23dc42668faf030a00fc75f404b9f9200dc7eb81251fce133424c804f004a192c093804b1dd6017c7f5839f00661cfc3d1806f1fde13b407882d5190e30fc7b885550d963afa037cfc9073e3ebc32a864b019a321a02fc6510c96195a025c025007605245d482c905ae4bca01bc04b006e01bc02f8fe701e33ebc066c18f1d7d017e037804b0932017c063c1471f25017e271806f00be012c02780250ca2193c0938feb018e3fb427e853d019a1314284850d1fe23dc40788eeb22e603ce0ee8f9281e3048c269833d00661cf43cc85f30c7a3fba066c06f00963fac0638fed0a7a017c26984e30932013c012864d00224bc40de80cd1ebe3bac1cf8033130e25c43a0858f0ab9033603782a0818f01bc02580c70bb63e4a063c6510a0e19342d7406f80be012c24c804f0ca2193c326812700de031c2718507098a032c2d780cd0732257a066c5db1f35032e328864b0ba61602063c0cb00be031c1cd8025019a00d477040cd8196017c06383991f35032e037805f018e0e641cd80cb0b76012c24c804f004a051c7fa8ef11ebe01dc2768f1d094e03c2065c04b0932009432682791fea3bc406692251ebd031e037805f0096126406580f31f2e09e47fa864d01ea084406340f589363dd4269804f004a193478c922524823d7c3a48eed0e7e00ca079c0cb0096126402785cf1c45033607a865105b60b4432685af018e) (ReplayFast.packedGroup 6 0x265202cc0590d1a208202cc34501560fd4886868d06b6259a02ac68d136d014e02a836706b2014c4c58815112a0fd4055830b021e480c3c6849508ca2682029c0550662047c02981590555014e02a8331023e05640c3815900aa007c00c80c10c9a12dc257834509820d0c1f7835b00be0b5407980592572065435d922f24ae0b2c1608053018e18f430c8257267e05ec16c83550ce605748e74355868a0d0c8ce904906fa467a16cc3450686477483d837d23dd031e00c84b724ae0cc42578345002218fc1398539029608e48d2918522b6031c8de4195896e12bc00c80110c7618e433682d924ae167c1168195034e0b4c162898285b30d141a182d923b644848a0919d239218948eb42d9868a0b648f69123239e45148cf9075083a098c0c1849e85b30d141a1815d06fa40cc81790490c4a41e2135c3450686475402791e680b3193416a8159096e00642d4805924ae19a4135405f868a0d0c20691d50d16017a135c5a901f2015432684bd095e130400f82d501e619bc0dd82d90c7e186417c826b05bd0b661a383430bb2174c26f426b8c7e09ac0d182090d16233a02cc4af0042006400884c1003e0c9c316829d220e0a6c34a82c30a7218fc02c861885af0d141a18385069a3f0c39542ab8d1625a213cc495043b1d6c3c841878d16266a092c35b07b5048e1958194811703ec155407185ba2bca02ac2d706aa01c41b3821d024a0d6400f8019018212dc257801100aa08d4117814902ea022c08e8836811708bc04580ab030e1eec18a8122830f061c87485e50411061e0bf818700c21794871408b920602a418a87bb00ca258202ac01f0032030413c805512062314054808b1c65015600c801f018202ac02a4279864206541628e32811712dc00c8175095e004417881490945015625780111c660bc40a48345068643cc87a90db21e2430c865902121120154045421d86ce0d6400f8019018201c41aa82d70c9a12dc2578011127e22e444480ab04f223f419585a906ca087c10e82d925d642221b2c8b9095e00441148149126e019481385e50d9909e605583150f76019449b407186aa0b5c00c801f00e208dc1168233127e030c47e88db04f21adc4444279815a11f41a3834315e6076c36c893b0d8a035c426807d08e609e2038c35505ae006400f8071127e11f41b3888901820d94901878d092a11a42338955109a0a8449d43678032007c247832d0f8e43f21b2caf3273223f449385a926ad0d86885902706e244321acc47d090222421abc0ad232d0d56401811d0fd10d3e17a8e3285bb1b4c24a40718a7201c40d342d785ae20441f7880685af0fd4202896085ab03e42399214859f24fc1fa880285670acc4b882c787ea202a159c3ff0dc50ab618a82b2855719347da42a18ae64c4a14fc2ff0aea196214bc2ff2249056e1848332827b47d474c40cf88e2033a021c043027a21940acc30100b34c4c8948575060211d4008801f076d010e0ac84af098227240ad894b00b2232402182570552269430c8605223d016602c804283bf0574399906480b304f402c82330a720d141a1803312c903ce1a383430aee03ca02cc8eb03be095c0ad894b139204f425784c1045a206c485830910ca01644299405054624bc29c862d242d01660d589c902b6252c173813d068e0d0c39887350dee1b147ce897908e6016403e8279878a178c1df405983560d1c1a180590a920ef41f280d7015a2642112c73110a508360d58207816649d20efc257002212bc0a69301027907762a483c4833715d499d41958b52087a0bbd3c50079057e180810482bb1edc1bb837d2391056640d815b129612bc00c8011003e010c015815d10ca23ac0a68117113603dc185815904be0aa412d82a3119224bc4d9815f121602fc7ca80a90daa3be4972415f82c24fa49a5415982b6252c40d804310ca045c44d830b05c605620aec0431036056c4a5896510ca045c985889b12f20c2c4d989a5090e0d3420b846b02ba0aa413182a31192107c497876f2406043c7ca80a512160894882415d92ca206c4bc83fb068a0d0c82f91c923960ddc3998065082a14e4464415b823a21920acc3330e5e480c7e6899082af092c18d8296828f209c1fa899a827b00f440d4125823a20ca091c11d108103d641083f5132903ce2398097078903c619393ec819f0d1c1a1934e818f05f406340cd870a0fb421340cb819625f42ad88ee8197154c2aa88e0818f0a0c45a40af8cfa255203bc1c500ed02060ac878c80ef0e7c470406380c6254434289d880c71a3403140758c6e48ba038c4af002249c471982ef029901be25e84b7095e130403592c128022722035c06b0d0219f44e9406b93b21a1c4ef40638d02256a02fc9ab069a260202ec2370671013e1be90e480970bbc3074049815638a2021c81b0056247a01fc03f12e20ff44ca403f87d20fcc4be40378fda0fd44484035895212cc2c240338f621c32016c3cf079a3c7a014cc8d07ea28ba012d00b006e49440128f8b005200d40278033006e04940128f970b960d9439f87a30d963d92012c035006e04940198029009e00947e58f75005a134c1cc8049069e1d1435a803f07ae01aa01fc037024a00cc01483e50932033c0688f1900ee3bb2012c035006600a41f28499009e0094328864d0b96132401f8f6d030e1b2c03187a103e2)) (q (ReplayFast.packedGroup 6 0x449e940d38022034a0a5c011259d052600891de8287004496b413d80221ae2090c0110f3503d60088294819f004413b40cb8022161a064c0112555031e008826c815f004479d40a180223c6a037c0110da101ae008936c80cf00449b14063802215ba029c01126c1011600884c4804700440114043804a010c0338f58808700940c581851ea500e69728730806f192c03482de804304c40e54011808600dc02180210d0a004200fc12109b600e4963401192d6010c4d78465002201144c3801f02ba0fe424a89bd0f1a018c4ce401180860044029401f8042045c021801f0d0a21e2031c417068a0d0c1a6835b1f820b5a010c0110042010c01b805382b2018a022c01100c604f405740218022213200fc0cf014500662a493128023047402180210032322c00f8575019e0cbc08e823505e212bc008855f0a72052c0f740198086014c00f823505e212dc257801900221dac02280c70672495c165814305560b3c0fa84050c7a09cc0a585f50bbe0d72022c01f05e21dac06784b7063a06cc7c191fe805b08dc3b54021804221b200fc11d003e21b4021811d004300dc3408878803f047400f80c90089007e0218037002212bc0358149008a008400c801f00de0284016822f0bca1a5410482aa814301141f2811d0236010c01b806f00d6033c25b80190b3e1ed433380a1092a1e3490182d501e900b6022811d023600b418d876b05860a6c00c8f310082010c01b806f019e124490a8477076618ec2f4406b823a011403582370825028623f847b137901ae03584b700320284190831b24ae032c0a1d19100dd032e0228413019304f420640a184fe010c01b84af00220ce4177814d260201ba03bc0f70c8a0c64970406b863a08ac0678019003e3e0c162811b11a9017e190922e808b01dc022896700861a0401b896a808b011403b8043006e017c238806a80bf011403b805f097a12bc1a38343077a160c17a86ce80bf017c02183ef0806265203bc04506860324008801f01320f0403b804300a6322c05040c980ee010c029804519160d1c1a184df01430284063c361105902860218405068a0d0c02f85e1139d01de0218053008a322c167404580860acc03b8045068a47a41a191e120fe0dc40654045818e12f425785850a72031c25e84af0b0a01142c4811d0022007c05082f5096e00640a4806107ee167c19c8143063e03249868b6b0fe1031e08e80c68197257c46e8011003e027485f880680ef033c2a480770bce017c0c040778a92033c03b85ed0a92032a03bc54900ee032e0c380ca80ef152403b81878c7a33a203bc011095e08dc0a480610032008400f822f0d2a010c0298077032a0b3c0328d36830323744af855712cd050e11780cf097a12bc2f6860f05ea162203bc80b104e156c3fa402d8c961934016814300ee01ba0a1c3430c9619340218345030e0b3a03bc2c905a2179419c406783020634756402d8c96193402180cf068a00b47f68fd700ce3c541ec819680cf01dc1a1844f068e0efc00c801f00cd00b62278343068e01dc1df8019003e050c016806786ca3cc2016c0cf005a019a0a1c64b0c9a065c0214077819e0d143258043097a12bc0088343003e162404e80771fba40047e78feb1de20f340a140778022007c04e80250c960d0c1bf82c700c23f2403b8eea858f0fa4163437f933625c42ad88e486d30dcc1bf906880cf033c1a28fdf00ce3f5a1aecb6b00c1033e067804285b30b2419c41959182233c2ad88ae819f0b6434280cf109a033c0ca805302b3056405740cf85b20d7406783618cfa209a1aec19506b20d82067c11b05b2033c2c6867d08fe26044cd88a7063202ac1ae8fcc85b3065406782d90736175c1b48053130e20b41ff8011003e02bc2ba88f7013a021c857439b832a014c1cd80af262621e21cdc19506d3014c08e887886cf0b3419c4365823203021b0c19500a612f425b85b886b30bd430743558262427a16cc0cf08190aae469867d119d033e0ca8053068a0d0c06785d90baa17741558033059d0aae989813c828f0bc430740cf85b2065402980cf028e0b3c15588cf068a26ec413805f00ca18ec8399081085640d2155c19500a60aac16a42d9832a014c06781470a72017c16742d58cfa21e2167c9690cfa25aa155c19500a6033c08e80ae828f06541f280cf055619f40a342ab832a014c15540af815e277c345895a815f1a1405742ab905a0fd44ce426b88fa1252065c0cb13a623cc2ab898081eb229c07a882683ef120424a41bb8d6e047a0cac58b006e010a0c3c1f71c9d057623f8481115503d64dd8f95122103ce363810e81170bbc19c405583761bea01fc0ed0f8900de0298413006e022c02a811b022e031c01f82cf08e21a2c0a340c7909e017e1a2834304d641f41b7805986ee41aa02ac63b24a500de0298413068a00641a1801f018200dc4db898b102a22544b183f301560d8201bc055003e00640608053082600dc02c893f023a216202cc053068a0164410896701ea02ac1ad910c80b31a1c1f9805300b224dc08e884e80b312dc257834506b6443405580b31006209c02c87f8806f015400f80190182014c20984b7095e0d14444889f0fda00dc448888b06b6443434380ad114e220402cc2f51f0614ec1354055803e0064060805300aa0164346889e80b3014c20980590d1a) (q (ReplayFast.packedGroup 6 0x10020a1c2cd02850eb61418b4c80f30eb403c4025804a3d8224fc0251df512760128eda850f0c3c143449b8e6e1a8224cc30f2719125e15886ac89230c1c82341598646056223bc4dd20190966158825888b7120c9d142db810e4d6a0a1c2db0285115e12985fe881f06cc7c843eb88d2119464843e1861612aa10dc2ff04350f46095812d0c9a0c8416f43b18c9615c2182c30b0afa0992144c68d102d086e2ba86be83cf04a4095821a82bf057c05680ab10fd057e48080a9111d0276095812705fe15d40f640858c96021417f809d073a488c6c683e1046201a441a409d813a0cd40f38113823a0ec2080c3f51d79027604e808505fe04ac09382890aea07b4075d3130761027604282ff04da47d407583210656047c989857503de103c080807d013a1a3444e840b1219040604282ff04da03ac190849681d7021417f826d0c960e74911811f00d2495441a409d91f2102c44240858252003c093801d01d601f404c8101013a0e74182811307d6067422b826d02be14841ce832b02522d0c8948637010a07bc06883d088af003c00e80eb01320e74089809d020244a414443eb801e00740758099073a044c04e810107d644a411e43eb801e00740758099073a044c19583eb05130a2401e43eb801e00740758099013a0404894415f918e21ec16488c282270cd402040bf802e007408980be81d703ac0af81ef22520c04430415f88b6115c0af8329073a0fac22b8329073a116c3e3868d10d1057e22d845702be03ac00b801d018611dc89483010d6e0faa23bc4bf097216cc051828888b7057c424815f128e115c075830108c244a4144445782be125a1e8c2890d1a0c9c14141bb8d1a1a044ab415f8c960bd40f38335073a488c034815f045620d20afc0eb03ce322c11d82f508e2196c31e84ac81d7192c25f84b102be06ec17a83d1066a488c228933b0b0a178c11780eb1d5d06ee24b847704da0c041d982fb0922116c22b849901ae02940dd449987fe10144ae449784fe047a23bc11708ee116a144c28912ae1a044a6449188b6057c120823904fe047c3e3847787d6212222dc27f10c1115e42888430d8a1cd441c845b08ae218222dc129025a047c42487930dca211222bc2f507a23e0c417883d03b712040ed439f866a01a4911417f873e245c153891482bf06740af847502fd057e0ce815f02ff0ecc0bf8834886b021c9a941e78256049c17a81e700810f4607d864b07a1109e03e840a881f0ffc204897a88170a5405486c688071c1c0ff421b8656086a200c129025a0c9c14c426d81f609b21f5c68510e90f5e3428828875f11c47c3435d86160c1c441421b8b52086a18fc67d12a50a26346868513a909be345868513b509b6326832d244509ae1fa826a842b1a1c4a640d181a209b410a913484db0a24136918281a346c4136913a8083034402082c1025a049c137431d8cfa241a068c041063e034408e882e81a3010418e831b0642034449088f5126a244c16c819d11a10b66094812702a204c48a740d185b2010418d811d1086211432280f700820c14122835d0daa158406887f286bb010418292e510710b66020831d023a20f2068c24501ee191497286d50ac21f9203ac8d10cfa231a020c2d9025604b402082f507ad01061ae8041033a0bcc094800f024e00741d788ad11e2239c29080990fe605fc32a867d0d0e034420088f511da176403a43af833a0bcc007801d075e0fac04c817e87d704a409381c507d505fe0948127214a40640bf909e875f0bcc41a4041825604b402082de86bb1b7c911835d075d10068b2918d02fe41721d7c2ef075e1fec09381290fe604c41f5d03922ae060c8a743af8fde208c8f28539102e1a1c40e435d8dbe488c25f84b90962005c1f58583086a0d742ef83af06d604a409381a10a4200cc45d435d85e6003c00e80990252049c0ce80d1213e4294854817d106903460ce8129024e20d41ae80d1209e40e40be904487d70bcc094812722c2462c8d5817d033a20d2020c00f002e007407c809900810f86095812d05e20f5e36f82de87a30c7c17a922281cf0bc4007812b024e007411a80e70d7d0f0643788690cf621d2042c94d11f212fc25c8017003a030c2d9893d015a02121dfc0ab27810ef63108488876f005c00e87c701850ece41c808710a10ec6007801d013247d439c41e183c23f321cfc2a50552248a1cec0f90c960c04911439b890212349274391854615fa1bfc56306fe4984224845524760b142a3437f85820b3491d844d0a8d0d96090869c86c30fac8bb434785c60aa4199434586862a5c1f98a928687101420183ef155d087e0438b168433087c0678218865f28441f48a0e85af190c236872885ab36b43458dd485a3120c1f8835b07c10b1e0dc86f485070b1c6ea811d050636b2167cfe915e50b1e6ea811d1b5a01f41638bef061629ec6e382c99f9a0fd49e542c79baa04746d689310d0a1a2c6ee86c31bb50ace31585ad18890aae9ae80d8819b03dc066425d84ba4aa214ac48113850a0e3458ddb04ff0c0423a810484ef105c24a92e9084509ce99181fe84db0a14140918e842b44ec141912c83df00f440b41978cb61124228865d244603d20cac2ff11ae1b8491d856b0089061629f85110089060620b847b085d05762408215092901e62a0807907210046008905882b3) (ReplayFast.packedGroup 6 0xcfc1a0864308d2111c36e811d0d1620044928295032906ee40c89c70456121424389cd03762262115c11d129219fc4e681bb113203dc015891d13460856321833b06820cfc236860502410676150819d16861804150833b068211ec08e822b08ca107c3b8878f042a20044a78409092908565a18601023a0a8411583410676119420f87710f1e1a3440f8215092908ae115894084db045c44c4231867a0cfc35583da84571a3434589a7054226a210dc68b1001085620483f5132507e61fa899883df1a1443b41bb837600f20f3c07d04f20e8a0e7c33d067e0fd405692488377028c2c692530c360d0419e833f0f8e24244c78483085a1df491c83e3015a20620cec03d1031065698188fa82b30d0419e8158830b1914242813d86820cf409e417f8c1601aa096c30b015604b20bec0ad265d057e30d842c82b30324252414b8a92179a09ec0c90ef210ba096c33d067e122c5b3810e82570cf419f83ed07b904a69018fcd1331049e1a0833d01da10bc3bf86dd04c904863b9878082270bec30987e281eb03d405680a9183903d66a180ab17a503ae23e872f0e6e48f43ae926307bd039e55283e9156103960158ac681bf073c72d40d3836608a40358eb307710346187932081930cfc1a08728818f32ac3428ca4818706ac90940c18aea17b2002c005095d02fe0028364815f00140c240a1800a0652008c005002102760028158813300140694097800a052a04ac00502790216002812080eb001407a406f800a0322035c005018d019e00280ae80c700140504053800a01ba022c00500d5010e0028066808300140314025800a014a011c005008900760028022801f0e1422d4005803a00140dd800f000a021440e401d800a0094089801c804b009400240378b360832012c0850ffd003e007800504360104012812d006e2364473868511ea10047ae817f097900de012800f000a086c0208085025a1ffc40b86851052079c2008f5d0fee1ff416c87fa800b00dc007804105e2009435f8549000a0f4408e80e7012900de01b8025024e04a40078520806f003c094863b053a034449189330d1624b2012c00f033a009404287ee804b0f5c466800f00820bc436f83d1098a039c03a401d801e04ac093874b0081005e1718304801f003c0128037025604a42d4832b0446005c00e87c7018100de0078025006e08bc0214025806e07bc04b81ef006e0264012831f10dd02660f78037004a02640f78687001e04a4093894d066e08ac1e880e51195026634581ee80eb2334468867b1195003e03a81ef00ea003c01b8024801f003c03a803703de025e04b868b0429025e4a9868d13a1003e03a800f006e04a4093833704620f440f780e5119a1a1c4654095804a07ba03ac00f046a025c3268075064e0264998811e80eb025c01b809d076e01d4144882280eb02741ae800f046608d403a868b05ce225c45980df131901d60af800f046a047c03a809d06ba130c25884bf0972025401b8233017e04a4487897f114624cc4cb89c507fe054416490e900fa178c07540bf873e233204ec00f046a23e411988b7124605443ff8097097e12e425881290986049c04e82f704da025444280a921b20e74873409d801e08d447c8233116e248c0a887ff012e04a4250809d017e0cb444280a921cd02760078235012e193400b801d01324de408f409981f20bf49114097801e08d401b804280eb025c2bb80ea808709bc8d0400f806e12fc25c84b10252130c26384c9066a0cdc22c800f01f204649118095008608dc260815f1dfe127c0be8f0a808700f4012c02513b61a044e8400f806e116400783c0804b1a1c33e89d4801f132419b83350252049c11b8043013a132411b8043001e007404c8335066e113c01b8459063a131c25f84b90252005c22e80c30b7200942f085e507860ecc76e849d02fa3b8a021c459006e01d44664025808600947ba81f91e31113e227845124450c76487831d12251166264831f107a132419b83d108b249cc26184b1097e12e41368095063e131c0948127099621f40548efd1dee3c240be8835046e16ca265c58d035620bc1038854899308f42648238876f0cb424783b702290c0e08b8302899304a409385390345131e01b8823098e0a243ff44c78fee1fcc0d5803710460cd419b84c710520f4413684590fd649842c682071019131e33e8816898300dc46684c1098b0c7c03a44c1806e0f5e46688b7073f1a2c463439d825206240be901e863f03e417983d0804b00947dd817d1ef50a26345881681d704ac09382fd03d900de01b80eb066a0a2423a8085102e1ffc1608129024e1a3491d881d0bc2068a144c085102e1ffc08f832d07ad06ee042828881d702141ce87e4813b03949114037810a1fbc075809d0c9600dc6c681bb047e0ca4911409d8c960e7a01bc0eb010a1fbc095812d013a0cd401b409d81d6192c6c69223013a06ea075c085066e0bfc18087ff0472090440b811f0f8e0f5a04ec329047202742ba80ea84130ca41d841bb810a1fbc40b8129024e047c0dd93130bc208220ddc39d010a08fc40e832b037509be137831f12ad12f609481270bf112de3428ace895f0bd400844ad8c52094c14d44ab88de0e1422344a784524882251c32305a6094c10c449185c612421bcc30f26c9013e1bc804e894305fc45844018c5a)))) (q (q (ReplayFast.packedGroup 6 0x363c1f18c2901ee19fc0548e89007a09c467681ab050e373c1938459a62a18b423c91c713850a1e0d580a906120a8c14387cc84e30c247338af30db2480c383872f06660a8c1548dcf19264ae429c82330b1a09c21f1c1ef07af045c5c943c38cfe3a221d4c03d03f10d06184834083df1a2c0a34195a66602520a3c19504f20f5c1d48147023a07e41e183ff07ea19f473681ef1c850f0e33e83c303de2e621e1c22f03f2027c22790af173207bc2064147828e0ea21d9c48108b90ea60fc803d023a1a1c5ca433f87520eca19bcb950d022e6218fc47d1bf109e67058469032a07e419b833f17f6120413c85a9063e4ae41fa8da905ba4e620cac3e308b206541e183d6881f091403b43d7823a2e4a1e1c1f9023619f41eb83c3023a2e645728b0f062a02a414a81ab17021b6410687070b1a07ec95c814f081e109e11b919087870bc42bb82351c660ce471a8d53185e0b34202842703d509360b984b509521864126419583f234a470583c317f60a54901878d090211a40ca8df8893b1c2424cc75d092912361198f8088b3116419b445d88fa306222cc11b03f200f423492810d0e353c7348c2b052a11f416e445782a207fc24c858d0c36017a1b2c36511fd103e5928b4902a22bda19bc3371c150f8e1f1840f03f2046c08e84571726113c57282d908162c9222bc2f1046a38cc5c9867d1731113e5bb8087161d103e0fc8e0b1a5237bc23483ff07862fec200c48105ba0a521f1c3e31c1a04745ca43e387a207e21ebc11d16490f46343803c8787045c5ad436187da02ac1b043c18c9e44e200fc30d061630ba00cc019003d0ede00c8698800f006400343b380321e0a1d4c0190d3d0e8600c8696873f0c2c1848bce839f0bc40e7439d979e3d8c60c436b88da18149544365815202ac69f43618d8e38a21aec229081d0d061838d16867f1f1c13c433d86121e343cb87010d524f74100433b861206ac7778852866f1a1c3458e0c863f1a2c6fc431d848a064a182c22727550b661fa83ff1c850b3e11a808a85130ffc24a42798cfa1a2c708426f8d0a3a3a136c48b1ccd094e245822a84631aa419941f983f227da115c59301662bcc3b28360843708d419c41f983f22b0455e822b147a4f1455f868d043508ae0fc8ac126262d0c272822b1586118450a8abd023a2a1c185868d05ca2afc09c81590ac6298c53b807505461aec55582cf149d08ae4fb8abd0d0a086e08e8a86842b11fc1f4838515e602cc2cd876683f32af43458a87023a27da0f7c3210b5208bc35d92b9067218ac31382c5008247fc29c913c83cf14d42f340b983660cac2d482290d76489c05c85fd0a2e01bc25340b58b523b7c1958229244e40fc35d864d05e2495405a910e839f08d43b541bb846a48fa02dc51500b50676297804280a739ec3a18613255e112402984e904e906561fa849480b70dac02d86b6830b18fc29a845700450566316931508a604f495d92b90b4a16840219091004504f612988de825b192c73d874305f6184c22584490ada158c0cb8075059617fc33885a5008504ae01a92f4825316841bf41278b260c5499b412180fa09fa08cc62d01931aec01e409381323112047c08f0126007200cc0c90032046408e894282330484342811882430464064811d1292045c44c848d01ee191419d8341067e268c33f89c70d062d0c4e086010542065409041198192006408c8127137226c4321846902521a1c4da412986820cfc4c4881308fa0fd40e78495120a1e343e3872b01ee224a093c019019204644ee89cd023a1a2c4ac4119824e0cec1a093131686180409489cd130a26b42328573083e275c3b8878f025625644158409023207dc454412b8d1a2732094c99f025a04a423289b082532d0c30083410676267c20f87710f1e11844d8812b025104b609389b5054225d2095c409102504a60fb8892824f0e4c19d8341067e4c4c5a18549032a18044cf841f0eea1d6c1d089b107d22622064c85d00330064095884b0192046c41840c9803204ac425812910c611ec07b812710ee19140c28159019203b430d86d5108e0c6c14d82c30d021dac43587e7045e3e5441f41278032218c23d8127108e18b400c812b10960c84094886308f648bc2c6885704620fd43f3412b8032218c23d812b0d16049c43888470d0a21dc346886b257218b42c685a50b52215c95d883f0142083441d412b803220c409580190fce04a400c886308f6028c2c6885707ea08c2095c01903de218a094c01910c6119442d4019827a04a40968819032a25dc00c923d131e120c09580ab04d9006623a833b067e1d5c0fc8019075104b609e819d0376045c446811d1272079c096896e83cf0fd44b741bb827a067423d812907fe119c19d833f0375067623d812906760cfc4048467033a06ee0f3827e833b0fa44074129825204740dd821b08f60674321868b12720ffc1a0833f022e1254443878d01ee1caa0fcc07d010e041417e88e8825320944e38117135204a4452419d88d211bc4bb4195832a268c2358976832b11942338972827b06740dd813d032a047408b868b110d065608b88a4827b06ec09e89a9104a04a623280f708f607e415c819502521e320fcc46508f60d0419f87290f1e06560fc8494827b03dc23d864308d204f40ac80ed0c360654345811d1282085448c419581ee) (ReplayFast.packedGroup 6 0x152e704867d1c0d15065af868116c514f63408e0888830bec30b8658874f119c36086c50eb21e441d38441092914ee6f986811bed14ce65280871a4514c654e855b147114a654083e91505149e0a6803b04fd149615293b48a472a6c33e8a988a37295c50e80b31565080e2f885ed0a5e080c28d85b88a3b295c5598af3143914360b991d30a1a17a228dc1b726311466188815c8a23112496d450f87ea101463a450b881a4c32284c3f507fe35ea253c3f5080a129c33e8e2c89fb142405484fc8a1330840568bd68a0738840f54501889211541e244ff98fe19f463e44fd8156351a27cc46908ce34ea27bc0ad01d513d61758b6089e71f5495444f19bea19f46fb448d8a721232277cd710cfa35ba270c30b09c113b62768a8b0d0e2a32276c68d0d162b2a271c4e30d1a1a143458e9689c7138c33e86811c31138e70d86871c3913867f4829489bf34b414a8bfe89b70fd42028de089af0fd42048dfc8983135c2608bf689af02ac0568bca89a708cc78044cd860e0c2452344cb88120ffc5bd44c9941a0fbc50844c794ba0fbc53044c588d22d82261c46516b113060548d24841306cc104434387ea0d0c2048e2a87fb0ff41f983e915450ff655783fd153912fe240847d142112ee5248af31505007617e801d02090e7e25d839f143d12ee15482a714b1095625d8255258912ee25a84bb258912f63458e5e897304ec11991fc896f10241ff8df2896311a42328ab8895f10241fa83ff1c8d016683e804f00b24752253c40507ea38ba252c5e3082912861fa83ff1c95095612a9372893f10141fa83ff1c3d07b60db81ec811b10246c0401d811a00721ebc46507ad122e1fa83ff1bd511762328467181d0f5e2338e508787300c33e8c0087730ee434584b687732a3c33e8a8c873f0a8c510439d81720e7414f801f046a15d48fa82f50abe0ce4166920b07710e7600f80b904562e545c091f516ee046c57286a504a62c921bfc411215d08ae08e801e80f301e496f41cb80ea169402f412f88ea08aa049c56900c5007e00f8093017204bc1508b92825f007c7058093017207e47298b931cce00ac6c781cb1a9a4f146768087008a4c4c73c854908d63e843af86ff025d072e23a83ed061202b40e58e8908c24f146148ced0916021c07941cb81860a5c67640d385fe15d414f86e10c16034a097c52f039600840978c9305c308b47a4417da176158200fc093017207e400f912905420b8417d817d06fe2d6c342834117310dfe572836516b60c2c240810f0d0a480c397833317322cdc1518159169105f61508b5b0d0a15e404a8b98803f024c00f817d023d0d062d4837f2692112435d862b0c4e0244021909082fb024c00f839d0d0a05f43e38b9882fb0e743428093003e2e64051858d03f202e4049801f073a0e7c16c815906822ddc5878b25170206ac23e838502f90e7e1ce86850126007c05c839f023d0ea63708074873f0a7c5cc9253014617dc2d285a10c22008a1cec09316b6007e05c81f908ea4c4c14b85490ada158c1d4868507860e741eb839f1cae007c6178e6d07c7021c16443d799e20e7e03a86ba873b0b64989854908ea0a5c1b2839f02720f5c1ce83e3090203cc0438e5687c7011498985630ada01d42d2867108f20484079439d98222f3c043839d27624d4a1ebc39f19e2329c6708bbf1966056457982e30afa32fa1d2c467069a125410e83a4878702e40fc84611cae33c41ff82e5010e011409c8d931cda3a743af86c90dfe3d8c06b81cd0042354c05281a9192e0ca42d38530875302e498985630ada152423a829703f237bc6668087022e2fec2408df91d3a02ac3ab9203247a01249cc91971c2236a42c680be812301d4622401d81220072049c3a904de024c5ad868d17290ede00183b6812707e494080b908ea07e4049868d078608ae143822a8787045c6158d4f0242102a115c32b060203e4325813904562d0c989860b0c2200d404c81492572095400d827e84570c045a185790022182c11542878dc2028446b822b813218ac62240938172045c18081f91c1a2fec2408b432626182c3088093199a08ac69480991bf24ae46228da90c5600446f78279810e4f22115c71d1bf1024e8fa856b1bde01d46fc822b012634a2138c593256509be137868d0d0a3a32137ce0d0d02384205ac7c70169058e51485a9065614e47bb922f0c4e01ba0a5c163232102e60a38b97023a051c7438e0f04e209bc0fc8147017233bc0a58b97022e30b418586bb0c5a18ac3138e6b1ba23f341649203010e1cbc72a885300820a8c1538b9b1b2232549ec80748297051c5cb8147017233bc6a881ab061207e408b8c2d03b602a414a8e550daa1b6490184730dee1c1c397820110a6163495c8dd105460a9c6c88c9505f214e4082807d08164d4c1f2814a817302e40a382788173051c7438e0f04de051c74382871c1e0f0c1eb8b97065619340d980f905fa02e416f43d78f8e09ba1e1c147172e051c0fc8e871aa20f0c61683d7261639521ebc29524061e34240846705110f0e0a38117172d0a1e0a3827104f304745cb4271828e3a1c745868d1c1d07be1a683a2828f07bc198814683df07e40f7814704e209e461483c30056363c18582e7007a16a473392b91f9a15f46e7427987ae09c6345827883df051c0f78d4d06120b9c32181f90056)) (q (ReplayFast.packedGroup 6 0x16e263840507ea35ca019c11b0066064c252805b220e18ac276862b0a6e1e5417b864707ea02b413587910d8a028c7e381b70a7e02f411f85b503d502f613587910d8a0bdc09d81ec80b712940ca8033823612940c98033022e02f42ec40338326129488380950f2a14d4943805b0c2a4f6413a8239176207d40198c668ccf1e341354657835611f405683f525664cbc384843b0b671d7413541ed891e0cb4080807d0346028c33c88e303da16ca328c6871b5d191e6fe83d11bfd157e6fe86871bfd0f561ea81808a87105c55b44a58326046c08b89ed16c6161c34090b90e862d7c5aa8b590abe2d4c2a186e7160e027c1a680872156129485e42ab87ea02b4155826a8c63101424a45a788e215e4051925300ea43849f245a38d1a36720cbc6850d16357a095c47f08fa2e2205ec2fb065a184c0cb8659014602f4095437988120fd45c2433d8d0a2e420d8c3f51b91064e0c9837903620cf42d1868d14cd168e0c9837903620cf42e7849d8d0a29aa19ec55f0c56168a0d8c379032606c419e849d0d1a342a24ec5cf0c8d0cf62af862b0d1a12720d8c68d073a06c43188685067906c62af81b10c561a145d143798d1a0de40c985a7022e27a22d3c11713f604b464c437983260de42d38b1908c2191e3428d0e8b4f045c594812d09d31a14596449d8d0a35721bcc19306620de4342801f0c620cf624e84612662028c9298129165e2cd42c6861b0a560cf224ec117167d0de619881170d0a39ec3a184710a92007c23d83790146494c29f83f300e90de65c88b7f06f20ffc04383a516e50fce274928e86f3337c67583ff043e0e9466d41938d1a064a158c3f31561064e0c9868b022e2caa084c78d06b604220c9c49d0c8e169c320864f012a028c998858d0f2a494c30d868b1b0e3594056848d18aa0a9c0a8837903fe0ac40c987048c9f1a143458d9e8c8f127408b868b0c8e2e8219ec0ad07ea09ac3c6833d0e0248ac14081fe8c8f1a1408b8331032a16ba2d3c68b14d112762d3830906621a2c1dc8a4301462ac42c684b108fa1adc54c80a507de127495946418d16366a318c1171675169e2d383090146163405c86b7014a045c128868b0c62339466c863384d61d841684631a5661c243ae826b170d169e34281170b4d18ae19681968383070491443c7848a0c3c97283c68bfb2ea42fe4383864e18b47cc425d848a054413280ed27fd077617586430fa209720c7c383069607720c6d077210a0dbc837418b831e06340c4818b21050636833818d23a1063e8b7917f031e410a2ffc5ff178118a63ac81ee8c4711249a4420381da080a094c4710ae6106c3059129058215e409480751fca008a30ec0371bf5185e18b93448b270c442c9460981da1f2413245ff82622eca2feca6f26520f122c9c0b30b2617ee5d785ada6464aca136c48704d916ae19585790b56004416185ad01320b1c01145ad8c1644da2d5c4b30b5a0242293c30108ea4c742934441870a0f9a1d4c2450c8a1c94393866503271c5c0c9415582623182042c12908824aec319808482a7054c0aa833e82df0bfc0cb861302dd0a1e195828708924d1c32e85ab075117e6067829c8a074c5431692b908a611242d685ab027a008c30881c108350f9e241934c83df11ac1c283e703dd01be297806f0a0517de2d486bb0c5647fa092c483070a0f9c0924313862609921bcc3790e5e17d61848225854e0cca010c02105521bdc11243bd848a0ef21f6c385015a0fb4241932e8bdf18841c8403986120a8c12280391fb515365aa868d16f512be257854c8bd729c42048dc08bcb0fd4200457186221f12220c1290ae202fe25480be810b18c40428043088102fe2d280be8bbf2dfc33e8b7c8b9f04a414b829f0dc20ea422485ce8bb32d7c3438b608bab27fc34089fa84ab497c5ff42038c421f120ebcba30cfa2e82060cda506b63682038c3e900e100360e78235053e182c069855f052e114422482ff0aea192c06084d30be2075c77482030a0e0b34006825486271b6c3ef83128b9f182c33885a50045058e2d481632572443a2b5ccd30d0e33420cdd31308ea3e1427281cb0089065e17b864d0c261d0c370856b032d009614f819b0252009422485a524e5172e09c8a548b8f0b4c9ea425984b24b922a6c54d1be917162d18a8a8b8708b475945c18b8233543458cfc8b831a1433e8cd28b7f04c44f145bd89ce13ac67445b7943a19f450d45b18b6233543468cfa8b631a143408cd08b5f161c2d3c68b1749168e342868d1599167e34289ec8b2328dc3428a448b1f27ac0438b048b171a046d845898b121a143468c388b132ffc3408c0287870f0c342868b1875161e5b0867d16c51616574868115d9160e5d28681174116064ff867d13f9155e1ff847d0aad146e03e93411d3913f61fc83e91c5913d60438ad2897b279c0438b00843f087c4ff44af8d1a12f2255c4fd0a350d1632184aa84ef11ec13b434386860d121fec4af07f904be1a0812e839712cc0e5414b845a052a24dc2e309e9034e2af80d287a316ec1e8413d8c5204f2172c2e5093509de232827689f713ec97d457d8942171a294c48b0a5115c617d80250cb515be23384651c99159e6f4867d1bcd15866d8867d1b5d1576700867d1bfd155e24a935d0aa9154e2a98d2e8aab021c7b145538cfa34c22a6c6871be5) (q (ReplayFast.packedGroup 6 0x14a434582e301ce138436f412589f21b3c24a81e906161e34345920302491c7e38287090802119c2348dc28e1b0fac11f81428e1329f43458a6c8e0b2f9c3458bf08d9f2f543458bca8d5b11ec0a883eb092a1e34901826502872eb43458bb481230acc0a180908d3310348c9465596de1a045b9465195f61a0457f464f8d322b922fdc5fb0d1a1c12320c0370ab9144e17585128aa7386c29e85530b1518665d1868516bd17ee3208d6c8be71ab43458e7e827704ec59d45d995fa2bac2798b4e87530a941d44513826206ac321830f048a0a9499686552335028698a84490c5a4ae40508513053915ae1618b8e8a230c542fd44f3854a0692277c4ef0d9e1a3473a820d1ab513be343868b1a5a08346fe44d18ad61a343458cf885ab0b54346865085ab0b546ed44778bb21a343458ba0885f2bb433e8aea84bb2bf433e8afe834f2d4433e8b4e834b0c5412e4123a61e492c09181b90a7217da0a6c1a7034a11dc0a6800924ad1086569813115a10f3629487630c7601621c2c64f09dd08c624a8309040f08c43cb415f8356057c10342d382ba03b45a3415f8b1a0f340af922e83df4c7c2568619008213ac28841e988f612543c6920304ca368c68880471b490496132810f1a3a02cc6e440dd853a12b414d80cb05860b4c93381e881630ba427940719bca1a1c6f3404788ce01c2017c02f04ca2bcc69a8d3b1a3a1354092402f97aa309460a88a11816105c1a681ef070a04941ad842f085a47cc20f8421070200bc1ee85950b32037402384d10be602c419f444588f60c2c24a815d0f1a03b43bb8dcd19e636e21edc47b1bce0d6c222843b087210bc3be877f24721b741ed84d50441111623d815d092a0c443c68daf247a1ddc95c842f0b1a11141ed47058e0a35ba1f3c38507cd1c163438d6c87cf190c343860507ce33443e78c488a7b14f4702458b8b1636b2363c6c7162d1bfe37f82a91b060fa46c346ff990e0fa464746c98d920fe41f48c068ce7119431844a9861e19ca136c48104d902fe25980be841303ec10441cb8952072a34bc1131a110ede12b8696804f009c1db46fb85fe3ba22c9c113166e2cbc2c98b3484c3098412f82768b7b322c2de83528deb0ba40fc89e313fe279c4f88417026219141cb458f8b1e2d12279c6050ab604c427946ef848a0eb21cbc1ab0f1a1e3c39586f703920e5c93b46ed8156003a375cbd917f6181494946e58f1e1c3c368c2e902621b42371c2a905462eaa36fcc1507d2307a368c2a524691b3e60084dd1c311ab63568e068d972f843408be489470914921826482930c8c25181488d8f1b1c59f46c9980a0fbc60646c782622bfa26ecdff0e3a34ba091c5a92496048c26e8090812711c431c85790126106a06fc4fd01be2a92361ca4507fe337a360c9ff07fe2dfa35fc3ef15651af6184830d16591ae65bf8b8903de2dca18fc47b063d050e0a185468d6b0ac456546298c521e3a338c63f25fe19c217dc139023d092e17d82508297383c0768dae80eb052c11682f900ea4dc49a4409d85f203e41258323013a47e217dc11d0a6d087e10f8cde833b0bec309865b0896196431f92c903391ace17d860e824716a42f6407582461aec16982c503724bcc03a46ad8d0e3812078cc5701e113d62348b14842713d41098bbc8c2b37249768a7c8c1b183430a454b8a961a2c35645a78daa1b5c16b92370b4d0ac620482b08b5f2e5c1328b4e876711ec1d945678ace1a2c3428e408b0f16bc34285868d5b1a14741455d8aba1a2c3428e768c2b185435646af85f640c402187428d5b026405141b1836229f21e4c3c905ad0276977809c80534a0c01446ab89b629fa33dc67b1561143e287928b14491a8e1778f828d431194200405f8642022c957805f0b4216942ed928700451a7e1e6820c8c8f191c34682548d2f0e740898033003e1a5c34f811d161e076c0fc469f803e02e408e90b916ed1a665ca8b0f0e3a2e0234bc22b15c9160e1d28a9a83af160c34381d68d2b120457983ef05b919ee1f78a988cf30e34011459b862e166c32b467585de43b2339c1ab264119be05980a9156119b62348aea8cd31194571464784aa1a2c61b462b88d2119473f45cb81662aba0c9c46908ca30920a3c4651719044e08981471a02047458c41478066044c5e3830b0d161a143468d0d1a1e342c09481590cd634146818cff07d208fc68341138066064c0898147023a16d633e8b2c828f051c08e8b2b0272468c5968b23164a2c6c2a9c3190405051e5ea813915a9044e0c9811d0066044c234814715aa441c2a945a7879206022a9c9e716422c6c29fc3f5098f0c4411fc0ed02b9044e0c9811d00662b5411f8b2b13ce2c940898b232172132c18882f781da11940ae423f825a131a089cb2b02262c6a0c9c03305ee11a4345867d179634c4694853f179612045248193047e349229fc0ed220e34421d2c3f907490bde019811f006614fc09c85cb1a5e07d417b8481092a1e3490192ed1a8914fe5e58bd50d0a2f5c096868d17a5131e08e8b2a894b119459142f787ea35120cbc1970aa508fe08586d304d507d623484651a9507b652483f51a49064e2608a48806700cc0c9811b249907ae24780fb0b4d06de6b686811ae100ce0198193022e046c598408d87fe02320cacb3d0d0e2cea09dc681167d02f659f867d1679) (ReplayFast.packedGroup 6 0x127c02c840700c209845b4414380f6072c19081430b5208bc71982c501ce47fa0a1c07b076602e40e580b104ae06ec0a181ed046e14e40a685f107ca094420084950f1a480c1328b1a83db050c03d80c5017202c40f68b2101562c6c0768aef054a43320f6c3b31386480c3c686d5062a03dc0dd81ed0bb2190c23492e5048a09ac5a341ed9386480c3c684f504d631042798cbc828701ec0dd81cb0162095c0a182370a7205342f4858d15aa19b405c8ae1015a18cc56e4143816201ec0dd80c5064249f456a866d15c202b40a181e9835602b4135878d0e022b640688ad082872ee42928ba68163047403dc07b028611843e380b103d1074e29481d283d3173c0948529163a27b40e9c4c3063e12543c886c516ae2c1c2aa8b5483632fdc66481db1bd506962338556828702c403d83410b9e0564094801f0d2614a40d281431416131c53641a58a521a4c0f48bca828714a400f8693028607a43498bf50aae2eea0a1c69303d22fda058c14300f604a40ac80b10146163423089f3034a03ac4f541a587de0fa45484143816201ec1a081590252007c1d984cd0af6050c5258a05149a291c1f4823e828713340a181b10af6005c19781a4836328240238a70834b0b8c1518206828729cc00b8a10816301ec00f812902b2173c1a080b1014611842c680ef16420fd458d80eba70203aa077c30901de0fd405680eb160a06ac1f68b4481d70a8c07584f881df2d1c15186b7014a0cec58540b180f6007c09481590b9e0d04058866b01de050c5e48ca31a260c2c1f14143854613e42d9873681df2f3400b8d14816301ec1a080c5003e04a40ac85cf061202c41fa80ef023e050c09082c8828711745dc855717d103be05682a3002e13e439a86c51d7a01f41099313080e178c87840b181622fac65e81db1b7902c623d82a3002e13e422e8c0d0e6e0ffc24c407b816201ec073c32b0d7616a415985c3045a189c020840d024501ee058801904ae4cc43ca80a3012a1234196925301f6193435b92a100f6173418182de8033039c05c8019257214dc2c681d28033039c05c81b10a6e00640d284db0801006629b80b9036211ec12b87051802282c5fb8bf317f20bac26084db028609ac1ad84170c0a09dc2cc85950f1a1e3c070923d0eee1c3c3b8845b030210b4375838901de0a1430f8019246906c61268d1081cf1a2c05c80e7257218b42c68125053a053c0d886cf1a8a34d405592ed0eca0b420d8c47b036202a413989c28363307c0c98c0b015a18ca073c68b0172049407386cf1a3a35140fa853e81cf1a2c23d80e7002e06c43508dcc81cf1a2c3828c1f03260a8c27c83f507561252058c0b901624c3c95c93310b1a039c29b81d38286292450581a595061a5453f414388f6130426d84950f1a48f40a184011a4a0b44690414397ee0b445f940e78d16049407383eb02863134287840081cf1a2c09282e30552039a092ca5514362ac454c84b10d29039e34580e70d9e351418583f5015603ac19940e789c2307c0c981a5181502c605880e7023e2bc43e384c5017204943848d111b4a36840d2c06505550496929861b0f8e11ec09280a30b1a494c30d87c7092a07b40a8816b0d6e1c640528402824b1e34389816b1639039e058868b15fa039c051858d0f8e1a2c05881250e1234746e481b109ee056a092d2530c361f1c34582a909f21cbc389816b1655039e05c81250c46039a058c0b10172095c2398117024a06940b186bb0b524d24159861b0c4e115402085fd012214d42f383e50ec60a2c0e98c5885170a2c3308709197603046d0813100ca40f2145ca0b17ee2fcc5dd806506b604c481e41a5816211cc08b812501720a2c0d283eb02860f846348a2301da0fd40ae428b8e0a1c246888daf1b4a11a42f241a5849a13cc0d28a0a849b1b3c69781ed062203b4234815c834b13cc6008bf708d20aac0328bf2824b1a2c05880b904ae039c0b186bb2692186c22a85fd0ec604940a1839118c50496171868b0552049418583910666481427e41259786307c6058131021f0d6c8b440e78d1611ec08781430d9e1c143718a1b09f20c240a882450e5e1cdc91e87130eba05ac145842b183e0fd413580ad08760f72058c0e7016202e423d811f0f8e494c30d8293024a14a424a878d0e262c745a08af102d70a9418e41258526126c34580df092a1e5c3548b4f060e4a5a087c2570d16043c52a8a3114fa0e7c0d2410f802e0492073c0b9257216340b59331261e11ec073824d092a1e343cb92030d52110434582e30616043c337833305523132220c47b092a1e3490180f709761304200810f1a4e349469182b908810936998930f0499081e103849481cf050c36780e7092a1e343cb923d0d52056c5fa8a0b06ae2fda0adc2e30552056a092c68b05c6347463182a909c102c605c81250f8e058c35d861b016214a434581b107221b7a058c0b10e0a1c242448daf1b4632ec6d2855b010e02ac1d380d689131a2c1858dc319860f8c6e440b183a60a9405841d382860c4438640b1848a11ec24481d3092a1e343cb92030d5202c227ec68b0c2902c60b5824504ca050c27c8c0117ea2eec0588bf889f30b8c3eb41258172045c092824d81ce13e429440e784ae14a4073868b0dfd049623d81250e3e0c3c356870d04ae0a94126869889f31a2c27e8d3a81cf))))) (q (q (q (ReplayFast.packedGroup 6 0x640e9842f073a0a4c00c829524061e340a5814c83a703ac0cd81d300322c5c33e8b1483a7006421781db0bbd0406080935d04d5066e08e811b191602e46458019033607062da8b2a8337322c075801904a210bc7ca92030f1a052c6458019029b2dcc33e8b70829711ec31840fb83e607b2075c0eb022e0064075811b020503ae07580191396052c0a6819b01f64c4c2a4827f00fa07043428a81074a29fa0e0c583154d066e08f814d823a27844f381f9062a00644ff814d13ea080c4f5414d8032272c0a580eb01ee15ec17a81cf005a27c44fa89e50dea12541fc89ee8297006407582a11916040e2cf89fe81f72a143428aba81df15f433e80de81d7028400c811d0771028600c858080f719ec291867d0d7d01c62db851d0cfa38a43378a5480330064050807b00e20a1c09785ab013e0ff4208809b01d61a3408f80a301de1adc7d890ae81df43542a640eb80f6028400c8071025e03ac5af801d850e04bc2d592530146189c04c86b71f6218ec20883fd237e172400e84e7079a2d4a075c0a1003201c4097811e813727b434689fa80e302840a5801f01461634929933100321184196848f01f6066c038868d00f6095c7e3809b0a8a0ff408183ad01de03ac6a1414b833601c400c80a100f603d634680c501ea052c8fa83fd0822053408f414b8d1a03d406284130686052a0cdc07105c61a3400c80a100f6066c9988a7b0546007c23d868d08c2314c529809b07fa08c20cdc0710d1a01ec50c848100f601c43468a5300322abc57992030f1a066c8fa856f07fa12520cdca5315e6480c397830905c62904199820d0546163495c8a7a80e30064050807b04ae01c4047933108c20cb40519253091e03ec7e385450136066c081c3b1020604520cdc1d31639026e04d81ea811f023c20484c1018a047c209814b029b159487b414b847a43da047c4df24061e346fe821b1c0901c600c80a100f62a2c5248a8300e2282c23089ec80e3094c38e8a8123ea28da00ec4152381006603d80a1011e01c41ce80a100f613b4323801903361a3420486870abe053400e814b07b5066e00c80a100f6191c038839d08f613b40e0868b061639d47e683f501561b6491c819b003a0b541c8861b188a16341ef843b040d070600c80a100f6191c038839d09da386426b846908ee007407fc4c705a9007698a862d070603fc224801c8033028400c419b8142047a038c0a100f601c4047c11708ed01c603d80a109da191c240808f0d1a1024343807105aa0c440cd801f0442052c2af86d9015648e4044861b188a16341ef843b02b9066e32384d10d0e1a3426e40718d1a13b432392b90abe007c2c680ab0a6e18cc038408f814201ec323848109da023c16a801f04ca480c3c680171c32135c922408f829a028403d864701ee13b495c93150c5a0e0c00f858d089211540e0819b01fe17cc3158417040e1a2c302855f04d60f9c3c784af0ee2023c20f834b0789081e73a8e1904d61b4c976419b8c8e13bc268414d814201ec23b41478e160b42050c11b023a0282092c29501520c542d64089862203b404440a1824a01ec0a382f124e20e747198227040e47d41fe80c5082202840a68ad515b22b4457082a5015a44020a6c52b080205320a3c20705ea049403d8257028e140c2d58f830a56027c1fe8411077601840cd8213089e131c2c7419ba16e097c84d4147840e049403d81ef028e066c3278b248337102423d819b15a62b5456c8669092a0c3c3c6870115c202b4138419b8812053414a819b24062c34585878d04371194135414d894a05320cdc2e908120c5438e81ab168e062c21e82d2828f081c3298125066201ec3318691028e1f843d78b9516262ba459483ad171a066c054831501da192428887c508020fd427d42078172049410383d104362bac2048251098e2d3a10dcaeb04a24ae42c68b87015618cc5b842078172049403d8ba1040e2ba42348379098e0eb2103cba115d24ae42c68469170a02ac3198b6e83370a5436a831501ee1bbc9724125823a2784103819b24e20bc47198227043602840924207823a01ec12b8207047e0bd42d58f8307fa10441dd80610b7e279211fc19b04371a1c4fe4207833627844f289e70e3a27ca0f7c2f525724c5431687e321c2112430885f9267507a638e8ab08337047403d89fa831703dc25140bf94a6290450c92b9155e163410640b188ce021c7d0926f077d0226044843902b901ee058811b00f502c603d832101620bd464580bf0682173c0cd805d0a56062c4f081cb95c22b4c0f48ad483170ecc092818b089e0b641b2840b01e60c4468b418b8a561b9c0a1814d898e2c6a0a1c52b0801049610381f8817f0564058c14d016201ec98780c5028604740928597046e279c98a845300f602fc95c85a10c5a061431e8321023a073c12b84d90b2e17742eb81ef13c61b340c580b30a61053603d8143023a2782058c07b064202c41178e33058a039c2fb40b180f60c8405881f50286314c05c81cb097e095c4f0821b046e14e40a685f107ca12543c6920306be09945798a72843702e4103c9e713c613cc4f541f585e2086a0f6c245062218220bac0ad24f5050e03d814321f202c40a1862d00f6072c95c85a1262a114c0c2930f018a073c05c832104ae136431e83630b2e12b414e85dd004605d40f784eb128a) (ReplayFast.packedGroup 6 0x2d0c98984e50a9201b403c80c70d0a032c29d8087074a3792065c0190006001427185690022029c2a9801e818f0064001800500f2138c026806d2626152400384811c36031c7308087074a38fa063d3131686139418085690022029c1418017003d029e0b480a180c60a7203cc01900060014271804d06024c4c12b81bd0a4e2d0c07c824100f21a14636800702620c64342801900060014271860b09ca12040de864b22ae0a942c580a10a7612dc01a808703b603cc69680a50291028630584e50ad2004403191670cca458c06585070a4101e612b81bd0a4e386c0da8c9e80db001400180190a7a1a14740404d820e001408f4007800a000c00c85c4800b04740018019018e1a940028b130d022c5a002c06d0006006408d800705ea095c0638f830d4a0eec32880790262001426589be800f000c00c8584800b01b417a84710cb6180432f8549000600641c980c71f0601e400286450d020c6419b800310ce028420b848101ee000c00c865102620ba42328655080a19cc13b815d0f1a1e3c0cb80e301c2013439586f70156029c00381c9035a0e2a002c06d0006006400280c7014201e45d18409066e120423284950f1a480c1328b5103d705b4317829c818f01e400180190236028423280c70996056c3408b2908022ba20adc465165a100457640c780da000c08d807905ea47d432f85790ad2031c3408b2915d20a5436c8707162602a418b82e9035601dc1218245075a07ec18d80632539031e00180190142119408d807917462cb45768409080102860018019171a1a045c84079823a000c00c85d480db0474001801903ad000e050806d00060064069807902b6045c989854905421644063868519ce337c5e2827f0a364bb2063d3130a920a846638cc904fe01f406341a5960e1a1410f415b803201e4001806d01a602845838685162d01e600c806d02b6000c08b8078833338040638df680f3034c15093131686182c23a80f90c96006e13f801b00f1056e0cc81a50142056c342847f16ae2d545ac808716a618a4339415b834a00640cc8b9116fe04ae043812b0d722dcc3ac815a833302840cc41a5800601b406980a10ae6197c1d7857905860b04300860b00d60b1c2e180230a5e179c1f2819b00320694342847f0986125457886e51681069612b8b6316a21b1c248419b80c63c920ccc0190205031e2338e9d043a09aa03cc34900f10286001835900db0064050854b0006031c03681eb0772159c232855d04d61e343bb920308fa4e640a6934b0c3633cc00f406d8032028403680a10032159c063855d03d6006405083b90a96119413587910d8a019420280ab01b1028605c80a10332000c08d8f8305e60b0c1288019094e066c51381a5039a02ac3c69203175e069a0e6c47b09290666050811b023a00640cd81a5033209720d2c019085d066e00c8b870cfa2e220ccc25100320fd4055826b032f1e343c892030d8a38a40cc8b7281430474050415b8f1e19ca0a6c5610d0a1a2c6ef40eb89e21a140a640d7a4d6336a016cdb90cfa36ea001c019005a000c06b8197278a13a458e40d780060e7423d801901ae1a14075829f0aea0a5c8fa86012626118c5c886c116fe105c24a878f0ee2107c1a68b7281d703ac01680190336152c23281a481af000c1ce847b005a03ac00c80d70aea0a5c8fa931308c62d8c5aa82890f1a48f42218b5681af000c01680190336035c0ad41a5822e15742f283c281af4c2c08b84f1078608542ae40c78032161a001c02d01d6006400180c7032e06943428b2d05424c4c69e8549010e0ffc1d380d7022e12aa0d8c2a309f1069600c802d0006065c0758d3108fe069415093131a4e14cc6918549074a34820d2c02d163a000e0018019005a06942e082a101d606c434283d70d86045c2008bc48363006401681a50b82000c07582a1198e0ffc3498401022e2eea0d2c0eb000600640d2868503620a840e681f3022e30820f9c11707ae155c60b41cd89020a540ed92031ca21e343398e268363000c016801903d603ac016801909020a54901878d0a9619cc2b341a581d6000c0168019034a0a840e69231022e2fd406181b0839b4c4c2a481ab05d20a5436a86f7024207320d2c003005a00640d281eb822e0f0a0d2c15b005a0064320415b805a006470e923108d203ac0168019052a480c3c6801f0296159a001c0030d0a00b4583802d00061a14075859b16ad000e00c8b1701d600640018b7f034a2e22001c019171200640168b630d7a066c5c88873075e1804075801f015a11f41fa8465035609dc07180e1092a040432b82ab0f1a1e5c03f859900061c0435483a103f63f6c0ad86e905461ea20e0c481052a480c3c68b910ce62dca0cdc019005a161a0a6cdf70d16398a016c01903360534006811d023600b40cd80eb00322c7c25e8b2d15aa0d84590402d829a066c00c802d001b1034006402d829a07040cd80eb023a0bd40168019023607ac0f98b1715a6085458541f383b62bb40618ae083d72c245bf8adf168a0ba40d5840e8383053417a82570382074e11a83670df5070608e814d0236066c04f852b05ea095c1dd8019066203ac54f81c1042648c456f8ad308422b94571864507fe0ba476c8417072e12520e0c1c107fe050a0e0c29524061e345ba867316c9053608e80190382047408d819b01d6)) (q (ReplayFast.packedGroup 6 0x496c000c0050002001c014811b027200641988ae90d0248c2014c0050002001c01483050d4600648d18f5d049e1d0c85c80350c2618d44b6863e8053001c01480011cf6118c85c84810032001400183b702260a5436b92372346100420483ff1cc239342f5841701da18842184029800e000400281390baa006600080070642014a000c005000204740eb40018002046c08e80190d0e2baa00cc001000a047408d8ae88003001c198800300020c140898019005210240124029800e000418280030226006414a86d70e2e1b6438380a924e2441c05c802d07ea0014014803f1b8d00b60018001000e0c1408980190662009612584008033000c0008007060a044c93891070172001400c8687146229f413280ed0db21b5c38387170cde115a00cd271220e02e45178a7b0a5a099436c86d70e0e1c5c2e58456800312041908007000a0cc404580b9023a0004078824b00321a1c15884950f1a480c2d7401980320d0c0fb40198f1a480c13283ac800300641908007023a022c05c80050006044c11d80010d0e2e1c38e8b1480030014001811306f20a54901878d020e03145d0800108d2052a000c17b01521204002833100060ab420580010d6205e4157878a80330c84003811d0172022c24080f7000a314c00c80f1004a1ad43438aaf156e29ec29684170b4e0992012c0b9004a1a1c2638a7c804b29ec29685188033047462980b9090203dc0028003022600945658a4100322abc3218af3041a0f2c36e8543088d009634381e9148500660018113062a04746298107000a02fc296815c800f001400380190236000c3654007800e00640018025025e046c56b40258032000c019811d15ad00660028003000e0bd4012801923ea023408e80030a5610042ce811280330014001811d0276001c00c811d004a001400185030b562cec5818b35165e09e45994019823a001400c8003027500660018007000a07bc58185931675001e0028003023a0652002c003000e322c17a8019000a012c019811d1cf61d0c309819d08a218ec2de8f5d0b8e0b2c35783390a2a178c364805915b900160038c8b000a003400c800302362edc003811b0032000c6458bdb000a2f9401682f50c1e044c0618bdc805b0064001811b140d00660038c8b0006006402583b70226047418a852b2346067430d802d0dce1002016c9eb01da1f144fa4019800e322c002800d023a0094001800705ea183c0898c8b000a00646578cb9042a32c2012c11d000627a2003c11d000a000c003804b006610bc08e804d000e009417780030c1e044c0168143005a0014077402d800e0b3c1668235039e009400182ef0c1e044c14a92030f1a0edc19880050496052c36c8707015215dc01681cd09720f9427f85ed02a24992026c007004a001400182ef0c1e044c14a92030f1a0edc198824b0296035c0128003000e0bbc3078113052a1b6438380a9062a00140d581fb029e04740ab81a701a2109c12e4025800e001402583b700060cc4125847b006601c4901878d00f61252003c0050006047405e4005823a00440038c8b000a000c0268675010a009435981130a56072c3738142809b0044001804d00b606ec5db405b800e000c02d83590225016e0038c8b000a000c2848142809b001c6458005000600441a0811315ae00660ed8b32800f00140088321000607d405c8007009619d4089910704a20064569829501521b6436b92030e0e1c5c3c6826b188232f401fc0ed08ad00661288003022619d40028011039606ac190829501523c1436c878d0e0e09ac5a380d115e9001e001801115ae000c0038113000a094400c40078642039c117860f261e001a00cc2952406199c59a4007858a17da002c007002207e417a8c530642000c2e7812d00ba001451940078172004419081f50006001c5198a030096017c08991070c3628ec18a803f1469004600187c70065001e05c8c530006001433a80e714c2281c089869514b90016001801107ca00640038113000a1322003c321045e048a002c0050dae48dc36c870708f60c84001800700be186c02680ed1d5210cc5158aa9079e12a2026ca7514e6105c0af400794c2287c0038a588033000c883805a802311ec0018011140e28045098a110096017c20b8113220e186c24a81ab14121e3418781510e021ddc0fd81fd07b210b2008c47b05ba0012003c0b3095100160018265000a2964539804b15e6044a002c003261e044c8838af314c1000e0018019000a138c003868d0d0200442d88a8f23ea2d8c989854904fe01f40cc4007800a000c00c80110b6209bc23d84e323ea001c2b7806d082e01343428e6107fe125430c878f16861dc4300841f069a38fa026c0030032001427180110b6209bc23d800723ea12dc30c847511ae4c4c70d856f0dc212543c6811704fe480c2c484df03c6076471485530646029410c40118006006400280110b12045c02686810d1a001400c8b62809b000c00c80050022162408b861880230064001800509c601e43468681151e1024026830116864c4c272854900c2004429d80b11c01004600c8003000a138c29e84650ad20044053858b06220064001800502ba03b4137406180f20064002868d0d022a3c2048257037a000c271804d0a4e31c4098806108224c4c1da827e80f3120400c8003000a138c003804d0602) (q (ReplayFast.packedGroup 6 0x1c002800300221a3400c801d08c204e45f0401d8032001c0028001022e191a00cc0030032007485c87431cf6184c224816f0ce2189c012803301460fcc04c402580221a34003800515d10076008868d000e000c59d4011800a00040018011003a118409c8bd8803b004400380050002045c12a4011800200740128011050e2c1a008c0250022001c00080030066023a012c01d0c9a001c0028001000617ec12a84d10066183419480fd2712025c35b401d8022001c0028001000606f400c802d003a42e404f854d15b6021c01980a30d6e08441bf401d8032001c0028001000635b45ec801d00650066003800108ed004600089ec800f00040038011004a4b9c0178029006a010401f86850e86152400f847b0032069466f8ceb074a336a00cc007008200fc3428011004a4b9c00c8b7f02560cf2020c117005100fe0088025005e00a401a800725ce00043a18549007e06946638cd5199611fc1d28cc4807f004401287430a92001c973801900022d545b18b59010e11fc1d28b52806b0a7c2ba82090452147a014c0070022009400280290d0a04e45764029800a00040088029004900be008802525ce00640038005000600cc0178685182e309c09c83ff02b500be0128003006600440028001005304e456d4025800e009408b800700810096002800100062f943428bd88033004400380190272000408140118002001c00283c3022e161a003c0070682000c0038113025a004200dc5490869004600180050022001c00d85cf02522edc5ee80290aae2f6a00dc12d140d001e003868b00220014000800317c6286c0c9801b261e058c3828bc3183e0c1c135879715d61aa403a8853054e2ed200dc011000a001c34580010326007c23d8a1b003630541ff84950f221d4c3c787710eb21e343bb923d240600bc60f401b800e1a2c00280111436000c0898be303262bac17c8473020a01f40808c1e800f000c0008011000a2f640968001002200140038bf7003e1aec30d8c0108d2282c5fc8bf3082e04240a54007802200140008a0b000e0fd45fb400780220014000800317b20edc23d8c0108d2001c00d8bf5092a1e3491e8a0b17ee13040078bf280370044002800100062f6417c8113180211a45058473020a01f40808bf6800f0044000811e800b00040018107000e0014271801b05f6168a00dc003000e001400081b709c604e492d4005800e0014012801b0b560ff200dc007000a006c012802d020e000407a402d8812000400184b7217235b2012c005003610242498007000200943458206804b001c000800509ae006a002c107000200b417d80050d161a3400d8025000e00042578467040d0016016810700020bec00d802d004a001c00081d1000a00fc04e80ff003d00b600d8007020e000400185fb005a1a3459d812f01e900b60038001000617ec00d8107011e04bc002401b800e0004276801b0272026a012c0070002009485c84ed005a1a34345830b000a0be4239810500fa0b2473a402d804a000400390b909da000c01682f908e6041403e840b0226027400f824b01fd00b60128001000e42e423b4025800e041c00080030bf616ac00d80f5011d006e000800314ce1a3452d40078002001c00d802d07ea011c01292e709161a142504025800e006c253802c8037041c000803505f600d40029313000e2d0c305804b08ea03e401280d30c96041c00d404b800e00d41508040808f00040018d890d0a35a2020c00100062cc43428b3e804b000c01a802d0226010401293c50285009600380030226010401a802d004a1a142058121167d0106003802d006a0a84000800303821a1459840358172011c0038001008203ac2338003006a00b2020c007005a010405c80478002000c0038385008e161c185809d029a0bdc2a540478002000c00383850b0e02740a6824b098d01060008003070a044c2058f0f0b0d00b600380010772006409c810280330004001849d14b5001e0008007003204b401686bb0566189c02383e500960104245868b01bd012e9a484550d76189c2d481e70121011e01686bb0c364c3c0008019003e04b42408089008e1a2c6e48dcd08ca1112023c24b1b4e030424a8417010100fe00180358802044a016c007005a10141fa8019025a00d43458e2c806b101400086aa805b000c0898019000e04b4205807d0802118c76482508033001c0018019068204a40898509080200a623384651af9006605c800700320fd400080031b0e1a2c6b440258002000c6b381db1959006600380030032058c08980250d161a846c540198006006408986bb261e186c014868b01123592014c001000602246b04019800e100400382950db602a407b8001000610f42348d6f196e0494172858d25723592003c48101ee00040018007025a00fc0b1801f0226006418a8029082e00b408686d50dae48dc0c080350d1619ea01fc007025a0004001801f003200a401f81130d764c3c30d85710e1100fe0168001000e007c0968029082e006424080f7062a043436a86d7246e060401a868b14861a7c558403595060f24546402d8002001c00f812d0052105c00c84b1090203dc24a815d0f1a0ae418592030eee1cac54183d5021500a60008ab90d162a1200cc00101da441c3844007890200040018a5b0d1629a41a0812914c2044c0238a5e800b) (ReplayFast.packedGroup 6 0xd1a010c001004e006c001802d0052045c2938037007e0a845a19313008a18042a4852f008200845e08bed18262ecc2ff808702ca1b42010c001061a00e46608dbf18c2021c01040418a5e0b8201fc001007a00de0008a170bde29e2016c01b004e000c019802c80530004001801b004e034c0144027822e000470a801b00062ff401b8dab004e149c00280450a5e00e60008621077a07b433b814f045a067a013c0011c2a2a240138002806f000470a8003000a00ce0f5804480370004001801b00662b1c74a93c3000200dc6eb83910c36032201bc001023100ce08b8001000604bc05d8c350066005e00b8dd8806700040978ac9006633dc01b82a116864c4c0228e5d0c2215242b180a7010e008464e4037800204bc0a040338002009e069803c8037000470a812f1c2d0066397920303c9001e397920325da39c2001c0010006006408e81170002000c00d800700560004001801b000e009c50b8a79006e28fc00080f71512190c13286db00660b9201bc001142e2a2400082e704ca480c39786890bea2b147608a2c804f04e40184007800229946b1891b17be35ac18780ed01ee121c05481110db2480c36d86dd0d8a1c1c91c872f092e001c321868905ce0b946ca802f0bea0afc65a8677035206bc1198f911b0a35fc1a28f630dda3eb420c8026800f00046cb8a65000e00f41508d85196a15546bf401b823a045c00080030036468c01891070056000401a8a8880630004072401b800229945ef8d6b01523e5436c9239003619fc6cc92b91b0a16341688d78803700045ef8a651ad63e5436a86f71b2e007415093c5262635fc00d8cb480331a5c0158a50801f00040154007800229940bb8d968007045c000800717a2006450b93250006190c33f8c35001e2f040d580c5183602b40188bed00020a8c5e08f07007100c600080ad2572163410081471811003e00080070006006401b8a1700022f4499280010cfe30d461186530062003c9858c12806300041a381b117662fb429c823325720c9c31680dd0c7d003e000867f186a181420b86430e5e1cc439a86a90e0248f43e886c506d600fc5f684911836120c0568f630f3a3eb400782bd01a200c201fc00125724c5460d858d08f20d5a01bc0070032000c00084ce806702cc55640258d122b12003c0010032000c00393bd0002000c00c830b0066001c6a4860508da007420b848701ee095c6a092ed01561b5436c92030ee21f4416b92390e5e0dac1a380371952214c6aa92b90b1a0b44699400780020064019830b090e03dc00182eb0c86007433f802f1f2a0aa436a86dd0ee21f4401f8e7d082e181423682d706d639cc3ce8e5d08e6001c01b8cf6800f190c0d592e5000e096c03e8024807f000400c80331f2a1b6491c8017015200fc7328dcb257216341688e30807f000c00c8033090e0bac00e802f002e3e5436a86d924721f443b882a901520c2c07b84170c0a11b416b836b006e11b430286430002105c3b8842304b64b946608ce319ae4ae42c682d0806f00042a4841f26160e5420684d3190500ce00080330032000c01ac67f159100ce00c800300022ad42368605082e2944329801714f20c9c31686890cba1a7456280c5155a114c2d085a501662bcc0c286d5152a0d8c14d877106b6499c21190ff04be437a00cc11d00310046000801080330004001801917f9009623686050ee2077416b818f084900660008d2b1512006470b80250c3a333a012c0010032385c695930b1be211bc0668dfa803300046958315015203dc17586430032333c0d580250d36090c122868f1b55009600083150daa1c0c5d7820109aa36aa00cc0011c06000420b84871a56190c7ca86dd0032000407b843e80334c2c6f84003800200cc012801900062f446ab932505422d0c9898045278a34e427285490ac632a40438017004234640538c4a806700040128a50805f0c247f48f94804b00040018309003200945638c3301523e5400b86d92406375c38392390e5e0d1c64d802f1d2a00cc67a80371ce100ce00082331ce2110c30b8e5b03523e42017c001257239c42c682d11c710096000801900060094017803305424f14984403380020c0423a83091f2a005c36a920322522d0c98982970dee1cbc2a484e50ac60d1c0228033014e36fc21a8cc0806700046418435188500be000802f278a0a845e08c132626021c2a493530dfa1cb46118c1b08d63e82017c001060211d41848f95002e1b64901912916864c4c14b86c50e5e13942b18347008a00bc6ec80a7193900be00081591b8a36fc2aa8cc0804b000400c800304ae285c07b8025159219145a19313008a4f1430885630a4e28fc0178a7901da188415183c6805f000451f8331014e08e40da8a2c804b00040ac8024803300640008e2480330064000803d14a100b60008029803a1a0c56240198002006401e8a16804b005c53c401980320076000803c803300045628aad04a61c7455091f5147d00460aa8cc0800f1bdc12c4003823a000470a800300020a845fe8a891a56384c7ca86d90e0e37ec093930b199d0016000803d1511000e001811d000238540008bfd1be22a24695825315e6384c36c93c50d8a15546674003800204746fd400180060004003800509c6004409c85a3036d00460038001000a00443468618802300040038541000b)))) (q (q (ReplayFast.packedGroup 6 0x16ec17882350ed60004321811b001e000c03e801b008e0bac307803300320202000c0c100da022c0048001001e001c17f81d300da003c0018013002b011c171805a802700040018049011601b406080090002001c001803900b6006c059872f247a030c01a4007801e001c00980150006003404f802d00ba0d541a88c310ba1005600a811d00b900560078007023a00b404f82f50776004c1aa80468027003c030803700a2004608e8038800f001c0018038800f000c003800f00ba0144024400d80f2014403d4007801e000c32582f5045e02741dd8069066a001c0b881730026005425a84b300a9001e016809f000e42740a8801a800f001c0a890a70312405a003c01101090006045806d018200242b98c8b001e000c000800d23ea44a42bc8129075e0b0416280910c16014c010806b058e008c29785e707ca00e4001800706661cd437986c50e5e1c4c00d804d00ca036406d80a50446007c0a785170c420644039828d038a091403d4021800200e40198239003605442869182801b000c645805a80130304036808b001a00240334007800e016a004c53900620a84645812923ea44a416090b90ae6023400f80090346053c0104009801229bc01d8086811b14e401883af0542322c09491f521724d440d1814f003e0086010805300664f1c01a4087a466140404d4067811603040068c8b010d00c62b985390af20ebc3058066805700c4015808c801b000c036808b018202ec08f8359015a08dc1a7800c815b031408f8237013e142a015c0ad005502ee036808b0182046c001805b0006012405d8003006a006c15181b10e5e1cd491e86c50186027c04c805d0aaa42a411680328187034c2e780330886014a060c003011101b6001803e805b0264016806c806302a40558030817f0bb409985590391022e00e808a810f000c08f40518006011c06380c1000602f405f803902620ba437c86fd0dee1bc438887510e5a1a9c398804100a2030c13340518c06181c23580390262012c04380e301c21074026806507f636d41c08191074603542a8850500a20e1c19f40c7800602f405f803902620ba406086f90dee1c44398826901870ad442940c1800602fc01c813105d2021c0e382b7068e1cd436282db009902fe001805a817b000c02d80bb00060aa401c40bb801e02e60018046805b00fc0438048804f009c01683170051009e1868309004d0266043805c80b30264044404f8172016402783688173016405c837b06da41d205cd06d06ea475a059c307044902c60c680b106ee0dc48f140b1a3d60df48ec409d813a08bc00e80a7823a00fa04ec11d0065026e1c790fc8133016c33f80528003000433b4097800206fa048c00108bd023e0008ca8811b00045e8408b80022b12044c001173902160008d62810300045c9407d80022b9a03dc001196901e60008d7e80eb00046cc407180022f02037c00119c501b60008cdc80c30004621405f8002318202ec0011621016e0008b5c80a700045cf404d80022db2025c00110bd01260008b78808f000459c404180022e2a01fc00113f100f60008c9c8073000457c40378002320a01ac001170500ce0008b26806300046a0402d800234aa015c001183500a60008e16804f00046ac4025800233da010c001003618845cf401b80022d2a00cc621062a062c07d8312802f000466782bb1ad5001e0008db2800708ac08e8001000a00ac08b8001002e2a2401a8001000a285c001809d14f203b42438a8922f20064003813f002e04343449203158a1cbc03a82251459006600080050056000400b8a89006a00040018a89002e058c0124017800e00c40024007827200160008003000a001c00b8d63023a35ac00d8d990cfe365c9e28045022e32d42938bdf0082006200dc0011ad6358c0b187c701ce32d45ef80198cee09f47b44017800200cc987811d03a9001e0008005007a2992002c11d0002000c0038005003219fc00d8021002e3b14000803d0f8e4d2407386bb1782306c22484550cee17fc0138c130bfa1d8c0878c08804f4d547818436802f000401e830b002e039c35d86770c3615fc66081e11b89005e00080168043000400d803d000a001c33f80190006045c0b180171869006e0008005000e1a2433f8019000629e45648ac502c61f1c07386bb147e285c516861b01da1cec38a870f0da2181455a40198002001400386530006045c33f8689003600f498780bb186a4cac95e8019068d006e0008ac5261e2b22002c001000e409400080211b56000c544801b199e001408b8bfd1bf602ac5d786d50db21b5c3879239246e1b4463580e71c2e00046fd84851c06105c6f1835b05a21994216402180022a24001811717fa37ec0558005265631ac9878e17063212149d08de280370004544800700060bf408b8bfd000a058c1ae8e171be211bc00d8dab004e409400080ed0c42091418c8229004214e479086770a920a3c38d92a8804f00042c681352401008607682450bd2152495487cf24061c4c5d780e90521006e0008007204a000417e80f9000606cc19183c1000e0014114801b00de0d746f88dfb1512045c5fe80ab02c6385c243804908de1b5436c87d124724aa488b9196803748640b0848d00d5001e00080030036009c0108ac7007a001c6eb85ef2785001e000830d022e30cc9958c9b000e) (ReplayFast.packedGroup 5 0x7ec2a78152805708d408d8011004b00c4038400b802200b4014800905d6095c04e8235045e08dc08d80370006002c19a801b061e0a940a891510a260ea493e802480174ca40a284d90016008c015902a806f000c04b4011846e0042018c09d046a4964037802300420ab2004c11d0012011a014c02919160302014c11b046e08d4014811d005a00e404c809f045e0314015908d0056031404f8009040a423c80a8183212500b608e8237007208d408e800f00ba04c4023402980060122013c2ed00b900361be800c80470194006402187e2003200fc377001900762dd801680330d6c0064017803a01b2009c17d24ed0036001804c800b16ec3298001001a00142b6856300c60fdc2f085e30ae6004c10b829d24a20082009c11d001b000c08f80050aea15cc2b1856d064a0284256804302d205b411c8012800b001400b86e100320a5c2268f73004614bc03181cf262600fc14f8159001a08cc8fa91a3016e0284928804d003e00e4032907b20e20dbc843401f83be02c43328075007a0aa40144017803200340028017191615e489482c305820b141c6802300c6066c14c81690471005e00293db0032003400285350a5e14e40118187002d0066305813d0896106a00bc239064606e42a3844d083648ec31b820a801b4c4c00283f70bda17a429c800d002614bc29a8005075e44a430582c50cf1004e04f803f005a02f4854400da3ea1032002c6530b76004c00081592346001429785390ba6176c02283f7002e003406986fb0a8a16e200bc0050c7a0eba006c03f06a21c8404f802d001a42ac85790b3213e0e6400b90a9055200da002c6530b7600048d18013000a17c4989803f00320cc417a8ce90236322c0e7822f046e16f41dd8639013e00b414e87c11da200ac0279099212a424c84590970d9a10a200cc6530b76000400c9129012615aa00cc013000a17c400c8233045a194c2dd8001262605642c6801f0c220d4c90d8021809e013200fc027003e106c32c863f08920b0c160861b023e1e4c08a814f014a008401881ff011d00c6959803280431c1c3ee83d300a5006632985bb0002001498980130be2008411c8019041e1964161914c8043194c2dd8001000a4c4c14f82970c72112408f8325053a1f0408a40058ca616ec00085d707ee15b42b180630aea15cc8d18013003e18fc002860b007e027c01680af019e42b485a90b1214a42bc854805706e61ee2009c6530b760004009840d22520b0c160863905350066308817e80270ebc2064009801e00fa003c11d007e007417882350ed6046c05380070006014c00d8321016a4954062803524fa00cc0ba8038800f)) (q (ReplayFast.packedGroup 4 0x44998807c80231354106400d803a022c002801b261e002e0008009803a004404540078002047a002c27b001a01b400e808b0ca6000402d8307001e011c0d8872f24061c0402c808104ca01f405187c70b1a00cc4028034800301b4003801700ba00240f8809d001e011c00285bb0002006401c81310046004c005401980ba0024007811b000a16ec0008643008e0ba400d807d0622025c12280e7006a0e6c0558fcd00421b5407987d10d36070c1b58040801b007400040098012046c03e4009800a006c019830f001e011c12280f7003a0004321800700ba4b9436a93990069001600b803500da001404486430012073c013805d0636046c04b807d010209b401080190156003401980c503560c547ca90f50ec6471a006c07d00da4c3c029800d0632008c3dd4013a65213640b34011800a0162006c03900fa04dc029400b8016457c006915b003e40e2006c00d22b2494400581a10a42453c8af9119224e455c312828122ca017c9718f5505390036005915f001a40e2005d11922ae18f48b2827504c602e2004c06d0236027400481ab002208d40124009800600a400480110016046c04e802d006e0c6c17586430056012c03e83150152004c22c8052802702a418a82eb002601dc714808300fe092412386d50db21bdc38380bf0392) (q (ReplayFast.packedGroup 1 0x1b40078015008e001402e805b04f60a8c00b8163010200cc017807d03621e5492980950e5e186c246871302d600e2002c00d0066001400d800b006a) (ReplayFast.packedGroup 0 0x600040048007000a4cc400d40058002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34554 : (runProg 6 (evenMask 217) (s34554,get4 s34554 0) p34554).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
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
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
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
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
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
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [12] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 27] [12] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [12] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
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
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h64 h72 h76 h80 h103 h108 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u16 := (R u80 Z777 80)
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
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34554 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4007 u72 72),Z6676,(R u1 Z3 1)⟩,⟨(R Z1172 u24 24),(R Z4768 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2046,Z5266,Z2046,Z2046⟩,⟨Z2946,(R Z5731 u103 103),Z2946,Z2946⟩⟩,⟨⟨Z251,Z4200,(R Z6861 u68 68),Z251⟩,⟨Z1368,(R Z4850 u72 72),Z1368,Z1368⟩,⟨(R u45 Z2386 45),(R Z5383 u106 106),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3272 64),(R Z5849 u106 106),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R u80 Z711 80),(R Z4390 u103 103),(R Z7120 u92 92),(R u80 Z711 80)⟩,⟨(R u93 Z1536 93),(R Z5088 u14 14),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2589 49),Z5510,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3536,(R Z6121 u24 24),Z3536,Z3536⟩⟩,⟨⟨Z993,Z4616,Z7559,Z993⟩,⟨(R Z1840 u44 44),(R (R (R Z5166 u14 14) u103 103) u107 107),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2781,Z5621,Z2781,Z2781⟩,⟨Z3733,(R (R Z6449 u24 24) u92 92),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4036 u72 72),(R (R Z6736 u24 24) u68 68),(R u65 Z32 65)⟩,⟨Z1199,(R Z4787 u72 72),Z1199,Z1199⟩,⟨(R Z2158 u44 44),(R Z5291 u103 103),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3018,(R (R Z5756 u100 100) u112 112),Z3018,Z3018⟩⟩,⟨⟨Z298,Z4245,(R Z6948 u92 92),Z298⟩,⟨(R Z1412 u75 75),(R (R Z4871 u72 72) u112 112),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u49 Z2496 49),Z5417,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3328,(R Z5958 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4466,(R Z7248 u74 74),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1583 93),(R (R Z5107 u14 14) u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2647,(R Z5532 u100 100),Z2647,Z2647⟩,⟨Z3585,Z6158,Z3585,Z3585⟩⟩,⟨⟨(R Z1038 u68 68),(R (R Z4652 u106 106) u107 107),Z7625,(R Z1038 u68 68)⟩,⟨Z1945,(R Z5188 u14 14),Z1945,Z1945⟩,⟨Z2815,(R Z5653 u100 100),Z2815,Z2815⟩,⟨Z3793,(R Z6482 u24 24),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R Z4136 u14 14),(R Z6800 u68 68),(R (R Z87 u68 68) u74 74)⟩,⟨(R Z1253 u72 72),(R Z4809 u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u45 Z2303 45),(R Z5319 u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3105,(R Z5788 u100 100),Z3105,Z3105⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4280,Z7029,(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1484 93),(R (R Z4892 u72 72) u107 107),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2518 113),(R Z5449 u112 112),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3393,(R Z6006 u68 68),Z3393,Z3393⟩⟩,⟨⟨Z926,(R Z4527 u106 106),(R Z7353 u75 75),Z926⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5127 u14 14),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2713 113),(R (R Z5561 u103 103) u112 112),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3635,(R Z6256 u75 75),Z3635,Z3635⟩⟩,⟨⟨Z1102,(R Z4695 u112 112),(R Z7662 u24 24),Z1102⟩,⟨Z1973,(R Z5217 u112 112),Z1973,Z1973⟩,⟨Z2843,Z5676,Z2843,Z2843⟩,⟨Z3854,Z6533,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z147,(R (R Z4170 u14 14) u112 112),(R (R Z6830 u68 68) u92 92),Z147⟩,⟨Z1322,(R (R Z4830 u72 72) u103 103),Z1322,Z1322⟩,⟨(R u109 Z2328 109),(R Z5358 u112 112),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3209,Z5813,Z3209,Z3209⟩⟩,⟨⟨Z469,Z4336,Z7087,Z469⟩,⟨Z1500,(R (R Z5065 u14 14) u103 103),Z1500,Z1500⟩,⟨(R u113 Z2551 113),(R (R Z5482 u103 103) u107 107),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3489,(R Z6056 u24 24),Z3489,Z3489⟩⟩,⟨⟨Z967,(R (R Z4560 u100 100) u103 103),(R Z7507 u24 24),Z967⟩,⟨Z1789,(R Z5146 u14 14),Z1789,Z1789⟩,⟨Z2760,Z5587,Z2760,Z2760⟩,⟨Z3680,Z6388,Z3680,Z3680⟩⟩,⟨⟨Z1135,(R (R Z4751 u14 14) u72 72),Z7743,Z1135⟩,⟨Z2002,Z5243,Z2002,Z2002⟩,⟨Z2879,(R (R Z5709 u100 100) u103 103),Z2879,Z2879⟩,⟨Z3887,Z6592,Z3887,Z3887⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4015 u72 72),Z6682,(R u65 Z19 65)⟩,⟨Z1178,(R Z4772 u72 72),Z1178,Z1178⟩,⟨Z2050,(R (R Z5272 u100 100) u112 112),Z2050,Z2050⟩,⟨(R Z2970 u60 60),(R Z5737 u106 106),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z269 u14 14),Z4212,(R Z6876 u68 68),(R Z269 u14 14)⟩,⟨Z1380,(R (R Z4854 u72 72) u112 112),Z1380,Z1380⟩,⟨(R u45 Z2396 45),Z5389,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u64 Z3279 64),(R (R Z5856 u107 107) u112 112),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4403 u112 112),(R Z7125 u92 92),(R Z745 u16 16)⟩,⟨(R u29 Z1555 29),(R Z5093 u14 14),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2603 113),(R Z5516 u112 112),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3542,(R Z6126 u92 92),Z3542,Z3542⟩⟩,⟨⟨Z1003,(R (R Z4627 u103 103) u107 107),(R Z7572 u24 24),Z1003⟩,⟨(R u45 Z1886 45),(R (R Z5171 u14 14) u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2785,(R Z5631 u103 103),Z2785,Z2785⟩,⟨Z3741,(R Z6454 u24 24),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4046 u72 72),(R Z6742 u68 68),(R u1 Z37 1)⟩,⟨Z1231,(R (R Z4791 u72 72) u103 103),Z1231,Z1231⟩,⟨Z2208,(R (R Z5298 u107 107) u112 112),Z2208,Z2208⟩,⟨(R u124 Z3029 124),(R (R (R Z5763 u100 100) u103 103) u112 112),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z308,Z4251,(R (R Z6971 u24 24) u92 92),Z308⟩,⟨Z1424,(R (R (R Z4876 u72 72) u103 103) u106 106),Z1424,Z1424⟩,⟨(R u113 Z2506 113),(R Z5426 u112 112),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3339,(R Z5974 u68 68),Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4476 u100 100),(R Z7311 u75 75),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1593 93),(R Z5111 u14 14),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2652 u60 60),(R Z5536 u107 107),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3594,(R (R Z6192 u74 74) u92 92),Z3594,Z3594⟩⟩,⟨⟨Z1042,(R Z4667 u106 106),(R (R Z7637 u24 24) u92 92),Z1042⟩,⟨Z1949,Z5194,Z1949,Z1949⟩,⟨Z2822,(R Z5657 u107 107),Z2822,Z2822⟩,⟨Z3800,(R Z6496 u92 92),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4146 u14 14),(R Z6809 u68 68),(R u1 Z91 1)⟩,⟨(R u29 Z1261 29),(R Z4815 u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2313 109),(R Z5332 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z5794 u103 103),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4296 u112 112),(R Z7055 u75 75),(R Z352 u103 103)⟩,⟨(R u93 Z1488 93),(R (R Z4897 u72 72) u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2523 49),(R Z5456 u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3399,(R Z6014 u68 68),Z3399,Z3399⟩⟩,⟨⟨Z932,(R Z4535 u112 112),(R Z7366 u75 75),Z932⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5132 u14 14) u107 107),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2734,(R (R Z5567 u106 106) u112 112),Z2734,Z2734⟩,⟨Z3644,(R Z6274 u75 75),Z3644,Z3644⟩⟩,⟨⟨(R Z1117 u24 24),(R Z4704 u112 112),(R Z7688 u92 92),(R Z1117 u24 24)⟩,⟨Z1978,Z5223,Z1978,Z1978⟩,⟨(R u64 Z2851 64),(R Z5685 u103 103),(R u64 Z2851 64),(R u64 Z2851 64)⟩,⟨Z3861,Z6540,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4174 u14 14),(R Z6839 u68 68),(R Z163 u12 12)⟩,⟨Z1329,(R Z4836 u72 72),Z1329,Z1329⟩,⟨(R u45 Z2332 45),(R Z5365 u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3254,(R (R Z5824 u103 103) u107 107),Z3254,Z3254⟩⟩,⟨⟨Z525,(R Z4351 u112 112),Z7099,Z525⟩,⟨(R u29 Z1505 29),(R Z5069 u14 14),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2555 113),(R (R Z5489 u106 106) u112 112),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3500,Z6070,Z3500,Z3500⟩⟩,⟨⟨Z971,(R Z4584 u100 100),(R Z7513 u92 92),Z971⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R (R Z5150 u14 14) u100 100) u106 106),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2768,(R Z5600 u103 103),Z2768,Z2768⟩,⟨Z3689,(R Z6406 u92 92),Z3689,Z3689⟩⟩,⟨⟨Z1143,(R (R Z4755 u14 14) u72 72),Z7771,Z1143⟩,⟨Z2032,Z5249,Z2032,Z2032⟩,⟨(R Z2888 u128 128),(R Z5716 u100 100),(R Z2888 u128 128),(R Z2888 u128 128)⟩,⟨(R (R Z3980 u14 14) u72 72),Z6610,(R (R Z3980 u14 14) u72 72),(R (R Z3980 u14 14) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4020 u72 72) u103 103),Z6696,(R u65 Z23 65)⟩,⟨Z1184,(R (R Z4776 u72 72) u103 103),Z1184,Z1184⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),(R Z5279 u107 107),(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,⟨(R u124 Z2983 124),(R Z5742 u107 107),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z290,(R Z4224 u103 103),(R Z6889 u24 24),Z290⟩,⟨Z1386,(R (R Z4859 u72 72) u100 100),Z1386,Z1386⟩,⟨(R (R (R Z2433 u103 103) u107 107) u112 112),(R Z5401 u106 106),(R (R (R Z2433 u103 103) u107 107) u112 112),(R (R (R Z2433 u103 103) u107 107) u112 112)⟩,⟨(R u64 (R Z3286 u60 60) 64),(R Z5864 u112 112),(R u64 (R Z3286 u60 60) 64),(R u64 (R Z3286 u60 60) 64)⟩⟩,⟨⟨Z750,Z4416,Z7146,Z750⟩,⟨(R u29 Z1565 29),(R (R Z5097 u14 14) u112 112),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2613 113),Z5521,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3566,Z6136,Z3566,Z3566⟩⟩,⟨⟨(R Z1010 u24 24),(R (R Z4632 u103 103) u112 112),(R Z7578 u92 92),(R Z1010 u24 24)⟩,⟨(R Z1920 u103 103),(R (R Z5177 u14 14) u106 106),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2796,(R Z5641 u107 107),Z2796,Z2796⟩,⟨Z3761,(R Z6462 u24 24),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4123 u14 14),(R (R Z6766 u68 68) u75 75),(R u1 Z41 1)⟩,⟨Z1238,(R Z4797 u72 72),Z1238,Z1238⟩,⟨(R Z2212 u44 44),(R Z5303 u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3038,(R (R (R Z5769 u100 100) u106 106) u112 112),Z3038,Z3038⟩⟩,⟨⟨Z316,Z4262,(R Z6976 u24 24),Z316⟩,⟨(R u29 Z1469 29),(R (R Z4881 u72 72) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2510 113),(R Z5435 u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3355,(R (R Z5984 u24 24) u68 68),Z3355,Z3355⟩⟩,⟨⟨Z894,Z4498,(R Z7324 u75 75),Z894⟩,⟨Z1606,(R Z5116 u14 14),Z1606,Z1606⟩,⟨Z2661,Z5541,Z2661,Z2661⟩,⟨Z3615,(R Z6214 u74 74),Z3615,Z3615⟩⟩,⟨⟨(R u29 Z1057 29),(R (R Z4675 u107 107) u112 112),(R (R Z7641 u24 24) u92 92),(R u29 Z1057 29)⟩,⟨Z1963,(R Z5200 u103 103),Z1963,Z1963⟩,⟨Z2835,Z5662,Z2835,Z2835⟩,⟨Z3820,(R Z6510 u92 92),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4154 u14 14),(R (R Z6819 u24 24) u68 68),(R u1 Z101 1)⟩,⟨(R u93 Z1292 93),(R (R Z4821 u72 72) u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2317 109),Z5343,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z5801 u106 106),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z366,Z4310,(R Z7060 u75 75),Z366⟩,⟨(R u93 Z1492 93),(R Z5057 u14 14),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2527 49),Z5460,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3430,Z6030,Z3430,Z3430⟩⟩,⟨⟨Z941,Z4540,(R Z7490 u92 92),Z941⟩,⟨Z1736,(R Z5137 u14 14),Z1736,Z1736⟩,⟨Z2744,(R Z5575 u107 107),Z2744,Z2744⟩,⟨Z3654,Z6350,Z3654,Z3654⟩⟩,⟨⟨Z1122,Z4714,(R Z7718 u92 92),Z1122⟩,⟨Z1987,(R Z5230 u112 112),Z1987,Z1987⟩,⟨(R Z2863 u24 24),(R Z5696 u107 107),(R Z2863 u24 24),(R Z2863 u24 24)⟩,⟨Z3874,Z6556,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z4183 u14 14),(R Z6846 u68 68),(R Z167 u12 12)⟩,⟨(R Z1355 u92 92),(R Z4840 u72 72),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2363 109),Z5372,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3258 u128 128),(R (R Z5830 u103 103) u112 112),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z533 u12 12),Z4362,(R (R Z7107 u24 24) u92 92),(R Z533 u12 12)⟩,⟨(R u93 Z1528 93),(R Z5077 u14 14),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2575,(R Z5498 u107 107),Z2575,Z2575⟩,⟨Z3510,Z6084,Z3510,Z3510⟩⟩,⟨⟨Z983,(R Z4592 u103 103),Z7523,Z983⟩,⟨Z1822,(R (R Z5155 u14 14) u100 100),Z1822,Z1822⟩,⟨Z2773,Z5607,Z2773,Z2773⟩,⟨Z3708,Z6420,Z3708,Z3708⟩⟩,⟨⟨Z1148,(R (R Z4759 u14 14) u72 72),Z7789,Z1148⟩,⟨Z2037,Z5256,Z2037,Z2037⟩,⟨(R Z2892 u128 128),(R Z5720 u112 112),(R Z2892 u128 128),(R Z2892 u128 128)⟩,⟨(R Z3988 u72 72),Z6624,(R Z3988 u72 72),(R Z3988 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4031 u72 72) u112 112),(R (R Z6719 u24 24) u68 68),(R u65 Z27 65)⟩,⟨Z1195,(R Z4780 u72 72),Z1195,Z1195⟩,⟨(R u45 Z2096 45),(R (R Z5286 u103 103) u107 107),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R Z2997 u106 106),Z5748,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4235 u112 112),Z6899,(R Z294 u72 72)⟩,⟨(R Z1408 u92 92),(R (R Z4866 u72 72) u100 100),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u49 Z2491 49),(R Z5408 u112 112),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3320,Z5935,Z3320,Z3320⟩⟩,⟨⟨(R u80 Z806 80),Z4427,(R (R Z7203 u24 24) u74 74),(R u80 Z806 80)⟩,⟨(R u29 Z1569 29),(R Z5102 u14 14),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2617 113),(R Z5527 u112 112),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3577,Z6148,Z3577,Z3577⟩⟩,⟨⟨Z1022,(R Z4643 u103 103),(R Z7584 u92 92),Z1022⟩,⟨Z1936,(R (R Z5182 u14 14) u107 107),Z1936,Z1936⟩,⟨Z2806,(R Z5646 u112 112),Z2806,Z2806⟩,⟨Z3765,(R Z6474 u24 24),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4130 u14 14),(R (R Z6794 u24 24) u68 68),(R u1 Z45 1)⟩,⟨(R Z1248 u72 72),(R (R Z4805 u72 72) u103 103),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u45 Z2298 45),Z5309,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 (R u108 Z3081 108) 124),(R (R Z5781 u100 100) u112 112),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨Z323,Z4272,(R Z6986 u92 92),Z323⟩,⟨(R u29 Z1476 29),(R (R Z4887 u72 72) u106 106),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2514 113),Z5442,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3382,(R Z5992 u68 68),Z3382,Z3382⟩⟩,⟨⟨Z907,Z4519,(R (R Z7335 u24 24) u75 75),Z907⟩,⟨(R (R Z1654 u92 92) u128 128),(R (R Z5122 u14 14) u112 112),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u124 Z2672 124),(R Z5554 u112 112),(R u124 Z2672 124),(R u124 Z2672 124)⟩,⟨Z3619,(R Z6244 u75 75),Z3619,Z3619⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4687 u107 107),(R Z7652 u24 24),(R u93 Z1083 93)⟩,⟨Z1969,Z5210,Z1969,Z1969⟩,⟨(R Z2839 u103 103),(R Z5670 u100 100),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3830,(R Z6518 u92 92),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4160 u14 14) u103 103),(R (R Z6824 u24 24) u68 68),(R u65 Z126 65)⟩,⟨Z1309,(R Z4826 u72 72),Z1309,Z1309⟩,⟨(R u109 Z2321 109),Z5352,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3205 u128 128),(R Z5807 u112 112),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4326,Z7082,(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1496 93),(R Z5061 u14 14),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2531 49),(R Z5471 u100 100),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3464,Z6045,Z3464,Z3464⟩⟩,⟨⟨Z957,Z4551,(R Z7502 u24 24),Z957⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5141 u14 14) u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2752,(R Z5580 u112 112),Z2752,Z2752⟩,⟨Z3672,(R Z6360 u92 92),Z3672,Z3672⟩⟩,⟨⟨Z1131,Z4720,Z7737,Z1131⟩,⟨Z1996,Z5236,Z1996,Z1996⟩,⟨Z2872,(R Z5701 u112 112),Z2872,Z2872⟩,⟨Z3879,Z6580,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4188 u14 14),(R Z6853 u68 68),(R u65 Z227 65)⟩,⟨(R (R Z1359 u74 74) u92 92),(R (R Z4844 u72 72) u112 112),(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨Z2382,(R (R Z5377 u100 100) u112 112),Z2382,Z2382⟩,⟨Z3263,(R (R (R Z5838 u106 106) u107 107) u112 112),Z3263,Z3263⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4378,(R Z7112 u24 24),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1532 93),(R (R Z5083 u14 14) u112 112),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2579 49),Z5504,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3530,Z6115,Z3530,Z3530⟩⟩,⟨⟨Z988,(R Z4604 u112 112),Z7542,Z988⟩,⟨Z1830,(R (R Z5160 u14 14) u112 112),Z1830,Z1830⟩,⟨Z2777,(R (R Z5612 u100 100) u112 112),Z2777,Z2777⟩,⟨Z3718,Z6432,Z3718,Z3718⟩⟩,⟨⟨Z1167,(R (R (R Z4763 u14 14) u72 72) u112 112),Z7846,Z1167⟩,⟨Z2041,(R Z5261 u106 106),Z2041,Z2041⟩,⟨(R u113 Z2928 113),(R (R Z5726 u103 103) u107 107),(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨(R Z3996 u72 72),Z6660,(R Z3996 u72 72),(R Z3996 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4008 u72 72),Z6678,(R u1 Z10 1)⟩,⟨(R Z1173 u24 24),(R Z4769 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2047,Z5267,Z2047,Z2047⟩,⟨Z2956,(R (R Z5733 u106 106) u112 112),Z2956,Z2956⟩⟩,⟨⟨Z259,Z4206,(R Z6869 u68 68),Z259⟩,⟨Z1369,(R (R Z4851 u72 72) u103 103),Z1369,Z1369⟩,⟨(R u45 Z2393 45),(R Z5385 u112 112),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 Z3273 64),(R Z5852 u106 106),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4392 u103 103),(R Z7122 u92 92),(R u80 Z712 80)⟩,⟨Z1552,(R Z5089 u14 14),Z1552,Z1552⟩,⟨(R u49 Z2590 49),Z5512,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3538,(R Z6122 u24 24),Z3538,Z3538⟩⟩,⟨⟨Z997,Z4618,(R (R Z7567 u24 24) u92 92),Z997⟩,⟨Z1871,(R (R (R Z5167 u14 14) u103 103) u112 112),Z1871,Z1871⟩,⟨Z2782,Z5623,Z2782,Z2782⟩,⟨Z3735,(R (R Z6450 u24 24) u92 92),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4042 u72 72),(R (R Z6737 u68 68) u92 92),(R u65 Z34 65)⟩,⟨Z1200,(R Z4788 u72 72),Z1200,Z1200⟩,⟨(R Z2159 u44 44),(R (R Z5293 u106 106) u112 112),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3021 u60 60),(R Z5757 u100 100),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z299 u72 72),Z4246,Z6954,(R Z299 u72 72)⟩,⟨Z1414,(R Z4872 u72 72),Z1414,Z1414⟩,⟨(R u49 Z2497 49),Z5419,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3333,(R Z5960 u68 68),Z3333,Z3333⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4470,(R Z7259 u74 74),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),(R (R Z5108 u14 14) u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2649 u60 60),Z5533,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3589,(R Z6184 u74 74),Z3589,Z3589⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R (R Z4655 u106 106) u112 112),(R (R Z7633 u24 24) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z1946,(R Z5189 u14 14),Z1946,Z1946⟩,⟨Z2817,Z5654,Z2817,Z2817⟩,⟨Z3794,(R Z6484 u24 24),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z88,(R Z4138 u14 14),(R Z6801 u68 68),Z88⟩,⟨Z1254,(R Z4811 u72 72),Z1254,Z1254⟩,⟨(R u45 Z2304 45),(R Z5322 u112 112),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z5790 u103 103) u107 107),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4282 u103 103),(R (R Z7041 u24 24) u74 74),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1485 93),(R (R Z4893 u72 72) u107 107),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2519 113),Z5452,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3394,(R Z6008 u68 68),Z3394,Z3394⟩⟩,⟨⟨Z927,(R Z4531 u107 107),(R Z7362 u75 75),Z927⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5128 u14 14) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2719 113),(R Z5562 u103 103),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3637,(R Z6260 u75 75),Z3637,Z3637⟩⟩,⟨⟨Z1105,(R Z4696 u112 112),(R Z7665 u24 24),Z1105⟩,⟨Z1974,Z5220,Z1974,Z1974⟩,⟨(R u64 Z2845 64),Z5678,(R u64 Z2845 64),(R u64 Z2845 64)⟩,⟨Z3855,Z6535,Z3855,Z3855⟩⟩⟩,⟨⟨⟨Z148,(R (R Z4171 u14 14) u112 112),(R (R Z6831 u68 68) u92 92),Z148⟩,⟨Z1323,(R (R Z4832 u72 72) u107 107),Z1323,Z1323⟩,⟨Z2329,Z5361,Z2329,Z2329⟩,⟨Z3211,Z5816,Z3211,Z3211⟩⟩,⟨⟨Z479,(R Z4338 u103 103),Z7089,Z479⟩,⟨(R u29 Z1501 29),(R (R Z5066 u14 14) u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2552 113),(R (R Z5483 u103 103) u112 112),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3495,(R Z6060 u92 92),Z3495,Z3495⟩⟩,⟨⟨Z968,(R (R Z4568 u100 100) u107 107),(R Z7508 u24 24),Z968⟩,⟨(R (R (R Z1812 u100 100) u103 103) u107 107),(R Z5147 u14 14),(R (R (R Z1812 u100 100) u103 103) u107 107),(R (R (R Z1812 u100 100) u103 103) u107 107)⟩,⟨Z2762,(R Z5593 u112 112),Z2762,Z2762⟩,⟨Z3682,(R Z6402 u24 24),Z3682,Z3682⟩⟩,⟨⟨Z1137,(R (R Z4752 u14 14) u72 72),Z7755,Z1137⟩,⟨Z2003,Z5245,Z2003,Z2003⟩,⟨Z2882,(R (R Z5712 u100 100) u112 112),Z2882,Z2882⟩,⟨Z3888,Z6596,Z3888,Z3888⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4016 u72 72),Z6683,(R u65 Z20 65)⟩,⟨Z1179,(R Z4773 u72 72),Z1179,Z1179⟩,⟨Z2053,(R Z5275 u100 100),Z2053,Z2053⟩,⟨(R u124 Z2973 124),(R (R Z5738 u107 107) u112 112),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z270,(R Z4216 u100 100),(R Z6885 u75 75),Z270⟩,⟨Z1381,(R Z4855 u72 72),Z1381,Z1381⟩,⟨(R u45 Z2397 45),(R (R Z5392 u103 103) u112 112),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u64 Z3280 64),(R Z5858 u107 107),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4404 u112 112),Z7129,(R Z746 u16 16)⟩,⟨(R u29 Z1556 29),(R (R Z5094 u14 14) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2604 113),Z5517,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3543,(R Z6128 u92 92),Z3543,Z3543⟩⟩,⟨⟨Z1004,(R (R Z4628 u103 103) u107 107),(R Z7573 u24 24),Z1004⟩,⟨Z1894,(R (R (R Z5173 u14 14) u106 106) u112 112),Z1894,Z1894⟩,⟨Z2786,(R Z5636 u106 106),Z2786,Z2786⟩,⟨Z3756,(R Z6456 u24 24),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4047 u72 72),(R Z6743 u68 68),(R u1 Z38 1)⟩,⟨Z1232,(R (R Z4792 u72 72) u106 106),Z1232,Z1232⟩,⟨Z2209,(R Z5299 u107 107),Z2209,Z2209⟩,⟨(R u124 Z3030 124),(R (R Z5764 u100 100) u103 103),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z309,Z4252,(R Z6972 u24 24),Z309⟩,⟨(R (R Z1437 u12 12) u60 60),(R (R (R Z4877 u72 72) u103 103) u107 107),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u113 Z2507 113),Z5430,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3341,(R Z5978 u68 68),Z3341,Z3341⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4492 u107 107),(R Z7312 u75 75),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1594 93),(R Z5113 u14 14),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2653 u60 60),(R Z5537 u112 112),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3595,(R Z6196 u74 74),Z3595,Z3595⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4668 u106 106),(R (R Z7638 u24 24) u92 92),(R u29 Z1044 29)⟩,⟨Z1950,Z5196,Z1950,Z1950⟩,⟨Z2828,(R Z5658 u112 112),Z2828,Z2828⟩,⟨Z3811,(R Z6500 u92 92),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4147 u14 14),(R Z6810 u68 68),(R u1 Z92 1)⟩,⟨(R u93 Z1281 93),(R Z4817 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2314 109),(R Z5335 u112 112),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z5795 u103 103),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z354,Z4298,(R (R Z7056 u24 24) u75 75),Z354⟩,⟨(R u93 Z1489 93),(R Z4899 u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2524 49),(R Z5457 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3417,(R Z6016 u68 68),Z3417,Z3417⟩⟩,⟨⟨Z933,(R Z4536 u112 112),(R Z7368 u75 75),Z933⟩,⟨Z1712,(R (R Z5133 u14 14) u112 112),Z1712,Z1712⟩,⟨Z2736,(R Z5570 u106 106),Z2736,Z2736⟩,⟨Z3645,(R Z6276 u75 75),Z3645,Z3645⟩⟩,⟨⟨(R Z1118 u24 24),(R Z4706 u112 112),(R Z7689 u92 92),(R Z1118 u24 24)⟩,⟨Z1980,Z5224,Z1980,Z1980⟩,⟨Z2852,(R (R Z5688 u106 106) u112 112),Z2852,Z2852⟩,⟨Z3866,Z6548,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z164,(R Z4175 u14 14),(R Z6840 u68 68),Z164⟩,⟨Z1342,(R Z4837 u72 72),Z1342,Z1342⟩,⟨(R u45 Z2334 45),(R Z5368 u112 112),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3255,(R (R Z5826 u103 103) u107 107),Z3255,Z3255⟩⟩,⟨⟨Z528,(R Z4352 u112 112),Z7101,Z528⟩,⟨(R u29 Z1507 29),(R Z5071 u14 14),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2556 113),(R Z5493 u106 106),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3503,Z6072,Z3503,Z3503⟩⟩,⟨⟨Z979,(R Z4588 u100 100),(R Z7514 u92 92),Z979⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R (R Z5151 u14 14) u100 100) u107 107),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2769,(R Z5603 u112 112),Z2769,Z2769⟩,⟨Z3690,(R Z6408 u92 92),Z3690,Z3690⟩⟩,⟨⟨Z1145,(R (R Z4756 u14 14) u72 72),Z7783,Z1145⟩,⟨Z2033,(R Z5250 u103 103),Z2033,Z2033⟩,⟨Z2889,(R Z5717 u103 103),Z2889,Z2889⟩,⟨(R Z3982 u72 72),Z6612,(R Z3982 u72 72),(R Z3982 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4027 u72 72) u107 107),Z6704,(R u65 Z24 65)⟩,⟨Z1186,(R (R Z4777 u72 72) u106 106),Z1186,Z1186⟩,⟨(R (R (R (R Z2081 u72 72) u100 100) u103 103) u112 112),(R Z5280 u112 112),(R (R (R (R Z2081 u72 72) u100 100) u103 103) u112 112),(R (R (R (R Z2081 u72 72) u100 100) u103 103) u112 112)⟩,⟨(R u124 Z2985 124),(R Z5743 u112 112),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z291,(R Z4231 u107 107),(R Z6890 u92 92),Z291⟩,⟨Z1401,(R (R (R Z4860 u72 72) u100 100) u103 103),Z1401,Z1401⟩,⟨(R u64 Z2449 64),(R (R Z5403 u107 107) u112 112),(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3317,(R Z5865 u112 112),Z3317,Z3317⟩⟩,⟨⟨(R u80 Z758 80),Z4418,Z7149,(R u80 Z758 80)⟩,⟨(R u29 Z1566 29),(R Z5098 u14 14),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2614 113),Z5523,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3572,Z6138,Z3572,Z3572⟩⟩,⟨⟨(R Z1012 u24 24),(R Z4635 u103 103),(R Z7580 u92 92),(R Z1012 u24 24)⟩,⟨Z1924,(R (R (R Z5178 u14 14) u107 107) u112 112),Z1924,Z1924⟩,⟨Z2797,(R Z5642 u107 107),Z2797,Z2797⟩,⟨Z3762,(R Z6464 u24 24),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4124 u14 14),(R (R Z6770 u68 68) u75 75),(R u1 Z42 1)⟩,⟨Z1240,(R Z4800 u72 72),Z1240,Z1240⟩,⟨(R Z2214 u44 44),(R Z5305 u112 112),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3043,(R (R (R Z5774 u100 100) u107 107) u112 112),Z3043,Z3043⟩⟩,⟨⟨Z320,Z4266,(R Z6977 u24 24),Z320⟩,⟨(R u29 Z1470 29),(R (R Z4882 u72 72) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2511 113),(R Z5437 u107 107),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3357,(R (R Z5986 u68 68) u92 92),Z3357,Z3357⟩⟩,⟨⟨Z896,Z4506,(R Z7327 u75 75),Z896⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5118 u14 14),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u124 Z2663 124),(R (R Z5546 u100 100) u112 112),(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3616,(R Z6216 u74 74),Z3616,Z3616⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4676 u107 107) u112 112),(R Z7643 u24 24),(R u93 Z1070 93)⟩,⟨Z1964,(R Z5203 u112 112),Z1964,Z1964⟩,⟨(R Z2836 u103 103),(R (R Z5666 u100 100) u107 107),(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z3823,(R Z6512 u92 92),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4156 u14 14),(R (R Z6820 u24 24) u68 68),(R u1 Z102 1)⟩,⟨(R u93 Z1293 93),(R Z4822 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2318 109),(R Z5347 u112 112),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3158,(R (R Z5802 u107 107) u112 112),Z3158,Z3158⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4312,(R Z7062 u75 75),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1493 93),(R Z5058 u14 14),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2528 49),Z5462,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3460,Z6032,Z3460,Z3460⟩⟩,⟨⟨Z942,Z4546,Z7493,Z942⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z5138 u14 14) u100 100),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨Z2748,(R Z5576 u107 107),Z2748,Z2748⟩,⟨Z3656,Z6352,Z3656,Z3656⟩⟩,⟨⟨Z1124,Z4716,(R Z7725 u92 92),Z1124⟩,⟨Z1989,Z5231,Z1989,Z1989⟩,⟨Z2867,(R Z5697 u107 107),Z2867,Z2867⟩,⟨Z3875,Z6560,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z194,(R Z4185 u14 14),(R Z6848 u68 68),Z194⟩,⟨(R (R Z1356 u74 74) u92 92),(R (R Z4841 u72 72) u103 103),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u109 Z2364 109),(R Z5373 u100 100),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3259 u128 128),(R (R Z5831 u103 103) u112 112),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z536 u12 12),Z4364,(R Z7108 u24 24),(R Z536 u12 12)⟩,⟨(R u93 Z1529 93),(R (R Z5078 u14 14) u100 100),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2576 49),(R Z5499 u112 112),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3512,Z6092,Z3512,Z3512⟩⟩,⟨⟨Z984,(R Z4595 u106 106),Z7531,Z984⟩,⟨Z1824,(R (R Z5156 u14 14) u100 100),Z1824,Z1824⟩,⟨Z2774,(R (R Z5609 u100 100) u103 103),Z2774,Z2774⟩,⟨Z3710,Z6426,Z3710,Z3710⟩⟩,⟨⟨Z1161,(R (R (R Z4760 u14 14) u72 72) u103 103),Z7810,Z1161⟩,⟨Z2038,(R Z5258 u100 100),Z2038,Z2038⟩,⟨(R u49 Z2895 49),Z5721,(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨(R Z3990 u72 72),Z6654,(R Z3990 u72 72),(R Z3990 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4032 u72 72) u112 112),(R (R Z6732 u68 68) u75 75),(R u65 Z28 65)⟩,⟨Z1196,(R Z4782 u72 72),Z1196,Z1196⟩,⟨(R (R Z2133 u106 106) u107 107),(R (R Z5287 u103 103) u112 112),(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨Z2999,Z5749,Z2999,Z2999⟩⟩,⟨⟨(R Z295 u72 72),(R Z4236 u112 112),(R Z6909 u74 74),(R Z295 u72 72)⟩,⟨(R (R Z1409 u75 75) u92 92),(R (R Z4867 u72 72) u100 100),(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u49 Z2492 49),(R Z5410 u112 112),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3321,Z5942,Z3321,Z3321⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4449 u112 112),(R Z7207 u74 74),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1580 93),(R Z5103 u14 14),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2626,Z5528,Z2626,Z2626⟩,⟨Z3579,Z6150,Z3579,Z3579⟩⟩,⟨⟨Z1028,(R Z4644 u103 103),(R Z7585 u92 92),Z1028⟩,⟨Z1937,(R (R Z5183 u14 14) u112 112),Z1937,Z1937⟩,⟨Z2807,Z5648,Z2807,Z2807⟩,⟨Z3767,(R Z6476 u24 24),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4131 u14 14),(R (R Z6795 u68 68) u92 92),(R u65 Z67 65)⟩,⟨(R Z1250 u72 72),(R (R Z4806 u72 72) u106 106),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u45 Z2299 45),Z5312,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 (R u108 Z3086 108) 124),(R (R Z5782 u100 100) u112 112),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z340,(R Z4274 u100 100),(R Z6988 u92 92),Z340⟩,⟨(R u29 Z1477 29),(R (R Z4888 u72 72) u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2515 113),Z5443,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3384,(R Z5996 u68 68),Z3384,Z3384⟩⟩,⟨⟨Z920,Z4520,(R (R Z7341 u24 24) u75 75),Z920⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5123 u14 14),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2677 u100 100),Z5557,(R Z2677 u100 100),(R Z2677 u100 100)⟩,⟨Z3620,(R (R Z6246 u24 24) u75 75),Z3620,Z3620⟩⟩,⟨⟨Z1091,(R Z4688 u107 107),(R Z7654 u24 24),Z1091⟩,⟨Z1970,Z5211,Z1970,Z1970⟩,⟨Z2840,(R Z5671 u100 100),Z2840,Z2840⟩,⟨Z3837,(R Z6520 u92 92),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4163 u14 14) u106 106),(R (R Z6825 u24 24) u68 68),(R u65 Z127 65)⟩,⟨Z1310,(R Z4827 u72 72),Z1310,Z1310⟩,⟨(R u109 Z2324 109),(R Z5353 u100 100),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3206 u128 128),(R Z5809 u112 112),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4328,(R Z7083 u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1497 93),(R Z5062 u14 14),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2532 49),(R Z5472 u100 100),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3465,Z6048,Z3465,Z3465⟩⟩,⟨⟨Z959,Z4552,(R Z7503 u24 24),Z959⟩,⟨Z1770,(R (R Z5142 u14 14) u107 107),Z1770,Z1770⟩,⟨Z2754,Z5582,Z2754,Z2754⟩,⟨Z3675,Z6372,Z3675,Z3675⟩⟩,⟨⟨Z1132,Z4730,Z7738,Z1132⟩,⟨Z1998,Z5238,Z1998,Z1998⟩,⟨Z2873,Z5703,Z2873,Z2873⟩,⟨Z3881,Z6582,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4190,(R Z6854 u68 68),(R u65 Z232 65)⟩,⟨Z1360,(R Z4845 u72 72),Z1360,Z1360⟩,⟨(R u45 Z2383 45),(R Z5378 u100 100),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 Z3266 64),(R (R Z5845 u106 106) u112 112),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4379,(R Z7114 u24 24),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1533 93),(R Z5084 u14 14),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2586 49),Z5505,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3531,Z6116,Z3531,Z3531⟩⟩,⟨⟨Z989,Z4606,Z7543,Z989⟩,⟨Z1831,(R Z5161 u14 14),Z1831,Z1831⟩,⟨Z2778,(R Z5617 u103 103),Z2778,Z2778⟩,⟨Z3719,Z6436,Z3719,Z3719⟩⟩,⟨⟨(R Z1169 u24 24),(R (R Z4764 u14 14) u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2043,(R Z5262 u107 107),Z2043,Z2043⟩,⟨(R u113 Z2933 113),(R (R Z5727 u103 103) u112 112),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨(R Z3998 u72 72),Z6664,(R Z3998 u72 72),(R Z3998 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4009 u72 72) u100 100),Z6680,(R u1 Z11 1)⟩,⟨Z1174,(R Z4770 u72 72),Z1174,Z1174⟩,⟨Z2048,(R Z5268 u100 100),Z2048,Z2048⟩,⟨Z2965,(R Z5734 u106 106),Z2965,Z2965⟩⟩,⟨⟨Z260,Z4210,(R Z6870 u68 68),Z260⟩,⟨Z1370,(R (R Z4852 u72 72) u106 106),Z1370,Z1370⟩,⟨(R u45 Z2394 45),Z5386,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u64 Z3274 64),(R (R Z5853 u107 107) u112 112),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R Z722 u74 74),(R Z4399 u107 107),(R Z7123 u92 92),(R Z722 u74 74)⟩,⟨Z1553,(R Z5090 u14 14),Z1553,Z1553⟩,⟨(R u49 Z2591 49),(R Z5513 u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3539,(R Z6123 u24 24),Z3539,Z3539⟩⟩,⟨⟨Z998,Z4619,(R Z7569 u24 24),Z998⟩,⟨(R u45 Z1873 45),(R (R Z5168 u14 14) u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2783,(R (R Z5627 u103 103) u112 112),Z2783,Z2783⟩,⟨Z3737,(R (R Z6451 u24 24) u92 92),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z35,(R Z4043 u72 72),(R Z6738 u68 68),Z35⟩,⟨Z1228,(R (R Z4789 u72 72) u100 100),Z1228,Z1228⟩,⟨Z2161,(R Z5296 u106 106),Z2161,Z2161⟩,⟨(R Z3023 u60 60),(R Z5759 u100 100),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z300,Z4247,(R Z6959 u24 24),Z300⟩,⟨Z1415,(R Z4874 u72 72),Z1415,Z1415⟩,⟨(R u49 Z2498 49),Z5420,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3335,(R (R Z5964 u68 68) u74 74),Z3335,Z3335⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4471,(R Z7285 u74 74),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1591 93),(R (R Z5109 u14 14) u107 107),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2650 u60 60),(R Z5534 u103 103),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3591,(R (R Z6186 u24 24) u74 74),Z3591,Z3591⟩⟩,⟨⟨(R (R Z1040 u68 68) u92 92),(R (R Z4656 u106 106) u112 112),(R (R Z7634 u24 24) u92 92),(R (R Z1040 u68 68) u92 92)⟩,⟨Z1947,(R Z5192 u14 14),Z1947,Z1947⟩,⟨Z2818,(R Z5655 u103 103),Z2818,Z2818⟩,⟨Z3797,(R Z6486 u24 24),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4142 u14 14),(R (R Z6806 u24 24) u68 68),(R u1 Z89 1)⟩,⟨(R u29 Z1255 29),(R Z4812 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2306 45),Z5329,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z5791 u103 103) u112 112),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4284 u103 103),(R Z7045 u74 74),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1486 93),(R (R Z4894 u72 72) u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2521 113),(R Z5454 u100 100),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3395,(R Z6010 u68 68),Z3395,Z3395⟩⟩,⟨⟨Z930,(R Z4533 u112 112),(R Z7364 u75 75),Z930⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5129 u14 14),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2720 113),(R Z5564 u103 103),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3641,(R Z6264 u75 75),Z3641,Z3641⟩⟩,⟨⟨Z1114,(R Z4702 u112 112),(R Z7674 u24 24),Z1114⟩,⟨Z1975,Z5221,Z1975,Z1975⟩,⟨Z2846,(R (R Z5682 u103 103) u112 112),Z2846,Z2846⟩,⟨Z3856,Z6536,Z3856,Z3856⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4172 u14 14) u112 112),(R (R Z6833 u68 68) u92 92),Z160⟩,⟨Z1327,(R (R Z4833 u72 72) u112 112),Z1327,Z1327⟩,⟨(R u45 Z2330 45),Z5362,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3216 64),(R (R (R Z5818 u103 103) u106 106) u112 112),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R Z4340 u103 103),(R Z7095 u24 24),(R (R Z480 u12 12) u14 14)⟩,⟨(R u29 Z1502 29),(R (R Z5067 u14 14) u107 107),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2553 113),(R Z5486 u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3496,Z6064,Z3496,Z3496⟩⟩,⟨⟨Z969,(R (R Z4572 u100 100) u112 112),(R Z7509 u24 24),Z969⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R Z5148 u14 14) u100 100),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨Z2763,Z5596,Z2763,Z2763⟩,⟨Z3684,(R Z6404 u24 24),Z3684,Z3684⟩⟩,⟨⟨Z1140,(R (R Z4753 u14 14) u72 72),Z7761,Z1140⟩,⟨Z2030,Z5246,Z2030,Z2030⟩,⟨Z2885,(R Z5713 u100 100),Z2885,Z2885⟩,⟨(R (R Z3978 u14 14) u72 72),Z6606,(R (R Z3978 u14 14) u72 72),(R (R Z3978 u14 14) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4018 u72 72) u103 103),Z6684,(R u65 Z21 65)⟩,⟨Z1180,(R (R Z4774 u72 72) u100 100),Z1180,Z1180⟩,⟨(R (R (R (R Z2078 u72 72) u100 100) u103 103) u112 112),(R Z5277 u103 103),(R (R (R (R Z2078 u72 72) u100 100) u103 103) u112 112),(R (R (R (R Z2078 u72 72) u100 100) u103 103) u112 112)⟩,⟨(R u124 Z2976 124),(R Z5739 u107 107),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z281,Z4219,Z6887,Z281⟩,⟨Z1382,(R Z4857 u72 72),Z1382,Z1382⟩,⟨(R u45 Z2398 45),(R Z5393 u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u64 Z3284 64),(R Z5859 u107 107),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4406,Z7137,(R Z747 u16 16)⟩,⟨(R u29 Z1557 29),(R (R Z5095 u14 14) u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2605 113),Z5519,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3563,Z6132,Z3563,Z3563⟩⟩,⟨⟨Z1005,(R (R Z4630 u103 103) u112 112),(R Z7575 u24 24),Z1005⟩,⟨(R u109 Z1905 109),(R (R Z5174 u14 14) u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2787,(R Z5637 u106 106),Z2787,Z2787⟩,⟨Z3758,(R Z6458 u24 24),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4048 u72 72),(R Z6745 u68 68),(R u1 Z39 1)⟩,⟨Z1234,(R (R Z4794 u72 72) u112 112),Z1234,Z1234⟩,⟨(R Z2210 u44 44),(R Z5301 u107 107),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z3032 124),(R (R Z5766 u100 100) u103 103),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z310,Z4254,(R Z6973 u24 24),Z310⟩,⟨(R (R Z1438 u12 12) u60 60),(R (R (R Z4878 u72 72) u103 103) u112 112),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u113 Z2508 113),Z5432,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3351,(R Z5980 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4494 u112 112),(R (R Z7320 u24 24) u75 75),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1595 93),(R Z5114 u14 14),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2654 u60 60),Z5538,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3613,(R Z6204 u74 74),Z3613,Z3613⟩⟩,⟨⟨(R u29 Z1051 29),(R Z4671 u106 106),(R (R Z7639 u24 24) u92 92),(R u29 Z1051 29)⟩,⟨Z1960,Z5197,Z1960,Z1960⟩,⟨Z2831,Z5659,Z2831,Z2831⟩,⟨Z3813,(R Z6502 u92 92),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4148 u14 14),(R Z6812 u68 68),(R u1 Z99 1)⟩,⟨(R u93 Z1286 93),(R (R Z4818 u72 72) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2315 109),Z5338,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z5798 u106 106),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z357,Z4306,(R (R Z7057 u75 75) u92 92),Z357⟩,⟨(R u93 Z1490 93),(R Z4900 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2525 49),(R Z5458 u107 107),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3422,(R Z6020 u68 68),Z3422,Z3422⟩⟩,⟨⟨Z934,Z4538,(R Z7390 u75 75),Z934⟩,⟨Z1723,(R Z5134 u14 14),Z1723,Z1723⟩,⟨Z2742,(R (R Z5572 u107 107) u112 112),Z2742,Z2742⟩,⟨Z3649,(R Z6280 u75 75),Z3649,Z3649⟩⟩,⟨⟨(R Z1119 u24 24),(R Z4707 u112 112),(R Z7691 u92 92),(R Z1119 u24 24)⟩,⟨Z1983,(R Z5227 u103 103),Z1983,Z1983⟩,⟨(R u64 Z2854 64),(R Z5691 u106 106),(R u64 Z2854 64),(R u64 Z2854 64)⟩,⟨Z3868,Z6550,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4176 u14 14),(R Z6842 u68 68),(R Z165 u12 12)⟩,⟨Z1351,(R Z4838 u72 72),Z1351,Z1351⟩,⟨(R u45 Z2335 45),Z5369,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3256,(R (R Z5827 u103 103) u107 107),Z3256,Z3256⟩⟩,⟨⟨Z531,Z4354,Z7102,Z531⟩,⟨(R u29 Z1509 29),(R Z5072 u14 14),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2557 113),(R (R Z5494 u107 107) u112 112),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3505,Z6080,Z3505,Z3505⟩⟩,⟨⟨Z980,(R Z4590 u103 103),(R Z7516 u92 92),Z980⟩,⟨Z1819,(R (R (R Z5152 u14 14) u100 100) u112 112),Z1819,Z1819⟩,⟨Z2771,Z5604,Z2771,Z2771⟩,⟨Z3691,Z6412,Z3691,Z3691⟩⟩,⟨⟨Z1146,(R (R Z4757 u14 14) u72 72),Z7784,Z1146⟩,⟨Z2034,(R Z5253 u112 112),Z2034,Z2034⟩,⟨(R Z2890 u128 128),(R Z5718 u106 106),(R Z2890 u128 128),(R Z2890 u128 128)⟩,⟨(R Z3984 u72 72),Z6616,(R Z3984 u72 72),(R Z3984 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4028 u72 72) u107 107),(R Z6713 u68 68),(R u65 Z25 65)⟩,⟨Z1190,(R (R Z4778 u72 72) u107 107),Z1190,Z1190⟩,⟨(R (R (R Z2082 u72 72) u100 100) u112 112),Z5283,(R (R (R Z2082 u72 72) u100 100) u112 112),(R (R (R Z2082 u72 72) u100 100) u112 112)⟩,⟨(R u124 Z2987 124),(R Z5745 u112 112),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z292,(R Z4232 u107 107),Z6892,Z292⟩,⟨Z1404,(R (R (R Z4863 u72 72) u100 100) u112 112),Z1404,Z1404⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z5406 u107 107),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3318,(R Z5868 u112 112),Z3318,Z3318⟩⟩,⟨⟨(R Z776 u75 75),Z4422,Z7150,(R Z776 u75 75)⟩,⟨(R u29 Z1567 29),(R Z5100 u14 14),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2615 113),(R Z5524 u103 103),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3574,Z6140,Z3574,Z3574⟩⟩,⟨⟨Z1016,(R Z4636 u103 103),(R Z7582 u92 92),Z1016⟩,⟨Z1930,(R (R Z5179 u14 14) u107 107),Z1930,Z1930⟩,⟨Z2803,(R Z5643 u112 112),Z2803,Z2803⟩,⟨Z3763,(R Z6470 u24 24),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4126 u14 14),(R (R Z6771 u68 68) u75 75),(R u1 Z43 1)⟩,⟨Z1242,(R Z4801 u72 72),Z1242,Z1242⟩,⟨Z2215,(R Z5306 u112 112),Z2215,Z2215⟩,⟨(R Z3051 u107 107),(R (R Z5778 u100 100) u107 107),(R Z3051 u107 107),(R Z3051 u107 107)⟩⟩,⟨⟨Z321,Z4268,(R Z6980 u24 24),Z321⟩,⟨(R u29 Z1473 29),(R (R (R Z4884 u72 72) u106 106) u112 112),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2512 113),(R Z5438 u112 112),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3359,(R (R Z5988 u68 68) u92 92),Z3359,Z3359⟩⟩,⟨⟨Z904,Z4510,(R (R (R Z7332 u24 24) u75 75) u92 92),Z904⟩,⟨(R u80 Z1640 80),(R (R Z5119 u14 14) u103 103),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u124 Z2665 124),(R Z5549 u100 100),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3617,(R Z6224 u74 74),Z3617,Z3617⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4679 u107 107),(R Z7644 u24 24),(R u93 Z1076 93)⟩,⟨Z1966,Z5206,Z1966,Z1966⟩,⟨(R Z2837 u103 103),(R (R Z5667 u100 100) u112 112),(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨Z3824,(R Z6514 u92 92),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4158 u14 14) u103 103),(R (R Z6821 u24 24) u68 68),(R u1 Z103 1)⟩,⟨Z1304,(R Z4824 u72 72),Z1304,Z1304⟩,⟨(R u109 Z2319 109),Z5350,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3169 64),(R Z5805 u107 107),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z376 u24 24),Z4314,(R Z7064 u75 75),(R Z376 u24 24)⟩,⟨(R u93 Z1494 93),(R Z5059 u14 14),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2529 49),Z5463,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3462,(R Z6036 u74 74),Z3462,Z3462⟩⟩,⟨⟨Z943,Z4548,Z7495,Z943⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5139 u14 14),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2749,(R Z5577 u112 112),Z2749,Z2749⟩,⟨Z3665,(R Z6354 u24 24),Z3665,Z3665⟩⟩,⟨⟨Z1125,Z4718,Z7733,Z1125⟩,⟨Z1990,Z5233,Z1990,Z1990⟩,⟨Z2869,(R Z5698 u112 112),Z2869,Z2869⟩,⟨Z3876,Z6564,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4186 u14 14),(R Z6850 u68 68),(R u1 Z195 1)⟩,⟨(R (R Z1357 u74 74) u92 92),(R (R Z4842 u72 72) u106 106),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u109 Z2365 109),(R (R Z5374 u100 100) u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3260 u128 128),(R Z5833 u103 103),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z618,Z4366,(R Z7109 u24 24),Z618⟩,⟨(R u93 Z1530 93),(R (R Z5080 u14 14) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2577 49),(R Z5501 u112 112),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3527,(R Z6108 u75 75),Z3527,Z3527⟩⟩,⟨⟨Z985,(R Z4599 u107 107),Z7540,Z985⟩,⟨Z1825,(R (R Z5158 u14 14) u106 106),Z1825,Z1825⟩,⟨Z2775,(R (R Z5610 u100 100) u106 106),Z2775,Z2775⟩,⟨Z3712,Z6428,Z3712,Z3712⟩⟩,⟨⟨Z1164,(R (R (R Z4761 u14 14) u72 72) u106 106),Z7835,Z1164⟩,⟨Z2039,Z5259,Z2039,Z2039⟩,⟨Z2916,Z5723,Z2916,Z2916⟩,⟨(R Z3992 u72 72),Z6656,(R Z3992 u72 72),(R Z3992 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4034 u72 72),(R Z6734 u68 68),(R u65 Z29 65)⟩,⟨Z1197,(R Z4783 u72 72),Z1197,Z1197⟩,⟨Z2156,(R Z5288 u103 103),Z2156,Z2156⟩,⟨Z3012,Z5752,Z3012,Z3012⟩⟩,⟨⟨(R Z296 u72 72),Z4238,Z6946,(R Z296 u72 72)⟩,⟨(R (R Z1410 u75 75) u92 92),(R (R Z4868 u72 72) u103 103),(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u49 Z2493 49),(R Z5411 u112 112),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3324,(R Z5954 u68 68),Z3324,Z3324⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z4451 u112 112),(R (R Z7216 u74 74) u92 92),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u93 Z1581 93),(R Z5104 u14 14),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2628,Z5530,Z2628,Z2628⟩,⟨Z3581,Z6152,Z3581,Z3581⟩⟩,⟨⟨(R (R Z1036 u68 68) u92 92),(R Z4648 u103 103),Z7588,(R (R Z1036 u68 68) u92 92)⟩,⟨Z1940,(R (R Z5185 u14 14) u112 112),Z1940,Z1940⟩,⟨Z2808,Z5649,Z2808,Z2808⟩,⟨Z3773,(R Z6478 u24 24),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4134 u14 14),(R Z6797 u68 68),(R u65 Z68 65)⟩,⟨(R Z1251 u72 72),(R (R Z4807 u72 72) u107 107),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u45 Z2300 45),(R Z5317 u100 100),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 (R u108 Z3092 108) 124),(R Z5784 u100 100),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨Z343,(R Z4276 u100 100),Z6993,Z343⟩,⟨(R u29 Z1480 29),(R (R (R Z4889 u72 72) u107 107) u112 112),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u113 Z2516 113),(R Z5446 u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3385,(R Z5998 u68 68),Z3385,Z3385⟩⟩,⟨⟨Z922,(R Z4522 u103 103),(R (R Z7344 u75 75) u92 92),Z922⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5125 u14 14),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2682 49),Z5558,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3632,(R (R Z6248 u24 24) u75 75),Z3632,Z3632⟩⟩,⟨⟨Z1095,(R Z4692 u107 107),(R Z7658 u24 24),Z1095⟩,⟨Z1971,Z5213,Z1971,Z1971⟩,⟨Z2841,(R Z5672 u103 103),Z2841,Z2841⟩,⟨Z3843,(R Z6524 u92 92),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4167 u14 14) u107 107),(R (R Z6826 u24 24) u68 68),(R u65 Z130 65)⟩,⟨Z1316,(R (R Z4828 u72 72) u100 100),Z1316,Z1316⟩,⟨(R u109 Z2325 109),Z5354,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3207 u128 128),(R Z5810 u112 112),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4332 u100 100),(R Z7084 u92 92),(R u1 Z408 1)⟩,⟨(R u93 Z1498 93),(R (R Z5063 u14 14) u100 100),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2549 113),(R Z5476 u112 112),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3467,Z6052,Z3467,Z3467⟩⟩,⟨⟨Z960,(R Z4554 u100 100),(R Z7504 u24 24),Z960⟩,⟨Z1787,(R (R Z5143 u14 14) u112 112),Z1787,Z1787⟩,⟨Z2757,Z5583,Z2757,Z2757⟩,⟨Z3677,Z6378,Z3677,Z3677⟩⟩,⟨⟨Z1133,Z4731,Z7739,Z1133⟩,⟨Z1999,(R Z5239 u103 103),Z1999,Z1999⟩,⟨Z2876,Z5704,Z2876,Z2876⟩,⟨Z3884,Z6584,Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z247,Z4194,(R Z6857 u68 68),Z247⟩,⟨Z1362,(R Z4847 u72 72),Z1362,Z1362⟩,⟨(R u45 Z2384 45),(R Z5380 u100 100),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u64 Z3267 64),(R (R Z5846 u106 106) u112 112),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4380,(R Z7118 u92 92),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1534 93),(R Z5086 u14 14),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2587 49),Z5508,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3533,Z6118,Z3533,Z3533⟩⟩,⟨⟨Z991,Z4608,Z7544,Z991⟩,⟨Z1834,(R Z5163 u14 14),Z1834,Z1834⟩,⟨Z2779,(R Z5618 u106 106),Z2779,Z2779⟩,⟨Z3721,Z6440,Z3721,Z3721⟩⟩,⟨⟨(R Z1170 u24 24),(R (R Z4766 u14 14) u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2044,(R Z5263 u112 112),Z2044,Z2044⟩,⟨(R u113 Z2934 113),(R Z5728 u103 103),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨(R Z4002 u72 72),Z6668,(R Z4002 u72 72),(R Z4002 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4012 u72 72) u100 100),Z6681,(R u1 Z18 1)⟩,⟨Z1177,(R Z4771 u72 72),Z1177,Z1177⟩,⟨Z2049,(R (R Z5269 u100 100) u103 103),Z2049,Z2049⟩,⟨Z2966,(R Z5736 u106 106),Z2966,Z2966⟩⟩,⟨⟨Z263,Z4211,(R Z6872 u68 68),Z263⟩,⟨Z1374,(R (R Z4853 u72 72) u107 107),Z1374,Z1374⟩,⟨(R u45 Z2395 45),Z5388,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3278 64),(R (R Z5855 u107 107) u112 112),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z724,(R Z4402 u112 112),(R Z7124 u92 92),Z724⟩,⟨(R u29 Z1554 29),(R Z5091 u14 14),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2602 113),(R Z5515 u107 107),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3540,(R Z6125 u92 92),Z3540,Z3540⟩⟩,⟨⟨Z999,Z4620,(R Z7570 u24 24),Z999⟩,⟨(R u45 Z1880 45),(R (R Z5170 u14 14) u103 103),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2784,(R Z5630 u103 103),Z2784,Z2784⟩,⟨Z3738,(R (R Z6452 u24 24) u92 92),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4044 u72 72),(R Z6740 u68 68),(R u1 Z36 1)⟩,⟨Z1229,(R Z4790 u72 72),Z1229,Z1229⟩,⟨Z2205,(R Z5297 u106 106),Z2205,Z2205⟩,⟨(R u124 Z3026 124),(R Z5760 u100 100),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z302,Z4248,(R Z6960 u92 92),Z302⟩,⟨Z1418,(R Z4875 u72 72),Z1418,Z1418⟩,⟨(R u49 Z2505 49),(R Z5425 u107 107),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3337,(R (R Z5968 u68 68) u75 75),Z3337,Z3337⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4472,(R (R Z7308 u24 24) u75 75),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1592 93),(R (R Z5110 u14 14) u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2651,(R Z5535 u106 106),Z2651,Z2651⟩,⟨Z3593,(R (R Z6188 u24 24) u74 74),Z3593,Z3593⟩⟩,⟨⟨(R (R Z1041 u68 68) u92 92),(R Z4659 u106 106),(R (R Z7635 u24 24) u92 92),(R (R Z1041 u68 68) u92 92)⟩,⟨Z1948,Z5193,Z1948,Z1948⟩,⟨Z2820,(R Z5656 u106 106),Z2820,Z2820⟩,⟨Z3799,(R Z6488 u24 24),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4143 u14 14),(R (R Z6807 u68 68) u92 92),(R u1 Z90 1)⟩,⟨(R u29 Z1260 29),(R Z4814 u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u45 Z2312 45),(R Z5330 u100 100),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z5792 u103 103),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4294 u112 112),(R Z7054 u75 75),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1487 93),(R (R Z4896 u72 72) u112 112),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2522,Z5455,Z2522,Z2522⟩,⟨Z3397,(R Z6012 u68 68),Z3397,Z3397⟩⟩,⟨⟨Z931,(R Z4534 u112 112),(R Z7365 u75 75),Z931⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5130 u14 14) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2731,(R Z5565 u103 103),Z2731,Z2731⟩,⟨Z3642,(R Z6272 u75 75),Z3642,Z3642⟩⟩,⟨⟨(R Z1116 u24 24),(R Z4703 u112 112),(R Z7680 u24 24),(R Z1116 u24 24)⟩,⟨Z1976,Z5222,Z1976,Z1976⟩,⟨(R u64 Z2848 64),(R Z5683 u103 103),(R u64 Z2848 64),(R u64 Z2848 64)⟩,⟨Z3857,Z6538,Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4173 u14 14),(R (R Z6834 u68 68) u92 92),(R Z162 u12 12)⟩,⟨Z1328,(R Z4834 u72 72),Z1328,Z1328⟩,⟨(R u45 Z2331 45),(R Z5363 u100 100),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3237,(R (R (R Z5823 u103 103) u107 107) u112 112),Z3237,Z3237⟩⟩,⟨⟨Z524,(R Z4350 u112 112),(R Z7096 u92 92),Z524⟩,⟨(R u29 Z1504 29),(R (R Z5068 u14 14) u112 112),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2554 113),(R Z5487 u103 103),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3498,Z6068,Z3498,Z3498⟩⟩,⟨⟨Z970,(R Z4576 u100 100),(R Z7510 u24 24),Z970⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R (R Z5149 u14 14) u100 100) u103 103),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2764,Z5599,Z2764,Z2764⟩,⟨Z3688,(R Z6405 u92 92),Z3688,Z3688⟩⟩,⟨⟨Z1142,(R (R Z4754 u14 14) u72 72),Z7770,Z1142⟩,⟨Z2031,Z5247,Z2031,Z2031⟩,⟨(R Z2887 u128 128),(R Z5715 u100 100),(R Z2887 u128 128),(R Z2887 u128 128)⟩,⟨(R (R Z3979 u14 14) u72 72),Z6608,(R (R Z3979 u14 14) u72 72),(R (R Z3979 u14 14) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4019 u72 72) u103 103),Z6692,(R u65 Z22 65)⟩,⟨Z1181,(R Z4775 u72 72),Z1181,Z1181⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R Z5278 u106 106),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨Z2979,(R Z5741 u107 107),Z2979,Z2979⟩⟩,⟨⟨Z282,(R Z4222 u103 103),Z6888,Z282⟩,⟨Z1383,(R Z4858 u72 72),Z1383,Z1383⟩,⟨(R u109 Z2424 109),(R Z5395 u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u64 (R Z3285 u60 60) 64),(R Z5862 u107 107),(R u64 (R Z3285 u60 60) 64),(R u64 (R Z3285 u60 60) 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4414,Z7141,(R Z748 u16 16)⟩,⟨(R u29 Z1564 29),(R (R Z5096 u14 14) u107 107),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2612 113),Z5520,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3564,Z6133,Z3564,Z3564⟩⟩,⟨⟨Z1009,(R (R Z4631 u103 103) u112 112),(R Z7576 u24 24),Z1009⟩,⟨(R u109 Z1906 109),(R (R Z5176 u14 14) u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2795,(R (R Z5638 u107 107) u112 112),Z2795,Z2795⟩,⟨Z3759,(R Z6460 u24 24),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4122 u14 14),(R (R Z6755 u68 68) u74 74),(R u1 Z40 1)⟩,⟨Z1236,(R Z4795 u72 72),Z1236,Z1236⟩,⟨(R Z2211 u44 44),(R Z5302 u107 107),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z3034 124),(R (R Z5767 u100 100) u103 103),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z314,Z4256,(R Z6974 u24 24),Z314⟩,⟨(R (R Z1439 u12 12) u60 60),(R (R Z4879 u72 72) u103 103),(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R u113 Z2509 113),Z5434,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3352,(R (R Z5982 u24 24) u68 68),Z3352,Z3352⟩⟩,⟨⟨Z883,(R Z4496 u112 112),(R Z7323 u75 75),Z883⟩,⟨Z1604,(R Z5115 u14 14),Z1604,Z1604⟩,⟨(R u124 Z2659 124),Z5540,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3614,(R Z6212 u74 74),Z3614,Z3614⟩⟩,⟨⟨(R u29 Z1056 29),(R Z4672 u106 106),(R (R Z7640 u24 24) u92 92),(R u29 Z1056 29)⟩,⟨Z1962,(R Z5198 u100 100),Z1962,Z1962⟩,⟨(R Z2834 u103 103),Z5661,(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z3818,(R Z6504 u92 92),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4152 u14 14) u100 100),(R (R (R Z6818 u24 24) u68 68) u92 92),(R u1 Z100 1)⟩,⟨(R u93 Z1287 93),(R (R Z4820 u72 72) u107 107),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2316 109),(R Z5342 u100 100),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z5800 u106 106),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z360,Z4308,(R Z7059 u75 75),Z360⟩,⟨(R u93 Z1491 93),(R Z4903 u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2526 49),(R Z5459 u112 112),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3427,(R Z6024 u68 68),Z3427,Z3427⟩⟩,⟨⟨Z936,Z4539,(R Z7489 u24 24),Z936⟩,⟨Z1735,(R Z5136 u14 14),Z1735,Z1735⟩,⟨Z2743,(R Z5573 u107 107),Z2743,Z2743⟩,⟨Z3651,(R Z6288 u75 75),Z3651,Z3651⟩⟩,⟨⟨(R Z1121 u24 24),(R Z4708 u112 112),(R Z7699 u92 92),(R Z1121 u24 24)⟩,⟨Z1984,(R Z5229 u107 107),Z1984,Z1984⟩,⟨(R u64 Z2857 64),(R (R Z5693 u107 107) u112 112),(R u64 Z2857 64),(R u64 Z2857 64)⟩,⟨Z3873,Z6552,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4182 u14 14),(R Z6844 u68 68),(R Z166 u12 12)⟩,⟨(R (R Z1354 u74 74) u92 92),(R (R Z4839 u72 72) u100 100),(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u45 Z2337 45),Z5371,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3257,(R (R Z5828 u103 103) u112 112),Z3257,Z3257⟩⟩,⟨⟨Z532,Z4356,Z7103,Z532⟩,⟨(R u93 Z1527 93),(R Z5074 u14 14),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2558 113),(R Z5497 u107 107),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3506,Z6082,Z3506,Z3506⟩⟩,⟨⟨Z982,(R Z4591 u103 103),(R Z7517 u92 92),Z982⟩,⟨Z1821,(R (R Z5153 u14 14) u100 100),Z1821,Z1821⟩,⟨Z2772,Z5606,Z2772,Z2772⟩,⟨Z3707,Z6416,Z3707,Z3707⟩⟩,⟨⟨Z1147,(R (R (R Z4758 u14 14) u72 72) u100 100),Z7785,Z1147⟩,⟨Z2035,Z5254,Z2035,Z2035⟩,⟨(R Z2891 u128 128),(R Z5719 u107 107),(R Z2891 u128 128),(R Z2891 u128 128)⟩,⟨(R Z3986 u72 72),Z6620,(R Z3986 u72 72),(R Z3986 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4030 u72 72) u112 112),(R Z6718 u68 68),(R u65 Z26 65)⟩,⟨Z1193,(R (R Z4779 u72 72) u112 112),Z1193,Z1193⟩,⟨(R u45 Z2084 45),Z5284,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2990,(R Z5746 u112 112),Z2990,Z2990⟩⟩,⟨⟨Z293,(R Z4234 u112 112),Z6895,Z293⟩,⟨(R (R Z1407 u75 75) u92 92),(R (R Z4864 u72 72) u100 100),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u49 Z2490 49),(R Z5407 u107 107),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3319,Z5871,Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4426,Z7165,(R u80 (R u76 Z804 76) 80)⟩,⟨(R u29 Z1568 29),(R Z5101 u14 14),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2616 113),(R Z5526 u107 107),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3575,Z6146,Z3575,Z3575⟩⟩,⟨⟨Z1019,(R Z4642 u103 103),(R Z7583 u92 92),Z1019⟩,⟨Z1934,(R (R Z5181 u14 14) u107 107),Z1934,Z1934⟩,⟨Z2805,(R Z5645 u112 112),Z2805,Z2805⟩,⟨Z3764,(R Z6472 u24 24),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4128 u14 14),(R Z6793 u68 68),(R u1 Z44 1)⟩,⟨Z1245,(R Z4802 u72 72),Z1245,Z1245⟩,⟨(R u45 Z2297 45),Z5308,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3080 124),(R (R Z5779 u100 100) u112 112),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z322,Z4270,(R Z6984 u92 92),Z322⟩,⟨(R u29 Z1474 29),(R (R Z4885 u72 72) u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2513 113),Z5441,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3373,(R Z5990 u68 68),Z3373,Z3373⟩⟩,⟨⟨Z906,(R Z4516 u100 100),(R (R Z7334 u24 24) u75 75),Z906⟩,⟨(R u80 Z1646 80),(R (R Z5121 u14 14) u107 107),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u124 Z2669 124),(R Z5552 u106 106),(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3618,(R Z6228 u74 74),Z3618,Z3618⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4680 u107 107),(R Z7646 u24 24),(R u93 Z1077 93)⟩,⟨Z1967,Z5209,Z1967,Z1967⟩,⟨(R Z2838 u103 103),(R Z5668 u100 100),(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨Z3829,(R Z6516 u92 92),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4159 u14 14) u103 103),(R (R Z6823 u24 24) u68 68),(R u1 Z104 1)⟩,⟨Z1307,(R Z4825 u72 72),Z1307,Z1307⟩,⟨(R u109 Z2320 109),Z5351,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3183,(R Z5806 u107 107),Z3183,Z3183⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4316,(R Z7066 u75 75),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1495 93),(R Z5060 u14 14),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2530 49),(R (R Z5468 u100 100) u112 112),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3463,(R Z6040 u75 75),Z3463,Z3463⟩⟩,⟨⟨Z954,Z4550,(R (R Z7501 u24 24) u92 92),Z954⟩,⟨(R Z1761 u100 100),(R (R Z5140 u14 14) u103 103),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2750,(R Z5579 u112 112),Z2750,Z2750⟩,⟨Z3671,(R Z6358 u92 92),Z3671,Z3671⟩⟩,⟨⟨Z1127,Z4719,Z7735,Z1127⟩,⟨Z1994,Z5234,Z1994,Z1994⟩,⟨Z2870,(R Z5700 u112 112),Z2870,Z2870⟩,⟨Z3877,Z6572,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4187 u14 14),(R Z6852 u68 68),(R u65 Z221 65)⟩,⟨(R Z1358 u74 74),(R (R Z4843 u72 72) u107 107),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R (R Z2381 u106 106) u112 112),(R (R Z5375 u100 100) u106 106),(R (R Z2381 u106 106) u112 112),(R (R Z2381 u106 106) u112 112)⟩,⟨(R Z3261 u128 128),(R Z5837 u103 103),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4368,(R Z7110 u24 24),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1531 93),(R (R Z5082 u14 14) u107 107),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2578 49),(R Z5502 u112 112),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3528,Z6114,Z3528,Z3528⟩⟩,⟨⟨Z986,(R Z4603 u112 112),Z7541,Z986⟩,⟨Z1828,(R (R Z5159 u14 14) u107 107),Z1828,Z1828⟩,⟨Z2776,(R (R Z5611 u100 100) u107 107),Z2776,Z2776⟩,⟨Z3716,Z6430,Z3716,Z3716⟩⟩,⟨⟨Z1166,(R (R (R Z4762 u14 14) u72 72) u107 107),Z7844,Z1166⟩,⟨Z2040,(R Z5260 u103 103),Z2040,Z2040⟩,⟨(R u113 Z2921 113),Z5724,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨(R Z3994 u72 72),Z6658,(R Z3994 u72 72),(R Z3994 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4035 u72 72),(R Z6735 u68 68),(R u65 Z30 65)⟩,⟨Z1198,(R Z4786 u72 72),Z1198,Z1198⟩,⟨(R Z2157 u44 44),(R Z5290 u103 103),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3015,(R (R Z5753 u100 100) u103 103),Z3015,Z3015⟩⟩,⟨⟨(R Z297 u72 72),Z4240,(R Z6947 u24 24),(R Z297 u72 72)⟩,⟨(R (R Z1411 u75 75) u92 92),(R (R Z4869 u72 72) u106 106),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u49 Z2494 49),Z5414,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3325,(R Z5956 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u112 112),(R Z4452 u112 112),(R (R Z7245 u74 74) u92 92),(R (R u80 (R Z827 u72 72) 80) u112 112)⟩,⟨(R u93 Z1582 93),(R Z5106 u14 14),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2644,Z5531,Z2644,Z2644⟩,⟨Z3582,Z6156,Z3582,Z3582⟩⟩,⟨⟨(R Z1037 u92 92),(R (R Z4651 u106 106) u107 107),Z7599,(R Z1037 u92 92)⟩,⟨Z1943,(R (R Z5186 u14 14) u112 112),Z1943,Z1943⟩,⟨Z2810,Z5652,Z2810,Z2810⟩,⟨Z3774,(R Z6480 u24 24),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4135 u14 14),(R Z6798 u68 68),(R u65 Z71 65)⟩,⟨(R Z1252 u72 72),(R (R Z4808 u72 72) u112 112),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u45 Z2302 45),Z5318,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R u124 (R Z3100 u92 92) 124) u128 128),(R Z5785 u100 100),(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩⟩,⟨⟨(R Z347 u72 72),Z4277,Z7011,(R Z347 u72 72)⟩,⟨(R u29 Z1483 29),(R (R Z4890 u72 72) u107 107),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2517 113),(R Z5448 u107 107),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3392,(R Z6000 u68 68),Z3392,Z3392⟩⟩,⟨⟨Z924,(R Z4524 u103 103),(R (R Z7350 u75 75) u92 92),Z924⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5126 u14 14),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2708 113),(R (R Z5560 u103 103) u107 107),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3633,(R (R Z6252 u75 75) u92 92),Z3633,Z3633⟩⟩,⟨⟨Z1101,(R Z4694 u112 112),(R Z7661 u24 24),Z1101⟩,⟨Z1972,(R Z5216 u107 107),Z1972,Z1972⟩,⟨(R u64 Z2842 64),(R Z5675 u112 112),(R u64 Z2842 64),(R u64 Z2842 64)⟩,⟨Z3850,(R Z6528 u92 92),Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),(R (R Z4169 u14 14) u112 112),(R (R Z6829 u68 68) u92 92),(R (R Z139 u68 68) u75 75)⟩,⟨Z1321,(R Z4829 u72 72),Z1321,Z1321⟩,⟨(R u109 Z2326 109),(R Z5356 u106 106),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3208 u128 128),Z5812,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u65 Z452 65),Z4334,Z7086,(R u65 Z452 65)⟩,⟨(R u93 Z1499 93),(R Z5064 u14 14),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2550 113),Z5480,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3488,(R Z6054 u24 24),Z3488,Z3488⟩⟩,⟨⟨Z962,(R Z4556 u100 100),(R Z7506 u24 24),Z962⟩,⟨Z1788,(R Z5144 u14 14),Z1788,Z1788⟩,⟨Z2758,Z5586,Z2758,Z2758⟩,⟨Z3679,Z6382,Z3679,Z3679⟩⟩,⟨⟨Z1134,Z4732,Z7742,Z1134⟩,⟨Z2001,(R Z5242 u112 112),Z2001,Z2001⟩,⟨Z2878,Z5707,Z2878,Z2878⟩,⟨Z3885,Z6588,Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z250,Z4198,(R Z6858 u68 68),Z250⟩,⟨Z1363,(R (R Z4849 u72 72) u100 100),Z1363,Z1363⟩,⟨(R u45 Z2385 45),(R Z5381 u100 100),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u64 Z3268 64),(R Z5848 u106 106),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4386,(R Z7119 u92 92),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1535 93),(R Z5087 u14 14),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2588 49),Z5509,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3534,Z6120,Z3534,Z3534⟩⟩,⟨⟨Z992,Z4614,Z7552,Z992⟩,⟨Z1837,(R Z5164 u14 14),Z1837,Z1837⟩,⟨Z2780,(R Z5620 u112 112),Z2780,Z2780⟩,⟨Z3724,Z6444,Z3724,Z3724⟩⟩,⟨⟨(R Z1171 u24 24),(R (R Z4767 u14 14) u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2045,Z5264,Z2045,Z2045⟩,⟨Z2942,(R Z5730 u103 103),Z2942,Z2942⟩,⟨(R Z4006 u72 72),Z6674,(R Z4006 u72 72),(R Z4006 u72 72)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34554 ok34554)
