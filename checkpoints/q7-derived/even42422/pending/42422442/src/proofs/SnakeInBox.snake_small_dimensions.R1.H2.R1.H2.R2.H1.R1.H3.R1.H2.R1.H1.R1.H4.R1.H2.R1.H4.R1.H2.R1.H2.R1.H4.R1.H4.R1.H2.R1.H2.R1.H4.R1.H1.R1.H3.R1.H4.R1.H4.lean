import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s19986 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98961684234292) (lf 57349) (lf 57349)) (node (lf 1098977826827436180) (lf 129752774836272) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 16577847527) (lf 3375481)) (node (node (lf 1220629) (lf 1135024762163740744) (lf 1220629) (lf 1220629)) (node (lf 12953559213) (lf 1130538762373087342) (lf 12953559213) (lf 12953559213)) (lf 16577896691) (lf 100066497560630)) (node (node (lf 1400995) (lf 138005219033096) (lf 1400995) (lf 1400995)) (node (lf 57730333745221) (lf 1044917583901753366) (lf 57730333745221) (lf 57730333745221)) (lf 136905775554777) (lf 819741998432305182)) (node (node (lf 1400875) (lf 747682760361295894) (lf 1400875) (lf 1400875)) (lf 696349) (lf 3375389) (lf 6715398563727063498796))) (node (node (node (lf 872488965) (lf 98963563479092) (lf 872488965) (lf 872488965)) (node (lf 1107986125593821334) (lf 1062957274601717828) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 136904835915945) (lf 878297595318222876)) (node (node (lf 98966516703364) (lf 139646433230924) (lf 98966516703364) (lf 98966516703364)) (node (lf 4228243487) (lf 747687700647411720) (lf 4228243487) (lf 4228243487)) (lf 136905641205941) (lf 13086916684)) (node (node (lf 8412526040113757855906) (lf 127553751547916) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 64327403610133) (lf 1153029267752779812) (lf 64327403610133) (lf 64327403610133)) (lf 68727329366077) (lf 774711501327269928)) (node (node (lf 1062952877763674276) (lf 1130538756467507222) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1925349) (lf 3391789) (lf 94563100852268))) (node (node (node (lf 2617319431) (lf 963870382258569270) (lf 2617319431) (lf 2617319431)) (node (lf 991297) (lf 1071965573368102982) (lf 991297) (lf 991297)) (lf 68727060930605) (lf 107213658783784)) (node (node (lf 963857191810515078) (lf 1135043453861691488) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 140750441922748) (lf 972885277557686280) (lf 140750441922748) (lf 140750441922748)) (lf 113038991888536552793096246) (lf 756690506821730332)) (node (node (lf 127005875364007) (lf 118757658394638) (lf 127005875364007) (lf 127005875364007)) (node (lf 9076798001593970114710) (lf 140750776483888) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9445881521099733975230) (lf 810740299420041256)) (node (node (lf 130854635823270) (lf 1071946881670430756) (lf 130854635823270) (lf 130854635823270)) (lf 7047258181) (lf 3293509) (lf 810743596075876398))) (node (node (node (lf 111062084173963) (lf 1135012667535753280) (lf 111062084173963) (lf 111062084173963)) (node (lf 1466539) (lf 1062977065811017832) (lf 1466539) (lf 1466539)) (lf 17114718443) (lf 819750800632234030)) (node (node (lf 1269899) (lf 16844718088) (lf 1269899) (lf 1269899)) (node (lf 125357547602052) (lf 1062968266563715084) (lf 125357547602052) (lf 125357547602052)) (lf 135805189939383) (lf 1116978477548535836)) (node (node (lf 26940786647049) (lf 882790749048438804) (lf 26940786647049) (lf 26940786647049)) (node (lf 16644776150) (lf 8707908146763358076998) (lf 16644776150) (lf 16644776150)) (lf 3293443) (lf 1134999473396187176)) (node (node (lf 16308936883) (lf 1062940781927301158) (lf 16308936883) (lf 16308936883)) (lf 15369543845) (lf 3178857) (lf 95663954755630)))) (node (node (node (node (lf 1204357) (lf 1116991671688036404) (lf 1204357) (lf 1204357)) (node (lf 3691405335) (lf 134150821412912) (lf 3691405335) (lf 3691405335)) (lf 16577781927) (lf 3391869)) (node (node (lf 3557007381) (lf 1135043453861691464) (lf 3557007381) (lf 3557007381)) (node (lf 12685058205) (lf 140754334695542) (lf 12685058205) (lf 12685058205)) (lf 68727597867093) (lf 1116999922186387510)) (node (node (lf 88253503491431971867082756) (lf 85222083428364) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1925323) (lf 1153040261929697302) (lf 1925323) (lf 1925323)) (lf 141303956283625) (lf 864777996316704798)) (node (node (lf 15772000427) (lf 1130511268676403222) (lf 15772000427) (lf 15772000427)) (lf 1827031) (lf 3473695) (lf 810742495758942252))) (node (node (node (lf 2483134469) (lf 864791188845625398) (lf 2483134469) (lf 2483134469)) (node (lf 3691421737) (lf 1098986071620747332) (lf 3691421737) (lf 3691421737)) (lf 128108541542568) (lf 86866250719262)) (node (node (lf 3691241495) (lf 1117010363385823316) (lf 3691241495) (lf 3691241495)) (node (lf 12953575599) (lf 140748494503944) (lf 12953575599) (lf 12953575599)) (lf 1135043461982863540) (lf 6443139139)) (node (node (lf 1368103) (lf 134150821412876) (lf 1368103) (lf 1368103)) (node (lf 48934106488855) (lf 1153051257985663012) (lf 48934106488855) (lf 48934106488855)) (lf 1153060609606975676) (lf 6641611585233067819048)) (node (node (lf 129754989961380) (lf 90170355744804) (lf 129754989961380) (lf 129754989961380)) (lf 1925351) (lf 3424567) (lf 94563637755948))) (node (node (node (lf 4764852231) (lf 1116992771199860790) (lf 4764852231) (lf 4764852231)) (node (lf 516147) (lf 1130538759688732742) (lf 516147) (lf 516147)) (lf 139104127639725) (lf 810742495423397932)) (node (node (lf 1543675913) (lf 16844423176) (lf 1543675913) (lf 1543675913)) (node (lf 1630403) (lf 1044943972181000200) (lf 1630403) (lf 1630403)) (lf 136905775538359) (lf 783712104586002460)) (node (node (lf 8486322021408760414342) (lf 130852286480398) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973401685) (lf 140753058463792) (lf 5973401685) (lf 5973401685)) (lf 141304359002305) (lf 819747498674798632)) (node (node (lf 62125695688745) (lf 1130538757407031332) (lf 62125695688745) (lf 62125695688745)) (lf 7852564549) (lf 3293511) (lf 7896026214343152943150))) (node (node (node (lf 9887797121270128132100) (lf 963875879816708160) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 2056363) (lf 1099005862830047336) (lf 2056363) (lf 2056363)) (lf 140203773452463) (lf 107214061240366)) (node (node (lf 1302559) (lf 138001997414408) (lf 1302559) (lf 1302559)) (node (lf 12027736542807803314182) (lf 1062977062656868366) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 9372058511608756486326) (lf 85769423945756)) (node (node (lf 57727112224777) (lf 972862741596012564) (lf 57727112224777) (lf 57727112224777)) (node (lf 1826971) (lf 1153055659521900632) (lf 1826971) (lf 1826971)) (lf 3547567) (lf 92366493548584)) (node (node (lf 3557187621) (lf 1130537658029604902) (lf 3557187621) (lf 3557187621)) (lf 7047274567) (lf 3342697) (lf 1116988373153349678)))) (node (node (node (node (lf 1204359) (lf 98962489573428) (lf 1204359) (lf 1204359)) (node (lf 65424633258007) (lf 17181138992) (lf 65424633258007) (lf 65424633258007)) (lf 66528037642281) (lf 3408255)) (node (node (lf 46732801187861) (lf 7516880972) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980091037) (lf 140747420631048) (lf 16980091037) (lf 16980091037)) (lf 112434676557187077582258228) (lf 13086851144)) (node (node (lf 99517413531813) (lf 91269867290636) (lf 99517413531813) (lf 99517413531813)) (node (lf 1495254455082844172) (lf 8560036937906308562980) (lf 1495254455082844172) (lf 1495254455082844172)) (lf 1153058410315284712) (lf 963857188119035934)) (node (node (lf 1417261) (lf 1130522263792844822) (lf 1417261) (lf 1417261)) (lf 17114587295) (lf 3227941) (lf 810742498443296812))) (node (node (node (lf 4630814725) (lf 100063074910262) (lf 4630814725) (lf 4630814725)) (node (lf 532535) (lf 140750642962500) (lf 532535) (lf 532535)) (lf 7449976939) (lf 819747494782369827)) (node (node (lf 47830836371475) (lf 139646433230932) (lf 47830836371475) (lf 47830836371475)) (node (lf 17114325175) (lf 140748628738056) (lf 17114325175) (lf 17114325175)) (lf 2023543) (lf 136352529055840)) (node (node (lf 88859811120685952352403462) (lf 85222217662478) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119311441649815) (lf 8707908129171172032550) (lf 119311441649815) (lf 119311441649815)) (lf 210015244697710) (lf 7895990182247599030312)) (node (node (lf 61026184060943) (lf 891802896575283236) (lf 61026184060943) (lf 61026184060943)) (lf 1990891) (lf 3350935) (lf 1135001672419475500))) (node (node (node (lf 11208417415) (lf 963875879145504832) (lf 11208417415) (lf 11208417415)) (node (lf 1548467) (lf 1130531064315183192) (lf 1548467) (lf 1548467)) (lf 130307833233580) (lf 107213927055404)) (node (node (lf 729111) (lf 137998641561608) (lf 729111) (lf 729111)) (node (lf 46734412161093) (lf 1062977062656868360) (lf 46734412161093) (lf 46734412161093)) (lf 136905775440055) (lf 819740900531290140)) (node (node (lf 2751782949) (lf 17181138958) (lf 2751782949) (lf 2751782949)) (node (lf 6510288981) (lf 7969885260326791331908) (lf 6510288981) (lf 6510288981)) (lf 141304291885248) (lf 864783493874843688)) (node (node (lf 62126769446953) (lf 137999849750566) (lf 62126769446953) (lf 62126769446953)) (lf 16443580645) (lf 3490135) (lf 864786791067549742))) (node (node (node (lf 1215988393071165446) (lf 1135012667535917120) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 4362575917) (lf 140753058881640) (lf 4362575917) (lf 4362575917)) (lf 62129856946281) (lf 819754099167117364)) (node (node (lf 1302685) (lf 138004279394312) (lf 1302685) (lf 1302685)) (node (lf 14430036103) (lf 972858889278455828) (lf 14430036103) (lf 14430036103)) (lf 66528440295513) (lf 6346436652957855711262)) (node (node (lf 7046766601) (lf 1062934734143586324) (lf 7046766601) (lf 7046766601)) (lf 1663131) (lf 3293449) (lf 963862685677174824)) (node (node (lf 7852171285) (lf 107762541953072) (lf 7852171285) (lf 7852171285)) (lf 7449927719) (lf 3375473) (lf 819754093328646196)))) (node (node (node (node (lf 1335443) (lf 98962489638964) (lf 1335443) (lf 1335443)) (node (lf 135801968320663) (lf 972885282054144068) (lf 135801968320663) (lf 135801968320663)) (lf 108807456308923179341512744) (lf 3539327)) (node (node (lf 85771907383428) (lf 117654187327564) (lf 85771907383428) (lf 85771907383428)) (node (lf 4362592287) (lf 891795194289242120) (lf 4362592287) (lf 4362592287)) (lf 136905641320629) (lf 13087146056)) (node (node (lf 125905424130181) (lf 108862053597196) (lf 125905424130181) (lf 125905424130181)) (node (lf 14430134419) (lf 972867685371478052) (lf 14430134419) (lf 14430134419)) (lf 2089211) (lf 6420241649148895789096)) (node (node (lf 59926672416781) (lf 1130533258909286422) (lf 59926672416781) (lf 59926672416781)) (lf 843843) (lf 3211559) (lf 819749696624312364))) (node (node (node (lf 107763146588293) (lf 100062001201206) (lf 107763146588293) (lf 107763146588293)) (node (lf 532533) (lf 1044943975603830854) (lf 532533) (lf 532533)) (lf 16040943787) (lf 107213658685480)) (node (node (lf 100615985488007) (lf 1135024762163822678) (lf 100615985488007) (lf 100615985488007)) (node (lf 1581121) (lf 127550328537096) (lf 1581121) (lf 1581121)) (lf 69826975260759) (lf 6346436651858344083484)) (node (node (lf 100616656707719) (lf 10402267150) (lf 100616656707719) (lf 100616656707719)) (node (lf 8191327264458147414166) (lf 1062957271447273520) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 141304358953199) (lf 6715425583125804515368)) (node (node (lf 104465350082726) (lf 1044925283906158628) (lf 104465350082726) (lf 104465350082726)) (lf 8929278100447367282850) (lf 3522881) (lf 1116987273641721900))) (node (node (node (lf 4899020807) (lf 105558754033728) (lf 4899020807) (lf 4899020807)) (node (lf 1564851) (lf 1130537661385048152) (lf 1564851) (lf 1564851)) (lf 1957999) (lf 94568939651116)) (node (node (lf 729097) (lf 137999715434504) (lf 729097) (lf 729097)) (node (lf 15302435010) (lf 972867685371379724) (lf 15302435010) (lf 15302435010)) (lf 135805995245751) (lf 85768350007324)) (node (node (lf 2751782921) (lf 1130493676355878932) (lf 2751782921) (lf 2751782921)) (node (lf 8120967257) (lf 8707908145663846449220) (lf 8120967257) (lf 8120967257)) (lf 3187075) (lf 963862685005971496)) (node (node (lf 1466419) (lf 1130512369261789222) (lf 1466419) (lf 1466419)) (lf 15906676933) (lf 3162467) (lf 95665028399150))) (node (node (node (lf 10134659219) (lf 6443139144) (lf 10134659219) (lf 10134659219)) (node (lf 4094074909) (lf 1130537662727225452) (lf 4094074909) (lf 4094074909)) (lf 1657386792662171696) (lf 1116991674574110772)) (node (node (lf 303139) (lf 138004682096648) (lf 303139) (lf 303139)) (node (lf 40136939708425) (lf 7969732112650693017622) (lf 40136939708425) (lf 40136939708425)) (lf 8121032793) (lf 783713203023888414)) (node (node (lf 127554691580068) (lf 1130538756333289492) (lf 127554691580068) (lf 127554691580068)) (lf 1024097) (lf 3162383) (lf 1134999473396383784)) (node (node (lf 134702322458773) (lf 118757658394672) (lf 134702322458773) (lf 134702322458773)) (lf 16040927463) (lf 3252619) (lf 864790089333997620))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 963869282075738164) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 9002857884217955877012) (lf 138004547862576) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 16040911047) (lf 3449251)) (node (node (lf 1946329107) (lf 136347495694408) (lf 1946329107) (lf 1946329107)) (node (lf 12953559197) (lf 140754334629998) (lf 12953559197) (lf 12953559197)) (lf 16577880275) (lf 963877534855512118)) (node (node (lf 1466531) (lf 17181138952) (lf 1466531) (lf 1466531)) (node (lf 48933166948361) (lf 1062931982679670806) (lf 48933166948361) (lf 48933166948361)) (lf 141303956300009) (lf 819741998700740638)) (node (node (lf 3154485291) (lf 1130494776001740822) (lf 3154485291) (lf 3154485291)) (lf 1024077) (lf 3359007) (lf 783720898263105580))) (node (node (node (lf 1409359877) (lf 1116991671688233012) (lf 1409359877) (lf 1409359877)) (node (lf 1107989974220062870) (lf 1130533261996294212) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 136904835899561) (lf 819744752848519196)) (node (node (lf 1237015) (lf 138546787516492) (lf 1237015) (lf 1237015)) (node (lf 8523341871) (lf 90163174998024) (lf 8523341871) (lf 8523341871)) (lf 139104664461493) (lf 6443073603)) (node (node (lf 8412490009117514285188) (lf 138004279394316) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 64327135043605) (lf 8707836070477622345764) (lf 64327135043605) (lf 64327135043605)) (lf 1711436585663037500) (lf 774711502401011752)) (node (node (lf 129753983303844) (lf 140754333909014) (lf 129753983303844) (lf 129753983303844)) (lf 1990885) (lf 3457327) (lf 94563637723180))) (node (node (node (lf 4764803079) (lf 963870383332311094) (lf 4764803079) (lf 4764803079)) (node (lf 991273) (lf 1130534361642156102) (lf 991273) (lf 991273)) (lf 62129722466349) (lf 1134999476013858856)) (node (node (lf 963870386419851410) (lf 1144050653250650208) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 565315) (lf 1044942872669356040) (lf 565315) (lf 565315)) (lf 113039213249465437307715638) (lf 774704902915325980)) (node (node (lf 127005875298439) (lf 127553751547918) (lf 127005875298439) (lf 127005875298439)) (node (lf 1777753) (lf 1062968266563715120) (lf 1777753) (lf 1777753)) (lf 9445881521099197104318) (lf 9297969753449839362088)) (node (node (lf 1071961176664260774) (lf 1130534359360454692) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 7047258149) (lf 3162439) (lf 810743596881182766))) (node (node (node (lf 42334217674757) (lf 963875879145603136) (lf 42334217674757) (lf 42334217674757)) (node (lf 1466523) (lf 1130533264412213352) (lf 1466523) (lf 1466523)) (lf 140203773485231) (lf 95662343831587)) (node (node (lf 1286173) (lf 107762541953032) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 1062977062656868364) (lf 1630279) (lf 1630279)) (lf 9372063017957968363734) (lf 963856087936303132)) (node (node (lf 57727649128485) (lf 1130511268542185492) (lf 57727649128485) (lf 57727649128485)) (node (lf 2031833) (lf 1153051260267364422) (lf 2031833) (lf 2031833)) (lf 3326211) (lf 1144006672785145896)) (node (node (lf 12282388627) (lf 1130533259983028262) (lf 12282388627) (lf 12282388627)) (lf 1892455) (lf 3211625) (lf 95665028497454)))) (node (node (node (node (lf 1335429) (lf 1135006070465953844) (lf 1335429) (lf 1335429)) (node (lf 3691307031) (lf 138005084799024) (lf 3691307031) (lf 3691307031)) (lf 15503777959) (lf 3416479)) (node (node (lf 5704491029) (lf 1144050653250650184) (lf 5704491029) (lf 5704491029)) (node (lf 16980091061) (lf 675621309442588680) (lf 16980091061) (lf 16980091061)) (lf 68727597867061) (lf 1144014371850010678)) (node (node (lf 88255274378863047984037892) (lf 85222217662476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663115) (lf 8707908120375079010326) (lf 1663115) (lf 1663115)) (lf 141303956283609) (lf 86867056361502)) (node (node (lf 11745452171) (lf 891797948437413910) (lf 11745452171) (lf 11745452171)) (lf 17114587351) (lf 3490079) (lf 810742496027377708))) (node (node (node (lf 4630618117) (lf 864791190456238134) (lf 4630618117) (lf 4630618117)) (node (lf 450613) (lf 1130537660042870852) (lf 450613) (lf 450613)) (lf 1117020816129425576) (lf 107212987695134)) (node (node (lf 5838725143) (lf 7516979284) (lf 5838725143) (lf 5838725143)) (node (lf 17114341567) (lf 91262686642184) (lf 17114341567) (lf 17114341567)) (lf 1117027414004498612) (lf 13087014996)) (node (node (lf 88858040197222780681601030) (lf 138005084798988) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 65426780905495) (lf 1153055656032239652) (lf 65426780905495) (lf 65426780905495)) (lf 1153060609606910140) (lf 6715398561528040243240)) (node (node (lf 1433647) (lf 137999715532836) (lf 1433647) (lf 1433647)) (lf 1990887) (lf 3359035) (lf 94564443062316))) (node (node (node (lf 2617434119) (lf 1135007169977778230) (lf 2617434119) (lf 2617434119)) (node (lf 417835) (lf 140750777180230) (lf 417835) (lf 417835)) (lf 139104127590573) (lf 864785697394393132)) (node (node (lf 188437) (lf 10401988616) (lf 188437) (lf 188437)) (node (lf 1663171) (lf 140750776483848) (lf 1663171) (lf 1663171)) (lf 140204444672231) (lf 810733699934355484)) (node (node (lf 8486322024707295297670) (lf 138004682096654) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6510288983) (lf 140753326932016) (lf 6510288983) (lf 6510288983)) (lf 141304358969537) (lf 9150404808059149271080)) (node (node (lf 62126769446959) (lf 140748495478820) (lf 62126769446959) (lf 62126769446959)) (lf 7852564517) (lf 3342663) (lf 819750796135940142))) (node (node (node (lf 25840603750411) (lf 963875880890449984) (lf 25840603750411) (lf 25840603750411)) (node (lf 2056347) (lf 1130537662458789992) (lf 2056347) (lf 2056347)) (lf 16040911023) (lf 107214061273134)) (node (node (lf 157234323775510) (lf 118757658394632) (lf 157234323775510) (lf 157234323775510)) (node (lf 98531217821732469624815622) (lf 7969669061156398088212) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2039929) (lf 1116978477548699676)) (node (node (lf 3288670217) (lf 1130522263658627092) (lf 3288670217) (lf 3288670217)) (node (lf 2056403) (lf 8781713156148537688168) (lf 2056403) (lf 2056403)) (lf 3178761) (lf 1134999473396219944)) (node (node (lf 64324987412517) (lf 1130538757541249062) (lf 64324987412517) (lf 64324987412517)) (lf 7047274535) (lf 3309933) (lf 1135002771931267118)))) (node (node (node (node (lf 1335431) (lf 98963563315252) (lf 1335431) (lf 1335431)) (node (lf 65424633159703) (lf 17181925424) (lf 65424633159703) (lf 65424633159703)) (lf 62129453998121) (lf 3441023)) (node (node (lf 99516339626131) (lf 136347495596108) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564735) (lf 738672804676943880) (lf 1564735) (lf 1564735)) (lf 112434676543674628493180980) (lf 13086916680)) (node (node (lf 95119098552453) (lf 137999849668620) (lf 95119098552453) (lf 95119098552453)) (node (lf 1958087) (lf 1153012775078117412) (lf 1958087) (lf 1958087)) (lf 1121531563521933528) (lf 1116979577060327454)) (node (node (lf 59926403964965) (lf 1044920335768289302) (lf 59926403964965) (lf 59926403964965)) (lf 23623114840) (lf 3260709) (lf 9297969755648862617644))) (node (node (node (lf 11074183301) (lf 1116992771199664182) (lf 11074183301) (lf 11074183301)) (node (lf 450601) (lf 140754334285892) (lf 450601) (lf 450601)) (lf 16040960235) (lf 92363808899107)) (node (node (lf 47832447049751) (lf 138546787516500) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819226783) (lf 107756703318024) (lf 12819226783) (lf 12819226783)) (lf 69827109511255) (lf 138551552344160)) (node (node (lf 100617059377319) (lf 90170355646478) (lf 100617059377319) (lf 100617059377319)) (node (lf 135804250415255) (lf 1153051258119880742) (lf 135804250415255) (lf 135804250415255)) (lf 210015244697662) (lf 783718700582027304)) (node (node (lf 61026049777679) (lf 1130512369127571492) (lf 61026049777679) (lf 61026049777679)) (lf 1925315) (lf 3375425) (lf 94564443127852))) (node (node (node (lf 13355901063) (lf 105560633049152) (lf 13355901063) (lf 13355901063)) (node (lf 1548459) (lf 1130533263338471512) (lf 1548459) (lf 1548459)) (lf 138554371817644) (lf 94568939421740)) (node (node (lf 172041) (lf 85222217662472) (lf 172041) (lf 172041)) (node (lf 97926681079912863791333380) (lf 140753326931976) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 136905775308983) (lf 864776895194464284)) (node (node (lf 3288670247) (lf 17181925390) (lf 3288670247) (lf 3288670247)) (node (lf 5973385289) (lf 8560181070686570725444) (lf 5973385289) (lf 5973385289)) (lf 141304291852480) (lf 864783494948585512)) (node (node (lf 11215908654132681343016) (lf 882796796832153638) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 15638241477) (lf 3318163) (lf 864786791604420654))) (node (node (node (lf 1215997189164187654) (lf 1144019866924875840) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 4362575901) (lf 140754334580840) (lf 4362575901) (lf 4362575901)) (lf 62129856946225) (lf 98966985932852)) (node (node (lf 1581215) (lf 129752774836232) (lf 1581215) (lf 1581215)) (node (lf 1035945575395639430) (lf 9002983966861419020308) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 8121147497) (lf 756691605259616286)) (node (node (lf 128104447402149) (lf 1071941933398343700) (lf 128104447402149) (lf 128104447402149)) (lf 1126021966727823514) (lf 3326217) (lf 963862686750916648)) (node (node (lf 64324987297813) (lf 138001863180336) (lf 64324987297813) (lf 64324987297813)) (lf 7986798663) (lf 3457393) (lf 819754094670823476)))) (node (node (node (node (lf 1597587) (lf 98963563380788) (lf 1597587) (lf 1597587)) (node (lf 855784546461073558) (lf 1130522266879852612) (lf 855784546461073558) (lf 855784546461073558)) (lf 108807751456828358694338600) (lf 107214463729699)) (node (node (lf 98966516703378) (lf 7516979276) (lf 98966516703378) (lf 98966516703378)) (node (lf 8523358271) (lf 972859988789870600) (lf 8523358271) (lf 8523358271)) (lf 139104664576181) (lf 139651063988296)) (node (node (lf 99517413499013) (lf 138001997414412) (lf 99517413499013) (lf 99517413499013)) (node (lf 1089988771729391762) (lf 1044925280483147812) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 2056435) (lf 6641602578033813061672)) (node (node (lf 59926403915789) (lf 1071941933532561430) (lf 59926403915789) (lf 59926403915789)) (lf 843811) (lf 3227943) (lf 864785691287486508))) (node (node (node (lf 1105927) (lf 1116992771199696950) (lf 1105927) (lf 1105927)) (node (lf 434217) (lf 1130531063107223622) (lf 434217) (lf 434217)) (lf 9224444023324234301610) (lf 963877533915988008)) (node (node (lf 118209782210711) (lf 1144031961552781398) (lf 118209782210711) (lf 118209782210711)) (node (lf 1441187619047702576) (lf 129749620228104) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 69826975260727) (lf 6420223628153316507676)) (node (node (lf 127005875314855) (lf 107762541953038) (lf 127005875314855) (lf 127005875314855)) (node (lf 9076798002144061571222) (lf 140750642249776) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 141304358887647) (lf 810740296735686696)) (node (node (lf 1071961176664260774) (lf 1130531060825522212) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1876069) (lf 3547567) (lf 1135001672419639340))) (node (node (node (lf 4899282953) (lf 963875879145537600) (lf 4899282953) (lf 4899282953)) (node (lf 1564843) (lf 1130538760896692312) (lf 1564843) (lf 1564843)) (lf 69826572574767) (lf 107213927350316)) (node (node (lf 1286299) (lf 91269867290632) (lf 1286299) (lf 1286299)) (node (lf 13222035588) (lf 1062939679260966924) (lf 13222035588) (lf 13222035588)) (lf 140204310323415) (lf 85769423749148)) (node (node (lf 7046766631) (lf 747682760227078164) (lf 7046766631) (lf 7046766631)) (node (lf 8120901705) (lf 1153051260133146692) (lf 8120901705) (lf 8120901705)) (lf 3195139) (lf 92365419773992)) (node (node (lf 3691421747) (lf 1130522264866586662) (lf 3691421747) (lf 3691421747)) (lf 15906676901) (lf 3195235) (lf 95663149383726))) (node (node (node (lf 12013707411) (lf 7516880968) (lf 12013707411) (lf 12013707411)) (node (lf 4094009373) (lf 140754334613612) (lf 4094009373) (lf 4094009373)) (lf 1657386792527921200) (lf 1144013272338382900)) (node (node (lf 319523) (lf 134150821412872) (lf 319523) (lf 319523)) (node (lf 57730333745223) (lf 7305658333195195957270) (lf 57730333745223) (lf 57730333745223)) (lf 13872496543863466164312) (lf 810734799177547806)) (node (node (lf 127554691580068) (lf 140754333892628) (lf 127554691580068) (lf 127554691580068)) (lf 794653) (lf 3211535) (lf 1144006672785342504)) (node (node (lf 846776247694688404) (lf 138003205521456) (lf 846776247694688404) (lf 846776247694688404)) (lf 16577798375) (lf 3277175) (lf 864790090944610356))))) (node (node (node (node (node (lf 1106053) (lf 98962489540660) (lf 1106053) (lf 1106053)) (node (lf 1098981675319459988) (lf 130852286480432) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 16040911015) (lf 3187075)) (node (node (lf 29139004465171) (lf 138546787385416) (lf 29139004465171) (lf 29139004465171)) (node (lf 16980123837) (lf 1130538762775740532) (lf 16980123837) (lf 16980123837)) (lf 9224480056519836713138) (lf 100062001020963)) (node (node (lf 1351717) (lf 17181925384) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 140747555078166) (lf 57729259970569) (lf 57729259970569)) (lf 141303956299993) (lf 819742000042917918)) (node (node (lf 11745468587) (lf 85222217875478) (lf 11745468587) (lf 11745468587)) (lf 630813) (lf 3408159) (lf 783720899605282860))) (node (node (node (lf 2483101701) (lf 1135006070466150452) (lf 2483101701) (lf 2483101701)) (node (lf 9076653868811560468630) (lf 1071964473856475204) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 136355080093924) (lf 89620667432988)) (node (node (lf 2080563219) (lf 1135043453861691468) (lf 2080563219) (lf 2080563219)) (node (lf 8523341855) (lf 972867685371379720) (lf 8523341855) (lf 8523341855)) (lf 1135043461982863588) (lf 7516815395)) (node (node (lf 8412526037914533249156) (lf 129752774836236) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1761367) (lf 1153040262869221412) (lf 1761367) (lf 1761367)) (lf 141304224719085) (lf 9297933724652820332584)) (node (node (lf 129754989961386) (lf 747687708499165220) (lf 129754989961386) (lf 129754989961386)) (lf 1876163) (lf 3211569) (lf 94564443029548))) (node (node (node (lf 1543626759) (lf 9371909859828724056118) (lf 1543626759) (lf 1543626759)) (node (lf 516157) (lf 1098987171132375110) (lf 516157) (lf 516157)) (lf 68726792233005) (lf 783720904101576748)) (node (node (lf 963870385950048390) (lf 1144052852273938528) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 581699) (lf 140750642249736) (lf 581699) (lf 581699)) (lf 140204444672243) (lf 774704904257503260)) (node (node (lf 8486322024707362447522) (lf 138004279394318) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 48934106603593) (lf 140751984590896) (lf 48934106603593) (lf 48934106603593)) (lf 9408965512754617893054) (lf 819747495990444072)) (node (node (lf 62125695688749) (lf 1130537657895387172) (lf 62125695688749) (lf 62125695688749)) (lf 7315693637) (lf 3211591) (lf 810743597954924590))) (node (node (node (lf 42334217805837) (lf 105559559405632) (lf 42334217805837) (lf 42334217805837)) (node (lf 2056371) (lf 1071984265065775208) (lf 2056371) (lf 2056371)) (lf 16040943791) (lf 95668450951214)) (node (node (lf 1279055281468375052) (lf 138001863180296) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 12027736550504451858498) (lf 140748628738062) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 9372063017957968363702) (lf 85768350105628)) (node (node (lf 2751766537) (lf 891797948303196180) (lf 2751766537) (lf 2751766537)) (node (lf 1827027) (lf 8707908156658962727000) (lf 1827027) (lf 1827027)) (lf 3449251) (lf 92364614500392)) (node (node (lf 16308953267) (lf 1071947981182058534) (lf 16308953267) (lf 16308953267)) (lf 7449944167) (lf 3260777) (lf 963865984212058158)))) (node (node (node (node (lf 1597573) (lf 1144013269854912564) (lf 1597573) (lf 1597573)) (node (lf 7986405415) (lf 135250333057072) (lf 7986405415) (lf 7986405415)) (lf 1908841) (lf 3359103)) (node (node (lf 5704687637) (lf 117653516222540) (lf 5704687637) (lf 5704687637)) (node (lf 12684992669) (lf 81367081844744) (lf 12684992669) (lf 12684992669)) (lf 66528305913909) (lf 1144021519950659638)) (node (node (lf 88255274414891845003001860) (lf 137998775795724) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15772246155) (lf 1153051257046138902) (lf 15772246155) (lf 15772246155)) (lf 136905641238745) (lf 86867861667870)) (node (node (lf 15772016811) (lf 1130512368188047382) (lf 15772016811) (lf 15772016811)) (lf 2089183) (lf 3178789) (lf 810742496564248620))) (node (node (node (lf 2483200005) (lf 864791191529979958) (lf 2483200005) (lf 2483200005)) (node (lf 8120623157) (lf 1107993270875504708) (lf 8120623157) (lf 8120623157)) (lf 136355080093864) (lf 774711499381112872)) (node (node (lf 5838921751) (lf 136347495694420) (lf 5838921751) (lf 5838921751)) (node (lf 12819292335) (lf 891803990382395400) (lf 12819292335) (lf 12819292335)) (lf 1135041812513980596) (lf 117660831187030)) (node (node (lf 88859811084653856798556166) (lf 135250333057036) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1540295949653041174) (lf 1044926379994775590) (lf 1540295949653041174) (lf 1540295949653041174)) (lf 1139548161054703804) (lf 783718698971414568)) (node (node (lf 26941189316623) (lf 882795697320525860) (lf 26941189316623) (lf 26941189316623)) (lf 1892547) (lf 3391803) (lf 94565516804140))) (node (node (node (lf 4764917767) (lf 1144014369366736950) (lf 4764917767) (lf 4764917767)) (node (lf 1414164371881738282) (lf 140754334302278) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 138554371817700) (lf 107213927022636)) (node (node (lf 188425) (lf 16844439560) (lf 188425) (lf 188425)) (node (lf 1728707) (lf 1044953867785797640) (lf 1728707) (lf 1728707)) (lf 140204444672215) (lf 810733701276532764)) (node (node (lf 1384489) (lf 134150821412878) (lf 1384489) (lf 1384489)) (node (lf 8120901719) (lf 140753461166128) (lf 8120901719) (lf 8120901719)) (lf 141304224751809) (lf 9297978760649094119464)) (node (node (lf 62125695672361) (lf 140754334023716) (lf 62125695672361) (lf 62125695672361)) (lf 6778560549) (lf 3391821) (lf 9150404811357684154414))) (node (node (node (lf 25840603750407) (lf 105560633245760) (lf 25840603750407) (lf 25840603750407)) (node (lf 9224227824150015983770) (lf 1108013062084804712) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 17114718383) (lf 107214061436974)) (node (node (lf 157234323775502) (lf 138003205521416) (lf 157234323775502) (lf 157234323775502)) (node (lf 12027736550504384708614) (lf 1153003977911222292) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 66528440393833) (lf 1134992876326617116)) (node (node (lf 7046832169) (lf 1044920335634071572) (lf 7046832169) (lf 7046832169)) (node (lf 1728667) (lf 1153051262549065832) (lf 1728667) (lf 1728667)) (lf 3211529) (lf 92365419872296)) (node (node (lf 3557072917) (lf 140748629696550) (lf 3557072917) (lf 3557072917)) (lf 7986864231) (lf 3162479) (lf 1144009971320225838)))) (node (node (node (node (lf 1597575) (lf 1135006070465986612) (lf 1597575) (lf 1597575)) (node (lf 93696104730988573316399126) (lf 891820488761327684) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 108807751488355205487820872) (lf 3473791)) (node (node (lf 99516339626117) (lf 138546787287116) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362592311) (lf 747680004065902600) (lf 4362592311) (lf 4362592311)) (lf 112434676557187076642734132) (lf 117660831105096)) (node (node (lf 99517145063557) (lf 10402267148) (lf 99517145063557) (lf 99517145063557)) (node (lf 130856783528134) (lf 882795691481890852) (lf 130856783528134) (lf 130856783528134)) (lf 1153058410180968664) (lf 1134993975838244894)) (node (node (lf 26941055082509) (lf 1130531059885998102) (lf 26941055082509) (lf 26941055082509)) (lf 843877) (lf 3309861) (lf 9371756731943835041836))) (node (node (node (lf 13221666949) (lf 100061195894838) (lf 13221666949) (lf 13221666949)) (node (lf 991287) (lf 972886381565771846) (lf 991287) (lf 991287)) (lf 15906726091) (lf 107213658587176)) (node (node (lf 100615985488019) (lf 117655261151318) (lf 100615985488019) (lf 100615985488019)) (node (lf 17114325167) (lf 108856349163528) (lf 17114325167) (lf 17114325167)) (lf 69827109511223) (lf 139651063988320)) (node (node (lf 96218610196615) (lf 137999715434510) (lf 96218610196615) (lf 96218610196615)) (node (lf 135804116066455) (lf 891820483057057840) (lf 135804116066455) (lf 135804116066455)) (lf 210015244632126) (lf 783718701655769128)) (node (node (lf 91277957943850287122169894) (lf 972867689868099620) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1925283) (lf 3408193) (lf 963864884700430380))) (node (node (node (lf 13356032135) (lf 1116998268757803072) (lf 13356032135) (lf 13356032135)) (node (lf 1548443) (lf 1071975468972752984) (lf 1548443) (lf 1548443)) (lf 1135037413930598572) (lf 94568939520044)) (node (node (lf 5972860937) (lf 137998775795720) (lf 5972860937) (lf 5972860937)) (node (lf 97926681115941660810297348) (lf 140753461166088) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 140204310421719) (lf 864776895462899740)) (node (node (lf 26940786663433) (lf 1130485979774369812) (lf 26940786663433) (lf 26940786663433)) (node (lf 8120901717) (lf 8560262135479863541828) (lf 8120901717) (lf 8120901717)) (lf 141304157634752) (lf 92364077596712)) (node (node (lf 11216124826914795126824) (lf 1130511269750145062) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 15638241445) (lf 3375457) (lf 864786792409727022))) (node (node (node (lf 1204243) (lf 1135012667536048192) (lf 1204243) (lf 1204243)) (node (lf 8389140541) (lf 1071986464089030764) (lf 8389140541) (lf 8389140541)) (lf 62129856913457) (lf 98966986031156)) (node (node (lf 1581213) (lf 138004547862536) (lf 1581213) (lf 1581213)) (node (lf 48933166964805) (lf 1153040261795479572) (lf 48933166964805) (lf 48933166964805)) (lf 66528306077785) (lf 774706002426953758)) (node (node (lf 11342758052) (lf 1098963531162615828) (lf 11342758052) (lf 11342758052)) (lf 794709) (lf 3195149) (lf 92366493712424)) (node (node (lf 99517816152213) (lf 108862053597232) (lf 99517816152213) (lf 99517816152213)) (lf 7986798631) (lf 3482023) (lf 819754095744565300)))) (node (node (node (node (lf 7158066364012550996100) (lf 963869282746941492) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1107989974220161190) (lf 1044942876092203076) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 108807751488355205487591464) (lf 756694358065217564)) (node (node (lf 98966046916740) (lf 136347495694412) (lf 98966046916740) (lf 98966046916740)) (node (lf 4228309023) (lf 1062931982679457800) (lf 4228309023) (lf 4228309023)) (lf 139104933028069) (lf 5637767203)) (node (node (lf 125906229502117) (lf 118757658394636) (lf 125906229502117) (lf 125906229502117)) (node (lf 64327403610181) (lf 140748494602276) (lf 64327403610181) (lf 64327403610181)) (lf 2056427) (lf 774711499716657192)) (node (node (lf 90673421238059478307651620) (lf 1130534358420930582) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 106994141370981130044981282) (lf 3309863) (lf 864785692898099244))) (node (node (node (lf 1006706695) (lf 100062001266742) (lf 1006706695) (lf 1006706695)) (node (lf 991285) (lf 1062958374113345606) (lf 991285) (lf 991285)) (lf 1941613) (lf 92365419511843)) (node (node (lf 118209782145159) (lf 136347495825504) (lf 118209782145159) (lf 118209782145159)) (node (lf 17248559295) (lf 17180262408) (lf 17248559295) (lf 17248559295)) (lf 69826975162423) (lf 756690504137375772)) (node (node (lf 127004935774343) (lf 138001863180302) (lf 127004935774343) (lf 127004935774343)) (node (lf 9076770979996205891734) (lf 1044943972181000240) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9445881521099734106334) (lf 810740297004122152)) (node (node (lf 130853629149350) (lf 1062939682415673380) (lf 130853629149350) (lf 130853629149350)) (lf 7315726437) (lf 3195205) (lf 1144008871808598060))) (node (node (node (lf 9740205152082650513412) (lf 105559559340096) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1564827) (lf 140751985139800) (lf 1564827) (lf 1564827)) (lf 69826438291503) (lf 1135014320024813612)) (node (node (lf 1302683) (lf 137999849668616) (lf 1302683) (lf 1302683)) (node (lf 125357547602052) (lf 118753161773068) (lf 125357547602052) (lf 125357547602052)) (lf 140204310323383) (lf 85767544733724)) (node (node (lf 57727112241161) (lf 1130494775867523092) (lf 57727112241161) (lf 57727112241161)) (node (lf 1777878) (lf 8560262136579375169606) (lf 1777878) (lf 1777878)) (lf 3219847) (lf 92366493515816)) (node (node (lf 12282405043) (lf 1044926383417786406) (lf 12282405043) (lf 12282405043)) (lf 16443547845) (lf 3309923) (lf 95663954690094))) (node (node (node (lf 14161191059) (lf 136347495596104) (lf 14161191059) (lf 14161191059)) (node (lf 8389107757) (lf 1099009161364930670) (lf 8389107757) (lf 8389107757)) (lf 1990771) (lf 864791194952532022)) (node (node (lf 1351843) (lf 138005084798984) (lf 1351843) (lf 1351843)) (node (lf 48933166964745) (lf 1153012774138593302) (lf 48933166964745) (lf 48933166964745)) (lf 141303956300021) (lf 810734799445983262)) (node (node (lf 15570641062) (lf 738675561106538518) (lf 15570641062) (lf 15570641062)) (lf 696397) (lf 3244303) (lf 1134999473396514856)) (node (node (lf 1098981675319574692) (lf 127553751547952) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 15638257863) (lf 3309943) (lf 864790092018352180))))) (node (node (node (node (node (lf 1138821) (lf 98963563282484) (lf 1138821) (lf 1138821)) (node (lf 1499191) (lf 138004682096688) (lf 1499191) (lf 1499191)) (lf 16577781959) (lf 3219847)) (node (node (lf 46731190509587) (lf 139646433361992) (lf 46731190509587) (lf 46731190509587)) (node (lf 12685058221) (lf 140754334679156) (lf 12685058221) (lf 12685058221)) (lf 2007157) (lf 107214598307894)) (node (node (lf 29140078370853) (lf 10401988620) (lf 29140078370853) (lf 29140078370853)) (node (lf 57730333745161) (lf 8707836062781040951318) (lf 57730333745161) (lf 57730333745161)) (lf 136905775456473) (lf 864777994974527518)) (node (node (lf 11611234443) (lf 137998776008726) (lf 11611234443) (lf 11611234443)) (lf 1024029) (lf 3440927) (lf 783720900679024684))) (node (node (node (lf 4630585349) (lf 1144013269855109172) (lf 4630585349) (lf 4630585349)) (node (lf 4362526773) (lf 1130534361507938372) (lf 4362526773) (lf 4362526773)) (lf 1117020816129425576) (lf 107212853477404)) (node (node (lf 3691175955) (lf 117654187327572) (lf 3691175955) (lf 3691175955)) (node (lf 12953575607) (lf 1044925280483049480) (lf 12953575607) (lf 12953575607)) (lf 9298276040563618513076) (lf 10939531348)) (node (node (lf 8412526040113556504708) (lf 130852286480396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 65426915254343) (lf 8707908128071660404772) (lf 65426915254343) (lf 65426915254343)) (lf 9445872513900345131196) (lf 9371720700947792756776)) (node (node (lf 1062952877763674276) (lf 1130494776941264932) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1876131) (lf 3244337) (lf 94565516771372))) (node (node (node (lf 2617368583) (lf 100063075106870) (lf 2617368583) (lf 2617368583)) (node (lf 499755) (lf 1130537660177088582) (lf 499755) (lf 499755)) (lf 110016382146554406048989228) (lf 878297596391964716)) (node (node (lf 963870386419851398) (lf 10401972232) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1614019) (lf 972886377069330440) (lf 1614019) (lf 1614019)) (lf 136905775538391) (lf 783712103512260636)) (node (node (lf 8486285992611741450374) (lf 129752774836238) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 66526426882133) (lf 1062977062656868400) (lf 66526426882133) (lf 66526426882133)) (lf 141304359002361) (lf 819747497601056808)) (node (node (lf 35737416622121) (lf 1107975678689460260) (lf 35737416622121) (lf 35737416622121)) (lf 7315693605) (lf 3227975) (lf 819750794525327406))) (node (node (node (lf 9887652997285959254020) (lf 105560633147456) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1400987) (lf 1130534363923857512) (lf 1400987) (lf 1400987)) (lf 17114718439) (lf 95662344003630)) (node (node (lf 103364630364308) (lf 108862053597192) (lf 103364630364308) (lf 103364630364308)) (node (lf 12027664485213765386246) (lf 17180262414) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 9150697582724241866934) (lf 1134992876326518812)) (node (node (lf 7046766629) (lf 1130512368053829652) (lf 7046766629) (lf 7046766629)) (node (lf 2056415) (lf 1153051261475323992) (lf 2056415) (lf 2056415)) (lf 3482023) (lf 92365419806760)) (node (node (lf 1482805) (lf 1130534359494672422) (lf 1482805) (lf 1482805)) (lf 7986815079) (lf 3309929) (lf 95665028595758)))) (node (node (node (node (lf 1138823) (lf 98961684267060) (lf 1138823) (lf 1138823)) (node (lf 7986405399) (lf 138005219033136) (lf 7986405399) (lf 7986405399)) (lf 66528037642313) (lf 3383707)) (node (node (lf 29139004465157) (lf 6443139148) (lf 29139004465157) (lf 29139004465157)) (node (lf 16980091053) (lf 972858889278226440) (lf 16980091053) (lf 16980091053)) (lf 68727329169461) (lf 107215269396544)) (node (node (lf 88255274414894044026257412) (lf 90170355646476) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 59928551661581) (lf 747687701318516772) (lf 59928551661581) (lf 59928551661581)) (lf 141303956185305) (lf 86867861733406)) (node (node (lf 8633859947400709554314) (lf 972862741730230294) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1826975) (lf 3195173) (lf 810742497369554988))) (node (node (node (lf 4630683653) (lf 100062001168438) (lf 4630683653) (lf 4630683653)) (node (lf 4362526761) (lf 1130538759554515012) (lf 4362526761) (lf 4362526761)) (lf 136355080077480) (lf 783718697226534947)) (node (node (lf 30238650327059) (lf 138546787385428) (lf 30238650327059) (lf 30238650327059)) (node (lf 12819292319) (lf 1044926379994693640) (lf 12819292319) (lf 12819292319)) (lf 1135043461982748852) (lf 13087146080)) (node (node (lf 88859811120682653817520134) (lf 17181138956) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 135804250415303) (lf 140748628820006) (lf 135804250415303) (lf 135804250415303)) (lf 2089087) (lf 783718699239850024)) (node (node (lf 61026184060967) (lf 1130511269615927332) (lf 61026184060967) (lf 61026184060967)) (lf 1892515) (lf 3522875) (lf 1116987273641558060))) (node (node (node (lf 4765048839) (lf 105558217130048) (lf 4765048839) (lf 4765048839)) (node (lf 1564861) (lf 1044953871208480856) (lf 1564861) (lf 1564861)) (lf 1135037413930598572) (lf 94568939356204)) (node (node (lf 5972877321) (lf 85222083428360) (lf 5972877321) (lf 5972877321)) (node (lf 1613893) (lf 140751984590856) (lf 1613893) (lf 1613893)) (lf 140204444672183) (lf 819740899189112860)) (node (node (lf 26940786663461) (lf 138005219033102) (lf 26940786663461) (lf 26940786663461)) (node (lf 53332287332425) (lf 140753863868464) (lf 53332287332425) (lf 53332287332425)) (lf 141304291885304) (lf 864783492264230952)) (node (node (lf 62126769446957) (lf 91269867372582) (lf 62126769446957) (lf 62126769446957)) (lf 15906709733) (lf 3424599) (lf 9371765740242601426990))) (node (node (node (lf 9961448981879698046982) (lf 1116998268757999680) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 4362575925) (lf 1130538761970434152) (lf 4362575925) (lf 4362575925)) (lf 1144045712696983726) (lf 107214061568046)) (node (node (lf 999903581552459926) (lf 127553751547912) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15503909063) (lf 738671705970737172) (lf 15503909063) (lf 15503909063)) (lf 8121147509) (lf 1144000075715575836)) (node (node (lf 57727649128457) (lf 1130531059751780372) (lf 57727649128457) (lf 57727649128457)) (node (lf 2056395) (lf 1153055660864077932) (lf 2056395) (lf 2056395)) (lf 3227913) (lf 92366493614120)) (node (node (lf 7852171301) (lf 140754334040102) (lf 7852171301) (lf 7852171301)) (lf 7449927751) (lf 3285391) (lf 819754093060210740)))) (node (node (node (node (lf 1204363) (lf 963869282075836468) (lf 1204363) (lf 1204363)) (node (lf 135801968418967) (lf 1130512371275055172) (lf 135801968418967) (lf 135801968418967)) (lf 108807751488355205487820840) (lf 3506559)) (node (node (lf 810733704834072708) (lf 139646433132620) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362592303) (lf 82466593488904) (lf 4362592303) (lf 4362592303)) (lf 139104933028083) (lf 7516782627)) (node (node (lf 125906229469349) (lf 107762541953036) (lf 125906229469349) (lf 125906229469349)) (node (lf 16309215443) (lf 891802890870849572) (lf 16309215443) (lf 16309215443)) (lf 2072827) (lf 1144001175227203614)) (node (node (lf 59926672416805) (lf 1062934734277804054) (lf 59926672416805) (lf 59926672416805)) (lf 942181) (lf 3162407) (lf 819749695282135084))) (node (node (node (lf 13221798021) (lf 963870381587398710) (lf 13221798021) (lf 13221798021)) (node (lf 4362510377) (lf 1130522267014070342) (lf 4362510377) (lf 4362510377)) (lf 15906726059) (lf 92369916100648)) (node (node (lf 118209782145171) (lf 1117010363385905238) (lf 118209782145171) (lf 118209782145171)) (node (lf 17114325151) (lf 118753161773064) (lf 17114325151) (lf 17114325151)) (lf 66528440148023) (lf 711654509474201628)) (node (node (lf 127005338443943) (lf 91269867290638) (lf 127005338443943) (lf 127005338443943)) (node (lf 9076798002144061571270) (lf 1044942872669356080) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1720444884563640382) (lf 9371729708147047514152)) (node (node (lf 131403384971431) (lf 1130522264732368932) (lf 131403384971431) (lf 131403384971431)) (lf 1990851) (lf 3473729) (lf 94565516967980))) (node (node (node (lf 108862792450183) (lf 1135012667535720512) (lf 108862792450183) (lf 108862792450183)) (node (lf 2056381) (lf 1130534362850115672) (lf 2056381) (lf 2056381)) (lf 138554371768492) (lf 107213927219244)) (node (node (lf 729109) (lf 90170355646472) (lf 729109) (lf 729109)) (node (lf 97926681115943859833552900) (lf 140753863868424) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 140204310421687) (lf 864776896805077020)) (node (node (lf 57727649128487) (lf 738675560972320788) (lf 57727649128487) (lf 57727649128487)) (node (lf 6510288969) (lf 1153040265016705092) (lf 6510288969) (lf 6510288969)) (lf 3162371) (lf 92364614467624)) (node (node (lf 11216124835161333661736) (lf 891803996086911014) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 16443613413) (lf 3514795) (lf 95663149350958))) (node (node (node (lf 1543675923) (lf 7516815432) (lf 1543675923) (lf 1543675923)) (node (lf 4094074925) (lf 1130534364192292972) (lf 4094074925) (lf 4094074925)) (lf 62129722695729) (lf 107214464090164)) (node (node (lf 12886196380) (lf 130852286480392) (lf 12886196380) (lf 12886196380)) (node (lf 57729259987013) (lf 738672805482364950) (lf 57729259987013) (lf 57729259987013)) (lf 8121131113) (lf 774706003769131038)) (node (node (lf 127554691580068) (lf 1130537656821645332) (lf 127554691580068) (lf 127554691580068)) (lf 794701) (lf 3244301) (lf 1116985074618466344)) (node (node (lf 103915996881045) (lf 138001997414448) (lf 103915996881045) (lf 103915996881045)) (lf 6912794663) (lf 3277173) (lf 9150404814656219037748)))) (node (node (node (node (lf 1089541) (lf 963869283820683316) (lf 1089541) (lf 1089541)) (node (lf 1107989974220161174) (lf 1130531062973005892) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 108807751488355205353373736) (lf 774708756574732316)) (node (node (lf 810733704834072708) (lf 138546787385420) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8523341879) (lf 140747554865160) (lf 8523341879) (lf 8523341879)) (lf 139104933028021) (lf 5637767235)) (node (node (lf 125906229436549) (lf 138003205521420) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933972254741) (lf 7969876235535350530084) (lf 48933972254741) (lf 48933972254741)) (lf 2072701) (lf 774711499985092648)) (node (node (lf 103365704237220) (lf 1130537656955863062) (lf 103365704237220) (lf 103365704237220)) (lf 1892581) (lf 3326247) (lf 864785693971841068))) (node (node (node (lf 1543577607) (lf 100063075008566) (lf 1543577607) (lf 1543577607)) (node (lf 532521) (lf 1130533262130511942) (lf 532521) (lf 532521)) (lf 68727060930637) (lf 92369916264488)) (node (node (lf 819742003734659206) (lf 138546787516512) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 17248559293) (lf 891820483057057800) (lf 17248559293) (lf 17248559293)) (lf 69826975031351) (lf 756690505747988508)) (node (node (lf 100617059360903) (lf 108862053597198) (lf 100617059360903) (lf 100617059360903)) (node (lf 9076798002144061472918) (lf 1062958370958917680) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9445881521099734106302) (lf 810740298346299432)) (node (node (lf 130854635823274) (lf 1130533259848810532) (lf 130854635823274) (lf 130854635823274)) (lf 7852597349) (lf 3227973) (lf 810743595539005486))) (node (node (node (lf 1006739467) (lf 105560633081920) (lf 1006739467) (lf 1006739467)) (node (lf 2056383) (lf 140754334449752) (lf 2056383) (lf 2056383)) (lf 13503521126143666995246) (lf 810743601377476654)) (node (node (lf 1269907) (lf 10402267144) (lf 1269907) (lf 1269907)) (node (lf 125357547602052) (lf 972885277557686284) (lf 125357547602052) (lf 125357547602052)) (lf 140204310192311) (lf 85768350040092)) (node (node (lf 3288670245) (lf 85222083657748) (lf 3288670245) (lf 3288670245)) (node (lf 16644776150) (lf 1153040265150922822) (lf 16644776150) (lf 16644776150)) (lf 3227907) (lf 1116985074618269736)) (node (node (lf 12148170899) (lf 1130531060959739942) (lf 12148170899) (lf 12148170899)) (lf 16443547813) (lf 3342691) (lf 95665028431918))) (node (node (node (lf 7748434236364146507923) (lf 1117010363385823304) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953559221) (lf 1108016360619688046) (lf 12953559221) (lf 12953559221)) (lf 7986913395) (lf 107214598111286)) (node (node (lf 1368227) (lf 135250333057032) (lf 1368227) (lf 1368227)) (node (lf 57729259986953) (lf 972859988790083606) (lf 57729259986953) (lf 57729259986953)) (lf 136905775554793) (lf 810734800788160542)) (node (node (lf 15570641060) (lf 1130493676490096662) (lf 15570641060) (lf 15570641060)) (lf 1024085) (lf 3293455) (lf 6641611587432091074604)) (node (node (lf 1098981675319574676) (lf 138004279394352) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 15638257831) (lf 3342711) (lf 98961147363380))))))
set_option maxRecDepth 524288 in
private def p19986 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18142ab439d8bbe0e722afc5dd073909362d6824c8007157c00145578aae000a2b0c5610005158e2b1800298330ec42274c05809230a25f0c04f183117fe17e85fe82170f1c08545f7809e17da5e8c16717a10b6e16382da8abb14642ae4baf858e2eba5e3c2c7178d2e9e0298ba6978b0ffc5e2407f81be01fa242c51b0909063e080818e8a7b146429e45418a3215022a1c5190a85051e07f8146828b03fc0a240e781b6039a093c0fd024d049607e8124824303f4090412381fa048a21dc51d087514a628b85288a4f145c29342f385920bca18dc2cd063503be06e80ee8a5b145c29642d9858e0b625cec05117392f261c68bc8866b101c19a4bb785622eda5e5c51917952e4e02a8b9285bb0b1c16e45f384c2096c10e42e587d20b1460282e483530c042f9412f87d603ec5f0812e8347068c12981a898b3017c0394c4f886611322fac2ad0be9167e2d8859e985f05b46174c3382b630ca062c325018930062008c4e8be700bc5e785f31801315e0ad84f317da2f865f0841a973b03fc10c8b9c98ab301c20c44e78a02139a600c2c307823002625c2c518950b5616182d498a703ec0974c3381f60fac6194c51851609b260ac0fb185206cc60a4c4f8a72138a0a5c05101fe08640a54c1f87ae307a626c3e905d1312e19482ea86cb03ec1b24c4987d6305a623c3c107ca11d420c4c4587d2301a2f4c5730bd21062621c5e90ae52f262368bc8985f11dc20c460f80a630ba19ac2c900a60cd417945fd82b201041fa84ef0bf915e63028578888f06641e2830f088d16ae30785ab0499310621183b8982f03ec0aa8c16987f120427144af81fe12ba61ec5f900e517f65f6847f098217f42cf4c3b89a60882618c04f186130e6140819e986f0ba461ac0730afa171a619c20b025d30c66098c0f17db03ec5f644478862111a617c3fd174d30b61d683af0039303e60785c898570fcc1744bbd85920fec5de4c2987de0ba2613c04305d1309626283b88bff010c60945fd8b6217fa2edc6070bb60e72261c3f3058a15c419585c90986174c2fe414981fe052216fc3d305bd308e07d804117db0fd45f64c218866114216fc2c705bd307e2408525094930760c6826c9837009c19f42df806a0b7a60cc0fb07ee04ba60bc1ad025930562e48c0f0259304e16283f3064e0baa2ecc005002a1762608c005002202622e2c5bd0b89303e2e9859c981b0ec42374c0b877a106a602cc050835302620d8c0785d230165eb85e086cb06bc096433f85860f2418e82d485cf0b14173433d867a0d9419f4c0389020f741dc4c01863e0b525ffc2c70bb115c61f9832b05d5088e2e985708443088412c822297fb0f44286842a97a303e45e84bfb894a078422945f98b3615f62fc857c97f3002400280be97ef00140604205899a133c0614201840a09441004bbf854a2e5629985d196fa03aa257c0550ba112a615a8b94818f0f4c21240c3818e00440614457899e2efa229c4af074612a21d0c4570742114a5fac3e908352fce156821a8c2701e406045e98b6217a2085c0f90052066c085460380f202720a5c409029516ee1548b988b5f186412685bb0b5d16a630986030b510b8616383e105c12fc627284e304320ce25f7c101030e00725efc04317bd2fb6106812e97d7004c1dc45f787ee0ba616282e889270b1402782ea821f0f2c08784930b27164c2f785f697d307741364be784aa099c0cf4be581fe10141dc4be38b2e15aa2c7c05d0b1e181c2b645a78bf2169a5f0c5970bc12f7e16282e90b8701742e186050ad525de0f6897689070ee428d848306e52f761fc842697b708d412088288a4709d429142d385860b4a5ecc2c505c92f5e30285c297ab08343a24bd381f2042a5e8c1ed078600b40864bcf87820c0420d4bcd80f202625e5c391056e150a5dbc5190716137c2a04587853a02a40754565852e2eda2aec2ab0a8514ae19685650b0d028628b85290a5612041eb83b88137026c00480a085b700d416d455b800615742ad4bc9856a15125e3c3d305b12f161ea817308512f0e23a83e508392f061e1810a974f0b245d34bbf856214fa5dec32f05e52eee0f2826c9773077410e4bb784ea0aea5dac0350139151628c854497670b1c1704bb1858e03f401b801c975f0f6416c45ed8c0a17b25d6c94b12920dca5d5cba90bc50b761f0803705b917062e985c09753181c2c744e78902139a5d3c33105e52e9603d826c974701e401981f901390186070806097430f6c2284b9f862606fa5cec40902912e6e07f814a973306140df4b978762129a5cac519071a11b42a14b9381fe102c0a54b918a96151c43845bf8b7e15de2fc85768baf145c29545bd8c0e16f22e8c40b0291168630585a08b9f175c2e845658aca173a5c7c5c10ba616525c6c281170914fe28c853e8be716f430385e288f317cc23c4b8b830a06ea306c3fb084910be1cf84e4885b10b41cf842e8be7183430785f08acf159c2f94b89844a09840e14b878202040c1364b85830a06925c1c111050e067a5c0c2cb059a0dca2fac1dd030a0a1c13645d987ba0b7a2dcc58d0b2f18142cb45698ad216e22acc5590bb20e722d1c5f50b451826305860896ff16cc2c1c60f0b052df630b858b8bae162a5bdc60f0c192de6128821c96ef0a240fe4b7585762dce306860f0b652dc621d826706e5) (ReplayFast.packedGroup 6 0xc3c4fa86910c970be446f404784aa099c0d280df04ba03843268d0d0372345c32580fd176200741648d191222241c48b8919008e300c17c88c69a33066468d86448c97097412a8267034a19340dc8d0d01be038468c81990c96191400e82c71a37193c18789d3035a24ea68cc911120e243c0d681970c89192e12e825504ce069432681b91a1a192c0cc83a70c9e0c3c5d9865908ee2872325c1990c8a0ed41d783a70cb211bc0e5864b0c9e2ecc212830f0a9628c268bc64d01be038468b81990c8a072432d86590039344e06f80e11a25345e0a68911029e055c4878c87124134565f1805c9a27048c07e83a50039193e06f80e10c9e194400e4d0f9a1e053c0b088da9a1f26940aa88d69a1b095413381a50c9a037c0708d0d003a343c5108d11874e2eca687c9e101fa26f40a78925199616342cb8d0f062628f2687c3f7009e343a686c25504ce069432689e1124a0b1c1648a21147a00ac1fb804f1a1a26f40ca83cd029e2f4c2c685971a1f31944a34d0d93c20b2451e83f7058e288401583a5024605344798d0985f22f7a32ec40d02f9193606f80e101fe007416382c9074a19744928a21147a00ac32689bd024605340b988f314c20c14683c3e917bd19361d28405032a19345308c85029a10a2642c2c714420f3401582c9147a23cc17c8d088c9b0b2451e82c714420bdc326465d858e0b243238197078e19446838917123200c432e892108ee0fa417b8163190a174a32ec1970ca2341c20282550cb610fc32e892e9a17036448e4d07832e0b1c2028255061e341c50e865b087e28c432ec65d194a14b2684c0430b1d341e0cb84770cb5191e1d282c9058e191c0cc8651061e26b450a812302e6238c50e82ff0c99191e06f80db118e034c04c89088c8b037c07086470c8a0072682c197121d0ce601988c701a62422166c2cd05920ce2681c13b02f134060c581be8937126c25183b899ff0a442944cfd88da06f20e0c4cd071615020dec1c104b606f267dc4cd179133e6156813316e717cc0dd412787aa049a18ccb730a6501fe18c807e99ef0a142eb4cf5866a2f0410e4cf388b633c61528534981b0eac6064cef899e1502676c2910bad33ae24f85288b9f0f5c610430b861601822afc5610abd0cb62e7832c99d3061423682b5037d339e22d853499cb04440ba4ce383ba07fa670c0a3044116a62d48532828b10140a24cdf896614ca66ec19f07b6049266dc11119b214940d04cd9822207f223cc4790a69335e13081a099ab096c0d04cd3897e14ca668c29f096a14ca0f5c1eb0b55333e1ff81448b9f173c30b4ccd833e2bee0c4844c955b00d460f4a99814612c410f4a95826606e2090c3d50241012e57d804b009e013454a404b95f62ab40258a9895f700fc020804315f5332e1e68c929993057c6614cc782be324a662c3d1197d330e0188ca1171e0cfa628c3f7025912ae25584a503ba31422c7c58f192532ce659826c998300942c78cb6997f0fe4284842687930c8c1e44c69864a081c6344c7b98f6043265ec05f025632ee03780af0ab5320e0118303190532e601983df03f2049265bc3c3192532d61f482ff004a0f0c6554cb38872063a658c3c307ca11d46428c92995f008401e805c995b0cc45e04cab8bd20172654c1b318f904260f6810897ff00d45ff4ca7804e2f7a1b2c3f106c932860f78ca0994b0f44284842499470f341694c9987e2008464c4ca18796043264fc2f905d132760108bde9937077410f4c998366017464bcbe3025932562058146992700a40ca8bd299230c941764c8f8096082c6294c8d80620bdc0868bab17e931fe63f85e299170774156821e99130a1c5c24c8787aa048a642cba90bc61062641c31f05a932061f0812298ff2ea40864c7d87d605740964c7b83ce026a625c04d1895139e204821909cd03a607480f6986b0a9c16045e5809230140d88c348b5b10240a344c1898216b42f24c79831a0ee263bc27f03f931d60d8845e98130fa41e08c0898e702942ad45bf878a017c015819900d216fc1694c7187f20f3c2134c6f856209b2619c04b1865300624084fd1801177621985dc98db0f0427c812e98d70efc27b841a87930f2416a4c6998a6303c1754c67871e0abc0774c65835a04b25f8c3f7035a2fc2001c00300e517e60d685f8987f178420b4c3d987a04aa2e2c3fb09fe30fa001c57d0005107e2e282ea883b107c1ca841c98c7178420a49b3936226cc1b94b89855a2e22630c58301d5317e02381ad07d604b262ec3c10831316e20182f298af17dc624cc0f17c12de65bc82c0985f08c43f94b11962217da614c3bf09ee107a60fc3d91765305e2118c158a0e143424283b8980717dc1fb81ad162117e603985f902592c462e5859f02592c3e5878b1b02a62c42587c15b02da2c3a5f8cc3d02612f0620582f296e310245f8410f81f2043a305c3bd185d181e1f58c568c0b0fbc60a44c3809a130a2fec51d16e117ee01e8c488bdf08342fe444788e6111a2efc041182d17761638c028ae30b142b845d381f22f02084c0f90211043607c810c85af0b0c16b413181f604c2095c0fb02550bae16282ea825b03ec09642ed858a0bb22d8c4fd183d158e2d885628ae716c42b945618ba615822e4c5d30b9115fe2e9857e849b182c12645cd8c1617322d6c5ef0bf515d630385748aaf)) (q (ReplayFast.packedGroup 6 0x341a02cc06b008e0754510801f124a01644de8033010501660b08ccb0b2a088c02c8a3d00860be402e405982c2332c2ca82230b1a15e402c8caf128d016602c831314ea251c19cc05f036201ca0eac03511e6020e069897080d316442bb88cb00be01a2035c1d504aa099c0d288c70332036c035830f0d860dec3d5406b808e01ac0ea88c70332007c19c88e301f200d42df831311ce0b142f488cb00be020a2f4c049119516fe1e38cc68107020c46743ef87a2143421241d580d607541f7831312310fbe0ea806b008e007c48385e912420fe40b583ef05f20bf448b891d018e143c49743ef803e17a4490804300ba15b42b585bd1752165c1f785bf02e624441fb8c6487df243c1e383ee8b7f007c06f80e1176200cc48b8909078a320c1e4891d17fa24a21f7cd0517a6243a0eac06b008e007c12a8267034a07541f785bf128617a60218477077a05bc17f83e9195516fe02182c50332007c02f85bf0bd2287401b8035137225b407c81610216020e2c685910aae15dc04180668bd30be42d245bf88ee0ef40b782ff07d217a465743ef8626066451c847707de00d40eb43ef8c9e2852190c30f060a0b4a116cbe3195d07560ea8161078e324c2ca822300d6011c00f8313045a163c6578043127d08b612a822d07f2066413381a506420be41f78a29006a034c4ba43ef84aa14b4082826303fa07bc2df878a864309542968161078e324c2ca85c10332007c13381a5148a0c841f785eb8a1e292a1f7c0c7142a0c3c16b87af09121ec2190ca45020a09541318a350606285401a820312ca07cc190878c845b0fe41e88425194a143406c8a5c83ab0664023825504ce069406f80e103aa0fbc0ba8bb100660f5408a85eb045a0c3c323422d84aa1e2c11685d70a1208f43d7422d81b61b0c3c580890f16097413189610bfa1ebc253822d090208743cb45fd8a1a1e8418189688bd7095406d852d0bd61e2c36187b10f52123c04889748bd70c3c514896103e216fe3c8843f0f250fbe0ea819900d6095413381a507de343c2df83d1197e272a2dfc2550a5a1c94391843f0e3d0fbe035804704aa099c0d280df01c22ec401983d50242066412a826302d616fa0eac19900d6011c12a8267034a037c13180e102d60fbc0ea8bb100660f5409085bf83fe1c7c65f830f14610fbe0b9804703ab24cc02f816b0332007c1f7856d0aea01a418781d48b4b0c3c2df45618bd61704169406b84ce09740df806a88bb2ea42d2433991c600dc46b41d781a625920eac9ad006a034c4ab406b867207540eb88d704aa099c0d2804700d611cc682872302fe0fbc2b785a700da24ca1f7c01f06e20da41b683ef00ba010c01f80d9136625f430789b487df034c06c80cd12ae26d44be80350c1e26b417c89b083af235c0a68d0f02de051c1ff89b883ab0ce40ea814d1a1e05840b1814707fe23ba0eac1d504aa099c0d28047067201ac6828473021616442d381d705720fb606d80dd01ed075612a8267034a011c19c806b1a0a0da41b8836d0bfa007c48788c7078e05845e9858d0b2e0754488804106c907562188473121e0f1c00f816117a62ea42f1858d01f2002c006825504c6075449083ff1736117448b82c307da156423e83b907a224a40fe81ef0f210fb61f683ef125a24645de8d0a88bb243c07c800b001a0954131803507a624240fd83b903da11f4324877f0ab20fb422e892d09ae1e520eac3e508320c1417f8307122e246448e8035195a2424064890a80db06c40ea406b9a0a270447b806b01f2249c00f80db01ba0584085862d0e321ae4378859500da25cc01a8a25061e1c7a036c9271292017c03680830ac101ae493814d021616442bb806b006a23dc069897280d7249c00f80dd144a0c3c3c186f506e20da41b6806900d62eb219cc04704aa099c0d280df01b603845d880330672289449388f712e60c3c0cc86c30c420454044878a8c431c7c0aa816f13ca29941ff81468673038406f8bb1008e095413381a50c420ce423981990c9a193e18787ac8c9b0664471864d13a6051c20583ff142a287417f816f0e3919360d781550e31188601980e101be2ec400f811506721884471864781a62582322c32f043d18860cc80db061e0f1422387830d861e2c2f581af0b820b4c16b809112b6233c0b9830512d9011e12a8267034a037c12e80e1008e196407e81051762344c326801d0c8a18840cc8647124e24440dd8473035e19ba310c2c904ce036c12e892514ea288451e864f037627840d7866b00ca1882327c3ef005605340b988f314c20be4021805d08ea310c62e464584aa099c0d286590c9a011c12e864f14ea196c0df86448cb706c44a3464f84aa099c0d280e101be196407e801d0c9a0414023825d0c8e06ec3278d108cb3011c12a8267034a097434881bf1a0a037c07086451a22193c53a89bd035e278407f801d075a051c0a68c848c9f193c18780df01c2196c00e83a70cb22ecc68b465b858e196c68bc4731449344632280df01c224944938473035e244407f865b003934166888d05124934460ca81991379343668681b1035a2792686c37106d20db449b81af17591a4612a8267034a28043488914808f095413381a5008e280448a864d0d2326a40cd80df01c2193c18789f1058e344400e464d922a280406f80e101fa2ec400e89f10592) (q (ReplayFast.packedGroup 6 0xf142838429178a23fc10e8c170c1e236a033c0e101be2ec4189806711ce238c47782f507f21094475850f1205019e03382f9060628e451a83f90bd61092033ca15143a0bf41fc84251432143c518403f808e099c06f825501c200fc03380871762067c3164087862601b418282ff0c9101b647382f711c5019e01f82d3008e019c0438307060a0bfc036891d122e2464556866a80db01b45d78a24813f07cc38d406d82de2ebc23a89ad1276065465b845d00d902465d78a14810f019c16988c711ee235c23a819502c632dc2c885a700da232a033c03f05a6099c06f825d01c22ec403388c711ee238c23a82f711ce232c0df81b1010e05340ab8c9511b5021e07080df01fa0b2400e80db0e6a1b24089878700ca1f7a033c0e101be2ec407e82d302de0c1417f8a25142a11d4164801d00662584512826701b609740df893b03621cd4364811501121f1201fc2d3067e13b40b7866f03aa008401f8d07010d00fe03384ed05a60cfc33781d501c2037c5d880fd05920074019816f04ce09745cf803f0ad6088c2cb85e70122075c4a485fb13ca102c5d3809e83af11d462387d9036224ea04fc9730192266a048ca55188e286201fc021195e01744a0803f0b6224c2043c62103ad019e27682d3067e19bc0ea802101c2037c5d8804707b603f40b780db0866196432482c307820c4c49f805f007a32bc2b6856b0b7a15d42cb857905aa17ec03989d70356114420281470322044c0888067003a027c4b280870122186c2ad465989da0b4c19f866f0cb2075607080df17620b4c48e89170cb60754493465b81c2037c5d88917004e0f04169816f08ea0f94623865b0bc224645eb8c2683ab009c0ea466f85a613b434884750cde243c493802503ab0c4c0ea89188d8718b448b466f85a61a4423a84ed02de008433782d302de0dc41b4836d06262704660803d17591a46276833f0d220954133819f01b61b6c3d3806510ed1a46169816f123a243c1e180250cb624641f4804318a9196e169816f0626249c1f284191886196a337cd0702de0dc41b4836d1366330401e893e8cb7017401f865a8cd72424064865b8b62242a32cc02103a9192e4878919008632d2276c4ed11ee0b4c23a88f704ce097446581bf03621f622f2c05f0bc913b6169816d008e240c32588e3118e0c4c47383e90c9a13b447f464f864a0302276c4330bd213b447d83d70a4a1132326c433080214e423788cb0356017c0248c368bd317a4604464b918e0b4c023826701be09540708bb1033e235c0b18cb111ee18b621983d908a10cfe169804704ce037c12a80e1067e036446388e307b22ec40cf88d702c632dc6588ba911ee178c219862d09ea23ec4818525089d18b607080df1762235c0b183c317ea18b2324c31314290cfe16984f9067d191e02182ea8c43037c06d803301310cfe1e080df01b605b4310841b0352178c2de8ba901b2231c467802b19960cfc46b88fb006607e404f462187ca0fa431080d90c5b0c4c473462181b223da2bbc43317c90b4e2bb82d289e3307c4f844b587ce13c420d42d385a627f425a817111bd12d616989fd0c4212d446f830505b227c22d8c0df01ba0cc406044b585a627f425a801f13f2011c46f862d00ba088c2f3856d1752191c4f883c10c92106c2d884f3141919261f283e9140a0c4c4fa45b198d628242d88a108c8f00dc01a89a917a2257a316c043008200fc4fa89cf130a102c5d34621896a007c4fc82d313fa011c1dd839f07b20f6c4f88621007227f446f83051352036c316859518f518b6111805d008600fc4fa8ba7130918860b389a88bfb037c06d8098896b037c06d88df01a602644af42d381c2037c16985fd003a170402384b5059227d416389f107660f3c133825504ba098c1e283ef0a1e141c2948a0d089e067c5e2864b139e0874307c20d0cfd17f602380fd04aa099c0cf83b5079e11422e0c0df01c230b22dfc3030ada15ac2de8bd7183617fc50484ff14190b4e46f82d3008e05341e7842907fe05644e7457781b2237a169c2d3096b237c06c89f885a70b4c4f8801f096a0f8c1fe89f51a12237a25ac0470b820f161e7842485a7011c1e78037006a26a446f8165078a0b4c2e08424878f10cc60a842485a7257c46f80dd07c60ffc1fe89cf13ea0104064898500b20c945fc820717c216742e482ec818f083439c405981be03740604047808e016416989f1006e26a446f816504aa099c0d2804700b2280448a82d313e20f1401b803512be007c06389fd1352042c2ca822311be0f1c25a89f500860bfc02e44b5974e15da1e3c9fd1352042c5d485e30b1a165c0cd83c711be0da412e83e30b7e0bfc4fa83130816101c50289cf02f228342a284710082314c39384b5082d16fe4d4819b11be037c06e871d0192340c05f8984818f00dc4d48a01122a042c2c68597006a257c46f80dd0b7e031c4fa83ff139e2f84064820717f22612063c0c70b83143c50845bf8c1e15de0648984878b00d44af857711bd0b4e02c89151402011c169819b078a26a22bbc0d513f10b4e02c804705a60f1601988df01a6257a169c059122a2804023801f04aa099c0d288df13520c3c1e2826704ba098c0b2810b0e3e16540bf81750b820ffc16982f9060627d44fc8ba7177a2e7c10f8b9a80d7036c04d405980d6016447941d582de) (ReplayFast.packedGroup 6 0xe621e3ca0113c223cc0aa802700ee011c01d8053128e265c0d6805d0ad602bc02f89248733251c68a85de80ef011c47982f9147a014c03b412b81be038407f8055003902be07d85790b2e04b4095806f073202bc2ab43c58066344a101c9fd05fe27d20b1c055192904266688b7d0b0d027e325892080ef03344cb40298052232a036c3cf00260054131836d07f20f1a014c8df003e00a4473805500a6097413381b911b606b403688d311b60974131821b02a6082c395406d8052239c0a688df003e015446d8053118e017c01d81ad11a6082c61e4029813e05341fa88df08ba06c447b82c5118e017c00f8005005205cc47782e107d20b8c471806d0b4a23cc2f484f302c500a600f805111a6231c46f803b000a235c2948029032a03e40a680770aae1634084409f91be231c133825501b6027c0cf88d7032a057c390814586f61ae204fc3f511be11740d888f70356051410188ef040e101400f805111a60b8c4638015013e238c03685a511e610cc1ed846f17ca14bc23e84d7098623fa101c01f00a2001400a826704aa321c1e281a4813f231c46f801f000a099c12a80db04c6307c60885d9034a23cc46788fb0332320446b820302be027a22ec01f118e0fd402888d3058a017c01d800500e615ec22e84ed0ab601dc294c5fd119d13b6014802b11ae0b74471445d85c60e6c07c8c3711ae0b745e2806d11dd0fd617188c700be237c00f803b01ba236c02b81ad07ee2fc403982070afa030c2e38c90878b10cc12e8263079e31c45f284c9043d0cfe4908195137107ce0f9891686730dc41b4836d123206544d942d38a8e14a20f9c195135907560f7871a80b3036450c403f819a242a00fc03f05a6016400f892114ca23bc0ea81f3067e27740aa804106ca166c2be8338867f0b2453280df01c203fc00e8035006628744dc8161199616342bc8339928600f419c41f3807e007c47780d312d9075601f801f147200fc00f88ef00b2299449082d303aa287417c85e5128507565d78046803f01641b88369003e0ff418a401f84ce016412a801f033e011c1e781d500d1075e48889e513ae179449b41d581fa037c07082c9003a044c214410f922e246448e8c1b182624a427f892c810f0084013891680d30dc41b4831480732e5c227401f808e0e8412a801f0a52038406f83cf08a20ecc1da801d07520164169826704ba098c01c808700d204540dd84250a06153410e8d0d03a6043c3ef837d0fc5074e3e8837d0fa5043e0e78781044e1dfa035ca4514fa30144a6403984aa098c00f81fd008e043c07080df079e11441d983b5003a01ac01c4067925a28b403889c6803f011c1d0852501c2037c1e7845107660ed400e801f0752043c06d8429084a0fbc0a684ff093e019c043809b0071019e023810f00ce016416981d514fe27944a483f503a507564f683f112a2074e01e85df03a6167402f8223123a245c181805c83a700f42fc410f879e0b62033c2d300b2011c46383a111c623dc1e7826704ba019c04381bb079e021c46d81af1206149407e88e311f601a40878033022a233c19181f10f81043e1e780df01c200741d9845080d30954131812100d2344a043c25504c60ffc0b984270242344c24f8069806607fa033c8f711ae01a403381950a3e00ac12a82631206149404388fb03fa07bc08782d10f11021e29288fb08fe23fc28183c480d3235c1f183ff07fa236c68788e7035e013c66585b90259019e1e68cc7032a00ac034405980b2021c0334191804a00844874087808e0f3c610407182c2332a033c04700b218b401f82d3124223bc50e816b00ce26e46658595044601c4657894280e30be40e9406787b6308202cc047007e0b4c1338255033e021c0eb892102d606441ed806700b2038406f8bb1143a0b0c01081d5062628e4021807100ba06ac2b5857918b2250a0eaca4f14da052c0e9c3131471052e02185c30bfd016601080e101be2ec450e83db062628e4021814b07c61704202803313ba25b40aa80c900ba264c2b5805917ae0c94323414b862628e40218021029629b41f981d3029a05544ee8147128606ac02f8c3683a70fcc02180df01ba01742b58bd70ae2191c327899282970c4c51c82c3086607540b5814b057229c429c85528297010c010805d00e215bc0d585a703a501c6010804300ba15ac2bc8bd70ada250c5ef82e70bee017c038839b13ba156c0a580b11325075612a85050a0207520ebc3f9008e10cc12a8267033e0da412e81d7067e11742a081f288bb0fe412a8267033e011c219845d03e72f140f9445d808e0954133819f07b610cc2a3844c867f0fe41ed842483e7099c12e81b908dd075e1fc804704aa099c0cf83db084a011c219825504ce067c1ed850309fe0756294844c810f0b4c01f804704aa099c0cf83db00ce038406f8bb101fa231c47188ef07f20c4c04388eb03aa007401981130236233c213831f03e623ac47380db06d20db447f8337064e205c04486e283ab021c18983f901c2037c5d883db03aa236c0b98149084e075c0f9c5031205075e06f836904ba098c1b680dd066e030410f41d5810e23ac47383f907b60da41b681d5084e075c47f8337064e054c31d41d791d6238c27f88fb02a60c7431c41d587ee021c475814d1862058e47f864d1205021e1fc83db01fa10cc12e826306da)))) (q (q (ReplayFast.packedGroup 6 0xde01b8c80828b01545e04135854a14ca097c13317e503be15980ee825b33ec095c5550951043e14380e681f3247c48e837281c302ec63340cf8a5603aa058c0ab01d502be1568a94814f0a6c22d81cb08f1027e1c882b70a81024624f8526810f0a1c66b81fc8107119c265853c80ef132c612407187d2009c1e0807117ea0d541a6841f05a901c601385e30bc216f45eb82d500df0d24323406d808231f2035c15b18d901a6292854e8053082c0974023804600a2033c21f172501660278090808f013c302403f80620f345e94023808e00fc0338069007e008c04f801f00a6011c60f83cf07fa1094035806d06060162036c0cd131d01ae12a825d0a1e0b041f6402380da027c023807704ce037c12e80e10106008c164812b03720c4c6868665003a00ec029825d04ce06e468686630cce098c02e856d0ad6165c2bc806f025a244449b898100d6086c3e3406f86e20da41b6892713ca2eb465e899a80470da4011837106da011c01f809f183e285448c806d010601dc00f803b00ba15b45d48071136615ac2bc85970586099c12e893f00ce017c52081bf025a06c44eb806f02e601443178c731315019e053801e804700fc03380210046021c16f89088107307c0434015802a2faa035c05f1975019e023803f003e029c021807700ba15ac2cb806d013e0f3c60f808307fe010c02e856b17ae2f14057856d175216f41718425194201ac1f784ff021e019c665814b1431020e17180831a1a3142053c013002a0f3c133825d08660fe41dc8429084a029c23781350371029e1b4825d04c60db42628541194a1212036c047013e029c4fa80b1007e307c4f883cf00ee01b44fc8027008601740a585bf0c1a2832036c37106d2007c036831481630be427840a7813e011c05380b113f20c0c27840b1803e24e4164809f0256273c020803f00ee011c0368a05025a06cc2cd857d18b22452053c01f12720b2404f812b139e010401f8077008e029c4fc806d140a326448a40a7803e014c0678984813f001400f409187ee2c4202bcc0718d500fe053801f0076005403b804701220f6c01f8a3913ea24fc48c805f00ae32bc2b585970af2317c4eb8073035606c45208433080a2f942198c0d089a10cc009801504aa027c05880a0813f0da412e826306da1214292854080af0c1416e8a14807f007c03b805705fe0fa404f8051193a00fa04fc2ff003e00ec03b809f004224544838c031221027e1f482ff00ee2f7a02bc01f0076001403b804713fa24844a18021028a01742b5859700ae264c02889dd07ee177a02bc04713fa250c490801f000a05142f28a65086600ec03b802100ba15ac5eb809107b6029c009801504aa028c2b8805714da101404f81ab0162028462740b1886614e4237409f808e00140a2803b00ee008402e856b0af23162048c0a7003e00ec03b804704ce097406e8be70322024402e856d0ad62ea45eb8169058a027c0d581b9027e06fc028813502f227f44dc89211286264c07c858f032a017c2ad83950de202c41754179858a007c01d8077032201742b5857917ae2f9c1f482eb02f224cc487897d00be01bc05880b30c62155a0bcc01f007601dc02e856b17ae0fa417582c50af215b407c8179127224544c2805f0ab602c4037417980ee0fa40238cc1194e1b0a0b4ca3913ea0ce42e989b0813f027c03b8191008e029c0488d07003e05e409e8051007601dc0c88047014e024402e856b17ae15b45d4801313fa26e449089431326332c2c785e50ae228741e58a6514da17745344091803e00140a28a39060a02420a2c2ff05f2307c50e409f814e027c03440af926630144e0409f814e064403b809f040627d468389fc813f029c0238be70c5a01dc04f8719067207cc17c872c813f2f9c06d80af013e1c8c36080650ed102be0e2872101b60512053c01f00aa029c0bc825d04ce06e401d800500ee011c1898c1f015e27744d289cf122205a44e940af803e00ec0578a0514ca27044938a2502d30c1466040af83222f9c00f803b025a1674111805d015e06cc38c816903e60c1419f416993fa0c144f8412d87e20d9409681b31271029e00f805502fa029a057c943060a24ea053c0a713fa245400f893900aa273c01d8077015e32641898a04815f0c1416e89f0814f007c02a8077014e0c4c68640a784ba007c13380550372036c35d83850e5d01de014807702d603344c240778052007c02880768107075c4e7407782b205ac4e74047814e01dc5108047015e265c02988f3147a0bfc53082df010502be4798047000a03242fe8970814f01dc510804700760014133825501ba05a447980af00aa01444a38a3d132e0b1450081a5124a0084657805f0ada15ac5eb82e1027208b43148701014e156a170c71d19023412116c2c5007608b42ad839b17bd08b605882e6815f251c4f088f302d2011c057899700a628f41fb8a01124a08b42ef40af93c223cc0b480470076280449281ad004232bc02f80af0ad505a64798169073229820b4c0771442011c002816905c226f21ccc047000a05341338255140206940b08c87137901de50088f302d6011c1cc88f3004e280402a8a3d00ee00ec02e856d17520f1c1ca83e914c22f144de8d0517a50f1e023839900aa28f403b8ca711e50e665008077008e00ec4f088f3004e05541e38a3d07ee) (ReplayFast.packedGroup 6 0x7a615582c105020a1439a87270dca07043d78559054208ac4258799108207140f4858501611ebe3d787048e4f18ec393823d0f6d1cd6374822b0e6a211a3e2cc35050a1e0a39acc35050a1cd23d8c109104500e601c80f50f621f06366838110311ec607a822b0d871b441c288388ab308ac3e5424d8dd20e044554039986a0a9c129828505060a040798a95049a1ec436185590e4e00e4245c23d0f7100e6220803909161ede1c386ea849b09343d8c6cd0f070e1c412424d8d8609342acc7830ab207141c386c68f071fac0e287ba849b1b0c3c1824d118a0e1c377424d849a156636283870f75093612686c7070e1faa126c2a508b60acc30886150c2e07a412685a30b16076405885588f071adc1c387148d871cd4374449583b60932248c491092919ae361873f047a1dda22fc66b08bd129e1ef84a6891b1e0c24688248f07122c3c140af826617cc05747af84561bfa00bc01703c632ca3cbc35f16891c9639287970ff5112e225849d0a4d1b6e04486da80732d3c01c8b4a8f5b134c06047a9850a0a9c39747a783662cba3cbc2b90e4a090441147958066067a3c8c239185d1bc637887fa8907101c241478d853a0a94426424d830609dc126478b87b605fa316c2a50c59174e1568133054a04bc2e9821c83d3060c13e85a1049a07a4278466f87e2227c3dd8443117d0fc6337843f07e119be33787b68f0f0a3c13645d787b6113215bc2b1071a1e04230854481430adc28c80dd170e175c22480a08f07122440c448d891a22ba3c0c38d07720e6423385448eff0aac2a582c083cb079410e4735870e22fa298c4590a61158e0c280ae849704a461d41d9849607642b1472f8a9a0b02393c23d11810a5614a829b10991c9611c823d10dd064e0c985ae8aeb0ac42ba471987fa0ee2388c42302f915ee2a3857a8deb04cc5c440eb855a04cc075858b0c2e04d467884b108b22dca075c2a501d6028c37a80ae8e030a9c2a584cf16f111f6158847c8deb098409746f1845608e44154563843a04a40da408f8a9612a2042c085011e158a372c22b0dc708f4424403987ae00e2092c3d502491b6e04686e48d930f540d146c38476090c41144958e7e08ac3a3418f85520b02007c00f031d1246119823b0fe5118e1e884a6872f12541cb8490833b09c40ce439b88c60e6a35dc3c3021918be145862f0a591ae60ff803303f91a4615280ea81db0a9407644c38d22130c41544bd8aae16ca1aac4bd10f20d544414691898608d443745e98bd216943bb45798af220ac11987508cdf111444d466b815a02a4388466788b206f2332c3d7089d198e04a811f0401196e09f81bc8cb30e2c2a245e98b4a17a2091c1fb0c72048a32bc1090d0d19563cc87bd02121ee22e8c1dd094212640a045ab8a3a3072235c46508d60ee2108c3a9089d02e65bd85d1053a160c5bd82110b5606040df40b5817202d400e4211853e04d410880ea8793146c1e4464f8516127c169464d86aa229a325c49f0a8e33fa217c481085e1292324c27105750db6094836c8aaf0a942c18b7b0aad18ee1588cee8c7307ec1ef81fe871f07741c7463183fa09b408281810339033e1a480ce8c5f07f41ed841e8c5b337c314c6170b1602c205dc0bb0b85188614d82ba8c37133c10f460f881e11ea302c40709c917f60b38b2c8bf7090435844b7896e033a2fcc1850341177e23085de8143145c04f8bcb0722100405045718ae21d44121886e8bd7335416045e9846a1d1a2f2c00d003602622d2c2330b49177e233849a8bbb0ffc21345d38962028c5ca45d188b233c2263c317098e126422e45c7854a174467845c383ba086a2e0c5bf02da23c22dfc8e102e227fa2dcc36f062916c64e8815911c1169e5ee842707f615122d2c2431091166e130819e8b2b29cc0b889048a7f109c5ee83fb0a7d16461fd84e481670a9411180b30ba107d60fa826c8b1f2ac40b28b128afb0774267821c8af7133c04f455989a622e225ec35b06a622b225dc4bb097a1564631455b83ba14a42fa851b0ab515e611f82310e8d077e0ef807903f515d626f85448ae3090411f87768adf09cc13886c48ab707742fa82ad0a3a050221dc4a1022e08020c6c18d07d90c261848461087502865c080a086230b441884557826a2a64075454384b207ea295c51d031209b2294c287023a12840fe447d899e11f2278c441030606721cac38d0a8504ae1ca812a89db01440a344e7869222b2265c4a503fd131604980950039130e120823110910a5e14b82990df11216143826103ea067a23ec38d0a8111e6130825304ce0f2a234c26104a607f222fc84101561c1222ec1e10909107e0fe81ff0066048a1fac6550cae0ee21f8c4410f550fbe1c183870dbd0fb6184843a879b1284288439989ba0e621e5cb8718f209b21e4c1e104d90f1e1368b8703120ee21cdc46907710e6626b83b8872b133c5e4438f855e09b21b8c11702fd0db622c81b482830ee419f814104390da60ee825c867f132426883b8867304440bf407185ee01c2034c50b00d10b861e68c8c80d70c0403542df85ee3022159c2a319cd098e0218c9e84bb0a1c66c422d808232a2111c29f19a50246145809081070e3404142038062328a0f9c04f18a1075e1818c1a805f00bc1e441918666139a0bcc15718bd05a60d8814b8862117a077c38f01dd)) (q (ReplayFast.packedGroup 6 0x140c283805b11b60196032805b04520f4c1e783d5077613fc28184eb010e03640488ad7155200c418e81ef072e3282048c50307a603645624087810e2b4c1818b5a810f0364220843f15522b5c562831d007e00c416b406580b6108c1e983d507f6141c28187a111a60c0c17a883f1552134c0a8858f159601540a4405b8452016c21183cf07aa140c043822710ae1d3c676809107de1b4c3fc879b109e041c032844315b5089e043822908460f4c1e784ff0a0e140c117876107de1d5c38e82270ea908be281850709fe0f3c1e984230452021c11b822f012208fc3b0422f90160fbc40087890ffe089e2218860810f08a402d8423079e0f5427f85070a06021c1a28319044e1cec11787ee844f0c64281850709fe0f541e7842300b608a40438345046e089c3a243198452140c28384ff07aa0f3c211805b010e0d1425884cf06320d4c11b876286a7140c28384ff07aa0f3c211805b0452021c1a284b106a50c66406873b03a20c621a9c31906a6072c0e781d10e5a1c741abc28d17090d4e18c81d1070e1af21a2c3450ff10d3e152862902690d1611d874e810f021c1a2882904661d3a1a2c74f09a60774428852903fa1e6c1f8844116ce2d8c4758329173a2c32043c087046208fc2588745099e0c643b14087839e0744043871c86330a6c18c86208453016c21182290eba08fc42942298a06141c1e9842300b608a45ab834f06a608fc433834510d50d4e281850707a6108c02d822916ae0d3c269835706a6219a1abc22f0b250d3e3a9834f0ee6134c1188748869f0d143b742298452140c283835311b62b3a114c423069e0bd4181876f0846016c433822f0b26140c27f83d50452134c0ee81fd07e22b2a1a7c5030a0e13fc1ea83cf07a6108c02d834f06ae08a443383bb0462164c0ee8529047e1c8c5b3844511ad164e11f87488453108c114874100b61ff4281850707a6206c403822f0fea134c40f83450b262d5a114c42300b608a43ae823710a508a6281850709fe0f541e783d30846016c1a7835704521d4c3b7848f0bd6089c3a445eb89a617ac3b942298a06141c27f83d5079e0f4c211805b069e0d5c11b8867091e08a441684d310d617ae1a28b68869f33b404883ef0bd621b442f87fd0f3e214c3a9886705a2041c1a78b1e8bd717ac3ae8237100d17ae2f586c10ede1c8c3b48775069e01941688ade8bd708dc410881b0ef2164e40d82d110250fc61278251066a051410d435780b6108c43a823f0ef9016e1e983cf07aa13fc28385030b260fc4420805b11c608ec405405b8bd6210402d835711c61f640e6823b0f250d5e420835706a622ba02dc8411166210445f834f00b62b0416888a287e3164c1e983d509fe141c28183f111a61e8418e8ad702ca2caa3d0c7a1158920fe41f8151155120fe2c78ac5028a0bd456543f187e2164c1ea84ff046608ec41f881b03ba31da430c86116dd238e13f85c105811e860b28b2087e3238c1e783d50a06239c220843f07e217ac1ab87a087e317ac1f848e78b260f3c1ea850311cd23ae59481511665239e5a5815f1651238e2c983d50a0e140c469cb2502ca2b3a2c9c42307a60f3c1ea84ff0a0e140c46985928bd70a042f548df81ea026246dc2f9019a2d7c19a8b0891af2c945b4803119420b5e5c782d691a7235c3ae877506ae235c4698b67164a2da422281ef0e46021c3a048d791a610fc5b3843f16de2ca45ad8cc305ea2d8c19a80d11619234e3aa876706ae1da45b38b2516d211040f7871f010e1cf2430cb67063a2d6a3bcc34f16ad164e27f83cf0a06108c3bc43978b260e5a3bcc8410ed71dac3bc4841850a149a324c1cf0c9116be24f884088cb060c2d782b28897218418282ff166901c6021807087df0a3c225426786f20fba0c6c465031909561338023087a09540d248cf850e336a465c421182d231e0298cf4915307f45ff81fa914f05b40b5815f154d2256127821e90fb0a64058487780a2184a18ac389062910ae3c5842a90c7102c1dc476586ee0dd43b24861966e0be459e48178fc62b0440b8acc908f2ae455982f715692106145852c8b83096412781fc8b7f17042df476b86f20ddc3b547d381fe1f4a1c7c0dd071d17060b585c08f6f142c0ff47278f6e1c9a3f1c7e316aa0be45ae481785ee2b1a3f1c2ff060a2d423efc37706ea21623edc37706ea1f6a3eccab702ca2c62310c2750c411f4e164840b028a131c1dc47d18512131407347cb819a2bfa2d4c3d107aa07f210ac5a904291f1e1a8834b10c51f161bd837706ea1b72350c37706ea1a823dbc16d02d6054c557478b81fa1e2a3d7c29905750f1e14383c68dcf0de41bd83750dcd1e2e07f817489af0ac426b81e48f070e642a247358a32077463747278e4e2cb40b88aaa8e4f05640ad8ab88dcb0d641a8835710f919d61bc837710c119ae56e819b1631173e1bc837706ea2252240c1dd0901132e55b80d315e112060ff8481099516161a5835906a222a2265c6390995156614d82990e2d124607a86cc83d30a84058407799fe173c676403981ea01dc01c849080ef0a9c03b86cd0f060a141604077807219ac3d4823b0d7e0e1c3bc4039807212a41c682ab0aba150423080f301ea0b04142828103d2208433b86750dfe1f0c36688250f1e1f140e284410fe602a411a8823040a01dc58184230f15) (q (ReplayFast.packedGroup 6 0x10742f085ed0c42238447888f508ee0f942188c75119900860258173029a008447888e107d2015c0fc88ed09f20b1c2f08bd7058a23941a2840912020b9e1938bd8858b0b9c01081f911da015c16283df11fa0c7443d42c58042012c0b988f103f223b427c83c105ce015c162851d0a36146407e82e911ea1a64443869717ca0ee447c813b081210c441884bb12010ba628e851708990b9e010804b02e623c4470851d0a2e11dc2eb88f4858f2fd420e83bb0b1d07e602b804b02e6008447883e911c2053428c81f90b92179c3058c6b11ea23f4034890483f3012c010817311e2015c62681d78092233202cc3330cb9015e025817300420ff4478402185c6012c0b980570b26012c0b9805700860b8c0eb85cb0ae60164010892283af075c1a283e3184d075e025817300ae010c1718a1f004e01642b581f917ae075c02182e907e6021c53741d785c6010c02b804b02e6287c01380590ad62f5c2b685bd03f229440eb85ff14d629bc27e8a7280b3012c0b9805883f3010c2b58bd703f230ac53741f98086138c19282e680af012c0a6851d0a360fa417f8057058e0f841a28be508121d4c63581f909f213cc52d86d3150907e628e8517181607e45e1844d14ed07e628e8517089a280a02bc0570086012c0a6866900e207e452c80cd133e0b7c27584f3150a0ccc27141f98096053433f81f900e2010c06980cd12d625540c8897909e60b7a33fc3df0a36145c256466980ae28ac06980cd12c62e8c4c4465d8a361464204821909d1015e0a682ff07d2010c02b44e38a36146420484e28c0b146c28c86048b1f147428b8477089a23d227fc407065e138a27aca2b09ea286a025c04b02f9139619a82d6810f1414539405d8a36146427184e5064a081c0434059829a164c02e404f81b22942025c25704be0994025842107f60874027856105822f6c419823110a9013e07e83d50e320b742b084471499012e07e83d50e32013c025851d0a360d141dc8059142e009c27f83ef084a143c52644ff829a146c28c84ff0b1e138c19986bc8b1f140c52644ff93b201045248d15184501661b3825f0a3209941b5858f05f213fc10e80590cba1a6c33f820d097e27bc34a850f066d1976132825f043a053428c865d0ac227ba32ec20d0d1a1a24259808680b327ac507814d04d2097c02c81bb150206bc33444ff8b1e0be432e850309fe141c3498a5f063a2a1a32ec58f05f2053428d851909c613941928333040e1b04043cc49010d163e0a6851b0a3227541fb858f145e197427184e5064a0ccc10383ef17c2303c323465d8a0628ca2c7c9d5029a308c2ce85c90bfe286c2c7850f1465163e2b08a32809f197402580fd11e20f5438c88e9009e0d143aa88e4809f23741fb804f11c20534134825f0a32099421083fb07f2087448081bb11f22fb410681af0b3a163c2e48c908eab0b3c38c88e911ba146c28c875512021da41f785070666138a3b4c3f7009e053428d85190ed2138c63484e48ed3140c482475591d223740a6820d18ae0b3c1f784250a1e241238cc51d0a360b2438c475385fe010c622474f8a3a0dbc1358367145e285c16484828e9313e427b8a588e830364069896a8e47140425246d387c2146c28b84a50a162a22360c0d913b51af606c8a3680b3147428c846f03560162190c021077a0c82314c0cd1331181e02086068c430c4c47c402980820b2428e851b0a3203f41a283b907760f7c3108683005213a419786288053268454284f7005118a61f580410a360d9c28c836b067613942758029083626244cf89910c52178a341c0cd132918a62de81d68c43146c28c862114de287c2748303065e2942310c51b0a320c1c1828a2f143617be19784e88bd70bfc1828a168b270b7416b43fd85ee0fc616e88e486570ef42388416859b0334478404d94a20bfc476404b84ca097c10d814d06ce0dac07e817d07aa0b341f883e308420fe41fe834100961584544404b8096097c132821b009a09a412f81bb0a3227dc4ec8a43041a06bc2c7404d84d2097c0dd8519009a260c4f3820f0656163c422845b1085013628c8bed041a16742e4804d133a163c0d789868b1f1f343e484b30f9d111e51982f912090fc607e826504be086c0be83d5059a147428d836706d60d141dc82c90682111c2c7850d0a1e0fc42c985eb149a188417c898914560cac2f7462191aa083419586828b1f0d9c1b582c90682099412f821b07e2164c2c785eb9202292417c8a2e8b1f14642c7459391ba276417c89d48b1f0834346868309661a222b0c517092714642a7444785920fbc1f8c36706d60b241a0826504be086c28c867f0d2a1a6c25f89eb041626821f7c3ef11da28dc17c8a1a87df0fbc47282fd142d0fbe17a830311d10b3628e851b06ce14641fd84e909ca0ee428382cc872f13cc544435385ba285a1a2c51d0a3603f416383e107710bb6164851d06de146c135836701fa0bb424183b907c6100c1a28a27145e13cc5e143458782311c20d84f315010c6653b8c4714450bb61ed83df05da0fac4f189e908ee30a2176c60b18d629e216bca3b143e0be4478423787820efc515422f832e2b62026c04d06560bb2114c3f90851089e1568782820f054459740918082055402e408787ee124a032c30f00561584223405b87a6141c281806516ae140c2838065159e) (ReplayFast.packedGroup 6 0x16450f8a6307b6248c0fc83b913fe00ac4ef83e30806299c0d788f102aa010464b809080b30c4c010826904be0164023806980d227440ae88e080d3055c0b788dc80b3016402b802104d2097c07e8a23144e27cc1ed81f913aa06ec08c405980ae03f402c806906320f6c0fc82ec80d30f0416480570a3a0dbc135836701fa281c50183e507b6106c24184f3141d016602c822d140501662f0859701fa016453b83db03f2279c0bc894a80b3015c01084750eb9011e5cf81628087015c0108043008e01a41f4806f197201642758075179e06a42f08bd7189625540438979173a17dc4ae408787d20b9a03ac06f0086008465c896301aa2392037c06907d2011c021834300ae08dc04384f5083617845eb807500de2392043c069008e010c0388087063a23f2043c04700eb015c010875680d3011c021807500ae008450f806914d60c743ab406980ea287c023804300ae008465c896f063e1d5a02cc3df023d011e03a85be8087015c03480470086286c16783e918d617845eb826311d9010e023804300ae008428b805900ba021c0ad850511060de4444415b82e22402043c06909ee011a02ec76106f21d6a02cc0750b2a011c03484f714660efc1f48057083617845eb82631209011e021807514a229bc043804300ea29bc528804700b20b344ca404780ae277c478815900ba10045338047128901a602180750a36145c0348a5114d629bc1ef872280d314640ad83c1077a01a20adc04302b617845eb8191058a28ac47e826387d2098a162c04307be146c28b84a50a161404544415b8086056c0c8ca5b14b20f7c08f84fd14bd056e1f480570a36145c16283df02b6106c27584a482b7010c0b8815b11ba008465c890111a2064406588d4858b015c162817111f90b1620d84eb0ac22a1a0ebc7610eae123c39d404387e6015c16282c70086286c2798213046e27cc0b681d680870b1c03a84f300850b1e03a8057143e0fcc4788027058d0b7e10e815917a90b1e16388f083af075c20d40438b7e010c16f41d78bc22f5c0eb42cf82da27ea163c5bf17bd075e02b8c4d0087010c0eb42c587e601d402b8a7314660f041168a7b058a284c23b84150bc22f5c626804912a50b162588396845b147428b85d68427142c2b041c381b227ea098c1591845047e28d8517094904660d7872c80eb0d9c171802107aa08a42dc405780ae01d416e83ef0232044c223411985ba015c03a83ef149a044e28b85190a1e153a03ac07500ae164a07dc5eb11d20bdc472407580ae01d41fe88e880eb015c18282ff06a5015e03a805700ce03ec16e8a1e81f7015c18380fb023205c4089411985ba13ac28d8519143613cc27f8a2e82270b740108a1b022628ac08f89d5095e05141038313064a0cbc5138a2f07ca046423f84c0823f0fac1898a27023217842cb822d1279046620b847513e5044e16482e3004214741b7826b06ce097c13280fd07be07e4241874f043a2754106874b0a1628ca07dc0570a320ef416e8069943608dc511806914650216106874a80eb0fc402bc0fd0a36147416480750772100c1f1836706de09ac24181f900ae0c141e0802104d2097c28c88dd120223e417781c3119a06cc470847502ae05e439887370b2e12cc61f407580ae0c0418283df07b60f04161825f04ca01d401d805300aa235446e88ed11ea23f446683eb062623e421881b3010a240410d804a810b03ec23f8213073a167c0984075873e0f7c1ed83c10586095c179831300ea00cc08f88ed11ea23f446688f911a2039c4648ba7065e0f942188323061e017c46a89010dba203c34e804508fe02141ce4075873e0bcc18983df07b60f0407e88ed11ea23f447c8ba7065e11c41f288d5120211fc466804508620b2446682c304d20dbc464806100560c3c02f801d0d4a01d42af405780ce015c478406781fa0f5438c405786060b3c528802104d2097c132868309ca014c5d3833114de316c20588c714ce277c0e1894502b208340d9872a8097146c28c84070bdd00be257864502890086134825f04ca012c0b9802f0042102c0a2834500ce044c478830300ae2942089c145081609a412f8265060a0c0402b88ec80cf0514205826904be09944728a1f060e286c02bcb9f174e0cbc0334021805e0084025817311d228ec1828352805f00840258173029a015c16382c51476129c08983db07be046408b8a3f148e0ba4190841d0bc616f4017860312cd044e163804b02e600841628a3b078227dc0898455147e147428d891b00ca06641878a430ca22f9222ac26904ae0692089c04b02e6008416280570a3a145c06680d3131a11544b383390226180a253c021058a012c4fb81731476147428b84770bae28fa174c51b0a2e13ac27b84a7148d0b1607e804b03f2045c08c83df07b6102c163805702e6053417489ff1416280c25d82c5064112ee2388313140d0ba607e804b03f2045c08c83df07b6102c1638057029a0b1427182e90975138e025817300ae03f40fc840b0232045c1628682897718a419080cd133d0c8627b841d0bc616f419080cd12190b165d382c485d311dc23a831314ed0b1e16e80570042012c50b840b019a03644c48ba714350b16301874083f3147428d82c910c5015e010804b02e6053428e851b01fa23c447088e90592102c1dc83db07be23d447e847709ee))))) (q (q (q (ReplayFast.packedGroup 6 0x16641828ba914662f445ff897a810b050c539804b00aa241401089cd03662934042817f095d021602a8021139a24140b289ef02f602120d9c3c302ca009417f8bf5106608ac63f4143920a050c06c8a5e8287012c0a18a890a0e0b9a0a1c00d009600ec01089cd120a0594012851d04ca0dac0a1850d150e32842c68597026227bc07f83ff119605220a1c00d05da012c02a80210a3a146c12b826505d207f440487f70cf2083410789ef13460ffc5d383b9149a0f4c223405589d601541738a8909de0ba4543405589d6145c28c8a7309ee0e5c2178a868097012c02a8a4d00d7102c48280cd01b2268c5d38a5e80ab003402580ff0042273428e82690a36095c132805514e60ffc1dc83d107a60f3c2d48a87088e29ec50981a103de065c3c44055920a0154179405b85c6043202ac3e9004227341e1890505fe012c0b28219072e2fd406c85e114be2f5c323832506b9012e1038021139a24140b2802504be146413289ef043a086c19a8a4d17c216645d48ca101b22a1c52f82e3066604342e283c314e500ee01089cd120a0594012825f0a32099401d8207009601544f7821b017a014c5268be10b322ea465080d9150e297c2e282e30d7629ca02ac03b004227344828165004a147428d813900aa050c526801500b629cc17f8d0680b700844e6890502ca095c13283d107a616a4543844703de1cea025c25f04ca0874028821e8077241401d805105e500ee006803b002614741b7826b06ce27bc1778a8903662934029804b0c0a120c4d18a5f00b614541ee820b14e601ac51941b393de0fdc1778a89004227344828165004a146c28c80d914be0bdc5438ca10b1a165c0f98c8f13460ccc4a984e90366100454142f78a2e1464280842e85df27bc01d8021139a24140b28025041a2fb42cc8ba919422a1c17b8053149a0bbc62b42f7920a0bce06689a285df176422342e98a36145c17442ed8042273428d851703ce07bc543850d08c50ba61e884a485cf146c28c859085c700844e6851703ce07bc543850108a50b7e12f8265096208745ea42d784aa17d2167c2ab0cb1094e130825303f50b1e3e382c6859b00341ed8576801300245fb42c790ca0d24434400d8d42003210ac391058d076e0ed821485970a9c64d41a9855606a2164cae70f4e2d32163c5490ab90b1615280b085872c6c0b28ab885772c3c0af81510bf90a8e151846484c70a143974245804226dc4d7831d1389070e13481c2846f09fc61a422d853219220e1c021034106fe1458cea81f703ec16b41a9850a1524160419181a62baa0b7cb7f0ac9056e13f82c0823f151c23e40e78a860b0203ac49f0a9a33fa00dc41308f5003603a8627001a006c35982750321006e03a8627032201d4313811f0a2e00341d983ad074a0edc13782710cee0fd4078862b071a1ad400d83890d59006e006824500ea189c06d86af016602c4343858b0bea185c159866c801b01d431380f500ea189c357868f035205bc08f8291001a19dc24f864b0b5e1ad400d80e701e218ac0ad81d1090a0974320415b85360aec2d983890b06056a00dc3b3074a1142006c0750c4e05bc0f382910036003404e80e682df1aac1bf86b282b721f4356407582b601d40d4415b82de01d41c3815b0d6505be07185e482b71a3c11882390d0e19dc0ee815a8297152401c407580ea1acc0b7814b007105be0a586770a9a05ba03ac51f00e905be11e86b0829709fc0b7864103861ad40a581bf0d6203cc31580eb0cad052e13f80e3003600340a58c3505821a1c12c83870d6602640ad82350d61052e0e186b507660eb416482cb01e6052c31586b10c5a1ab42378314838709fc15582c10a9201d20b7c16f04fe038c00d800d0132052c03a815b04b20b020dfc2a902960b020d4c5fb0d1d064607a868e82f30a44073416f84861ac20aec27f19c5056e24f828b03fd055e0ee82b10c35052e2a68074823f145c06d8b8081ab0774048c2a70435021e158857c80eb0e1c359406f832a2b82036c7e305fa0c1c1818b5280cf0bd417d8ac280cb0c04564405986c62b3202bc2810efd011e2198437037d010e2258846805f0f5c16c402185ba0082015c4f309f2296a014c0e301ed00860218029004223c403388e8804300a4021802b1476010c1ea80570042147428d80fd005e0ee44fb816b0c6900be12f826507f60ffc52482df13b100ae0148067005e05644ef840b01b200aa017c02900ce013c03380570042097c28c82650d061d8c19883350eb2231c53784bf0e8900ae5288ba70d0500a602380290c42010c4744029805200ac02b802102e21d72015c02b008611dc4fb4029808e00ac1de80650626103402b802104be09940b88059174e00bc10d899d13ce1d14107802880cb011c18980d914ad0166205840713ce181c540404780560ef42068057004210c41f2804700b227cc47085bf0586019406689870386146419887630c660cd43ac85db0972283a032c3e508e20ef402b85e302e2106202cc04313ed011e02c83e5005611c41de8057004209a412f806511ca05bc20c85e10b2e01b402389d480db06bc03640658056015c1de806500b2103401085bf188e17842f6806f035606bc0b1891280df0f9401584710295016601583bd0086015c50b8065123500ae021802b045a28fa015c0570a3a146c07e82c900ce) (ReplayFast.packedGroup 6 0x7e41ee804b009e1d24010826504ae07f420680250a262024098803506d605141b3860306750096013802f01fe00040fc83dd0042099412b81fd004a012c28b802b10160e0c3ff402b866a03fc0fc83dd005603440f7899e805700840634001801a0094013804b005e03fc027840d004214741b7851b06ce0dac02d800113660fa4015802d08120ee41dd8bf50bc22f5c1758049126900b61b5836f00420d9c4d9802b066e21fc2898bff01ae2562015c021064a0c9c19489c90cba25fa000c00d009e00bc02d8027009603fc010851d0a36095c1b3851904ca0dac1e1800107ba2ffc1dc81fb07c6102420d83370bc62ea4015873b101a200c086813b005a1fbc25f89788057003402783c3005e016c025851b0a3a03fc013800107ba0ee45ff8409004a0214015832705c900ae0f689668003003402783c3005e016c0128027009603fc094840d0042147428d825706ce1464132836b03fa00041ec83b907c6102420d83370a26178443f875f111620245eb813b00d6312c4198327053e076a000c02104ca095c0fe804f078600bc02d8025009610340158a3f14f20fa45fa81ef0bc617844048ba917ae144c0868c4b0002266417583250cb900ae02783c3005e016c025802b00d62fd42f18ba9021607bc495402b8042099412b81fd009600ac0e187888057012c28b880b0882201a012c027009600bc0278021136e0f0c0b3802b146e016c5fa85e317522f444b58bff14b2328401288ec8057013c01089b7004e012c01780ff081a095c28b851904ca07e40a283d907ba294c0fe874914b20314406880b1012148428984d309620cd45c987ef132203bc2fc829f04121bec3c481930269009e025802f01fe013c0138a1b00aa07e401885e300560cd44c880cd11d900ae01089b702ce0f0c0158a5b07ce106a018c021136e00c40b383c3175200fc086804d0189015601089b702ce0f0c28d8517146e016c1708bf503ce03142f18ba9007e12b4026c3d714a6065c4fd4027809600bc027803b004e013402a80d911c9016e28d83670a320dac2758b71005501561e1851b06ce14641b584f902ce330c02d8071148e015401883c30a36145c5d4803f021a079c25683d7147e065c4fb405b8786146c1b3851706d623a447e82e117ea079c2f185bd1752080c01f84ad08a60f5c27e88f5066e24042228327110101562f184b5149213f45b8404d80420dbc1b3836b135e26cc01089ab004205b403888d8804f012c017804f0042013427c89ab004e11d418989c2804f00844d5816d135e03fc0fc841d0bc617842de85ed00aa009c46c4055804226bc1dd82d5048a0f5c4df8313138624d41f28168809b012c027840d0042145c0b3817f00b9012e027804b009a0c1c18088e4809b286c18288ec8097013c017804b090e1d2407f8055009a07e41ec8a53004226dc0b388ed0626009452b8ca107ca2eac195404d881a013451b4055860e0bec47483070c4203fc0fc83d9060e23d41f283070096121c3a4802111b2059c19585e31752042c464404b80aa03fc18382ff060a296451b804b1435015607f88ed11fa0bec18088e900962392017c04f081a0084134825704ca01a40bd811300b6015407c88d911da23f418088e517fe00bc0fd88d111ea23240d3811881f30084134836f04ae0d9c132836b060e0c144db8a5914362ffc01781fb12d6294c0d380f9023307b40cd871a80b7237418389da80ab00841328257090e07f4206817b00d2097c02a88d911da07bc17d805b11d20cd410d88d504161ce202ac02104ca095c24381fd00d20c1c17f89b7146e00940628ca100aa163419a859718662642089c04f081a00840bd80690a2e0172063c0d112fd03160f78a5880d707bc523405584ca097c10e89db00aa296a02dc9010042236412f826511ba087402ac151018d013e027803b0226145c28d803b0366050c010851d04d2095c0f8811900aa0f4c1e781a100b627ec505814f11c227cc18e83031001016e010851700b601ac06289b7138a26bc18181d6818b03140cb8a53144629e41818cc8818b1c7438d81ef14560c0c52c406b80b6008446c80c503aa23f202dc02100b5015628d851d023201541d7842880b7057c0b588d880ab003428d851d02321c641dc83ff178e08a428b851b0366050c28e83ef089a09a412f81bb0042095c0d081f3029e01ac02d805483e71cec4038789039a16c208cc00d0f1604620f8c517092600ea0d9c00d0042147428d825704ca07f42d4850903660ee41ff8175085906ce1d7842a829f00844d581ef1415050e28484628263008409889c503e22562098c1ef12ed04662108c40810b00844e481ed12f1013e01d8021137627fc0af825704ca05fc02781fd14d607bc4ff80211376021438d81951245013e4788213009d031601088d9032e23d2042c02104d2095c0cf405b80d602140cb805b0232278a042c021134e09140d787d680d71c743d1824500b7053c0b088dc80ab00844e1819714ed012e1ee81f8807724140258055028629cc01d805b149a0cd4179405b804227341e18165004a0bfc5fa80d90bc6297c5d4805a807700844e6814314e60f0c0258055007624140b28a8907ce02140358a4d05fe2fd406680d30bc2268c4bd8bd700f20314323408582862a24042851114e600844e6890502ca27bc0bd813105be)) (q (ReplayFast.packedGroup 6 0x3d43e24115822a05fa0cfc2ad17d1018e1468185033d000e031800282830ab406d814101de097a03dc2910a2e0ab406d85f500f605e2073c2ad01b60a340c281a101cd043e08781ef020d069e1ba837b06ee069c07a86dc817f014405f4283880a13b213ec241114907de11882390fe107be0fb81ee82f70a9c0bd4129855a04a201ac2ad006909b61208231107509a61bb8268834f1f6c0d382290fbe173c13681e684df08e4407426d86ea0ddc1368891036209bc407426d8b5e10f4053889083eb096c5c141a78b9e0ddc3ef822903ea151c1bd8231034e1b3a134c375112108a63ef82410451097e28b855319da33fc1eb8451076210dc25542578516128c2934153898e128400e40bd80d605e200ac28103ba05ec295802d017a005464d4103820605ac0a9421b89a6086a124c3890aea135c000424588660fe4237423386b20d44449422986ee0dd44494227879e1b2210ec38b0ae9086e26f854e842706940cf844c80ff02dc03f420f830a0a0466e8b8c8203132c06c810084172adc0688a9681bf037c5d24209999a068a103c111040711a45c1415382a62ac20cfc1a507b6067a0fcc13f017a30ea0fac38b0a8e18ea0f9c0bd016e006200ac4e109b200520f8c4fd03fd07be01081f483cf0dd40f341ed86ea0ddc38541e786ee225a0f1c19f03460f3c57d41db896214c40de409d82222e0c0d1852508d101ee06d8185013a01ec08541d98b0a193445b41d786ea0ddc44641d5893e0da20e1c3a31831068628d8bba8007068400141b3859621dc0b641b18536072c5ba82b2835f07742e9407d8562137c03e41ad81060072062c4df0595011614d82b3008a1862041c31708b901f61c681ac80f30e3428b80db0a8e33fc6768083092e1274062807906e60c6c03e8178835b15542a041a799fe33b41eb807883430684354837d0d4506861ba83770d3d064e20784fa82f709fc5f4409d8f2a02720afc8b107021bba0acc48d104622b424788c082072af40ac8b2e8203035c54640ff8066049207ec2b5171503ee1fd8503084903161eb84350039000600080c481f3000407d4079800203e201ac00100690036000800c80e3000403c406b800201c2034c00100d50176000806880b7000402e40558002016a027c00100a90136000804e807f0004026403b800200fa018c001007500be000803080570004017401d800200aa00cc01d0003068407f81030032087400081928033069c0c982af056203dc08080fd020e057c07f817b0576006428483b5074e15442288170834f0af400c41a181fe05ec07e82bb0032140c0afc3af074e03fc0bd80fd05760534213401982f603fc07e801902a6057c589419b82a6057c550419382f608fc119867c803300640bdc78b0c6e0ddc31f4001820203f461c8000808b15a43244003808a017c001407f83c601fa0b8c2910a59053e14c814f0c91059e11c873c81df0a3c28b82ad030a09545dd80ee80270a74009406785fa019a05ac1c502cd010602080b482db0a9c5dc404984b601220b4c24903b1005e06f801680b70ab402d4069856201a20b3c27d09e1028614780a0809309a402441318556152c0e0410b8a2e1e1a083c28d033d03a622d85c681770abc05d4091857203a2009c0a90215002e19983608003004c000824f0015006607f80fd020e2c72009c01300020aac33d82a704561a2a009c00100260aa4048401380320004153813101ea004c31283810d4d004e000829300260dd424a867282631a041c080f50c45006600080ff0c220a4c29a82bd0031024632f82a7055208ac330401988b20b240d881af15c9004e32983810c3d000600080128017002c00c810301fa237c0fd40138202004c0818091050a007c136409182d21e2c098827f012208ec0b3409184fe1e2c09880f3047602420b4c2c10202040c15f826d0026007a0b3c2430cf1024604882330ce104c63218283070e1872048c0ff0026006408182a7026203fc0818090829f31842d941438a06109a0a0c4df179104c63d6821c825304cc5dc411984aa09fc0c2819f0552000464483db07922e1c02a85ba8227019c55f410d914e0b0c0b381711545042e1a384b681f7136c26a802a81f3133424b80c5019d03be0c280e7973206e45c282cd033d033e1c5853c818f02ac06740c588ce118401540b582aa0d9201ac3a903ba0eac1cf8034801b00341134085801a0f1a03cc00d0fa101c600684c480d7003405a4069801a1e0202ec00d056d016e00685d080ab0034235404f801a0e6a026c00d0bbd012e00683ca8093003423c403f801a156a01dc00d073100d600681408063003419f402f801a126a016c00d17dd00ae00683b8803b003400e402784fe039a012c38b099a14f2000c1f1009e0094000803b0a0a142c134825f03720084206817704ca095c0fe821d00d200ac01689a713d207bc013402d8042099412b81fd0042083450789c9150a253c0f781ad0e5100ae28b874d06f21d1a013c517005900960008363004e000401280010076008413282570a1607f4027840d0a2e16fc015802d8e860de439f402b881a16fc010826504ae142c0fe850506ce145c1b5813100ba03ec5da835d00f20d02013c04f081a00840bf402584ca0514197825f08162e9c10f8b9304d2097c5cf40018002013c20685be8003009c01780ff0002) (q (ReplayFast.packedGroup 6 0x304426822b104d003e00781090d850306060822b0f61030637187f2816701dc1538263016603d406080eb018e0e0445682430ed9031e37582430d7d01e6162862d16fa01e2059c0770166030407a82a704c6003c0ee82a70aae17c407186c7038a031a071c381070a223a063c6df0886183c36c400f801e1baa060c077001a03d40af40b380ee02cc05bc54d007102ce04f87c1014b029411e889c814b08f41c286ea813f03d403b40838eee18b43b840778006004a01fc0a50dad004e432837d10b900360018077001a1e7437b854905561ecc059879900261ed40e082350f71004e00982630f71005e1218720801f0e1444e400d801a07e403b400d801a01dc001885d000603e432584c2801b06a4001885d000603e41c6800300ee0774158828b01b6003c23681db0b560034251862e801f219414580db0e6a077428b87d5038a003c10e803f010607bc0b8400f8e121f541508181071a0ac443480b1018e162425885a30a8a027c2308017001e030203bc0770006052c052c38510b901de00180b700ee029407a8089845620aa03bc003016e08f403b86d70dd6152404440778006147c07a8076816f12443fd407790de2e4403b8456814b052c36b403588420072001c0350006226a01ac003006a1b7c1c0888e80f3230c15987e8806b000c3d58003006a03c4386403580f2000c450829b04e20ae41168231036216cc41c87dd0b062dec0588691026a33c444c80a3096211640a086f5006a02da03cc079000608c441c407981c6000c12b82411139000e0018078812308e4410407986fa22aa00dc3850d89000e001801a806b077424f81af0c5d006e1be87b28007006c12f80f100f2006c14a86490b6616d42c18b7b0b9a024401a8cf300050246118884c806b08c438240038886161c34880ed0d0a029441e80030451006e082801b0122145c01a828b093e06842964105803601e42ac803503ba0e1437786b703ee192415684bc806b0e14119401b81e2059c03c85590522073c22180910c9216d42d0801b03ba127c01a81fd020a06740c1837d0fc1006e00d81ab84721bfa00dc0790ab219242db85670b6a17342d9809102ce134c0e78443044606ac05782250476006c40242258b06110c3bd876d0c7a1a4407680a50eb6000e0018310844701e411c825282cf01e42ac829101b6073c22182710122145c32485b30b6a160c2d0816703ba127c31881fd055a04140ce81830fda1be416287e482cf01e42ac86490b662dec2c1827104461c5c37f82b304761be40b386f2844702c41118225103901e6048811f00f2097e1c282310da101e603c809084af151c327845700ee08ce11c86cc812302441c282410dd603c438942298b0e20ba048c2b9098608a404882b90aa608cc0e7836306aa2d12111c2230fc9094e3e1878f008a209a048c0910453090445e4091812208a4119c2410f7108a614880db04720a6422181cf0c9216cc2da85b70b0616842b380b104521cd40c0819d020a08cc10e803f08d108ce12088b68453073c22188230c1e2012112c8bb0a661a4467884b10146116411d86f50ee1088e45d81b11169085622d81cb169907de0fb8215070a1ba210ac56f036107de1c286c683db062418441e785622ee464d82830a8903e61c286d68107118401f800101f2020a0ebc1d103961cca0d3c1870615062e0618b0482ff0ab4099802f03c9044e0c4802a806300c42a240e1902e01b408940ad82763392044c10b034d01ee03d80890b9e1f140bf818a811b0aac129408981120ddc05680f503ee1f7a044c0e1011a022403d85cf0317192c11440e181ea022204fc2b10a8a0db4112408d86ea0ddc046826f10b1023604681a900f50236044837701ea0de433a82391029022603d83770dce062c2bd8089011a1464145838f0a92085404f843909ba00c4015825707b611a2044c6e700f6062c2bd8377011202361bd86e104821b52044c07b06ee03842a4823306be026c57a80890d96023436e40898112022c407418b8dce02b407b807b0167152411b40ad8dce01ec1bb837b0d9608e40d486d480f7079c0bf807b06ee03840c580b306ee02b41bd80f10d9d02b61a580ac8317088c42d407b8b9e05fc3e281d701e20ddc0c5807b04d207b405585c7047e116c3b281af0fb501ee1bb825f06ee08e437e80ab058a2efc2e385830962116c2d987bf045a08fc03d80af0e3d097e11c881283170d2c383818b0589075e07081d681670ddc1a58375016602b438140b3816620d2111c231106d062e2c185d5072502b611180ad0315069e14282d308ae12746108cf6817b0a3c0ee852b034d001e00380050179094e2a5815a83f31524155815a83df0f6c0fe41db826633f20d3c1dd0562097401584dd02762ee2085c2810a9630d2035c1111706094c0c3806b02723392034c1dd055e03740858187050e14ac03441a1871e10dc5d08468831712fc19641678266076c0574069893e14a435c802f00d2326a01dc03b04d60b5a070c37701c20a740d381a102ce0dd41494167806a134c05780b7847e059a01ac4d3055a036c144803503ba131c64581f90b56007405b80550c72198c00c81fd031607ba0d0c29d06ee09b4070817f034e050414e837706f209f2070c377053a0684070837b04bd0a760bf87de852708c441a425f84621b3a0d0c0f702ff) (ReplayFast.packedGroup 6 0x2ac5804135896214bc15281350a9e185c269858b016206aa123c24701a20364549424795f2033455241ef82f208ac0f7421187020842045c08b0301090611c8170844708e411881f6842308ac0fc40f181e2099c10842138472060a108c00301e20836111820c83a308c40f24187814a08fc3b54031856200c2030c18700c20c3410941c9800608a206ac0d503a207340a041c7838e05040e58232838f07140e781d2833315440cc41b58392071408f4199809e2d3209dc2410275064e001815c80b30aa413f81dd00b207f20c8c3d703f9035e1cf821080d301a406c80d715150086132802103f502ee05d8241031f000c05280f98706064a076c2530176090411e8179048e0ac40018555072a000c2aa8bb7036a0d340c880a506be071c52e848916d203b4035828902821cd422084390cca2d9a076c38701f102ee0c7823902ee091c12980030aaa03b4136813b0176073c55e40ed831e08e40bb8253048e033405d80ed0332053c136813a81db000c112838701e203b2136c003044a01ac1c380ec835b000c2aa40d5821e047c0e780d4822f045c0d640d380ca05f439380d282bf08c40af426b84ce0832134c3870445098e1c381a884a309442cd4223870a088a03dc07b052d097e03d86da809f01ec027400380f6000a0acc07b02b1097603d845e807301ec01c425780f619ba129c07b0985093603d8578849701ec2d2424780f615c2119c07b0f0908be03d87ea845301ec45f422580f62302111c07b113d083603d86ec840701ec44e41f980f61b420fbc07b0fe507d603d883883df01ec41541eb80f621220f2c07b1095076603d887883af01ec38741d580f620f20e3c07b10c906fe03d87e0837b01ec45841bb80f61ed20dac07b10d106ae03d88b8835301ec35b41a180f61c320cfc07b0dfd067603d8708833301ec389419380f621720c8c07b10d9063e03d886e830b01ec3c7418380f620420c0c07b103105fe03d881c82f301ec3fd417780f6208a0b8c07b1049059e03d882682bf01ec3cc415d80f61eea0a5c07b0ded050603d879c827b01ec3d9413b80f61ee209bc07b0e7d047e03d8720823701ec379411380f61d1a087c07b0ea1041603d86c481f301ec36b40ef80f61b32076c07b0dd5038e03d876c81c301ec35f40dd80f61d9a06ac07b0ee9034e03d875a818f01ec3bb40c180f61f9205ec07b115502ee03d88bc816f01ec38a40b580f62212059c07b10e502be03d88c4815b01ec46140a780f61ef2052c07b10e1028628d851d0039027e1ff8220813b094444a400f84fe003a006c585001902661d1817e81231b941aa408980f61f0a037c06f0cd60664117406f964601bc5a1408388460dc203fc0f7055a061406d810e80db2dfc116406783ba067c01081fc80cb205c070806d00ce019203cc137084205f202cc5ab00a900b602c802c80ef16a420f407584fe063a034c1911535016606980cd15d900b654f80cb152100ae26781e6802f09dc0c182a103d602d200ac4cf015d004e02481ba800f0ac426781e500b5000e00380f3002a004c0018017000e01a42bc40158ae2004e00180170222004c24f82028027005c0098003000e0284261811101ba0a3c28b81dd055e0e3c295825d005604ec05d85f30b8a05da009c003000e005c26180dd055e02f42a94007802e00540df8003002e001c00a802d002617a2016c28f03ea0b0200ac003000e004c00b854d013a17a2003c0130af2000c00b801501ee04440bc800719da33fc0498107089200ac016813d19c90056001809d002d004e00b800301de004c3d482370352016400a80770e25005600b8003051e03bc07a823700b201d425185250f52145c0638091023632e400a838501110056153807f048622f446188ad00f2022c00a88b680ff0a9c3bd876d0116020c00ac95f00fe0052048c1a30005022644d87dd03921d9a03ac1dd02ba1ae45e6809901aa0b2c00885ac80b3077405688cf02260972009c01301ed013e03a80588027013c0018017093e05c421e864f03aa004c11f877b0e66029c3ba407583ae1f9c0e38774809f013c07b40598faa21b40e48750809f005c001806b0ae1005e00b80b7002e03d43e0801701ea029201fc005012d005e00b804f0ff600fc044404f802e1e4401fc0ef0005006e02781bc802f005c37880170f21003600681d8802f005c00d885d0e1203c407c401b802e006c02c8091007e08e436682730361016607881aa802f004c00d8725012200fc152845b036233cc11c85c7048e185405180ab0b462074125801680371c9400d811f10e5006e08f801a807f08e43e1401b8472209a00bc1cb036900361a684e680070034001886d01ea0932007c1dd0b52109c2ee83fb02d9003600680f300060034078803e801b000c006800f0f3a1bdc04f80170f5601d400d4017813e1ef4001879d050a1ee432a805901d6005a02cc2a70f7207742ab86010f0a116c2e380a30596035425887a5081e0d6c0c98487048603340fe872102e6016204fc78f00061e7405b848a80ef090c379400f801e027c35b83810e1d003e03b80c101660aa4007854d02b502ce060800d01661e3403b800f00ea057c36185870b12162c2d1861701c61b1c0e2818308b614dc10681b4801f01dc05980ed01ea003a076c00d0166213411a88c2818302cc03b800d016e)))) (q (q (ReplayFast.packedGroup 6 0x3c400180b70152008e05780e9045d003e07a800f05560a9c13380f10006013405b400f801e03d4078806700de038c011816d01f604c2011c0e301ea003c03380f909ae01bc08182810136016c02e81ed042e10f4011852a8137038c07a800f00ce01bc04d410381c603d4007806702ea03e40378127013603c4124800881f3000c2a780da81df03d408640e380060734112823503c9003e001814d0206024c15e854f07aa169c077838b049603c400782210012049206bc04b0006064c0e2822e8027000c06b81c300250376001876b009610fc06e409381f2038c04940f982d6066a071c15102ca2aaa06fc02f034900ae078802a81ab01141bf81bc814b03c412e818a812f011404b838303e9025e118805981f201160018041000602bc07880b7014a0164025818701d601ac0d78193008a08ba019c0df012e00cc12840918212024411a81f681a705d40be8033024d02d65a28b3b016a2af204fc551007a048a04dc09b013e109204dc42d00de1832044c0f5022d01ce078835701ed00be0c4802f0be5019607180d301b900fe294803e80bf0d745d9806480830904052403d81aa012a01bcb4715a22b8c04d8b27006e2d64001808916c22ba401e805f0626012c5b58b6d036a01cc2bf859d00822cc40b184af028a007c03085508137065404d406f80de0f441ea813d084602ea09ec8e3007101be09e8423035a089c07a811707aa0f3c2118003070e08940ae809500dd04f62118362826b0dfc0eb40f390fa09d42c180f2826308dc07b412f8096095c1d081c7169504b611781e9035504a61c3822e82470e8412b8b4a822f000c135411181e204440018387015302dc05481e4822307e405481a8814f04640788003016e079411780a9014e015c07480ae814f000c05340bf83be02fa086c003021a04441bf817082230844086c1d504560602084c23d0121041659d8b4101122af2056c54b0556056c05640c9844607ba04cc1e1093201da049caa30126036458c4093820a2c6c551809301322c5c58a80c915ee2e9c1cf82d88193041458d8aa301322c5416d80c8818f092c0638235022503260648aee820b0d8c2878b1c81e716cc3d740ef81e614fa05ac3030169033e20980b481330c1405a409586b602d2049c2ff0169022617c80b4810b103c05a407d83ba22a2030c00100f9012613f81fa80870ec404c403f81420212008c011007d00ae11c819e8003000c000813100560292000c04300020e0c1094043826203e201ac239030900ae0008240803308e40444001809600641c58131099a33ec000854504b2093c0fd802b038e0444027402b899a0004067838b0a8a093c00c82590f6e0402000c019098e00ac21d8000805733ec1c581310056093200cccfb00310096001812c8033000c07780250262006428480b50006012416d8035040e093201ac50f00060e8412b80348033012c05a800302620b6c00c81c70742095c59c8b47060a2aea00cc131000603bc04a809305120b6c05a8061090a006429482f104120444027804281df09a41354035809604c40e384c70716133428480ef0a8a0964127825b0b5201dc1f6803481df0c4c0774025898e133401281c104b2093c00085a9079903ce1fd814280d3032c03440d1841603643e540cb819603440668a8e81df2ce459f82f5168503ae07880f681c3030c12e8b0281b708dc01c409b82c2047a048c1eb045605da045c09106c6114c04d815901162bca032c0650169034e16880b4818b116c67982a3038a18542d18168816b0764001837f016902f605e823f047605e205ec10f047204da045c25f011603ba056c54b0071029e11a822480b3000c0e880a4809b02bc0f281090449004e15a804d0025012e0e4837f0179012614480db03ba0ac439a8bb709be08742f98555043e101402c843900a2051c0a9811703f90086050804a803f007c0248021014e08ec11e80c68043007c0798049015a031401084b1099e134c069817f069e059a069c0f5047604d2056c19f0476046a024c0f301ea031413181db02660aa4010801f01d6059c11e80ad099213440dc8711009103160018021003e05c4062876b01e602dc11e80eb044a133c05740c58006007c11d8170804303d400f8003004203bc1c381708043000c01080c519f20e1c11d876a818b008467c80f504760382053c1370476090c0bb40538296171c053402181ea007c01080c50266014a062c2ad00b206e2033c0e1070a037202cc1b70be5015608283810279014e11d80e1070a08ec06e402181de0e140c1401f823209fc07a823700060084029816d0252007c0db805519723314086812e803f014c0b6813f01e600840d982cb000608dc1568d01059e07cc2a78033003e0162029c003046e03d408c8053043203140ae838702090156099813f03ba07f41e2806680a7008400180f3046e077413f82ad0b86015429c81231802184c0fe8053037210e42a785050a0600bc1f080d2824714e400184d30a9d01560798021000608dc32d821b0c25008613f823703ba00840f880030901008613f81dd03fe008400180f3046e0464156816d059604a409f8123003e00242d5817b00aa06dc167854e825f04d43b540c583ba04bc06281cd81ea099a09ac38701c10316165800301e61dac05b8229039a04d4057854b018a089400781ab0822) (ReplayFast.packedGroup 6 0x192005c017001601c200bc0eb0027005c00980070006006c11b81dd054e326c2a784c909a2095401f401b8026002402e4017802603d408b80a3001202a2009c00f011a031c00782ab000e0024143823703ba004c12a80110a5604741c68030802714ec29c81e68023001c1438003034609440c88208801f001c00283388017069c0034009800e04640038ce901e201fc04b4007800e000c12b40078012000c003800b0a9e005c03a80388017005c0058009003e03ba005c0170012000c1d0818d000a012c07a800b00ce033c01b400b800a0454041807902fa00743e984c700bd001e004800701e2000c2548bc90742002c0478001099e081428282c704ba2c1a005c1ad0012007c00183a10016080c1c28088801700140258085012a2d9400580f502222c2a004c0030012045c0948009022e004c007804b00220714002800304ae0e840428b46801303d400980030011004e0098017800e063a009c003002607341174013815a03d408b80f10006004c1c380b68027004407a811704f60e1c0258003009a02bc01182a70156031426981aa8023001c0a080f500a9001e00182b90022001c004c1ad025d001e0788011000e0004004801b0026097400b814f0095006e02580f1000602dc036812c8027001c00080090022004c00bc0f10269004e0258441000208b40a785b30b6a028c05585a10c12055c0608523002e05fa004c0f1002201ec004800302ba052c11981bb02de02c2008c00700060ae4095804b01e2057c008825d029e002400880f102be012c00180b708820e840704011800e0ae401240098096073c0af804b039e0ae40e3803d000e005403940078572012c078809701aa001c01e81c7039e052c0d78034800f000c15c8551024500160038005001203ba003c0090192001600480030022001400383a100c5001e00880ba800b001c143800502e6000c0f140118012012c07a8011022e0e1c053401181ea045c003800502e603c4004827f017e000c00988e300220344287800f046a0e1c0f2401181ea045c1c38007000a05cc13f801311c6170400d808101ea045c0788009017e000c0f2819301ae004407a811704f6002400181e501e202dc003800502e61dfc28780af048e02e40ca858101c9004e00480f50222045c003800502e603c413f80bf070e004c03a80d71609004e07a8117070e0024001801303c9006e003800502e603c4004827f017e01bc0018049004e080400d8bfa80271424008c235001f000c1c38224801300140038009001e05cc0ee827f03fa08dc1ff8ca4801f002400280070266012c07880110262003c03581c6802300240ee8007000a05cc0d6850916ee03aa007c00903ba001c002817301d602ec144807d03fa143405a4009800a001c0998009001e0044001812e8023001400381330012012c00781c7027203c400181ad0a1e154403081010c260342007c005000e05cc001800f051a078a007c0eb0013002400383ff001d002600280f5022e0a9c003813307fe01bc050804b01e2000c01c850f0a06152c0e680b702e202bc011822f04f2031405180cb02ba027410f82610065001600383ff001210b4002801f028e13b407a8013002200e41ff84ed0035004e11b8503059500162168009000e0ffc02580f1199e12bc0a482a9000a01440098c8701ea00b4010815b0a1e140c2a5833d04ba00a4123805b08e6065c029402d80060f3c023844e8043001c1ff814900a210b400480110072006e28780688027001c1ff8149000a333c0048119041d002605e800707fe000c05d8013199e058c27681570aa20022009c003002600f400d85090aa2000401481dd01d60a2403b401b802600f400383ff01d62844144824d0132077415685a90041004e01d8ce9012d003e216806f0849002600383ff009e10a41e98104800f000c0078013005a001c004801b0242021c04f401b8036003c0038009007a00b4009804b01e2024c06e811f0236043c5a5814f0a06338200dc00900060e82004c007001e03c407b802d0026089c004804f0036021c23e850f005e040407f81068037001c007800901e203dc113828d005a004c06f8003030e012c122819901aa116c1bf81be8013003c07880f701ce004a003c0130012158c004800f01e203dc1468013005a01bc01781a519ca012c00180070aa2091400d81d3033a02cc074845b019a2b5200dc0030aa2012c00c821501a90026009802d02ea003c07880030036010c03084cf010e088400481268087000c2a8812e8037004c016806f0086006a039c13b028100b600780ba801b06b4035804f001a1e5a009c00f0176003c04b80010026012c014804f038e3394064402981e2030c052850f01a1004e00780970052045c01680bb00c60f3c009406381e2025c00080c304ba000c12b805b961a2a7428780d9160d00b6001807301fa018c6274029801e03c4014400f81e2000c07a800f00b6026c00f811101a6073405780010a960294061815b15fa2a7c01681550ed5034e07a811701a603c41c281a081a7199c2e3409b81ea045c007809b0e02036c2818221014602a61c38023809603c40018023016d026e007805b01e20174000854b014a0974061815b15fa2a7c0aa802d026e08ac089402d8a96015c069802c80bb03d4133804c80b703d408b82a905560a9c1c3804d8096)) (q (ReplayFast.packedGroup 2 0x1c004800b0216063a000c00b0002001c004810b000a012c0bc817f01e6072c05e80150031002e00580050006022a005c0f501d900260028091000e015c06480058026003c12680050016005c0098009000e000c030800d02ae0144043400580220b740098009001e013c002804b000615445a48b3b019e) (q (ReplayFast.packedGroup 1 0x1c0d88018800f000404b8005000e158c05e40018002002c00380090216001400180408003001c004800b02160014078800100560672000c0010472) (ReplayFast.packedGroup 0 0x14001800101ea0832002c1cd0003000402c8001008a001402580d504ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19986 : (runProg 6 (evenMask 217) (s19986,get4 s19986 0) p19986).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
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
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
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
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h28 h46 h64 h72 h76 h80 h103 h104 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u104 (R u80 (R u72 Z388 72) 80) 104)
  have u70 := (R u104 (R u80 (R u72 Z394 72) 80) 104)
  have u68 := (R u104 (R u80 (R u72 Z397 72) 80) 104)
  have u88 := (R u104 (R u80 (R u72 Z399 72) 80) 104)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u104 (R u103 (R u72 Z2060 72) 103) 104)
  have u100 := (R u104 (R u103 (R u72 Z2063 72) 103) 104)
  have u112 := (R u104 (R u103 (R u72 Z2065 72) 103) 104)
  have u120 := (R u104 (R u103 (R u72 Z2066 72) 103) 104)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s19986 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5610 u100 100) u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1357 u92 92),(R Z6474 u88 88),(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u113 Z2612 113),Z3858⟩,⟨⟨Z459,(R Z5777 u100 100),Z459,Z459⟩,⟨(R u93 Z1528 93),Z6696,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2921 113),(R Z4486 u106 106)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6024 u68 68),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1832,(R Z7337 u88 88),Z1832,Z1832⟩,Z3081,(R Z5248 u100 100)⟩,⟨⟨Z1042,Z6242,Z1042,Z1042⟩,(R u46 (R u45 Z2336 45) 46),Z3451,Z5419⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5643 u112 112) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1410 u92 92),Z6550,(R Z1410 u92 92),(R Z1410 u92 92)⟩,Z2663,Z4136⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5810 u102 102) u112 112),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u29 Z1567 29),(R Z6793 u68 68),(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2987,(R (R Z4596 u102 102) u106 106)⟩,⟨⟨Z931,(R Z6078 u70 70),Z931,Z931⟩,⟨Z2152,(R Z7530 u64 64),Z2152,Z2152⟩,Z3176,(R Z5322 u112 112)⟩,⟨⟨(R Z1143 u88 88),Z6288,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u113 Z2507 113),Z3528,(R (R Z5464 u100 100) u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5693 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u28 (R u12 Z1432 12) 28),Z6586,(R u28 (R u12 Z1432 12) 28),(R u28 (R u12 Z1432 12) 28)⟩,Z2749,(R Z4296 u112 112)⟩,⟨⟨(R Z560 u76 76),(R Z5866 u112 112),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z6841 u68 68),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,Z3023,(R Z5084 u120 120)⟩,⟨⟨Z980,(R Z6142 u71 71),Z980,Z980⟩,⟨Z2241,(R (R Z7659 u64 64) u88 88),Z2241,Z2241⟩,Z3260,(R Z5348 u120 120)⟩,⟨⟨(R (R Z1199 u71 71) u88 88),Z6386,(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,(R u49 Z2525 49),Z3639,(R Z5514 u106 106)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),(R Z5723 u102 102),(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨(R u93 Z1493 93),Z6654,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u103 Z2827 103),Z4374⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5984 u68 68) u88 88),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z7017 u70 70),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,Z3045,(R Z5162 u102 102)⟩,⟨⟨Z1001,Z6194,Z1001,Z1001⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z7782,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,Z3325,(R Z5380 u100 100)⟩,⟨⟨(R u93 Z1287 93),Z6430,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u113 Z2558 113),Z3793,(R (R Z5567 u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5614 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z1363 28),(R Z6482 u88 88),(R u28 Z1363 28),(R u28 Z1363 28)⟩,(R u113 Z2616 113),Z3874⟩,⟨⟨(R u12 Z471 12),(R Z5786 u100 100),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1532 93),(R Z6712 u64 64),(R u93 Z1532 93),(R u93 Z1532 93)⟩,Z2958,Z4504⟩,⟨⟨Z904,(R Z6034 u70 70),Z904,Z904⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z7382 u64 64),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z3089,(R Z5263 u112 112)⟩,⟨⟨(R u93 Z1077 93),Z6256,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u109 (R u103 Z2419 103) 109),Z3464,(R Z5433 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5653 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 Z1415 28),Z6558,(R u28 Z1415 28),(R u28 Z1415 28)⟩,(R (R Z2677 u100 100) u120 120),(R Z4213 u100 100)⟩,⟨⟨(R u12 Z518 12),(R Z5840 u106 106),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1581 93),(R (R Z6805 u64 64) u68 68),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R Z2995 u106 106),(R (R Z4655 u106 106) u112 112)⟩,⟨⟨Z936,(R Z6090 u70 70),Z936,Z936⟩,⟨Z2198,(R Z7560 u64 64),Z2198,Z2198⟩,(R Z3207 u110 110),Z5327⟩,⟨⟨(R (R Z1147 u70 70) u88 88),(R Z6354 u88 88),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,(R u113 Z2511 113),Z3575,(R (R Z5474 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5699 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1473 29),Z6596,(R u29 Z1473 29),(R u29 Z1473 29)⟩,Z2769,Z4319⟩,⟨⟨(R u12 Z567 12),(R (R Z5956 u68 68) u70 70),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6850 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z3029,(R Z5111 u120 120)⟩,⟨⟨Z986,(R Z6154 u71 71),Z986,Z986⟩,⟨(R u12 Z2246 12),(R (R Z7677 u64 64) u88 88),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3294,(R Z5359 u120 120)⟩,⟨⟨Z1208,Z6396,Z1208,Z1208⟩,(R u49 Z2530 49),Z3649,Z5526⟩⟩,⟨⟨⟨(R Z270 u8 8),(R Z5738 u112 112),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1497 93),Z6662,(R u93 Z1497 93),(R u93 Z1497 93)⟩,Z2831,(R Z4384 u100 100)⟩,⟨⟨Z724,(R Z5996 u68 68),Z724,Z724⟩,⟨(R Z1788 u39 39),(R Z7158 u71 71),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z3051,(R (R Z5183 u112 112) u120 120)⟩,⟨⟨Z1005,Z6206,Z1005,Z1005⟩,⟨(R u109 Z2321 109),(R Z7831 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3339,(R (R Z5386 u102 102) u120 120)⟩,⟨⟨(R u28 Z1309 28),Z6440,(R u28 Z1309 28),(R u28 Z1309 28)⟩,(R u49 Z2578 49),Z3800,(R Z5578 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5620 u102 102) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1376,(R (R Z6490 u64 64) u88 88),Z1376,Z1376⟩,Z2646,Z3882⟩,⟨⟨Z478,(R (R (R Z5798 u102 102) u106 106) u120 120),Z478,Z478⟩,⟨(R u93 Z1536 93),(R (R Z6763 u64 64) u68 68),(R u93 Z1536 93),(R u93 Z1536 93)⟩,Z2969,(R (R Z4556 u100 100) u102 102)⟩,⟨⟨Z920,(R Z6050 u70 70),Z920,Z920⟩,⟨(R (R Z1947 u37 37) u40 40),Z7495,(R (R Z1947 u37 37) u40 40),(R (R Z1947 u37 37) u40 40)⟩,(R Z3100 u92 92),(R Z5298 u112 112)⟩,⟨⟨Z1095,Z6268,Z1095,Z1095⟩,(R u109 Z2424 109),Z3491,(R Z5439 u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5668 u100 100) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u28 (R u12 Z1419 12) 28),(R Z6566 u64 64),(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,(R u49 Z2682 49),Z4265⟩,⟨⟨Z525,(R (R Z5846 u106 106) u112 112),Z525,Z525⟩,⟨(R u93 Z1592 93),(R (R Z6817 u64 64) u68 68),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2999,(R Z4700 u112 112)⟩,⟨⟨Z962,(R Z6106 u71 71),Z962,Z962⟩,⟨Z2224,Z7618,Z2224,Z2224⟩,(R (R (R Z3232 u47 47) u61 61) u64 64),Z5334⟩,⟨⟨Z1158,Z6366,Z1158,Z1158⟩,(R u113 Z2515 113),Z3613,(R Z5479 u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5711 u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1485 93),Z6632,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R (R Z2783 u102 102) u120 120),(R Z4336 u102 102)⟩,⟨⟨(R u28 (R u12 Z575 12) 28),(R Z5964 u68 68),(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨Z1723,(R Z6869 u68 68),Z1723,Z1723⟩,Z3034,(R Z5133 u112 112)⟩,⟨⟨(R u28 Z991 28),(R (R Z6166 u64 64) u71 71),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u12 Z2255 12),Z7734,(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R (R Z3314 u112 112) u120 120),(R Z5368 u112 112)⟩,⟨⟨Z1219,(R Z6404 u88 88),Z1219,Z1219⟩,(R u113 Z2550 113),Z3722,(R Z5533 u102 102)⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u39 39),(R Z5745 u112 112),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u29 Z1502 29),(R Z6670 u64 64),(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2841,Z4422⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z6008 u68 68),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u103 Z1809 103),(R Z7231 u88 88),(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z3060,Z5193⟩,⟨⟨(R u28 Z1009 28),Z6214,(R u28 Z1009 28),(R u28 Z1009 28)⟩,(R u109 Z2326 109),Z3357,(R Z5403 u112 112)⟩,⟨⟨(R u28 Z1323 28),(R Z6454 u88 88),(R u28 Z1323 28),(R u28 Z1323 28)⟩,(R u49 Z2588 49),Z3826,(R Z5589 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5633 u106 106) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1406,Z6542,Z1406,Z1406⟩,Z2651,Z3886⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5802 u102 102) u112 112),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u29 Z1556 29),(R Z6770 u68 68),(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2976,(R (R Z4576 u100 100) u120 120)⟩,⟨⟨Z925,(R Z6066 u70 70),Z925,Z925⟩,⟨(R u109 Z2122 109),(R Z7505 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u109 (R u93 Z3147 93) 109),Z5313⟩,⟨⟨Z1111,Z6276,Z1111,Z1111⟩,(R u49 Z2497 49),Z3500,(R Z5449 u112 112)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),(R (R Z5675 u102 102) u112 112),(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨(R u28 (R u12 Z1425 12) 28),Z6578,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,(R u113 Z2720 113),(R Z4288 u106 106)⟩,⟨⟨Z555,(R Z5855 u112 112),Z555,Z555⟩,⟨Z1606,(R (R Z6823 u68 68) u88 88),Z1606,Z1606⟩,Z3011,Z5073⟩,⟨⟨Z970,(R (R Z6122 u71 71) u88 88),Z970,Z970⟩,⟨Z2237,(R Z7647 u88 88),Z2237,Z2237⟩,Z3242,Z5340⟩,⟨⟨(R (R Z1195 u71 71) u88 88),Z6378,(R (R Z1195 u71 71) u88 88),(R (R Z1195 u71 71) u88 88)⟩,(R u113 Z2521 113),Z3619,(R Z5500 u112 112)⟩⟩,⟨⟨⟨(R u12 Z150 12),(R (R Z5718 u102 102) u106 106),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u93 Z1489 93),Z6644,(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2787,(R Z4354 u120 120)⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R Z5976 u68 68),(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z6952 u70 70),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,Z3041,(R (R Z5152 u100 100) u112 112)⟩,⟨⟨(R u28 Z997 28),Z6180,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R u12 Z2261 12),Z7754,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3318,(R Z5376 u100 100)⟩,⟨⟨Z1254,Z6416,Z1254,Z1254⟩,(R u113 Z2554 113),Z3765,(R (R Z5547 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R (R (R Z5769 u100 100) u106 106) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1506 29),Z6680,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R (R Z2864 u40 40) u64 64),Z4458⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6016 u68 68),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1822,Z7313,Z1822,Z1822⟩,(R u28 Z3072 28),(R Z5230 u112 112)⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z6228,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,(R u46 (R u45 Z2332 45) 46),Z3382,(R Z5410 u112 112)⟩,⟨⟨Z1353,(R Z6466 u88 88),Z1353,Z1353⟩,(R u113 Z2602 113),Z3854,(R Z5598 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5611 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1358,(R Z6476 u88 88),Z1358,Z1358⟩,(R u113 Z2613 113),Z3861⟩,⟨⟨(R u12 Z460 12),(R (R Z5780 u100 100) u112 112),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1529 93),(R Z6700 u64 64),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2933 113),Z4492⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6026 u64 64) u68 68),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1833,(R Z7338 u88 88),Z1833,Z1833⟩,Z3083,(R Z5249 u102 102)⟩,⟨⟨(R u29 Z1044 29),Z6244,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u46 (R u45 Z2337 45) 46),Z3460,(R Z5422 u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5644 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1411 u92 92),Z6552,(R Z1411 u92 92),(R Z1411 u92 92)⟩,Z2669,Z4142⟩,⟨⟨Z512,(R (R Z5812 u102 102) u120 120),Z512,Z512⟩,⟨(R u29 Z1568 29),(R (R Z6794 u68 68) u88 88),(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2990,(R (R Z4603 u102 102) u112 112)⟩,⟨⟨Z932,(R Z6080 u70 70),Z932,Z932⟩,⟨Z2156,Z7547,Z2156,Z2156⟩,(R (R Z3180 u61 61) u64 64),(R Z5323 u120 120)⟩,⟨⟨(R (R Z1144 u70 70) u88 88),(R Z6292 u64 64),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,(R u113 Z2508 113),Z3540,(R (R Z5466 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5694 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u28 (R u12 Z1433 12) 28),Z6588,(R u28 (R u12 Z1433 12) 28),(R u28 (R u12 Z1433 12) 28)⟩,Z2750,Z4306⟩,⟨⟨(R Z561 u76 76),(R Z5867 u112 112),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6842 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z3025,(R Z5093 u102 102)⟩,⟨⟨Z982,(R Z6146 u71 71),Z982,Z982⟩,⟨Z2242,(R Z7668 u88 88),Z2242,Z2242⟩,Z3261,Z5350⟩,⟨⟨(R Z1200 u71 71),Z6388,(R Z1200 u71 71),(R Z1200 u71 71)⟩,(R u49 Z2526 49),Z3642,(R Z5516 u112 112)⟩⟩,⟨⟨⟨Z266,(R Z5732 u106 106),Z266,Z266⟩,⟨(R u93 Z1494 93),Z6656,(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2828,(R Z4381 u100 100)⟩,⟨⟨Z671,(R Z5990 u68 68),Z671,Z671⟩,⟨Z1765,(R Z7022 u70 70),Z1765,Z1765⟩,Z3046,(R Z5172 u106 106)⟩,⟨⟨Z1002,Z6196,Z1002,Z1002⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112),(R Z7790 u64 64),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112)⟩,Z3327,(R Z5381 u100 100)⟩,⟨⟨(R u93 Z1292 93),Z6432,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2575,Z3794,(R (R Z5568 u106 106) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5615 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 Z1368 28),(R Z6484 u88 88),(R u28 Z1368 28),(R u28 Z1368 28)⟩,(R u113 Z2617 113),Z3875⟩,⟨⟨(R u12 Z472 12),(R Z5787 u100 100),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1533 93),(R Z6748 u68 68),(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2959,Z4510⟩,⟨⟨Z906,(R Z6038 u70 70),Z906,Z906⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7383,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z3090,(R (R Z5278 u102 102) u106 106)⟩,⟨⟨(R u93 Z1082 93),Z6258,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u109 Z2420 109),Z3465,(R Z5434 u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5658 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 (R u12 Z1416 12) 28),Z6560,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,(R Z2678 u100 100),(R Z4236 u112 112)⟩,⟨⟨(R u12 Z519 12),(R (R (R Z5843 u106 106) u112 112) u120 120),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1583 93),(R (R Z6806 u68 68) u88 88),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R Z2996 u106 106),(R (R Z4656 u106 106) u112 112)⟩,⟨⟨Z957,(R Z6092 u70 70),Z957,Z957⟩,⟨Z2209,(R Z7565 u64 64),Z2209,Z2209⟩,(R Z3208 u110 110),Z5328⟩,⟨⟨Z1148,(R Z6356 u88 88),Z1148,Z1148⟩,(R u113 Z2512 113),Z3589,(R (R Z5476 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5700 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1477 29),(R Z6598 u64 64),(R u29 Z1477 29),(R u29 Z1477 29)⟩,Z2778,Z4326⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R (R Z5958 u68 68) u71 71),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6855 u64 64) u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z3030,(R Z5118 u102 102)⟩,⟨⟨Z988,(R Z6156 u71 71),Z988,Z988⟩,⟨(R u12 Z2249 12),(R (R Z7681 u64 64) u88 88),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3297,Z5360⟩,⟨⟨Z1210,(R Z6398 u64 64),Z1210,Z1210⟩,(R u49 Z2531 49),Z3651,(R Z5527 u112 112)⟩⟩,⟨⟨⟨Z314,(R Z5739 u120 120),Z314,Z314⟩,⟨(R u93 Z1498 93),Z6664,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u103 Z2832 103),(R Z4388 u102 102)⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R Z6002 u68 68),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨Z1789,Z7181,Z1789,Z1789⟩,Z3052,(R Z5184 u112 112)⟩,⟨⟨(R u28 Z1006 28),Z6208,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R u109 Z2323 109),Z7833,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3351,(R Z5388 u102 102)⟩,⟨⟨Z1316,Z6444,Z1316,Z1316⟩,(R u49 Z2579 49),Z3816,(R Z5579 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5621 u102 102) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1380,(R (R Z6492 u64 64) u88 88),Z1380,Z1380⟩,Z2647,Z3883⟩,⟨⟨Z491,(R (R Z5799 u102 102) u106 106),Z491,Z491⟩,⟨Z1553,(R Z6765 u68 68),Z1553,Z1553⟩,Z2971,(R (R Z4564 u100 100) u106 106)⟩,⟨⟨Z921,(R Z6052 u70 70),Z921,Z921⟩,⟨(R u104 (R u103 Z2009 103) 104),(R Z7500 u64 64),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,(R Z3102 u92 92),(R Z5304 u112 112)⟩,⟨⟨Z1102,Z6270,Z1102,Z1102⟩,(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),Z3493,Z5441⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5669 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 (R u12 Z1421 12) 28),(R Z6568 u64 64),(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,(R u113 Z2708 113),(R Z4273 u100 100)⟩,⟨⟨Z531,(R (R Z5848 u106 106) u120 120),Z531,Z531⟩,⟨(R u93 Z1593 93),(R (R Z6819 u68 68) u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z3005,(R Z4704 u112 112)⟩,⟨⟨Z967,(R Z6114 u71 71),Z967,Z967⟩,⟨Z2225,(R Z7626 u64 64),Z2225,Z2225⟩,(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z5335 u112 112)⟩,⟨⟨Z1167,Z6368,Z1167,Z1167⟩,(R u113 Z2516 113),Z3614,(R (R Z5489 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5713 u100 100) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1486 93),Z6636,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R (R Z2784 u102 102) u120 120),(R Z4342 u106 106)⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R Z5966 u68 68),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨Z1735,(R (R Z6877 u64 64) u68 68),Z1735,Z1735⟩,Z3035,(R Z5138 u100 100)⟩,⟨⟨(R u28 Z994 28),(R (R Z6168 u64 64) u71 71),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R u12 Z2257 12),Z7735,(R u12 Z2257 12),(R u12 Z2257 12)⟩,(R (R Z3315 u112 112) u120 120),(R Z5369 u120 120)⟩,⟨⟨(R Z1222 u8 8),Z6410,(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R u113 Z2551 113),Z3756,(R Z5535 u106 106)⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u39 39),(R Z5746 u112 112),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1503 29),(R Z6672 u64 64),(R u29 Z1503 29),(R u29 Z1503 29)⟩,Z2844,(R Z4442 u106 106)⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z6010 u68 68),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R Z1815 u100 100),Z7275,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u28 Z3061 28),(R Z5203 u112 112)⟩,⟨⟨Z1019,Z6218,Z1019,Z1019⟩,(R (R u109 Z2328 109) u110 110),Z3359,(R Z5404 u120 120)⟩,⟨⟨Z1327,(R Z6456 u88 88),Z1327,Z1327⟩,(R u49 Z2589 49),Z3829,(R Z5593 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5634 u106 106) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1407 u92 92),Z6544,(R Z1407 u92 92),(R Z1407 u92 92)⟩,Z2652,Z3922⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R (R Z5807 u102 102) u112 112) u120 120),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u29 Z1557 29),(R Z6772 u68 68),(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2979,(R Z4588 u100 100)⟩,⟨⟨Z926,(R Z6068 u70 70),Z926,Z926⟩,⟨(R Z2133 u106 106),(R Z7506 u88 88),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u109 (R u93 Z3150 93) 109),Z5314⟩,⟨⟨Z1114,Z6278,Z1114,Z1114⟩,(R u49 Z2498 49),Z3501,(R Z5454 u100 100)⟩⟩,⟨⟨⟨Z88,(R Z5677 u102 102),Z88,Z88⟩,⟨(R u28 (R u12 Z1427 12) 28),Z6580,(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,Z2731,Z4292⟩,⟨⟨Z557,(R Z5856 u112 112),Z557,Z557⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z6824 u68 68) u88 88),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,Z3012,Z5074⟩,⟨⟨Z971,(R Z6130 u71 71),Z971,Z971⟩,⟨Z2238,(R (R Z7651 u64 64) u88 88),Z2238,Z2238⟩,Z3245,(R Z5342 u100 100)⟩,⟨⟨(R Z1196 u88 88),Z6380,(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2522,Z3620,(R Z5501 u112 112)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z5719 u102 102),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u93 Z1490 93),Z6648,(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2796,(R Z4356 u120 120)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5978 u68 68),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z6954 u70 70),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,Z3042,(R (R Z5153 u100 100) u120 120)⟩,⟨⟨(R u28 Z998 28),Z6182,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R u12 Z2262 12),(R Z7762 u64 64),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3319,(R (R Z5377 u100 100) u112 112)⟩,⟨⟨(R u29 Z1255 29),Z6424,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u113 Z2555 113),Z3767,(R (R Z5552 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u65 Z440 65),(R (R (R Z5770 u100 100) u106 106) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1508 29),(R Z6688 u64 64),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R (R Z2866 u40 40) u64 64),Z4466⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6018 u68 68),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1826,Z7323,Z1826,Z1826⟩,(R Z3073 u64 64),(R Z5237 u100 100)⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R Z6232 u64 64),(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,(R u46 (R u45 Z2333 45) 46),Z3384,(R Z5411 u112 112)⟩,⟨⟨(R Z1354 u92 92),(R Z6468 u88 88),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u113 Z2603 113),Z3855,(R Z5603 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5612 u100 100) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1359 u92 92),(R Z6478 u88 88),(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u113 Z2614 113),Z3866⟩,⟨⟨Z465,(R (R Z5781 u100 100) u112 112),Z465,Z465⟩,⟨(R u93 Z1530 93),Z6704,(R u93 Z1530 93),(R u93 Z1530 93)⟩,Z2942,(R Z4493 u112 112)⟩,⟨⟨Z883,(R (R Z6028 u64 64) u68 68),Z883,Z883⟩,⟨Z1834,(R (R Z7342 u64 64) u88 88),Z1834,Z1834⟩,Z3084,(R Z5253 u112 112)⟩,⟨⟨(R u93 Z1070 93),(R Z6246 u88 88),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u46 (R u45 Z2338 45) 46),Z3462,(R Z5426 u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5645 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1412,Z6554,Z1412,Z1412⟩,(R (R Z2675 u100 100) u120 120),(R Z4170 u112 112)⟩,⟨⟨(R u12 Z513 12),(R Z5814 u102 102),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1569 29),(R Z6799 u68 68),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R Z2993 u106 106),(R (R Z4605 u102 102) u120 120)⟩,⟨⟨Z933,(R Z6082 u70 70),Z933,Z933⟩,⟨Z2189,(R Z7551 u64 64),Z2189,Z2189⟩,Z3195,Z5325⟩,⟨⟨(R (R Z1145 u70 70) u88 88),Z6350,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,(R u113 Z2509 113),Z3546,(R (R Z5468 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5697,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1468 29),Z6590,(R u29 Z1468 29),(R u29 Z1468 29)⟩,Z2754,Z4314⟩,⟨⟨(R Z562 u76 76),(R Z5868 u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6847 u64 64) u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z3026,(R Z5097 u112 112)⟩,⟨⟨Z984,(R Z6148 u71 71),Z984,Z984⟩,⟨Z2244,(R (R Z7672 u64 64) u88 88),Z2244,Z2244⟩,Z3263,(R Z5353 u100 100)⟩,⟨⟨Z1205,Z6392,Z1205,Z1205⟩,(R u49 Z2528 49),Z3644,(R Z5517 u120 120)⟩⟩,⟨⟨⟨Z267,(R (R Z5733 u106 106) u112 112),Z267,Z267⟩,⟨(R u93 Z1495 93),Z6658,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u103 Z2829 103),(R Z4382 u100 100)⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R Z5992 u68 68),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R Z1786 u39 39),(R (R Z7106 u64 64) u71 71),(R Z1786 u39 39),(R Z1786 u39 39)⟩,Z3047,(R (R Z5173 u106 106) u112 112)⟩,⟨⟨(R u28 Z1003 28),Z6198,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u109 Z2318 109),Z7818,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3333,(R (R Z5383 u102 102) u106 106)⟩,⟨⟨(R u93 Z1293 93),Z6434,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u49 Z2576 49),Z3797,(R Z5572 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5616 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z1369 28),(R Z6486 u88 88),(R u28 Z1369 28),(R u28 Z1369 28)⟩,Z2628,Z3880⟩,⟨⟨(R u12 Z475 12),(R (R Z5796 u102 102) u106 106),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1534 93),(R (R Z6752 u68 68) u88 88),(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2962,Z4512⟩,⟨⟨Z907,(R Z6040 u70 70),Z907,Z907⟩,⟨(R u109 Z1917 109),(R Z7391 u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z3092,(R (R Z5280 u102 102) u112 112)⟩,⟨⟨(R u93 Z1083 93),Z6260,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u109 (R u103 Z2422 103) 109),Z3488,(R Z5436 u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5659 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u28 Z1417 28),Z6562,(R u28 Z1417 28),(R u28 Z1417 28)⟩,(R (R Z2679 u100 100) u120 120),Z4255⟩,⟨⟨(R u12 Z522 12),(R (R Z5844 u106 106) u112 112),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1590 93),(R Z6809 u68 68),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R Z2997 u106 106),(R Z4676 u112 112)⟩,⟨⟨Z959,(R Z6094 u70 70),Z959,Z959⟩,⟨(R (R Z2212 u41 41) u47 47),(R Z7572 u88 88),(R (R Z2212 u41 41) u47 47),(R (R Z2212 u41 41) u47 47)⟩,(R Z3209 u110 110),(R Z5330 u100 100)⟩,⟨⟨Z1154,Z6362,Z1154,Z1154⟩,(R u113 Z2513 113),Z3591,(R (R Z5477 u102 102) u120 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5701 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z6600 u64 64),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R (R Z2781 u102 102) u120 120),(R Z4332 u100 100)⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R (R Z5960 u68 68) u71 71),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6863 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3031,(R Z5122 u112 112)⟩,⟨⟨Z989,(R Z6158 u71 71),Z989,Z989⟩,⟨(R u12 Z2252 12),(R (R Z7684 u64 64) u88 88),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3303,Z5361⟩,⟨⟨Z1214,(R Z6400 u64 64),Z1214,Z1214⟩,(R u49 Z2532 49),Z3672,Z5529⟩⟩,⟨⟨⟨Z317,(R (R Z5743 u112 112) u120 120),Z317,Z317⟩,⟨(R u93 Z1499 93),Z6666,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u103 Z2833 103),(R Z4404 u112 112)⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R Z6004 u68 68),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R Z1791 u39 39),(R Z7187 u64 64),(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z3054,(R Z5185 u112 112)⟩,⟨⟨(R u28 Z1007 28),Z6210,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨(R u109 Z2324 109),(R Z7836 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3352,(R (R Z5398 u106 106) u112 112)⟩,⟨⟨(R u28 Z1321 28),(R Z6446 u64 64),(R u28 Z1321 28),(R u28 Z1321 28)⟩,(R u49 Z2586 49),Z3818,(R Z5580 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5623 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1386,Z6534,Z1386,Z1386⟩,Z2649,Z3884⟩,⟨⟨Z502,(R (R Z5800 u102 102) u106 106),Z502,Z502⟩,⟨(R u29 Z1554 29),(R Z6766 u68 68),(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2972,(R Z4568 u100 100)⟩,⟨⟨Z923,(R (R Z6054 u70 70) u88 88),Z923,Z923⟩,⟨(R u103 (R Z2029 u71 71) 103),(R Z7502 u88 88),(R u103 (R Z2029 u71 71) 103),(R u103 (R Z2029 u71 71) 103)⟩,(R Z3104 u92 92),(R Z5305 u112 112)⟩,⟨⟨Z1107,Z6272,Z1107,Z1107⟩,(R u49 Z2490 49),Z3495,Z5442⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5673 u102 102) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 (R u12 Z1423 12) 28),Z6574,(R u28 (R u12 Z1423 12) 28),(R u28 (R u12 Z1423 12) 28)⟩,(R u113 Z2713 113),(R Z4276 u100 100)⟩,⟨⟨Z550,(R (R Z5853 u112 112) u120 120),Z550,Z550⟩,⟨(R u93 Z1594 93),(R (R Z6820 u68 68) u88 88),(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z3006,(R Z4708 u112 112)⟩,⟨⟨Z968,(R Z6116 u71 71),Z968,Z968⟩,⟨Z2235,(R Z7643 u88 88),Z2235,Z2235⟩,(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z5336 u120 120)⟩,⟨⟨Z1170,Z6374,Z1170,Z1170⟩,(R u113 Z2517 113),Z3615,(R Z5494 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5714 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1487 93),Z6638,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R Z2785 u102 102),(R Z4350 u112 112)⟩,⟨⟨(R u12 Z580 12),(R Z5968 u68 68),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1736,(R (R Z6880 u64 64) u68 68),Z1736,Z1736⟩,Z3037,(R Z5139 u102 102)⟩,⟨⟨Z995,Z6172,Z995,Z995⟩,⟨(R u12 Z2258 12),Z7748,(R u12 Z2258 12),(R u12 Z2258 12)⟩,(R (R Z3316 u112 112) u120 120),(R (R Z5373 u100 100) u102 102)⟩,⟨⟨(R Z1224 u8 8),Z6412,(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R u113 Z2552 113),Z3758,(R Z5537 u112 112)⟩⟩,⟨⟨⟨Z406,(R Z5748 u120 120),Z406,Z406⟩,⟨(R u29 Z1504 29),Z6674,(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2847,(R Z4450 u112 112)⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z6012 u68 68),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1820,(R Z7277 u64 64),Z1820,Z1820⟩,Z3066,(R Z5213 u102 102)⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),Z6222,(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,(R u46 (R u45 Z2330 45) 46),Z3373,(R (R Z5408 u112 112) u120 120)⟩,⟨⟨Z1341,(R Z6458 u88 88),Z1341,Z1341⟩,(R u49 Z2590 49),Z3830,(R Z5594 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5638 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1408 u92 92),Z6546,(R Z1408 u92 92),(R Z1408 u92 92)⟩,Z2653,Z4126⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5808 u102 102) u112 112),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1565 29),(R Z6774 u68 68),(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2983,(R (R Z4593 u102 102) u106 106)⟩,⟨⟨Z927,(R Z6074 u70 70),Z927,Z927⟩,⟨Z2150,(R (R Z7511 u64 64) u88 88),Z2150,Z2150⟩,(R u109 (R u93 Z3151 93) 109),(R Z5317 u100 100)⟩,⟨⟨Z1117,Z6280,Z1117,Z1117⟩,(R u49 Z2505 49),Z3505,(R Z5459 u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5688 u106 106) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u28 (R u12 Z1429 12) 28),Z6582,(R u28 (R u12 Z1429 12) 28),(R u28 (R u12 Z1429 12) 28)⟩,Z2734,(R Z4293 u112 112)⟩,⟨⟨Z558,(R (R Z5863 u112 112) u120 120),Z558,Z558⟩,⟨(R u80 Z1642 80),(R (R (R Z6828 u64 64) u68 68) u88 88),(R u80 Z1642 80),(R u80 Z1642 80)⟩,Z3017,(R Z5078 u100 100)⟩,⟨⟨Z972,(R Z6132 u71 71),Z972,Z972⟩,⟨Z2239,(R Z7654 u88 88),Z2239,Z2239⟩,Z3258,(R Z5343 u102 102)⟩,⟨⟨(R (R Z1197 u71 71) u88 88),Z6382,(R (R Z1197 u71 71) u88 88),(R (R Z1197 u71 71) u88 88)⟩,(R u49 Z2523 49),Z3633,(R Z5502 u112 112)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z5720 u102 102) u112 112),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u93 Z1491 93),(R Z6650 u64 64),(R u93 Z1491 93),(R u93 Z1491 93)⟩,Z2805,Z4364⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5980 u68 68),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z6975 u70 70) u88 88),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,Z3043,(R (R Z5158 u102 102) u106 106)⟩,⟨⟨Z999,Z6184,Z999,Z999⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112),Z7776,(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112),(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112)⟩,Z3320,(R (R Z5378 u100 100) u120 120)⟩,⟨⟨(R u93 Z1281 93),Z6426,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u113 Z2556 113),Z3773,(R (R Z5554 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z441 65),(R (R Z5771 u100 100) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1509 29),Z6690,(R u29 Z1509 29),(R u29 Z1509 29)⟩,Z2893,Z4470⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6020 u68 68),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1827,(R Z7331 u64 64),Z1827,Z1827⟩,Z3079,(R Z5238 u102 102)⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),Z6238,(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,(R u46 (R u45 Z2334 45) 46),Z3385,(R Z5413 u120 120)⟩,⟨⟨(R Z1355 u92 92),(R Z6470 u88 88),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u113 Z2604 113),Z3856,(R Z5604 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5613 u100 100) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1360,(R Z6480 u88 88),Z1360,Z1360⟩,(R u113 Z2615 113),Z3868⟩,⟨⟨Z466,(R (R Z5785 u100 100) u120 120),Z466,Z466⟩,⟨(R u93 Z1531 93),(R Z6708 u64 64),(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2946,(R Z4496 u112 112)⟩,⟨⟨Z894,(R (R Z6030 u70 70) u71 71),Z894,Z894⟩,⟨Z1838,Z7378,Z1838,Z1838⟩,Z3086,(R Z5259 u102 102)⟩,⟨⟨(R u93 Z1076 93),(R Z6248 u88 88),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u46 (R u45 Z2339 45) 46),Z3463,(R Z5427 u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5646 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z1414 28),Z6556,(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R Z2676 u120 120),(R Z4172 u112 112)⟩,⟨⟨(R u12 Z515 12),(R (R Z5838 u106 106) u112 112),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1580 93),(R Z6800 u68 68),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2994,(R (R Z4654 u106 106) u112 112)⟩,⟨⟨Z934,(R Z6086 u70 70),Z934,Z934⟩,⟨Z2197,Z7552,Z2197,Z2197⟩,Z3206,Z5326⟩,⟨⟨(R Z1146 u70 70),Z6352,(R Z1146 u70 70),(R Z1146 u70 70)⟩,(R u113 Z2510 113),Z3547,(R (R Z5469 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5698 u112 112) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1470 29),Z6592,(R u29 Z1470 29),(R u29 Z1470 29)⟩,Z2757,Z4316⟩,⟨⟨(R Z563 u76 76),(R (R Z5954 u68 68) u70 70),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6849 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z3028,(R Z5110 u112 112)⟩,⟨⟨Z985,(R Z6150 u71 71),Z985,Z985⟩,⟨Z2245,(R Z7673 u88 88),Z2245,Z2245⟩,Z3291,(R Z5358 u112 112)⟩,⟨⟨Z1206,Z6394,Z1206,Z1206⟩,(R u49 Z2529 49),Z3645,(R Z5522 u100 100)⟩⟩,⟨⟨⟨(R Z268 u8 8),(R (R Z5734 u106 106) u120 120),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u93 Z1496 93),Z6660,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u103 Z2830 103),(R Z4383 u100 100)⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R Z5994 u68 68),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R Z1787 u39 39),(R (R (R Z7117 u64 64) u71 71) u88 88),(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z3049,(R Z5176 u106 106)⟩,⟨⟨(R u28 Z1004 28),Z6200,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u109 Z2320 109),(R Z7826 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3335,(R (R Z5385 u102 102) u112 112)⟩,⟨⟨Z1307,Z6436,Z1307,Z1307⟩,(R u49 Z2577 49),Z3799,(R (R Z5577 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5618 u102 102) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u28 Z1370 28),(R Z6488 u88 88),(R u28 Z1370 28),(R u28 Z1370 28)⟩,Z2645,Z3881⟩,⟨⟨Z476,(R (R (R Z5797 u102 102) u106 106) u112 112),Z476,Z476⟩,⟨(R u93 Z1535 93),(R Z6757 u68 68),(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2965,(R Z4536 u112 112)⟩,⟨⟨Z908,(R Z6046 u70 70),Z908,Z908⟩,⟨Z1943,(R Z7489 u88 88),Z1943,Z1943⟩,Z3095,(R (R Z5293 u106 106) u112 112)⟩,⟨⟨Z1091,Z6266,Z1091,Z1091⟩,(R u109 (R u103 Z2423 103) 109),Z3489,(R Z5438 u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5667 u100 100) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u28 Z1418 28),Z6564,(R u28 Z1418 28),(R u28 Z1418 28)⟩,(R (R Z2680 u100 100) u120 120),Z4257⟩,⟨⟨Z524,(R (R Z5845 u106 106) u112 112),Z524,Z524⟩,⟨(R u93 Z1591 93),(R Z6812 u68 68),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R Z2998 u106 106),(R (R Z4696 u112 112) u120 120)⟩,⟨⟨Z960,(R (R Z6098 u64 64) u70 70),Z960,Z960⟩,⟨Z2223,(R (R Z7577 u64 64) u88 88),Z2223,Z2223⟩,Z3211,(R Z5331 u102 102)⟩,⟨⟨Z1155,Z6364,Z1155,Z1155⟩,(R u113 Z2514 113),Z3596,(R Z5478 u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5708 u100 100) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1484 93),Z6630,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R Z2782 u120 120),(R Z4334 u102 102)⟩,⟨⟨(R u12 Z574 12),(R Z5962 u68 68),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1712,(R (R Z6868 u64 64) u68 68),Z1712,Z1712⟩,Z3032,(R Z5129 u102 102)⟩,⟨⟨Z990,(R Z6164 u71 71),Z990,Z990⟩,⟨Z2253,(R (R Z7686 u64 64) u88 88),Z2253,Z2253⟩,(R (R Z3311 u112 112) u120 120),(R Z5363 u100 100)⟩,⟨⟨Z1216,(R Z6402 u88 88),Z1216,Z1216⟩,(R u113 Z2549 113),Z3719,Z5531⟩⟩,⟨⟨⟨(R Z321 u8 8),(R Z5744 u112 112),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1501 29),Z6668,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R Z2835 u120 120),(R Z4408 u120 120)⟩,⟨⟨(R Z776 u71 71),(R Z6006 u68 68),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u103 Z1808 103),(R Z7203 u88 88),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u28 Z3056 28),(R Z5186 u112 112)⟩,⟨⟨Z1008,Z6212,Z1008,Z1008⟩,⟨(R u109 Z2325 109),(R Z7847 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3353,(R (R Z5399 u106 106) u120 120)⟩,⟨⟨(R u28 Z1322 28),(R Z6448 u64 64),(R u28 Z1322 28),(R u28 Z1322 28)⟩,(R u49 Z2587 49),Z3823,(R Z5588 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5632 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1402,Z6536,Z1402,Z1402⟩,Z2650,Z3885⟩,⟨⟨(R Z506 u76 76),(R (R Z5801 u102 102) u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1555 29),(R (R Z6767 u68 68) u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2973,(R (R Z4573 u100 100) u120 120)⟩,⟨⟨Z924,(R Z6062 u70 70),Z924,Z924⟩,⟨(R u109 Z2121 109),(R Z7503 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u109 (R u93 Z3141 93) 109),(R Z5306 u112 112)⟩,⟨⟨Z1108,Z6274,Z1108,Z1108⟩,(R u49 Z2492 49),Z3498,(R Z5445 u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5674 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z1424 28),Z6576,(R u28 Z1424 28),(R u28 Z1424 28)⟩,(R u113 Z2714 113),(R Z4278 u102 102)⟩,⟨⟨Z554,(R Z5854 u112 112),Z554,Z554⟩,⟨(R u93 Z1595 93),(R (R Z6822 u68 68) u88 88),(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z3009,(R Z5068 u112 112)⟩,⟨⟨Z969,(R Z6118 u71 71),Z969,Z969⟩,⟨Z2236,(R Z7646 u88 88),Z2236,Z2236⟩,(R (R Z3237 u47 47) u61 61),Z5339⟩,⟨⟨Z1187,Z6376,Z1187,Z1187⟩,(R u113 Z2518 113),Z3617,(R (R Z5499 u112 112) u120 120)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),(R Z5715 u100 100),(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R u93 Z1488 93),Z6640,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R (R Z2786 u102 102) u120 120),(R Z4352 u112 112)⟩,⟨⟨(R u28 (R u12 Z581 12) 28),(R Z5974 u68 68),(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨Z1737,(R (R Z6882 u64 64) u68 68),Z1737,Z1737⟩,Z3038,(R Z5143 u112 112)⟩,⟨⟨Z996,Z6178,Z996,Z996⟩,⟨(R u12 Z2260 12),(R Z7753 u64 64),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3317,(R (R Z5375 u100 100) u106 106)⟩,⟨⟨(R Z1227 u8 8),Z6414,(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u113 Z2553 113),Z3763,(R (R Z5544 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u1 Z408 1),(R (R (R Z5757 u100 100) u102 102) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1505 29),Z6676,(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2853,(R Z4452 u112 112)⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u112 112),(R Z6014 u68 68),(R (R u80 (R Z826 u76 76) 80) u112 112),(R (R u80 (R Z826 u76 76) 80) u112 112)⟩,⟨Z1821,(R Z7308 u88 88),Z1821,Z1821⟩,(R u28 Z3067 28),(R Z5217 u112 112)⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z6224,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,(R u46 (R u45 Z2331 45) 46),Z3375,(R Z5409 u112 112)⟩,⟨⟨Z1350,(R Z6460 u88 88),Z1350,Z1350⟩,(R u49 Z2591 49),Z3847,Z5595⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5639 u120 120),Z35,Z35⟩,⟨(R Z1409 u92 92),Z6548,(R Z1409 u92 92),(R Z1409 u92 92)⟩,Z2654,Z4130⟩,⟨⟨(R Z510 u106 106),(R (R Z5809 u102 102) u112 112),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u29 Z1566 29),(R (R Z6778 u64 64) u68 68),(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2985,(R (R Z4595 u102 102) u106 106)⟩,⟨⟨Z929,(R Z6076 u70 70),Z929,Z929⟩,⟨Z2151,Z7524,Z2151,Z2151⟩,Z3158,(R Z5318 u102 102)⟩,⟨⟨(R (R Z1142 u70 70) u88 88),Z6284,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,(R u113 Z2506 113),Z3506,(R Z5460 u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5689 u106 106) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u28 (R u12 Z1430 12) 28),Z6584,(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,Z2748,(R Z4294 u112 112)⟩,⟨⟨(R Z559 u76 76),(R (R Z5864 u112 112) u120 120),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u80 Z1648 80),(R Z6839 u68 68),(R u80 Z1648 80),(R u80 Z1648 80)⟩,Z3018,(R Z5083 u112 112)⟩,⟨⟨Z979,(R Z6134 u71 71),Z979,Z979⟩,⟨Z2240,(R Z7655 u88 88),Z2240,Z2240⟩,Z3259,(R Z5347 u112 112)⟩,⟨⟨(R (R Z1198 u71 71) u88 88),Z6384,(R (R Z1198 u71 71) u88 88),(R (R Z1198 u71 71) u88 88)⟩,(R u49 Z2524 49),Z3635,(R Z5512 u102 102)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5721 u102 102) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1492 93),(R Z6652 u64 64),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R Z2810 u39 39),Z4370⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5982 u68 68) u88 88),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z6994 u70 70),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,Z3044,(R (R Z5160 u102 102) u112 112)⟩,⟨⟨(R u28 Z1000 28),(R Z6186 u88 88),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z7781 u64 64),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,Z3321,(R Z5379 u100 100)⟩,⟨⟨(R u93 Z1286 93),Z6428,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u113 Z2557 113),Z3774,(R (R Z5555 u102 102) u120 120)⟩⟩,⟨⟨⟨Z455,(R Z5776 u100 100),Z455,Z455⟩,⟨(R u93 Z1527 93),Z6694,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2895 49),(R Z4476 u100 100)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6022 u68 68),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1828,(R Z7336 u88 88),Z1828,Z1828⟩,Z3080,(R Z5242 u112 112)⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),Z6240,(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,(R u46 (R u45 Z2335 45) 46),Z3388,Z5418⟩,⟨⟨(R Z1356 u92 92),(R Z6472 u88 88),(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u113 Z2605 113),Z3857,(R (R Z5608 u100 100) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19986 ok19986)
