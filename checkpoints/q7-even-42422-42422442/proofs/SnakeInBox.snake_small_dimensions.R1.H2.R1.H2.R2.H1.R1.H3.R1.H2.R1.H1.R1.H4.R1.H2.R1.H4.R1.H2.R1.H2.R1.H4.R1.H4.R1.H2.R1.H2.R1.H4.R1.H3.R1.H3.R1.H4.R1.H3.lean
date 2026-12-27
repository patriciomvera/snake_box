import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1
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
private def s28301 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522845) (lf 57349) (lf 57349)) (node (lf 100617059377319) (lf 116553870311459) (lf 100617059377319) (lf 100617059377319)) (node (lf 105565532881064) (lf 105559559307328) (lf 105565532881064) (lf 105565532881064)) (node (lf 1827031) (lf 6789068428839538032652) (lf 1827031) (lf 1827031))) (node (node (lf 2751602697) (lf 3440973) (lf 2751602697) (lf 2751602697)) (node (lf 3154485291) (lf 1144031961552699408) (lf 3154485291) (lf 3154485291)) (node (lf 17114325151) (lf 639588121155059724) (lf 17114325151) (lf 17114325151)) (node (lf 15503777959) (lf 7969786154746709934100) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013723795) (lf 107213926793232) (lf 12013723795) (lf 12013723795)) (node (lf 1450033) (lf 9371900839435329765406) (lf 1450033) (lf 1450033)) (node (lf 1958087) (lf 1130531060959739942) (lf 1958087) (lf 1958087)) (node (lf 8389566517) (lf 8560118009296671146032) (lf 8389566517) (lf 8389566517))) (node (node (lf 1286173) (lf 1144006675268616232) (lf 1286173) (lf 1286173)) (node (lf 9002857885867424759972) (lf 954857685445673004) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973401685) (lf 6493893499862860808200) (lf 5973401685) (lf 5973401685)) (lf 8389566573))) (node (node (node (lf 1335443) (lf 3309863) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 117654187327555) (lf 22542605918217) (lf 22542605918217)) (node (lf 1466539) (lf 138546787221576) (lf 1466539) (lf 1466539)) (node (lf 1990887) (lf 6789194529629104635916) (lf 1990887) (lf 1990887))) (node (node (lf 13624254603) (lf 3440987) (lf 13624254603) (lf 13624254603)) (node (lf 90673421238059478307651596) (lf 810733701276532764) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1614019) (lf 1130533258238197772) (lf 1614019) (lf 1614019)) (node (lf 13429720636300764741676) (lf 9076545764274534137878) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 954848892909928580) (lf 711654507528044572) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106114751783085) (lf 7822230227550390878248) (lf 106114751783085) (lf 106114751783085)) (node (lf 64327403610181) (lf 1130511270958104632) (lf 64327403610181) (lf 64327403610181)) (node (lf 2023543) (lf 9076843016143592292400) (lf 2023543) (lf 2023543))) (node (node (lf 10671546511) (lf 1144008871808360492) (lf 10671546511) (lf 10671546511)) (node (lf 93696104703966975552176150) (lf 864786792409727022) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1777876) (lf 9076473698983914684424) (lf 1777876) (lf 1777876)) (lf 9408965512754617893054))) (node (node (node (lf 13221568645) (lf 3473717) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128457) (lf 1144000075715018768) (lf 57727649128457) (lf 57727649128457)) (node (lf 8389107741) (lf 139646433230924) (lf 8389107741) (lf 8389107741)) (node (lf 7852564549) (lf 6493929531958414721038) (lf 7852564549) (lf 7852564549))) (node (node (lf 94567463469188) (lf 3309929) (lf 94567463469188) (lf 94567463469188)) (node (lf 8707709976289488486564) (lf 1144000075715411996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 98531217821732469624815622) (lf 1130500273425743892) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943791) (lf 7305703376888051138596) (lf 16040943791) (lf 16040943791))) (node (node (lf 118209782145171) (lf 1134992876326379548) (lf 118209782145171) (lf 118209782145171)) (node (lf 16308936883) (lf 1144006672785145896) (lf 16308936883) (lf 16308936883)) (node (lf 134704738771141) (lf 1130533261996294212) (lf 134704738771141) (lf 134704738771141)) (node (lf 1144050111280365750) (lf 8707836088069808390212) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1400995) (lf 107214464090164) (lf 1400995) (lf 1400995)) (node (lf 135801968320663) (lf 819754094670823476) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056413) (lf 7231916385199915925512) (lf 2056413) (lf 2056413)) (lf 3293443))) (node (node (node (lf 4764917767) (lf 3522881) (lf 4764917767) (lf 4764917767)) (node (lf 101716705222821) (lf 100060390408208) (lf 101716705222821) (lf 101716705222821)) (node (lf 8523358271) (lf 1130493675550572552) (lf 8523358271) (lf 8523358271)) (node (lf 7047274567) (lf 7305793436785970806798) (lf 7047274567) (lf 7047274567))) (node (node (lf 10671480967) (lf 3219847) (lf 10671480967) (lf 10671480967)) (node (lf 91277957943850287122137102) (lf 7895990176750040891422) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12101460469257547055112) (lf 1130531059885998102) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15906709681) (lf 7969786164642314584102) (lf 15906709681) (lf 15906709681))) (node (node (lf 3825377289) (lf 1144003926154002462) (lf 3825377289) (lf 3825377289)) (node (lf 93091568025198314593222676) (lf 810742497369554988) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441748119) (lf 1130533264412213352) (lf 119311441748119) (lf 119311441748119)) (lf 958553)) (node (node (lf 125906229502117) (lf 105564055797824) (lf 125906229502117) (lf 125906229502117)) (node (lf 35737953542185) (lf 9372080995515052818484) (lf 35737953542185) (lf 35737953542185)) (node (lf 8389369941) (lf 7969885227341442498568) (lf 8389369941) (lf 8389369941)) (lf 3408145)))) (node (node (node (node (lf 1106053) (lf 3473695) (lf 1106053) (lf 1106053)) (node (lf 127005875314855) (lf 6443073603) (lf 127005875314855) (lf 127005875314855)) (node (lf 516147) (lf 105559559340096) (lf 516147) (lf 516147)) (node (lf 1826975) (lf 8781316788803793485836) (lf 1826975) (lf 1826975))) (node (node (lf 79791760605864921497911300) (lf 3375445) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745452171) (lf 711654509474201628) (lf 11745452171) (lf 11745452171)) (node (lf 106115691389105) (lf 1130493675819008012) (lf 106115691389105) (lf 106115691389105)) (node (lf 13282128667113555558440) (lf 7305793440084505690132) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 29139004465171) (lf 105564055535632) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737416622121) (lf 1144001175227203614) (lf 35737416622121) (lf 35737416622121)) (node (lf 13624729743) (lf 1130538757541249062) (lf 13624729743) (lf 13624729743)) (node (lf 139104664576181) (lf 9076626843361478115376) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10478164998020038606868) (lf 819749701120606252) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 9002857885867424645268) (lf 1135001672419639340) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 729175) (lf 7969633025762309292040) (lf 729175) (lf 729175)) (lf 1139548161054703836))) (node (node (node (lf 872488965) (lf 3506473) (lf 872488965) (lf 872488965)) (node (lf 57727649128487) (lf 138549404860512) (lf 57727649128487) (lf 57727649128487)) (node (lf 2056347) (lf 1144030862041055304) (lf 2056347) (lf 2056347)) (node (lf 1925315) (lf 9076590794773249785868) (lf 1925315) (lf 1925315))) (node (node (lf 1155085) (lf 3375457) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 9371765730346996776988) (lf 97318390292621) (lf 97318390292621)) (node (lf 1613893) (lf 1130494775464869902) (lf 1613893) (lf 1613893)) (node (lf 15906676909) (lf 7231952421693516349462) (lf 15906676909) (lf 15906676909))) (node (node (lf 954862087519248516) (lf 783715955829489692) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12953460911) (lf 819747495990444072) (lf 12953460911) (lf 12953460911)) (node (lf 102762089264516544363790356) (lf 1130533261190987832) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69826975260759) (lf 7969876246530466807864) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 8191210140077751713934) (lf 864786790463569966) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 135802102669491) (lf 95663954657326) (lf 135802102669491) (lf 135802102669491)) (node (lf 1007709) (lf 7969732104954111623176) (lf 1007709) (lf 1007709)) (lf 1040481))) (node (node (node (lf 11074183301) (lf 3408183) (lf 11074183301) (lf 11074183301)) (node (lf 89464347826477860678582280) (lf 92363808899088) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 16980123837) (lf 1135023662652194900) (lf 16980123837) (lf 16980123837)) (node (lf 16443580645) (lf 6493992582353198022670) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171471) (lf 3244397) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488437388) (lf 9371909845535072895004) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1035945575395639430) (lf 1130522263658627092) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2089199) (lf 8781442902787499622436) (lf 2089199) (lf 2089199))) (node (node (lf 118209782145159) (lf 774708756708950046) (lf 118209782145159) (lf 118209782145159)) (node (lf 8929043885775664726162) (lf 7896161319033439420456) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134705007206549) (lf 972886381565771846) (lf 134705007206549) (lf 134705007206549)) (node (lf 9372058511608756486326) (lf 9076861041537218084932) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 29140078338053) (lf 107214598111286) (lf 29140078338053) (lf 29140078338053)) (node (lf 9076653868811560468630) (lf 98962489540660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056415) (lf 8707655911099364409352) (lf 2056415) (lf 2056415)) (lf 3514795))) (node (node (node (lf 11208302727) (lf 3293509) (lf 11208302727) (lf 11208302727)) (node (lf 128105521160357) (lf 963875879145439248) (lf 128105521160357) (lf 128105521160357)) (node (lf 4228243487) (lf 1130500272620437512) (lf 4228243487) (lf 4228243487)) (node (lf 7986798663) (lf 8560181040999756775438) (lf 7986798663) (lf 7986798663))) (node (node (lf 9346855575561) (lf 3506557) (lf 9346855575561) (lf 9346855575561)) (node (lf 97318524477583) (lf 9371756724247253647390) (lf 97318524477583) (lf 97318524477583)) (node (lf 1925323) (lf 1130538756467507222) (lf 1925323) (lf 1925323)) (node (lf 7986913395) (lf 8560118003799113007142) (lf 7986913395) (lf 7986913395))) (node (node (lf 1261056275651919880) (lf 783718705078321192) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 99517816152213) (lf 7896026213243641315372) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415255) (lf 1130534364192292972) (lf 135804250415255) (lf 135804250415255)) (lf 860249)) (node (node (lf 8412490009117514285188) (lf 1135012667535679552) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 466997) (lf 100062001168438) (lf 466997) (lf 466997)) (node (lf 8389369885) (lf 9002983960264349253640) (lf 8389369885) (lf 8389369885)) (lf 3211543)))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 1597573) (lf 1597573)) (node (lf 6715398561535624495238) (lf 139648916504652) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1564861) (lf 9371900858127027437632) (lf 1564861) (lf 1564861)) (node (lf 876647) (lf 6125057699778824273932) (lf 876647) (lf 876647))) (node (node (lf 92368171745412) (lf 3490133) (lf 92368171745412) (lf 92368171745412)) (node (lf 26941055131685) (lf 7822176177757792567324) (lf 26941055131685) (lf 26941055131685)) (node (lf 12953559217) (lf 1130500272888872972) (lf 12953559217) (lf 12953559217)) (node (lf 16040960235) (lf 6125057705276382412822) (lf 16040960235) (lf 16040960235))) (node (node (lf 29139004465157) (lf 10939531280) (lf 29139004465157) (lf 29139004465157)) (node (lf 26941055115281) (lf 774711501327269928) (lf 26941055115281) (lf 26941055115281)) (node (lf 5839167571) (lf 1130511270421233712) (lf 5839167571) (lf 5839167571)) (node (lf 139104664330421) (lf 8707746005082144538672) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14832345229) (lf 94568939356204) (lf 14832345229) (lf 14832345229)) (node (lf 31339772698647) (lf 9371756733043346669614) (lf 31339772698647) (lf 31339772698647)) (node (lf 729173) (lf 6051198663690790535176) (lf 729173) (lf 729173)) (lf 9335178535360133824700))) (node (node (node (lf 2483134469) (lf 3457325) (lf 2483134469) (lf 2483134469)) (node (lf 31339370061861) (lf 139646433230915) (lf 31339370061861) (lf 31339370061861)) (node (lf 4362575917) (lf 1144052852273938504) (lf 4362575917) (lf 4362575917)) (node (lf 8929278100447367282850) (lf 9002839847275296391180) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42333143965709) (lf 3514795) (lf 42333143965709) (lf 42333143965709)) (node (lf 130303739125901) (lf 954848888547246108) (lf 130303739125901) (lf 130303739125901)) (node (lf 125358554259650) (lf 1130512367651176462) (lf 125358554259650) (lf 125358554259650)) (node (lf 1957999) (lf 9076861016248450646038) (lf 1957999) (lf 1957999))) (node (node (lf 3691241495) (lf 864776894858919964) (lf 3691241495) (lf 3691241495)) (node (lf 12953460905) (lf 864783492264230952) (lf 12953460905) (lf 12953460905)) (node (lf 119311307530437) (lf 1130538758749208632) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204310421719) (lf 8707908139066776682552) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12886196380) (lf 107214061436974) (lf 12886196380) (lf 12886196380)) (node (lf 101717107859607) (lf 1144009971320061998) (lf 101717107859607) (lf 101717107859607)) (node (lf 1007711) (lf 6789149491433807593480) (lf 1007711) (lf 1007711)) (lf 1024065))) (node (node (node (lf 1006706695) (lf 3391803) (lf 1006706695) (lf 1006706695)) (node (lf 92919941079177) (lf 94564442800144) (lf 92919941079177) (lf 92919941079177)) (node (lf 12684992669) (lf 1144031961552781398) (lf 12684992669) (lf 12684992669)) (node (lf 15906676933) (lf 7305658328797149446158) (lf 15906676933) (lf 15906676933))) (node (node (lf 9961376916589078724614) (lf 3285391) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 26941189316623) (lf 7895963155152276619294) (lf 26941189316623) (lf 26941189316623)) (node (lf 57730333745223) (lf 1107970730417373204) (lf 57730333745223) (lf 57730333745223)) (node (lf 17114718439) (lf 9076626836764408348708) (lf 17114718439) (lf 17114718439))) (node (node (lf 963870385950048390) (lf 864780749256523806) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 31339638464533) (lf 9371909852132142661672) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406036) (lf 1130534361642156102) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986913337) (lf 9002983994349209714758) (lf 7986913337) (lf 7986913337))) (node (node (lf 88255274414894044026257412) (lf 107214598307894) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 3825655861) (lf 98962489573428) (lf 3825655861) (lf 3825655861)) (node (lf 2056395) (lf 7231952413996934955016) (lf 2056395) (lf 2056395)) (lf 3293449))) (node (node (node (lf 11208417415) (lf 3227975) (lf 11208417415) (lf 11208417415)) (node (lf 128105521160329) (lf 6443040784) (lf 128105521160329) (lf 128105521160329)) (node (lf 12953575599) (lf 1130512367248523272) (lf 12953575599) (lf 12953575599)) (node (lf 16577798375) (lf 9076842997451894620174) (lf 16577798375) (lf 16577798375))) (node (node (lf 10035244958226898321416) (lf 3441023) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 131404458746023) (lf 864777996316704798) (lf 131404458746023) (lf 131404458746023)) (node (lf 12249052438445024641036) (lf 828752501791981604) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16443662515) (lf 7305793449980110340134) (lf 16443662515) (lf 16443662515))) (node (node (lf 237595) (lf 92363808899107) (lf 237595) (lf 237595)) (node (lf 103916265447573) (lf 7896071249239915102252) (lf 103916265447573) (lf 103916265447573)) (node (lf 8191327264458147414166) (lf 1130537662861443182) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 13872483031964266987576)) (node (node (lf 30239724216359) (lf 1144021520621748288) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115288719541) (lf 1144014369366573110) (lf 106115288719541) (lf 106115288719541)) (node (lf 138553297895580) (lf 5460875833932270125068) (lf 138553297895580) (lf 138553297895580)) (lf 3473689)))) (node (node (node (node (lf 1597575) (lf 3162407) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 116561319559252) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1564851) (lf 1135012667535917120) (lf 1564851) (lf 1564851)) (node (lf 1990885) (lf 6494001588452941152268) (lf 1990885) (lf 1990885))) (node (node (lf 1006739467) (lf 3424599) (lf 1006739467) (lf 1006739467)) (node (lf 59926403915789) (lf 9371720694350722990108) (lf 59926403915789) (lf 59926403915789)) (node (lf 565315) (lf 1130512367516958732) (lf 565315) (lf 565315)) (node (lf 9224444023324234301610) (lf 9076536757075279380502) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516339626117) (lf 139648916504592) (lf 99516339626117) (lf 99516339626117)) (node (lf 11215841098488869093392) (lf 783718700582027304) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16309215443) (lf 1130533260654116912) (lf 16309215443) (lf 16309215443)) (node (lf 1135041812513849524) (lf 9076689893756261417008) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10551960965571011592206) (lf 94564442988588) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 65424633159703) (lf 819750796135940142) (lf 65424633159703) (lf 65424633159703)) (node (lf 729161) (lf 6124994647185017716744) (lf 729161) (lf 729161)) (lf 1148555360443678942))) (node (node (node (lf 4630814725) (lf 3244337) (lf 4630814725) (lf 4630814725)) (node (lf 57728185999397) (lf 1144052856904466556) (lf 57728185999397) (lf 57728185999397)) (node (lf 4094074909) (lf 1144030862041055308) (lf 4094074909) (lf 4094074909)) (node (lf 7047258181) (lf 9076842996352382992396) (lf 7047258181) (lf 7047258181))) (node (node (lf 95118293049483) (lf 3342691) (lf 95118293049483) (lf 95118293049483)) (node (lf 103915460010125) (lf 954848888547278876) (lf 103915460010125) (lf 103915460010125)) (node (lf 1026937276495052932) (lf 1130485979774369812) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1648386740300103726) (lf 8560036937906308562980) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 47832447049751) (lf 85768349704220) (lf 47832447049751) (lf 47832447049751)) (node (lf 3557187603) (lf 954855485617012776) (lf 3557187603) (lf 3557187603)) (node (lf 134704470319253) (lf 972885282054144068) (lf 134704470319253) (lf 134704470319253)) (node (lf 140204310323383) (lf 8707755023276515573828) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 303139) (lf 107214463893556) (lf 303139) (lf 303139)) (node (lf 135801968418983) (lf 9371909855430677545006) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608356753915930) (lf 8560036922513145774088) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3162371))) (node (node (node (lf 1543626759) (lf 3375425) (lf 1543626759) (lf 1543626759)) (node (lf 128104984289447) (lf 1144009971319816208) (lf 128104984289447) (lf 128104984289447)) (node (lf 1564735) (lf 1130481580922486792) (lf 1564735) (lf 1564735)) (node (lf 15369543845) (lf 8560081961807954444302) (lf 15369543845) (lf 15369543845))) (node (node (lf 96217938911371) (lf 3277175) (lf 96217938911371) (lf 96217938911371)) (node (lf 61026049777679) (lf 7895981169550786134046) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933166948361) (lf 1130504671606538262) (lf 48933166948361) (lf 48933166948361)) (node (lf 1958125) (lf 9076861023945032040484) (lf 1958125) (lf 1958125))) (node (node (lf 5972877333) (lf 89620801650718) (lf 5972877333) (lf 5972877333)) (node (lf 93089501971846011145191444) (lf 7084333445201925619756) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48934106488855) (lf 1130533263338471512) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986815065) (lf 9076870070726705397868) (lf 7986815065) (lf 7986815065))) (node (node (lf 99517145063557) (lf 105564055633984) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362543159) (lf 963869282746941492) (lf 4362543159) (lf 4362543159)) (node (lf 6510321741) (lf 8707691939896383438856) (lf 6510321741) (lf 6510321741)) (lf 3162383))) (node (node (node (lf 1122313) (lf 3457353) (lf 1122313) (lf 1122313)) (node (lf 8560118005452542083208) (lf 139646433067024) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12819292319) (lf 1130533257969762312) (lf 12819292319) (lf 12819292319)) (node (lf 16040911047) (lf 9002749779680795328532) (lf 16040911047) (lf 16040911047))) (node (node (lf 1225005488064790536) (lf 89620666875920) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 8781442908838841073806) (lf 1144001175227007006) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1663175) (lf 1130504672680280102) (lf 1663175) (lf 1663175)) (node (lf 9224480056519836713138) (lf 9076861025044543668262) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1286299) (lf 92369916264488) (lf 1286299) (lf 1286299)) (node (lf 103915996881045) (lf 1144008871808401452) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798001593970114710) (lf 6493884492663606050824) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2089211)) (node (node (lf 88859811120685952419553314) (lf 13087014984) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 864792845495992488) (lf 9371909859828724056118) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6510338079) (lf 7969633027961332547596) (lf 6510338079) (lf 6510338079)) (lf 3391773))))) (node (node (node (node (node (lf 90117) (lf 3359007) (lf 90117) (lf 90117)) (node (lf 96218610196615) (lf 116553870311491) (lf 96218610196615) (lf 96218610196615)) (node (lf 516157) (lf 1144019866924679232) (lf 516157) (lf 516157)) (node (lf 17114587351) (lf 7969660049559096819724) (lf 17114587351) (lf 17114587351))) (node (node (lf 4899086345) (lf 3457357) (lf 4899086345) (lf 4899086345)) (node (lf 11745468587) (lf 138546787385360) (lf 11745468587) (lf 11745468587)) (node (lf 1581121) (lf 666609712476880908) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266164902) (lf 8707655917696434176020) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14161207443) (lf 95668450738192) (lf 14161207443) (lf 14161207443)) (node (lf 26941189365801) (lf 963857188119035934) (lf 26941189365801) (lf 26941189365801)) (node (lf 1630351) (lf 1130533259983028262) (lf 1630351) (lf 1630351)) (node (lf 7852433461) (lf 8707691961886615994416) (lf 7852433461) (lf 7852433461))) (node (node (lf 33537050976269) (lf 783720904101576748) (lf 33537050976269) (lf 33537050976269)) (node (lf 9002857885867424759956) (lf 9371900847131911159852) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510288983) (lf 6789041405042750504968) (lf 6510288983) (lf 6510288983)) (lf 114852565098911132447113276))) (node (node (node (lf 1597587) (lf 3326247) (lf 1597587) (lf 1597587)) (node (lf 57727112241189) (lf 1135024762163740739) (lf 57727112241189) (lf 57727112241189)) (node (lf 2056371) (lf 139646433067080) (lf 2056371) (lf 2056371)) (node (lf 1892547) (lf 7969786150348663422988) (lf 1892547) (lf 1892547))) (node (node (lf 11476787339) (lf 3473755) (lf 11476787339) (lf 11476787339)) (node (lf 90673421238057828838834188) (lf 9371756723147742019612) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1630403) (lf 1130537656284774412) (lf 1630403) (lf 1630403)) (node (lf 16980484331) (lf 6789194535126662774806) (lf 16980484331) (lf 16980484331))) (node (node (lf 954862087519248530) (lf 756694358065217564) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11879702701) (lf 7896017203845363302440) (lf 11879702701) (lf 11879702701)) (node (lf 48933972254741) (lf 1130512370469748792) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800663) (lf 9003074054247129382960) (lf 8523800663) (lf 8523800663))) (node (node (lf 12819095703) (lf 810743601377476654) (lf 12819095703) (lf 12819095703)) (node (lf 93696104730989123407757334) (lf 9298023799943902789678) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778333) (lf 6125057697579801018376) (lf 778333) (lf 778333)) (lf 1040509))) (node (node (node (lf 10000375941) (lf 3506485) (lf 10000375941) (lf 10000375941)) (node (lf 57728185999369) (lf 86866250678288) (lf 57728185999369) (lf 57728185999369)) (node (lf 12953559221) (lf 1144052852273938508) (lf 12953559221) (lf 12953559221)) (node (lf 7852564517) (lf 6789077437138304417806) (lf 7852564517) (lf 7852564517))) (node (node (lf 94568470126730) (lf 3342697) (lf 94568470126730) (lf 94568470126730)) (node (lf 8707655931444491223180) (lf 954848889352650780) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12027736550504384708614) (lf 1130504671472320532) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 17114718439) (lf 7969786163542802956324) (lf 17114718439) (lf 17114718439))) (node (node (lf 100615985488007) (lf 1144000075715338268) (lf 100615985488007) (lf 100615985488007)) (node (lf 12282388627) (lf 92365419806760) (lf 12282388627) (lf 12282388627)) (node (lf 119311307415701) (lf 1130534361507938372) (lf 119311307415701) (lf 119311307415701)) (node (lf 1144050111280234678) (lf 8781623064364780814404) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1466531) (lf 1144013272338382900) (lf 1466531) (lf 1466531)) (node (lf 7010591510958326464662) (lf 9371765743541136310324) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810587) (lf 7305703361494888349704) (lf 1810587) (lf 1810587)) (lf 3326211))) (node (node (node (lf 4765048839) (lf 3547567) (lf 4765048839) (lf 4765048839)) (node (lf 97318121808009) (lf 100060658843664) (lf 97318121808009) (lf 97318121808009)) (node (lf 4228309039) (lf 747682759421771784) (lf 4228309039) (lf 4228309039)) (node (lf 7047274535) (lf 8560172033800502018062) (lf 7047274535) (lf 7047274535))) (node (node (lf 11745222791) (lf 3416479) (lf 11745222791) (lf 11745222791)) (node (lf 97318524510375) (lf 783713203023888414) (lf 97318524510375) (lf 97318524510375)) (node (lf 99135754527523827993837576) (lf 1130533258909286422) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1941681) (lf 8560081975002093977638) (lf 1941681) (lf 1941681))) (node (node (lf 5972860937) (lf 1144001175226966046) (lf 5972860937) (lf 5972860937)) (node (lf 101716973740197) (lf 9371756731943835041836) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110881991) (lf 1130534363923857512) (lf 122610110881991) (lf 122610110881991)) (lf 958521)) (node (node (lf 125906229436549) (lf 105559559266368) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362543157) (lf 864791189114060854) (lf 4362543157) (lf 4362543157)) (node (lf 6241820701) (lf 8560262102494514708488) (lf 6241820701) (lf 6241820701)) (lf 3440913)))) (node (node (node (node (lf 1138821) (lf 3490079) (lf 1138821) (lf 1138821)) (node (lf 100617059360903) (lf 13087014988) (lf 100617059360903) (lf 100617059360903)) (node (lf 1007679) (lf 1135012667535753280) (lf 1007679) (lf 1007679)) (node (lf 17114587295) (lf 9002677717688710758412) (lf 17114587295) (lf 17114587295))) (node (node (lf 92368171745412) (lf 3391829) (lf 92368171745412) (lf 92368171745412)) (node (lf 15772016811) (lf 9371657643955939688476) (lf 15772016811) (lf 15772016811)) (node (lf 12953575609) (lf 1130494775330652172) (lf 12953575609) (lf 12953575609)) (node (lf 15638257833) (lf 7969876226739257507860) (lf 15638257833) (lf 15638257833))) (node (node (lf 3557007381) (lf 105557613084688) (lf 3557007381) (lf 3557007381)) (node (lf 26941189333009) (lf 9372080983420424912926) (lf 26941189333009) (lf 26941189333009)) (node (lf 14966907023) (lf 828759092217905179) (lf 14966907023) (lf 14966907023)) (node (lf 134706483601589) (lf 7305793455477668479024) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10478164998020038606860) (lf 864785697394393132) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1499191) (lf 1144008871808598060) (lf 1499191) (lf 1499191)) (node (lf 6510288981) (lf 8559928836122088685576) (lf 6510288981) (lf 6510288981)) (lf 1139548161054703804))) (node (node (node (lf 1409359877) (lf 3375405) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174537) (lf 138546787385411) (lf 31338833174537) (lf 31338833174537)) (node (lf 9224227824150015983770) (lf 117654187327560) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925283) (lf 7969822179145682452492) (lf 1925283) (lf 1925283))) (node (node (lf 24740152582155) (lf 3408225) (lf 24740152582155) (lf 24740152582155)) (node (lf 130304007577771) (lf 864776895462899740) (lf 130304007577771) (lf 130304007577771)) (node (lf 46734412161093) (lf 792711607997562894) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980484269) (lf 7969822184643240591382) (lf 16980484269) (lf 16980484269))) (node (node (lf 1237015) (lf 810737553593761820) (lf 1237015) (lf 1237015)) (node (lf 106114751766697) (lf 7896026211044618059816) (lf 106114751766697) (lf 106114751766697)) (node (lf 102762974726248130400632852) (lf 1130534360702631992) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826975260727) (lf 8560172056890246201400) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 12953313437) (lf 107214061240366) (lf 12953313437) (lf 12953313437)) (node (lf 105015777091751) (lf 1135002771931070510) (lf 105015777091751) (lf 105015777091751)) (node (lf 761883) (lf 8560027915313891016712) (lf 761883) (lf 761883)) (lf 1040449))) (node (node (node (lf 13221666949) (lf 3424567) (lf 13221666949) (lf 13221666949)) (node (lf 89464347826477860678565896) (lf 92365419511824) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12685058221) (lf 1144030862041153620) (lf 12685058221) (lf 12685058221)) (node (lf 15638241477) (lf 6789140487533087719438) (lf 15638241477) (lf 15638241477))) (node (node (lf 25839664226315) (lf 3309933) (lf 25839664226315) (lf 25839664226315)) (node (lf 1433647) (lf 1134992876326617116) (lf 1433647) (lf 1433647)) (node (lf 48933166964805) (lf 1130531059751780372) (lf 48933166964805) (lf 48933166964805)) (node (lf 17114718383) (lf 9002803831672416895012) (lf 17114718383) (lf 17114718383))) (node (node (lf 819742003734659206) (lf 783715955963707422) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1482805) (lf 954855486422417448) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 1130522267014070342) (lf 134704470204565) (lf 134704470204565)) (node (lf 974965) (lf 8560262136579375169606) (lf 974965) (lf 974965))) (node (node (lf 88255274414894044227608610) (lf 963877534855512118) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1515577) (lf 1135006070465953844) (lf 1515577) (lf 1515577)) (node (lf 1826971) (lf 8781442887394336833544) (lf 1826971) (lf 1826971)) (lf 3547567))) (node (node (node (lf 13355786375) (lf 3342661) (lf 13355786375) (lf 13355786375)) (node (lf 128104447385737) (lf 105559559241744) (lf 128104447385737) (lf 128104447385737)) (node (lf 8523341871) (lf 828747552714588168) (lf 8523341871) (lf 8523341871)) (node (lf 7986798631) (lf 9076689875064563744782) (lf 7986798631) (lf 7986798631))) (node (node (lf 26939175854093) (lf 3539325) (lf 26939175854093) (lf 26939175854093)) (node (lf 96218744414351) (lf 819742000042917918) (lf 96218744414351) (lf 96218744414351)) (node (lf 1663115) (lf 747687708499165220) (lf 1663115) (lf 1663115)) (node (lf 7986896947) (lf 8707691956389057855526) (lf 7986896947) (lf 7986896947))) (node (node (lf 1261056277933637652) (lf 810740302842593320) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 134702322573477) (lf 819749696624312364) (lf 134702322573477) (lf 134702322573477)) (node (lf 118211661586583) (lf 1130537662727225452) (lf 118211661586583) (lf 118211661586583)) (lf 860217)) (node (node (lf 8412526037914533249156) (lf 1135014321366990912) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362543145) (lf 1144014369366540342) (lf 4362543145) (lf 4362543145)) (node (lf 16980353237) (lf 9076770936559321677832) (lf 16980353237) (lf 16980353237)) (lf 3375385)))) (node (node (node (node (lf 1138823) (lf 3227941) (lf 1138823) (lf 1138823)) (node (lf 8486322024707362447522) (lf 139646433067075) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1548467) (lf 963875879816708160) (lf 1548467) (lf 1548467)) (node (lf 106994141370981130044981282) (lf 6493992581253686394892) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11275411590) (lf 3539285) (lf 11275411590) (lf 11275411590)) (node (lf 26941055082509) (lf 756690505747988508) (lf 26941055082509) (lf 26941055082509)) (node (lf 12953526449) (lf 828739301008433164) (lf 12953526449) (lf 12953526449)) (node (lf 15906726091) (lf 6493992586751244533782) (lf 15906726091) (lf 15906726091))) (node (node (lf 46732801187861) (lf 6442999824) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737416605713) (lf 9371720700947792756776) (lf 35737416605713) (lf 35737416605713)) (node (lf 5704933395) (lf 1130512369932877872) (lf 5704933395) (lf 5704933395)) (node (lf 134705544077493) (lf 9076680886557006659632) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 8117414155484147122316) (lf 107213927055404) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 65424767508519) (lf 7084369475098456277038) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510288969) (lf 6124985639985762959368) (lf 6510288969) (lf 6510288969)) (lf 2089087))) (node (node (node (lf 4630618117) (lf 3506477) (lf 4630618117) (lf 4630618117)) (node (lf 26940786647049) (lf 139651063988320) (lf 26940786647049) (lf 26940786647049)) (node (lf 4362575901) (lf 963886874261880908) (lf 4362575901) (lf 4362575901)) (node (lf 1876069) (lf 9076626823570268815372) (lf 1876069) (lf 1876069))) (node (node (lf 42334217707533) (lf 3162467) (lf 42334217707533) (lf 42334217707533)) (node (lf 103915728511141) (lf 85768350007324) (lf 103915728511141) (lf 103915728511141)) (node (lf 116561454579844) (lf 1130531059349127182) (lf 116561454579844) (lf 116561454579844)) (node (lf 69826438324271) (lf 6494001601647080685604) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5838725143) (lf 89620667269148) (lf 5838725143) (lf 5838725143)) (node (lf 864788446912544936) (lf 864783493874843688) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 134704738771155) (lf 891820488761327684) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204310421687) (lf 9076861034940148318264) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12886196380) (lf 1144009973803499566) (lf 12886196380) (lf 12886196380)) (node (lf 135802102669479) (lf 954858784957300782) (lf 135802102669479) (lf 135802102669479)) (node (lf 778267) (lf 7231871349203642138632) (lf 778267) (lf 778267)) (lf 8389402689))) (node (node (node (lf 1543577607) (lf 3440955) (lf 1543577607) (lf 1543577607)) (node (lf 128104447402149) (lf 1144008871808172048) (lf 128104447402149) (lf 128104447402149)) (node (lf 16980091053) (lf 9372081014206750490710) (lf 16980091053) (lf 16980091053)) (node (lf 15906676901) (lf 8560036925811680657422) (lf 15906676901) (lf 15906676901))) (node (node (lf 9961448974183116652550) (lf 3342703) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 61026184060967) (lf 756691605259616286) (lf 61026184060967) (lf 61026184060967)) (node (lf 48933166964745) (lf 1130538756333289492) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911023) (lf 7305793448880598712356) (lf 16040911023) (lf 16040911023))) (node (node (lf 963870386419851398) (lf 864777994370547742) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 64325255864357) (lf 1134999473396383784) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002017000365523092) (lf 1130537660177088582) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974953) (lf 9076861042636729712710) (lf 974953) (lf 974953))) (node (node (lf 99517413531813) (lf 1144014371850010678) (lf 99517413531813) (lf 99517413531813)) (node (lf 3825655861) (lf 1144013269854945332) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956932425629850) (lf 7305739390291907379208) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3326217))) (node (node (node (lf 13355901063) (lf 3293511) (lf 13355901063) (lf 13355901063)) (node (lf 6789194545579406164104) (lf 139646433034256) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12953575583) (lf 972862740790706184) (lf 12953575583) (lf 12953575583)) (node (lf 15638257863) (lf 9076861011850404134926) (lf 15638257863) (lf 15638257863))) (node (node (lf 1224988445433233416) (lf 3506559) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 131403384938639) (lf 9298023791147809767454) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249124496039062568972) (lf 792724804284579878) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16577880275) (lf 7969876236634862157862) (lf 16577880275) (lf 16577880275))) (node (node (lf 253979) (lf 107213658587176) (lf 253979) (lf 253979)) (node (lf 101716973625493) (lf 864785692898099244) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571222) (lf 1130538762373087342) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1024123)) (node (node (lf 25841275035655) (lf 13086851144) (lf 25841275035655) (lf 25841275035655)) (node (lf 101717107974313) (lf 954863183003811894) (lf 101717107974313) (lf 101717107974313)) (node (lf 1826911) (lf 5534662810227242549260) (lf 1826911) (lf 1826911)) (lf 3490073)))) (node (node (node (node (lf 1204363) (lf 3211559) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 1135023667417153620) (lf 1384489) (lf 1384489)) (node (lf 1564843) (lf 1144019866924875840) (lf 1564843) (lf 1564843)) (node (lf 1876163) (lf 6789149493632830849036) (lf 1876163) (lf 1876163))) (node (node (lf 80396297311661228071944203) (lf 3539287) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 90671650296583557193433100) (lf 783712103512260636) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 581699) (lf 972862741059141644) (lf 581699) (lf 581699)) (node (lf 1941613) (lf 6494001593950499291158) (lf 1941613) (lf 1941613))) (node (node (lf 117108525670533) (lf 139646432993296) (lf 117108525670533) (lf 117108525670533)) (node (lf 11215908654132681310224) (lf 9297942731852075089960) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14430134419) (lf 1130534360165761072) (lf 14430134419) (lf 14430134419)) (node (lf 1103514964915290292) (lf 8560262124484747264048) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10551960982613777399830) (lf 107213927219244) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 93694038668630720082395158) (lf 9371765740242601426990) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564376788) (lf 6493929528659879837704) (lf 14564376788) (lf 14564376788)) (lf 1148555360443678910))) (node (node (node (lf 9463472261) (lf 3375413) (lf 9463472261) (lf 9463472261)) (node (lf 57727112224777) (lf 810733698323546128) (lf 57727112224777) (lf 57727112224777)) (node (lf 8389107765) (lf 117654187327564) (lf 8389107765) (lf 8389107765)) (node (lf 7047258149) (lf 9076861010750892507148) (lf 7047258149) (lf 7047258149))) (node (node (lf 95118293049477) (lf 3178857) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304812884133) (lf 963856087936237596) (lf 130304812884133) (lf 130304812884133)) (node (lf 1630279) (lf 738671711003901972) (lf 1630279) (lf 1630279)) (node (lf 1648386740300070958) (lf 9002758795676143108132) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 84023517546408279781031942) (lf 89620667432988) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7717953587) (lf 963862685005971496) (lf 7717953587) (lf 7717953587)) (node (lf 121510599237829) (lf 972885279906660420) (lf 121510599237829) (lf 121510599237829)) (node (lf 140204310192311) (lf 8781541999571487998020) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 319523) (lf 107214463926324) (lf 319523) (lf 319523)) (node (lf 135801968418967) (lf 1135002771931267118) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827037) (lf 8707610875103090622472) (lf 1827037) (lf 1827037)) (lf 3187075))) (node (node (node (lf 2617368583) (lf 3408193) (lf 2617368583) (lf 2617368583)) (node (lf 101716168335497) (lf 954862082686615568) (lf 101716168335497) (lf 101716168335497)) (node (lf 4362592311) (lf 1130484879457419272) (lf 4362592311) (lf 4362592311)) (node (lf 9003074085041038983332) (lf 9076590795872761413646) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10671480971) (lf 3424633) (lf 10671480971) (lf 10671480971)) (node (lf 91276186993368266130636814) (lf 774706003769131038) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57729259970569) (lf 1130511268676403222) (lf 57729259970569) (lf 57729259970569)) (node (lf 1958121) (lf 6789194543922755797030) (lf 1958121) (lf 1958121))) (node (node (lf 3825393673) (lf 86867861594142) (lf 3825393673) (lf 3825393673)) (node (lf 93091568025198314593337380) (lf 7895990184446622285868) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215151174) (lf 1130534362850115672) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986815033) (lf 9076897092324469669996) (lf 7986815033) (lf 7986815033))) (node (node (lf 125906229469349) (lf 105558217089088) (lf 125906229469349) (lf 125906229469349)) (node (lf 3825655849) (lf 9371909858729212428340) (lf 3825655849) (lf 3825655849)) (node (lf 8389402717) (lf 9076626821371245559816) (lf 8389402717) (lf 8389402717)) (lf 3244303))) (node (node (node (lf 1140924423) (lf 3539273) (lf 1140924423) (lf 1140924423)) (node (lf 8560118009301034123400) (lf 116554675683344) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 17114325175) (lf 1130534357481406472) (lf 17114325175) (lf 17114325175)) (node (lf 16040911015) (lf 6494001592850987663380) (lf 16040911015) (lf 16040911015))) (node (node (lf 1543675923) (lf 89620801110032) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715651726) (lf 86867861667870) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1958091) (lf 1130511269750145062) (lf 1958091) (lf 1958091)) (node (lf 2007157) (lf 7231952435987167510576) (lf 2007157) (lf 2007157))) (node (node (lf 1302683) (lf 92365419733032) (lf 1302683) (lf 1302683)) (node (lf 134702859460773) (lf 94564443062316) (lf 134702859460773) (lf 134702859460773)) (node (lf 1777753) (lf 6789032397843495747592) (lf 1777753) (lf 1777753)) (lf 2056435)) (node (node (lf 88859811084653856798556166) (lf 138551552344136) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 105565532897460) (lf 1135007169977778230) (lf 105565532897460) (lf 105565532897460)) (node (lf 8523604055) (lf 9076437672385918910476) (lf 8523604055) (lf 8523604055)) (lf 3440925))))) (node (node (node (node (node (lf 90119) (lf 3408159) (lf 90119) (lf 90119)) (node (lf 127005338443943) (lf 6443073571) (lf 127005338443943) (lf 127005338443943)) (node (lf 499763) (lf 954868679756578880) (lf 499763) (lf 499763)) (node (lf 14967038111) (lf 8559955859918876213260) (lf 14967038111) (lf 14967038111))) (node (node (lf 40134926016521) (lf 3490125) (lf 40134926016521) (lf 40134926016521)) (node (lf 11611234443) (lf 139646433230864) (lf 11611234443) (lf 11611234443)) (node (lf 4362543153) (lf 666609718919331852) (lf 4362543153) (lf 4362543153)) (node (lf 1908841) (lf 9002803822876323872788) (lf 1908841) (lf 1908841))) (node (node (lf 7748434236364146507923) (lf 98966985670672) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416622125) (lf 9371909846634584522782) (lf 35737416622125) (lf 35737416622125)) (node (lf 1826959) (lf 1130534359494672422) (lf 1826959) (lf 1826959)) (node (lf 68727329169461) (lf 8781478938181588418608) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10478020865789331144716) (lf 810742501865848876) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 9002839869819446395028) (lf 963864884700430380) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288983) (lf 7231763262812585050120) (lf 6510288983) (lf 6510288983)) (lf 139104664527037))) (node (node (node (lf 7158066364012550996100) (lf 3375401) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339370061863) (lf 1144031961552699459) (lf 31339370061863) (lf 31339370061863)) (node (lf 1400987) (lf 116554675683400) (lf 1400987) (lf 1400987)) (node (lf 1892515) (lf 8560081960708442816524) (lf 1892515) (lf 1892515))) (node (node (lf 13624500363) (lf 3539291) (lf 13624500363) (lf 13624500363)) (node (lf 90673421238059478307602444) (lf 7084369465202851627036) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1663171) (lf 1130484879860072462) (lf 1663171) (lf 1663171)) (node (lf 15906726061) (lf 7969786155846221561878) (lf 15906726061) (lf 15906726061))) (node (node (lf 954862087049461892) (lf 774708756574732316) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106114751783081) (lf 810740298346299432) (lf 106114751783081) (lf 106114751783081)) (node (lf 64327135043605) (lf 1130522266074546232) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523800631) (lf 9076861030542101807152) (lf 8523800631) (lf 8523800631))) (node (node (lf 14966579351) (lf 819750800632234030) (lf 14966579351) (lf 14966579351)) (node (lf 101717107957927) (lf 9371810776238875213870) (lf 101717107957927) (lf 101717107957927)) (node (lf 761939) (lf 6493992579054663139336) (lf 761939) (lf 761939)) (lf 8523849825))) (node (node (node (lf 11074117765) (lf 3522869) (lf 11074117765) (lf 11074117765)) (node (lf 89462576903014139050622984) (lf 86867861291024) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 12953559213) (lf 963886874932985940) (lf 12953559213) (lf 12953559213)) (node (lf 6778560549) (lf 8781325797102559870990) (lf 6778560549) (lf 6778560549))) (node (node (lf 774704907278172292) (lf 3178861) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8707709976289488486540) (lf 9371900838335818137628) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15503909063) (lf 1130511268542185492) (lf 15503909063) (lf 15503909063)) (node (lf 1958119) (lf 8560081973902582349860) (lf 1958119) (lf 1958119))) (node (node (lf 118208171532423) (lf 1144021518205829148) (lf 118208171532423) (lf 118208171532423)) (node (lf 16308953267) (lf 1134999473396219944) (lf 16308953267) (lf 16308953267)) (node (lf 134704738771093) (lf 1130537660042870852) (lf 134704738771093) (lf 134704738771093)) (node (lf 1112522164304265398) (lf 9002983993249698086980) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1351717) (lf 1144013269854871604) (lf 1351717) (lf 1351717)) (node (lf 9076653869361651925158) (lf 864790090944610356) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827027) (lf 7969786148149640167432) (lf 1827027) (lf 1827027)) (lf 3350935))) (node (node (node (lf 9597689991) (lf 3178821) (lf 9597689991) (lf 9597689991)) (node (lf 128104984289445) (lf 100062001020944) (lf 128104984289445) (lf 128104984289445)) (node (lf 4228309023) (lf 1130494775062216712) (lf 4228309023) (lf 4228309023)) (node (lf 7449927751) (lf 9002893891570336563214) (lf 7449927751) (lf 7449927751))) (node (node (lf 11745353871) (lf 3441021) (lf 11745353871) (lf 11745353871)) (node (lf 97318524510351) (lf 9371729702649489375262) (lf 97318524510351) (lf 97318524510351)) (node (lf 12101532535098123534344) (lf 1130534358420930582) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1908913) (lf 9002803832771928522790) (lf 1908913) (lf 1908913))) (node (node (lf 5973155849) (lf 1144021518340046878) (lf 5973155849) (lf 5973155849)) (node (lf 101716973740181) (lf 7084369473998944649260) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415303) (lf 1130537662458789992) (lf 135804250415303) (lf 135804250415303)) (lf 7852597337)) (node (node (lf 6641602578041397330052) (lf 107215269396544) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 3825639465) (lf 864791190456238134) (lf 3825639465) (lf 3825639465)) (node (lf 8389369933) (lf 8707836055084459556872) (lf 8389369933) (lf 8389369933)) (lf 3457297)))) (node (node (node (node (lf 1204357) (lf 3522847) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 138546787221571) (lf 127005875364007) (lf 127005875364007)) (node (lf 417835) (lf 1144019866924712000) (lf 417835) (lf 417835)) (node (lf 1585320401457348696) (lf 6493929530858903093260) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 9195012228) (lf 3424597) (lf 9195012228) (lf 9195012228)) (node (lf 8633859947400709554314) (lf 6641584557038233780252) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12953575601) (lf 792710503452598284) (lf 12953575601) (lf 12953575601)) (node (lf 128108541542568) (lf 9076770943156391444500) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 5704491029) (lf 13086818320) (lf 5704491029) (lf 5704491029)) (node (lf 35737416622097) (lf 774711499716657192) (lf 35737416622097) (lf 35737416622097)) (node (lf 16040648847) (lf 828759096714264624) (lf 16040648847) (lf 16040648847)) (node (lf 139104664461525) (lf 7969876242132420296752) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 85837127663780156267462668) (lf 878307491996762156) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 31339772796967) (lf 9372080991117006307372) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288981) (lf 8707502788712033533960) (lf 6510288981) (lf 6510288981)) (lf 1139548161054572732))) (node (node (node (lf 2483101701) (lf 3391789) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999399) (lf 138551552344160) (lf 57728185999399) (lf 57728185999399)) (node (lf 1548349) (lf 138546787385416) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 8560117989505461846028) (lf 1990851) (lf 1990851))) (node (node (lf 24740152582149) (lf 3440993) (lf 24740152582149) (lf 24740152582149)) (node (lf 95119232770189) (lf 864776896805077020) (lf 95119232770189) (lf 95119232770189)) (node (lf 97926681079912863791333380) (lf 828740405016592398) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 139104127590573) (lf 9076626829067826954262) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 2080563219) (lf 878300893853155356) (lf 2080563219) (lf 2080563219)) (node (lf 11879686313) (lf 819747497601056808) (lf 11879686313) (lf 11879686313)) (node (lf 102762974708232082422267924) (lf 1130537659237564472) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 69826975031351) (lf 7969885253729721565240) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12886196380) (lf 95668451147822) (lf 12886196380) (lf 12886196380)) (node (lf 105015777091735) (lf 1144009971320029230) (lf 105015777091735) (lf 105015777091735)) (node (lf 778323) (lf 9002749773083725561864) (lf 778323) (lf 778323)) (lf 8523620417))) (node (node (node (lf 13221798021) (lf 3506487) (lf 13221798021) (lf 13221798021)) (node (lf 97318121824421) (lf 1144006672784883728) (lf 97318121824421) (lf 97318121824421)) (node (lf 12685058205) (lf 9372081013107238862932) (lf 12685058205) (lf 12685058205)) (node (lf 15638241445) (lf 6494001589552452780046) (lf 15638241445) (lf 15638241445))) (node (node (lf 25839664226311) (lf 3162479) (lf 25839664226311) (lf 25839664226311)) (node (lf 26941189349415) (lf 1144000075715575836) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729259987013) (lf 1130533258775068692) (lf 57729259987013) (lf 57729259987013)) (node (lf 1958063) (lf 9076590807967389319204) (lf 1958063) (lf 1958063))) (node (node (lf 963857191810515078) (lf 810737553727979550) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 29140480991253) (lf 9371900844932887904296) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002018649834406084) (lf 1130531063107223622) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986913385) (lf 8707836089169320017990) (lf 7986913385) (lf 7986913385))) (node (node (lf 88255274378863047984037892) (lf 100066497658934) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35737953558581) (lf 1144013269854912564) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728715) (lf 9002803816279254106120) (lf 1728715) (lf 1728715)) (lf 3178761))) (node (node (node (lf 10134610055) (lf 3162439) (lf 10134610055) (lf 10134610055)) (node (lf 101716705222793) (lf 1144019866924613648) (lf 101716705222793) (lf 101716705222793)) (node (lf 8523341855) (lf 1130504670667014152) (lf 8523341855) (lf 8523341855)) (node (lf 6912794663) (lf 8560262105793049591822) (lf 6912794663) (lf 6912794663))) (node (node (lf 26939175854089) (lf 3359103) (lf 26939175854089) (lf 26939175854089)) (node (lf 131403384971431) (lf 9371765731446508404766) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928551661581) (lf 792723704772952100) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577896691) (lf 9002839861568947552294) (lf 16577896691) (lf 16577896691))) (node (node (lf 1261056277933637640) (lf 819747502097350696) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 134702322573461) (lf 9371765739143089799212) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116066455) (lf 1108015261108060268) (lf 135804116066455) (lf 135804116066455)) (lf 729145)) (node (node (lf 8412526040113556504708) (lf 1144019869408149568) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 532537) (lf 963870381587398710) (lf 532537) (lf 532537)) (node (lf 14832803997) (lf 8707908112678497615880) (lf 14832803997) (lf 14832803997)) (lf 3408153)))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 116559172075604) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1548459) (lf 9298122889031309770816) (lf 1548459) (lf 1548459)) (node (lf 1892581) (lf 6789140486433576091660) (lf 1892581) (lf 1892581))) (node (node (lf 11275411588) (lf 3359063) (lf 11275411588) (lf 11275411588)) (node (lf 59926672416805) (lf 9371702679952213475356) (lf 59926672416805) (lf 59926672416805)) (node (lf 869299194305118384) (lf 828739305504964620) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906726059) (lf 6789140491931134230550) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516339626131) (lf 13087014928) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737416572945) (lf 6715398561528040243240) (lf 35737416572945) (lf 35737416572945)) (node (lf 14430150867) (lf 1130522265537675312) (lf 14430150867) (lf 14430150867)) (node (lf 1135041812513980628) (lf 7969885249331675054128) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1302559) (lf 954870334929666092) (lf 1302559) (lf 1302559)) (node (lf 65424767508503) (lf 819750794525327406) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510288969) (lf 6493920521460625080328) (lf 6510288969) (lf 6510288969)) (lf 8523800687))) (node (node (node (lf 2483200005) (lf 3359023) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128485) (lf 1144052854756982908) (lf 57727649128485) (lf 57727649128485)) (node (lf 8389140541) (lf 116554675683404) (lf 8389140541) (lf 8389140541)) (node (lf 7315726437) (lf 8781623033578455236620) (lf 7315726437) (lf 7315726437))) (node (node (lf 42334217805837) (lf 3195235) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 1134992876326420508) (lf 97318390243469) (lf 97318390243469)) (node (lf 125357547602052) (lf 1130534357884059662) (lf 125357547602052) (lf 125357547602052)) (node (lf 13503584176538450182190) (lf 6789149506826970382372) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 3691175943) (lf 107212853313564) (lf 3691175943) (lf 3691175943)) (node (lf 1466419) (lf 9298023796645367906344) (lf 1466419) (lf 1466419)) (node (lf 119311307530389) (lf 1130512371275055172) (lf 119311307530389) (lf 119311307530389)) (node (lf 135805995245751) (lf 7969885260326791331908) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1573022) (lf 819754099167117364) (lf 1573022) (lf 1573022)) (node (lf 135802102669463) (lf 9371900848231422787630) (lf 135802102669463) (lf 135802102669463)) (node (lf 680011) (lf 7305658325498614562824) (lf 680011) (lf 680011)) (lf 794689))) (node (node (node (lf 2617319431) (lf 3506491) (lf 2617319431) (lf 2617319431)) (node (lf 101716705222823) (lf 963865983540641808) (lf 101716705222823) (lf 101716705222823)) (node (lf 16980091037) (lf 1144052852273938528) (lf 16980091037) (lf 16980091037)) (node (lf 16443547845) (lf 6789194530728616263694) (lf 16443547845) (lf 16443547845))) (node (node (lf 9961448981879765196810) (lf 3482023) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 61026184060943) (lf 9371702681051725103134) (lf 61026184060943) (lf 61026184060943)) (node (lf 57729259986953) (lf 1130494776001740822) (lf 57729259986953) (lf 57729259986953)) (node (lf 17114718383) (lf 7969876235535350530084) (lf 17114718383) (lf 17114718383))) (node (node (lf 1543675913) (lf 107212987498526) (lf 1543675913) (lf 1543675913)) (node (lf 64325255864341) (lf 1144006672785342504) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 1130538759688732742) (lf 1761367) (lf 1761367)) (node (lf 974937) (lf 9076861052532334362712) (lf 974937) (lf 974937))) (node (node (lf 95119098552453) (lf 1144021519950659638) (lf 95119098552453) (lf 95119098552453)) (node (lf 35737953558569) (lf 954862083492184116) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810525) (lf 7969822176946659196936) (lf 1810525) (lf 1810525)) (lf 3391755))) (node (node (node (lf 13356032135) (lf 3342663) (lf 13356032135) (lf 13356032135)) (node (lf 8560118009301034123428) (lf 6443073552) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 17114341567) (lf 1130522262853320712) (lf 17114341567) (lf 17114341567)) (node (lf 15638257831) (lf 6125057704176870785044) (lf 15638257831) (lf 15638257831))) (node (node (lf 1225005488064806924) (lf 3178881) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 7010555477762724118670) (lf 9371810767442782191646) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12249124504285601153036) (lf 1130500274633703462) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577880243) (lf 7969885243834116915238) (lf 16577880243) (lf 16577880243))) (node (node (lf 221203) (lf 92369916100648) (lf 221203) (lf 221203)) (node (lf 134702591025317) (lf 9371810775139363586092) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076770979996205891734) (lf 1130538762775740532) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1040507)) (node (node (lf 56628003282983) (lf 117660831105096) (lf 56628003282983) (lf 56628003282983)) (node (lf 106115288719529) (lf 9371900852629469298742) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510338135) (lf 6124958620587021942796) (lf 6510338135) (lf 6510338135)) (lf 3522841)))) (node (node (node (node (lf 1335435) (lf 3227943) (lf 1335435) (lf 1335435)) (node (lf 26940786663461) (lf 1144030864524427348) (lf 26940786663461) (lf 26940786663461)) (node (lf 1564827) (lf 9372081002112122585152) (lf 1564827) (lf 1564827)) (node (lf 1876131) (lf 7231871351402665394188) (lf 1876131) (lf 1876131))) (node (node (lf 9597722763) (lf 3359067) (lf 9597722763) (lf 9597722763)) (node (lf 90673421238059478307651620) (lf 9371729701549977747484) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 614467) (lf 1130522263121756172) (lf 614467) (lf 614467)) (node (lf 68726792233005) (lf 6789149499130388987926) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117110136348821) (lf 139651063988240) (lf 117110136348821) (lf 117110136348821)) (node (lf 11215908654132547092496) (lf 9371729708147047514152) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 8929188018558074372242) (lf 1130537658700693552) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298262528114529304756) (lf 9076770958549554233392) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10551960982613777399822) (lf 1135001675037114412) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 93696104730989123407855654) (lf 864786791067549742) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564376788) (lf 6789077433839769534472) (lf 14564376788) (lf 14564376788)) (lf 1148555360443547838))) (node (node (node (lf 10000343173) (lf 3391797) (lf 10000343173) (lf 10000343173)) (node (lf 31339370061833) (lf 954848888546885648) (lf 31339370061833) (lf 31339370061833)) (node (lf 4094009373) (lf 1144031961552699468) (lf 4094009373) (lf 4094009373)) (node (lf 7315693637) (lf 6789068429939049660430) (lf 7315693637) (lf 7315693637))) (node (node (lf 774704907278172292) (lf 3211625) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130303739076749) (lf 85768350040092) (lf 130303739076749) (lf 130303739076749)) (node (lf 12027664485213765386246) (lf 1130494775867523092) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 17114718443) (lf 6789194542823244169252) (lf 17114718443) (lf 17114718443))) (node (node (lf 100615985488019) (lf 85768349966364) (lf 100615985488019) (lf 100615985488019)) (node (lf 12282405043) (lf 92365419773992) (lf 12282405043) (lf 12282405043)) (node (lf 134705007239381) (lf 1130522266879852612) (lf 134705007239381) (lf 134705007239381)) (node (lf 135805189939383) (lf 9002902928456405270596) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1351843) (lf 98966986031156) (lf 1351843) (lf 1351843)) (node (lf 105015642742935) (lf 1144009971320225838) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810643) (lf 9002758780282980319240) (lf 1810643) (lf 1810643)) (lf 3195139))) (node (node (node (lf 4764852231) (lf 3440961) (lf 4764852231) (lf 4764852231)) (node (lf 128105521160359) (lf 98962489376784) (lf 128105521160359) (lf 128105521160359)) (node (lf 4362592303) (lf 1130485978969063432) (lf 4362592303) (lf 4362592303)) (node (lf 1892455) (lf 7969822180245194080270) (lf 1892455) (lf 1892455))) (node (node (lf 11745222795) (lf 3449251) (lf 11745222795) (lf 11745222795)) (node (lf 91277957943850287122169894) (lf 9371720695450234617886) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 57730333745161) (lf 1130512368188047382) (lf 57730333745161) (lf 57730333745161)) (node (lf 1958065) (lf 7231916401692590342182) (lf 1958065) (lf 1958065))) (node (node (lf 5972877321) (lf 107212987695134) (lf 5972877321) (lf 5972877321)) (node (lf 93091568025198314593337364) (lf 783720899605282860) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103366625961301253300994070) (lf 1130537661385048152) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 7986683961)) (node (node (lf 125905424130181) (lf 954868679756505152) (lf 125905424130181) (lf 125905424130181)) (node (lf 3825655849) (lf 1135006070466150452) (lf 3825655849) (lf 3825655849)) (node (lf 6510321693) (lf 7969876220142187741192) (lf 6510321693) (lf 6510321693)) (lf 3326223))) (node (node (node (lf 2751537159) (lf 3375437) (lf 2751537159) (lf 2751537159)) (node (lf 8560118009301034107016) (lf 1144030862041055248) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12819226783) (lf 1130537656016338952) (lf 12819226783) (lf 12819226783)) (node (lf 16577781959) (lf 7969741118750436147220) (lf 16577781959) (lf 16577781959))) (node (node (lf 10134659219) (lf 92369915805712) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715618958) (lf 1144001175227039774) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1663119) (lf 1130512369261789222) (lf 1663119) (lf 1663119)) (node (lf 7852679253) (lf 7305739412282139934768) (lf 7852679253) (lf 7852679253))) (node (node (lf 1269907) (lf 107213658783784) (lf 1269907) (lf 1269907)) (node (lf 134702322458773) (lf 1144008871808434220) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106603593) (lf 7969624018563054534664) (lf 48934106603593) (lf 48934106603593)) (lf 2056427)) (node (node (lf 88859811120682653817520134) (lf 139646433034307) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 101717040857256) (lf 1144014369366736950) (lf 101717040857256) (lf 101717040857256)) (node (lf 6376054815) (lf 6051198665889813790732) (lf 6376054815) (lf 6376054815)) (lf 3473693))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440927) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100616656707719) (lf 10939531340) (lf 100616656707719) (lf 100616656707719)) (node (lf 499755) (lf 963875879145537600) (lf 499755) (lf 499755)) (node (lf 2089183) (lf 8707529812508821061644) (lf 2089183) (lf 2089183))) (node (node (lf 4899282953) (lf 3539277) (lf 4899282953) (lf 4899282953)) (node (lf 15772000427) (lf 1144052852273938448) (lf 15772000427) (lf 15772000427)) (node (lf 11806208975238779568176) (lf 1130484879725854732) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047028777) (lf 9002839851673342902292) (lf 7047028777) (lf 7047028777))) (node (node (lf 1220629) (lf 100066497314832) (lf 1220629) (lf 1220629)) (node (lf 26941189365777) (lf 1134993975838244894) (lf 26941189365777) (lf 26941189365777)) (node (lf 1958031) (lf 1130537658029604902) (lf 1958031) (lf 1958031)) (node (lf 139104664576213) (lf 9002839867066505691184) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10478164980977407000588) (lf 878300894926897196) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9002857884217955877012) (lf 9371909854331165917228) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973401673) (lf 7305550239107557474312) (lf 5973401673) (lf 5973401673)) (lf 139104127525053))) (node (node (node (lf 1089541) (lf 3457321) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 1144031966183538774) (lf 26940786663433) (lf 26940786663433)) (node (lf 2056363) (lf 1135023662652096584) (lf 2056363) (lf 2056363)) (node (lf 1990891) (lf 9002803818478277361676) (lf 1990891) (lf 1990891))) (node (node (lf 7453250302387237781643) (lf 3318163) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390292645) (lf 819740900531290140) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728707) (lf 1130485979371716622) (lf 1728707) (lf 1728707)) (node (lf 16980484325) (lf 9076590800270807924758) (lf 16980484325) (lf 16980484325))) (node (node (lf 7822230220957683957892) (lf 878296495806578716) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702697) (lf 9371756729744811786280) (lf 11879702697) (lf 11879702697)) (node (lf 102762974726248130400632900) (lf 1130531062167699512) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986667575) (lf 7305793459875714990136) (lf 7986667575) (lf 7986667575))) (node (node (lf 12819095695) (lf 864786796906020910) (lf 12819095695) (lf 12819095695)) (node (lf 101717107957911) (lf 954858784151896110) (lf 101717107957911) (lf 101717107957911)) (node (lf 761931) (lf 6789140484234552836104) (lf 761931) (lf 761931)) (lf 8523849793))) (node (node (node (lf 13221601413) (lf 3359031) (lf 13221601413) (lf 13221601413)) (node (lf 89464347826477860678582308) (lf 1144001175226662928) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 12953559197) (lf 9371909876321398472788) (lf 12953559197) (lf 12953559197)) (node (lf 15906709733) (lf 9076473702282449567758) (lf 15906709733) (lf 15906709733))) (node (node (lf 94568470126724) (lf 3195245) (lf 94568470126724) (lf 94568470126724)) (node (lf 8707709974640019669132) (lf 963856088607408156) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430036103) (lf 1130512368053829652) (lf 14430036103) (lf 14430036103)) (node (lf 16040911023) (lf 8707655926492527198244) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782210711) (lf 756694358199435294) (lf 118209782210711) (lf 118209782210711)) (node (lf 16308920467) (lf 1144006672785178664) (lf 16308920467) (lf 16308920467)) (node (lf 134705007206597) (lf 1130538759554515012) (lf 134705007206597) (lf 134705007206597)) (node (lf 1144050110474928310) (lf 9076770969544670511172) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 29140078370853) (lf 864791194952532022) (lf 29140078370853) (lf 29140078370853)) (node (lf 9076653869361651925142) (lf 954862082686779444) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827019) (lf 8560081958509419560968) (lf 1827019) (lf 1827019)) (lf 3449251))) (node (node (node (lf 10134560903) (lf 3195205) (lf 10134560903) (lf 10134560903)) (node (lf 101716168319113) (lf 1144014369366392848) (lf 101716168319113) (lf 101716168319113)) (node (lf 8523341879) (lf 792718755695558664) (lf 8523341879) (lf 8523341879)) (node (lf 7449927719) (lf 9076680867865308987406) (lf 7449927719) (lf 7449927719))) (node (node (lf 783713206178758790) (lf 3473789) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 105015240155303) (lf 810734800788160542) (lf 105015240155303) (lf 105015240155303)) (node (lf 1663051) (lf 1130537656955863062) (lf 1663051) (lf 1663051)) (node (lf 130857723297968) (lf 9076590809066900946982) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 1261038683465875464) (lf 774711505823563816) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 134702591025331) (lf 819749695282135084) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311441649815) (lf 1130538761970434152) (lf 119311441649815) (lf 119311441649815)) (lf 7852597305)) (node (node (lf 8412526040113757855906) (lf 1135012670153392192) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 3825639465) (lf 9298023804341949300790) (lf 3825639465) (lf 3825639465)) (node (lf 6241755165) (lf 8781623031379431981064) (lf 6241755165) (lf 6241755165)) (lf 3490065)))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 1335429) (lf 1335429)) (node (lf 127005338427527) (lf 138551552344140) (lf 127005338427527) (lf 127005338427527)) (node (lf 94905178124558540946620442) (lf 954868680561950784) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 876645) (lf 6789077436038792790028) (lf 876645) (lf 876645))) (node (node (lf 92368171745412) (lf 3473749) (lf 92368171745412) (lf 92368171745412)) (node (lf 1417261) (lf 756690504137375772) (lf 1417261) (lf 1417261)) (node (lf 12953559225) (lf 792710508485935116) (lf 12953559225) (lf 12953559225)) (node (lf 7449976939) (lf 9076861015148939018260) (lf 7449976939) (lf 7449976939))) (node (node (lf 5704687637) (lf 10939367440) (lf 5704687637) (lf 5704687637)) (node (lf 35737416605737) (lf 7895981175048344272936) (lf 35737416605737) (lf 35737416605737)) (node (lf 1071978770662473870) (lf 1130504673351368752) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 139104664461493) (lf 8560172052492199690288) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10537312397) (lf 107213927022636) (lf 10537312397) (lf 10537312397)) (node (lf 31339772796951) (lf 810743596881182766) (lf 31339772796951) (lf 31339772796951)) (node (lf 5973385289) (lf 9002650693891923230728) (lf 5973385289) (lf 5973385289)) (lf 1139548160517701820))) (node (node (node (lf 4630585349) (lf 3440941) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241161) (lf 139648916504672) (lf 57727112241161) (lf 57727112241161)) (node (lf 4362575925) (lf 139646433230920) (lf 4362575925) (lf 4362575925)) (node (lf 1990819) (lf 8707691942095406694412) (lf 1990819) (lf 1990819))) (node (node (lf 24740957921293) (lf 3473761) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739125925) (lf 9371810766343270563868) (lf 130303739125925) (lf 130303739125925)) (node (lf 97926681115941660810297348) (lf 1130504671069667342) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1135037413930598572) (lf 9076770944255903072278) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 2080563207) (lf 864780749122306076) (lf 2080563207) (lf 2080563207)) (node (lf 12953460909) (lf 9371765736944066543656) (lf 12953460909) (lf 12953460909)) (node (lf 102762974726248130400518164) (lf 1107986671322202139) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 113039213249465437307715638) (lf 8560181064089500958776) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 1294492) (lf 95663954616366) (lf 1294492) (lf 1294492)) (node (lf 135802505339063) (lf 95663954690094) (lf 135802505339063) (lf 135802505339063)) (node (lf 778315) (lf 6494001586253917896712) (lf 778315) (lf 778315)) (lf 1024097))) (node (node (node (lf 1105927) (lf 3359035) (lf 1105927) (lf 1105927)) (node (lf 101716168335525) (lf 963864884028997648) (lf 101716168335525) (lf 101716168335525)) (node (lf 16980091061) (lf 1135024762163822678) (lf 16980091061) (lf 16980091061)) (node (lf 16443613413) (lf 6789149494732342476814) (lf 16443613413) (lf 16443613413))) (node (node (lf 25840603766799) (lf 3211631) (lf 25840603766799) (lf 25840603766799)) (node (lf 26941189349391) (lf 9372080982320913285148) (lf 26941189349391) (lf 26941189349391)) (node (lf 40136939708425) (lf 1130537656821645332) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114718443) (lf 8560118002699601379364) (lf 17114718443) (lf 17114718443))) (node (node (lf 963870386419851410) (lf 819744752982736926) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 64324987412517) (lf 963862685677174824) (lf 64324987412517) (lf 64324987412517)) (node (lf 8117540287063797563540) (lf 1130533262130511942) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986913369) (lf 8781623065464292442182) (lf 7986913369) (lf 7986913369))) (node (node (lf 88255274414891845003001860) (lf 100062001127478) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 31339772813353) (lf 954862082686812212) (lf 31339772813353) (lf 31339772813353)) (node (lf 2056403) (lf 9076590792574226530312) (lf 2056403) (lf 2056403)) (lf 3227913))) (node (node (node (lf 11208351879) (lf 3211591) (lf 11208351879) (lf 11208351879)) (node (lf 128104984289417) (lf 117653516124176) (lf 128104984289417) (lf 128104984289417)) (node (lf 12953575607) (lf 1130511267736879112) (lf 12953575607) (lf 12953575607)) (node (lf 16040927463) (lf 8707908115977032499214) (lf 16040927463) (lf 16040927463))) (node (node (lf 26939175837705) (lf 3383707) (lf 26939175837705) (lf 26939175837705)) (node (lf 131403384971407) (lf 7896071241543333707806) (lf 131403384971407) (lf 131403384971407)) (node (lf 12249124504285601153092) (lf 1130500274499485732) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16443662547) (lf 9076626837863919976486) (lf 16443662547) (lf 16443662547))) (node (node (lf 1261056277933621256) (lf 864783498371137576) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 103916265447589) (lf 864785691555921964) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061571270) (lf 1130538762238869612) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 7047159865)) (node (node (lf 1368103) (lf 1144019866924638272) (lf 1368103) (lf 1368103)) (node (lf 466985) (lf 100062001201206) (lf 466985) (lf 466985)) (node (lf 16980353181) (lf 9076861008551869251592) (lf 16980353181) (lf 16980353181)) (lf 3424537)))) (node (node (node (node (lf 1335431) (lf 3326245) (lf 1335431) (lf 1335431)) (node (lf 8486322021408760414342) (lf 116554675683395) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 2056381) (lf 9371909865326282195008) (lf 2056381) (lf 2056381)) (node (lf 1925349) (lf 9002749775282748817420) (lf 1925349) (lf 1925349))) (node (node (lf 1138699) (lf 3408215) (lf 1138699) (lf 1138699)) (node (lf 59926672416781) (lf 774704904257503260) (lf 59926672416781) (lf 59926672416781)) (node (lf 1597507) (lf 1130504670935449612) (lf 1597507) (lf 1597507)) (node (lf 16040943787) (lf 8560027923010472411158) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108525670547) (lf 138549404860432) (lf 117108525670547) (lf 117108525670547)) (node (lf 11215908654132681343016) (lf 7895990182247599030312) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14295916691) (lf 1130531061630828592) (lf 14295916691) (lf 14295916691)) (node (lf 1135041812513980596) (lf 8560181059691454447664) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10551816850382935736334) (lf 94568939520044) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 30239992635415) (lf 7896026214343152943150) (lf 30239992635415) (lf 30239992635415)) (node (lf 794713) (lf 7969660047360073564168) (lf 794713) (lf 794713)) (lf 115457101795695841518534718))) (node (node (node (lf 4630683653) (lf 3457327) (lf 4630683653) (lf 4630683653)) (node (lf 31338833158153) (lf 1144052852273938499) (lf 31338833158153) (lf 31338833158153)) (node (lf 4094074925) (lf 1135023662652096588) (lf 4094074925) (lf 4094074925)) (node (lf 7852597349) (lf 8707908114877520871436) (lf 7852597349) (lf 7852597349))) (node (node (lf 80999653353768227677749252) (lf 3309923) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577765) (lf 1144000075715379228) (lf 130304007577765) (lf 130304007577765)) (node (lf 1026937276495052932) (lf 1130537656418992142) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1648378493627318318) (lf 7969741127546529169444) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 5838921751) (lf 954848888547205148) (lf 5838921751) (lf 5838921751)) (node (lf 3691421747) (lf 9371810772940340330536) (lf 3691421747) (lf 3691421747)) (node (lf 134704470319301) (lf 972885277557686299) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204310323415) (lf 8560181070686570725444) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1573020) (lf 864790095440904244) (lf 1573020) (lf 1573020)) (node (lf 100617327796375) (lf 963865984212058158) (lf 100617327796375) (lf 100617327796375)) (node (lf 614427) (lf 7969741112153366380552) (lf 614427) (lf 614427)) (lf 1729451534465105984))) (node (node (node (lf 4764803079) (lf 3350935) (lf 4764803079) (lf 4764803079)) (node (lf 97318121824393) (lf 95663954444304) (lf 97318121824393) (lf 97318121824393)) (node (lf 9298023808193998979228) (lf 1130480481410842632) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16443547813) (lf 7969786151448175050766) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961448981879765196806) (lf 3252619) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 25841409253391) (lf 7084324430306089467934) (lf 25841409253391) (lf 25841409253391)) (node (lf 57730333745221) (lf 1130500273559961622) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040960233) (lf 7969885242734605287460) (lf 16040960233) (lf 16040960233))) (node (node (lf 3825393685) (lf 86867861331998) (lf 3825393685) (lf 3825393685)) (node (lf 64324987297813) (lf 9372080988917983051816) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254343) (lf 1130531064315183192) (lf 65426915254343) (lf 65426915254343)) (node (lf 974905) (lf 9076861061328427384936) (lf 974905) (lf 974905))) (node (node (lf 125905692598437) (lf 107215269199936) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362543159) (lf 9371900851529957670964) (lf 4362543159) (lf 4362543159)) (node (lf 6510321749) (lf 8560117987306438590472) (lf 6510321749) (lf 6510321749)) (lf 3195149))) (node (node (node (lf 7305658333200028598407) (lf 3375433) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8560081976655523119240) (lf 138546787221520) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12819292335) (lf 1130531058946473992) (lf 12819292335) (lf 12819292335)) (node (lf 16577847527) (lf 6493992585651732906004) (lf 16577847527) (lf 16577847527))) (node (node (lf 1225005488064806920) (lf 3211649) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 8781505959783715651750) (lf 86867861635102) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12249124504285601103884) (lf 828753601303609382) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16309182643) (lf 8707908129171172032550) (lf 16309182643) (lf 16309182643))) (node (node (lf 221195) (lf 954855490918711336) (lf 221195) (lf 221195)) (node (lf 134702591025301) (lf 94564443029548) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061472918) (lf 5239505895649074839560) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2072827)) (node (node (lf 88858040197222780681601030) (lf 6443040835) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115288703145) (lf 963870382258569270) (lf 106115288703145) (lf 106115288703145)) (node (lf 8523620447) (lf 6789041407241773760524) (lf 8523620447) (lf 8523620447)) (lf 3375389)))) (node (node (node (node (lf 1597579) (lf 3260711) (lf 1597579) (lf 1597579)) (node (lf 31338833174565) (lf 1144030862041055299) (lf 31338833174565) (lf 31338833174565)) (node (lf 2056383) (lf 6443073608) (lf 2056383) (lf 2056383)) (node (lf 1925351) (lf 8707610877302113878028) (lf 1925351) (lf 1925351))) (node (node (lf 11476770955) (lf 3391835) (lf 11476770955) (lf 11476770955)) (node (lf 90673421184014633310388236) (lf 810733699665920028) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 680003) (lf 1130531059214909452) (lf 680003) (lf 680003)) (node (lf 13429788191944845590572) (lf 7305658333195195957270) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 810733704834072708) (lf 734173611149213724) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 97318524526761) (lf 810740296735686696) (lf 97318524526761) (lf 97318524526761)) (node (lf 1744981) (lf 1130538758212337712) (lf 1744981) (lf 1744981)) (node (lf 1135041811574325428) (lf 8707908134668730171440) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 86441664369572064459407374) (lf 1144008874291871788) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 93696104730989123407855638) (lf 7896071250339426730030) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777878) (lf 7305586267904576503816) (lf 1777878) (lf 1777878)) (lf 1148555359906676926))) (node (node (node (lf 11074084997) (lf 3424565) (lf 11074084997) (lf 11074084997)) (node (lf 57728186064937) (lf 85768349646864) (lf 57728186064937) (lf 57728186064937)) (node (lf 8389107757) (lf 138546787385420) (lf 8389107757) (lf 8389107757)) (node (lf 7315693605) (lf 7969660050658608447502) (lf 7315693605) (lf 7315693605))) (node (node (lf 85771370446980) (lf 3228009) (lf 85771370446980) (lf 85771370446980)) (node (lf 6936768500368374268044) (lf 1134992876326453276) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12027736542807803314182) (lf 792714906532446228) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1958123) (lf 7231916400593078714404) (lf 1958123) (lf 1958123))) (node (node (lf 118208171532435) (lf 107212853477404) (lf 118208171532435) (lf 118208171532435)) (node (lf 12148170899) (lf 1134999473396187176) (lf 12148170899) (lf 12148170899)) (node (lf 121510599237781) (lf 1130531062973005892) (lf 121510599237781) (lf 121510599237781)) (node (lf 1144050111280365782) (lf 8560262135479863541828) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1368227) (lf 98962489499700) (lf 1368227) (lf 1368227)) (node (lf 135802505322663) (lf 9372080992216517935150) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810635) (lf 6789194527430081380360) (lf 1810635) (lf 1810635)) (lf 3219847))) (node (node (node (lf 2617434119) (lf 3473729) (lf 2617434119) (lf 2617434119)) (node (lf 128104447402121) (lf 1144013269854748688) (lf 128104447402121) (lf 128104447402121)) (node (lf 4362592287) (lf 738675560167014408) (lf 4362592287) (lf 4362592287)) (node (lf 7449944167) (lf 8560117990604973473806) (lf 7449944167) (lf 7449944167))) (node (node (lf 96217938911367) (lf 3187075) (lf 96217938911367) (lf 96217938911367)) (node (lf 91277957943850287122169870) (lf 7084333437505344225310) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12101532535098123534404) (lf 1130522263792844822) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1941737) (lf 7305703377987562766374) (lf 1941737) (lf 1941737))) (node (node (lf 5973155863) (lf 1134993975838007326) (lf 5973155863) (lf 5973155863)) (node (lf 93091568025196665124454420) (lf 9371729710346070769708) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038939215151126) (lf 1130538760896692312) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 958569)) (node (node (lf 99517413499013) (lf 963875879145463872) (lf 99517413499013) (lf 99517413499013)) (node (lf 466999) (lf 1144013269855109172) (lf 466999) (lf 466999)) (node (lf 6241820749) (lf 9002893888271801679880) (lf 6241820749) (lf 6241820749)) (lf 3375377))) (node (node (node (lf 1140924421) (lf 3391821) (lf 1140924421) (lf 1140924421)) (node (lf 1400875) (lf 117654187327504) (lf 1400875) (lf 1400875)) (node (lf 17114325167) (lf 1130538755527983112) (lf 17114325167) (lf 17114325167)) (node (lf 16577781927) (lf 9002758786880050085908) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013707411) (lf 94568939094032) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959233624260750) (lf 954849988864278558) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1827015) (lf 1130522264866586662) (lf 1827015) (lf 1827015)) (node (lf 8389566549) (lf 7969822198936891752496) (lf 8389566549) (lf 8389566549))) (node (node (lf 1269899) (lf 1134999476013858856) (lf 1269899) (lf 1269899)) (node (lf 6936804533563976614036) (lf 7896161321232462676012) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973401685) (lf 8707493781512778776584) (lf 5973401685) (lf 5973401685)) (lf 2072701)) (node (node (lf 88859811120685952352403462) (lf 139651063988296) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 105565532897448) (lf 9372080996614564446262) (lf 105565532897448) (lf 105565532897448)) (node (lf 8523603999) (lf 6493920523659648335884) (lf 8523603999) (lf 8523603999)) (lf 3490077))))))
set_option maxRecDepth 524288 in
private def p28301 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x411e33f90469f8f0ac421548c38fa6230c34446d58daa3f1a82bc07320ad14d629a85d28a17142c2e948df894601cc2b684c8918f238446347d991be1f62350c2970c7a13b435050858d6e208c42b88d2896f192c25b508383420532840c6071eed12de2a184b6909f23bc427840ea07f06ec113903ea0ff1bb439f506fa0de414283ec44f06fd41ee1c88fc4a0f300f40465077837e3e5283ac8d701a541ce2a285a0a0e300f4045455780c6155a81dc06320763fc2837c0d30fb621c2836c5cd0b8e15ba835c03b011541a601d808ca0cf0e440fe50658b9a15ba82ac4a120a9418e1bb85450e3541861da83fea0bf0b2c35b436589260aa40c781ad08020ffc23c837106ca10aa2abc55720663fc60dd8ff0a0bb1e5482dc2d316391a8634786a0a0b3063c05f50578ce63efa12cc2e904b140ce8198872a0ab011c25a50538c02174a81dd03b1045151e25186710a8d414633284be8aef063c02180be85cb15dc41142ab85ca0aac051828ca09f015c25f504d80ae155a1dfc6f108550ee61dc83bf085522d647088b50c25412e0df82168553010c0c7809f055202f2824c1bb00aa3fc63358ff0a08f0ecc10b5045893200bc25744b7894212da821c02f205512de02584b69f8b06ec33681fc8fab19d47e2409b8faa026a820c8e31156183218dc485063540fe16881faa07b21cc81981faa077215c43a8feca073063c021879e8aaf126c3348557098140de1368092a06b219c4375033914e2082818c4bf205f3f7c45d502d85a607ea815c4990c821484257457790ae21d425f44bd893612f22bac5750b8a15da814c523095d3f8632a85411fc13da62508f68a0330e6480c4f1d8086006c04f8f1d08551f4645387d0a04f019c04850258cfa01ac264502380761d1a810c6490d1940660dd9018a03f00fc0358090a03b0544006808c91af20743edc8d70fb5205e3168621102d406e006800902954066331805f03f90e261388092870b0e2420983849f2b01d47ca50178c0e1b243cc4f9b88fe3e6a80ac5c10b7611ec3ce41538076022c00980c0829f054c00a814ea02706f402281e48e3f03f408f47198e3e186438c48e791ce20c646a8830a0230a0416f500f8cb207b2806c09d0179402e3768716a0130ebc1d4842aa00f11dc1e1500581fa0532736c76b1cd9400e0598abc9187215c461500186da047a436c8df10da12fa7ffc0fd02493ff608e83829ff702740734747813a03023a1c7430c421d1a7fcc1bf043319fc10c44f788e213da478c39f11e2212e46e884a850b0b041648285017d3fde3a0873f078215c27fac09d017d3c761b2811e8ebb3c743ae4ff383820a140124fe380ae3f8a7f8c39303f93fbe00b86309fdb19b425fc49b097d3fae24d806309813fa619e842a9fcf06fc33d86308ac320643e6451d8206158428e483991ae20e27f2c68903f6206445d4fe3893612fc044886d11be1f32446c8dd11193f862508041096d1bce318877b0de6174a46dc1b9006218ec0e847b9800e203c46f87b88f8f1f1c46d44ad893212b27efc8df10d93f761c98b28839b06e40e64fdb80ce02327ecc77b0dde174a7ebc2830146039a7eac7110f191e7e07e8120818f182c240879e8187030c00580c69fa71de4301873b0f393f460b984650262066a2d3c70d0e0e18c227bc28306420bea279c4f30b4e13da7e7c77908ea1e7a7e6c55f1f972264403478f8eee1e343c786ed0c9e18c2094c3290dcd048e091800d025102560de803f0cae0dd413381ea8127025400480928f7f012c25947bd800e1efc3de40a1814203027e4c8ad0fdf23743f74f1b8ace167a3aecf1b1e021d747904f1d9f923bfc3ad8f1c9f931dbc3ac8f089f8f11fc3d04fc5837e0ec412e82169f871e545a04fc18c7607327dfc4a3102d3ef623d879a9f7715142ce45478aca132229bc5370a8e174a12cc1bf0cea096410a4fab87823eaa7dcc0a305d6039a7dbc53b0ba53ed61a2842a9f6703f40a847a18ef21e8225cc4a109710dee1b5837b0855233646f88cc8ad713e427f856b0ba53ec632c804d096921a645388689f5f06840a5801b01cd204647088109f571bb43a248178ace13223e2c0fd00920df409242e78f8a205a053c17f014d0b8e17382e308553e7e2818faa90073e7c4014fad8ef21e7a7d5c50105f53ea63bc82190cf619fc3d04fa78cfe085a7d2c1bf04313e8e22184949f43039417d4f9f91de22a27cec11b022e00927cdc7790c0e1b543cf4f99837e1a0410c48c991ae2322422c6ed0e291f2e3e588449f2f1ddc3c7486791c2219a7cac681042d3e4e454889591de22527c8c7e7115520b6471882c91331f1c44c4f8f864a125240ac869114e20527c6c4451ef93e2e41f88dd0ff51e6e3bc879a9f1302046d24f878f8e212c1cf4f8585060bda7c1cf6311d13e0633b87409eff07040e1842a9efb0a0c1624f6b88b63daa3fcc85b0fcf238c3fc47c98f921f9a7bdc1d308960afa7bcc35d10b620f6471883c9eef129425385d29eeb15fc288852a9ee70d8c7b74f71867a3dbe141844b08553db60b885e903113dae19b839e9ed3195425b48b3901e206646f881890c31f2c43047bb8f7622cc309483791aa20da41ac8ef10693d9e47788029ecb23cc405c8b1101523b647788ec9ec71f243ff4f6182e202bc0c58f5f81ea3d763fc88e30fc1) (ReplayFast.packedGroup 6 0x43d62aa84c2a1e7017c1c881fca1e3134431c86371e923f847ad50ef911a227a876c65703d5433e30a81e8a14b19bc34650538c9a07a2537c51520a5290e43582e7039d13467aa826f1e4a13445378f53214a433c76c8a43004e010401e803b1e923a3c71d84cb0a460a4c40a50eb8a4612ba867c4d11eaa00fc8678f570ede3ccc1339026a19f00fc268826b204d42961378f250436429476c90ab807e409a852c235043a08c47ab8ef91ee31f547994a6f9eaa09bc7928a43004e010401f803d00763d2476c8e8f1c76148c87482930c8a20540e68a6f102639cc41c850101d63d6416a831894873f6c26842b9857207922acc18f035d13462688f5300d6290c8348e3a89a33ac47b88e73148638ec01d8f5509a23be403490a5011e433c7ab44d18ab2016401d826f1e4a0b4433684d11eae42ac43a8823215a43a610d8092a157156426084cb1f8342ac7a444d18cda13441148fc10981433e12d90cea1cf141c7ac4f71948638ec032906894873ac47aa8a431ce6019487348158c8a073440a84ae94df132c8684a558cea1934527d04b042a07ac7b881e8948709bc79280eb019202a47588f55149e43a4758859914de04cc5214a4f9eaa43ac527858914dd293e1378f252186104420d847d08e60b142c38a4f14d20c1452a50eb9d623d54874c57500d6439e046803d02b23a3a872c2b503d1438e01f81e4a1c314047ac426f812640dc1378f3321bf1dac7ab50dd80d6023286dc7691ead436601f808aa1af019404650d58ed23d52869c76f1ea943462818f52a19f1dbc79950cd8cc608bc0fd50cb90920e7a864c66d00c6431e169900085e70bcc33d8fa49f5f0bcc7d7453f88f20f1a29ac53f0a694236030908c9f5719fc7d542b185621a5634a90bea18b11bc24a460f8c1e431206bc67f0429035606b800501a9431616a86b68a97152c25c50c38c1206a2860c697217f027c14650bd8926385285dc47b0855419e02f9066a173063c09150b79fbe3f4a85ac641095d42ce0fe9033098142c609b84c0a15f182423c81a8a15b0b440fd50ab8c9612d27eac2d11fa942a6338868ca14b097c84ec069011d421681a84c09ed3152c7b4507b8c1606a2828d03d0c7200dc45e8867095d40fe02d82d10cc607ea81ec6390d1140a633c84c891af016c16881fb11ae035a80ecfd31fcb40cc7e2405d80ba3f92800cfc11fa53fde32884b49fcb3f4c33682d11f813f5606988d703f53f0643a882303f53ebe33d82149f531a3c8424f6b8d02132278ec17f1e39095633f8ff6842f095410b4f6180da4072477c43d1ec1238e02190a491c3198c7f248dd8c6a427246cc665207923560368fae91a306fc7d448b980aa40fa45bc06320f522c607f9000914f06e47e048a58eee3f520c4c1710311065e0b98196833b05cc0ce47838ee61e0a0e5c1b9039507460dc81d0839f06e40e7418b82e2062a0c6c171031906160b88184830f05c40c34891879a3daa0cfc173033d066e0b9819a833305cc0cc41ff837607fa0fbc1bb03ed130624d84c083f706ec0fd41f9837607e23cbc7750f2d130e24d84c290c7135c814480d90c62032400c86310011fd643187f4910b22c44484857916222123f9c8b10fe51f0e42b87c28fbb215c3ee47d390ae1f4a003c8a7000d21ce453887291072354441487991aa21e2413c8d5104d1f9646a87e4907f237441f485391c6214a3e0c8e30f81026e471809a90ff238c43f485591de2152423c8ef108d228e46888d88faf23843eb46139172184a450c8b70c2516e645285b8913f22842dc489d914616e242ac89d0b71214e44f85b8881f2154207485190a6103a3e0c851081d001e3e080068f871f0c003504d80ba414240bc073102d3f160318fc4a02f134c826500f837a403a28ec4a70a393fb63bc90169fa7018c7f647bf89421efa7dfc0731f7d3ee60378fb8820b05f408246f98ef61be2146c1c105191e663bc87988f3b1de43ce4215837e0852109c1bf0425064e0bc819283db06f40f641eb837a07aa0f3c1bd03cd07a60de81e8842306fc10844b3894212ca34cc77d0d311e363bb878c8f171ddc3c547898eee1e22264c4a309910d260e1834883cb06f40f241a982f606a23c8c7770f2112d625084b4896312842584fa780e23e9a36ac6070da9237e33e88de8fab01c43ea42ab83820aaa12cc06f04b13ec623d8fd2818f1de40634f9980ea3e62164c4a11f610b0e16184150591429e04c80d2a05300dc81450a5831e047c00d80bc9fcb08a47f250258946159481250a3832a06d212bc06904ad428632890549ee311dc7b847ff8ffe103c4588854a13f01a412d90469047215c411509d847e1a22833c22d20cd426e23e81b4a1330e94215425784ae022a136c26d01153f960dd82d31fc90b9633082e49f4f06fc1e08fa6a06340c434450978b9a15e2096c1bf076619fc10940d1825a034210bc1bf042e08541d282e2a08f06fc823488b91c6222a814c4990c7240a23fcc7f9090d423624d908ca12b06ec16c81fa895f126425741fd837607f2833c1bb0cc6419a155c6950555424e227842aa07b06ec82882d9207942460748088843301c40df83c10431423e33084be8007000c044508b837e422a846c559098140b60dd902c9f2b06fc1d98f94a1170ec47ca50898c72197c3445041a082222a843c6612061)) (q (ReplayFast.packedGroup 6 0x15c7ac80971eae197c03e82e7008e3d2431c903085cf00c46f780571eb2025c7ab865f00fa0b9c73988d9209a3be443988c10a763f8c0768f25101e3b6431d8688901f025c7ab8d6f1ada0ad412681e9114e195c79987671eb51efe2a187be8a7700c46f7802d005e3b647a4850b8cb24152173c09d006237bc6b78d6d05ce3d2428590591eaa058c747450b896614ec29884fd0a0a174a173c0971eae18e40188def00ae3d6432f807d2061025e0188def0dca3c9428580ef1c761ae47a4802f012e140c7a9887100fa203c02280431db23a3c32282e721d612bc7aa87d98a3e1682173c0451db221c4432886b216e0b9c3ec8ef8901f00c46f786e51e4a142c0778e3b012e140c7a988711eb2199402b807d101e431c77c480f806237bc35c8f490a063d4c43880571ade35b403785091db21f64436880e8fb319140188def005e073c0e6834b051e238c747815521ee3dc475846b98c964152285c097006237bc2858f530d7221c426984cf1eaa3d2425b8e8f006237bc0aa8eb1034216840d781b50a761aee22381928d733d642858f530dca3c9403e86b921923be235cc6b91e923d642858f530cca00c46f7809700fa35bc6b6806f0d763b640168fe28d77013428446b99eb2142c7a98665006237bc03e802f1fc5158e27a88831139142e28180968a13094c52a42598a12142a10bc6672059025e3728f251eb200c46f78e7300a20b5407682171e66096440c8fdf0fb21ae477c867504ba034c04b80991c761aec7a9807520ee08541d582fb0506158c0c78fc1808602f22b1ce73042e3ccc0188def1eb21b94792825910321ae477c87d50571096610b8f33215a00c46f786e51e4a03b4028807d1eb21f3440780891f8238ec04c85631d1e09640aa8f531d6219943ea8fd51df1158e0188def1ade35b486f8f49099e13647a98f550b42167c2b184f90a69437e325804b09693f0685688711ea60964747804311723b647e088711ea609647478645039e07341a5828f11c542b60188def004e00b40158ed91d1e22e6134864d06370dcc0f54217806237bc18d802f00563d2474784b7042d1aee438904c8d73199c45c431b8dca3c947ac807d05aa00c46f780ed00a242b43e788390635184635c86110d7542b60188def011205940ad81611eaa3ac47479057096e3d4c2678f488913199c01480e9091141be26784be9ec30cf41e34871806237bc7b084cf008e3d222b0c1611d1d122616c808901a315840fd407d9eb201f40688f57006237bc2448f25044e08f41198ef91e663b643ea804905730ae4758448981a21b947ab43658a0639ca159c6730d1909660188def02aa058c75890571ea9085e0b28f5481a3002410d80311bde08bc121824104763be47998f251db2013402480451e923a3c71d84db01a23d4c02b82171d620ec410882cb05d239cc04c80e920dd085e01881551bdd03460188def04863ccc1178ef90436422c0aa8eb080fb3d641b28e3b00fa00c40438dee80fb00c46f78029043635bc6b6807d01020acc7ab82a71db206e41108233046e3be47928f330cea09643ea8e731d6202640aa815d1d1e3d5425b84931e92100424c8371042e01d47a9904d10de21c43de87db01a10a9e10d80311bde35bc6b6864d03d607a422590531d6242b477c822b044e3ccc79282a7091142b60388a548913414c7588d6f1ada0d8c2158489075a0ffa829c0311bde056c0aa8f3306e63a3a159c0311bde0204014821b1ade35b41178243048208ec77c8f331e4a3b64159801500ea01c40378f531d6239cc0aa8099209a3a3c43783730fae079408f828f030202da159c2b3042e18540f581e906c60a9c171842b07560842159c2b306de0792268c68104290d9610d80311bde134476c823b044208cc11b8f571df23c9479987d51d6200c46f78d6f1ada05541b28e8e9ec300c46f784cf1f81134610d80311bde414c79984d11df208bc1138f60a0a7086c0188def047a090c7b0cf251eae0ad482944d1843600c46f78d6f1ada229c2688f24914f09c415a81e92026185430b8363042e0b8c0098213051a0eac21544d184823d5c32687d503d63ac41b982b982aa3a3a138c36f057109be034906a806343a4018826f1ea601ac834426f806200ec86f8f3304de19843368f571df209c484e426fa1be3ccc13783891ead09be018803b09a2437c799826f1e4a3d84009806900ca3be4739903f1036204404982671db242b42668f49096603042a1828f1d1e00d445350ad84de3c948788f6100d23be40328e73207e206445d86889ec341a4018c0930436437c799825b1df209bc7928f611d62017c1388f570cc6099c76c8e3b00620a4c453880f103242b473981fb05a6439a7b0ce3b0126437c799826f1e4a086c133827104b63b647ab8ef90c76198c87c880f103240fc7398f6121a1437e1378f2521f63be411284d121be43846b78d6d21fa39cc02d90ad104221cc2cf85a10aaa18042618f5320ae13e4758853502ae3a3a87ec26f1e4a43ec77c822509a2438428185071ea63d6403182d303f6208443984c30aaa167a87dd0df04be19d487d50e1a1be19748708ef904be43ee81087631eb54386336866721c23d4a87cc0310526073287bc03706a2073a7b0c06300ce09bc792808d004e00fc01d8ed91c760a4c0e6880f10323f7c7e2838b1ec2) (ReplayFast.packedGroup 6 0x181c7e750758ca6079a82cc7c110920e6a829c1f105b53e0e7b88f83031941464198f63031940b60f38fe38cae194c3c84faf8b1614aa7b8c69d0bca1e0a7b4c4551f2d3d56416883d1ea93d6e206829106b53d66204835c9eaf14442bf855e9eab0a84206835c9ea71aa435286309e93212c4034f478caa12d2799c67b04253c96365847f05ee01bc17d45178686145c0824f1d84423b8a77cc80111253b6615f865303d53ac60e983809d3f14542b84e8f80de0092739c6ab1f2d38ee7cb8def8d3613d26cfcfd90e35366608581889adf106c160457d895615f47a345338a66174a6b6c137073d295619b884e9487044c0c648c39162059a45cc65703cd22c63f387ec914f01240f2489d84020bd2438c64d03cd203e0f381e50c2a002410a471f8166033c183819d06f703d41bcc7e510110da61b4837900c601846cc437986d236d402f8d9e86d3014c02a80571d3d0bce01f81e885db1c6c38a833d21250ae61bc842a855301bc17942a78a4a42d2138c555071642ca03ec00b01460dec0f5402b80fa141c015403180de3eba015c0311bde09c477c802b054e088417680491db10a9e15c80311bde39cc02882a71e9200bc15480890f9a3f7c1388ef900fa140438f42a99ce600c46f780e91c7600ac0768f250552063c02182b9054e3d240178d6f1ada06bc0db8473092210ac07f88b10242047c7ad851f06960da432084af14863b6215cc2a71e9201f40188def099e0ae2153c02b054e1efc7aa46b9909e20ac15044b78a8614ea176c02b04e23be40188def044208ac1178ed91e6622e47ab42a7a1b60a9c35c8e3a854f00ac02582a71eae3da47ad82ed0eca3d52176c7bf00550a9e73980311bde03a4014802b009609c477c84b71eaa0bb47a9866d09a63f8c11082a686e301140f4402b9d1e203c7ab802b06e23c92435c493036900ae1388ef9006237bc117802b1ce6014403e80ed207e20843e8808902aa058c26a8eb11eaa3d4c33c8fbe901f1b6c03e471f9fa63d4a31dc0491171183e21585618de20d2225cc00903d10d9603883b120950bc6024865706fa07aa173c047096509c60188def1ce60dc479280ed00a209c410d82e705e20bb47a983651db2093c79990d3006237bc02883651db2013432c84b9006237bc2a185608a77196429d42f1843600c46f78f4909b600bc04487d1118240f43308f5305db140403e42e785ce01f2138ce7306e23c9403e827105cf1b6c7ab42a7854e3b62138c07d0cf609c417386cd04290b9e0188def00e20b9a138c0311bde0904076807d0cf601446b78d6d1e66183c109907720960bc41768f53002a00241b28ed904e210ac1b183490c3207aa307cf33006237bc12080ed00fa1b343074271806237bc02883651db209c438f8e3a86cb198426a83648c1f0e941d5807d0cf600c46f78051042a004c00480751ea61354330860f1db20d96016863b06c9183e6b78d6d0c1e1c7c71d827110d51c7e33080311bde13540148fe28c1f07940f4836f0c2e1226146842a86f31a5c14643718dba01f2173c15b1d610ae62808f52812f189c30b871a80fb025c7ab8f5900fa0b9c1bc8ed90c76197c34482e7057238ec03e80311bde23043e884891ce60dc402b90d086e300c46f7807d057238ec17388c10fa21224739837111751226014805121210de61bc8f550e3e1f44460860e86f300c46f78f5900fa203c77c805505ce0ae471d848906f239ca407c71f0fa223041738f59012e3d5c32f807d207a1a247a486330c6e1dbc0268f5b1e660dd412781ea86f30de438f47cf849e422a38fc0311bde1c7c028805721a239ca38fc2e7006237bc15c8e3b0052025c7ab807d011203a4739837111764354307c2e71eb2025c7ab865f00fa1a2481e86330c6e3d247ad85410a77013425c43798f9a0dc67ef82e71eb2025c7ab865f0a0612fc7a9436591860222173c2e706ca3ac2173c2b91c76025c7ab80311bde13547a984dd1eaa0b9c7ac8fbf0d02140c77c8e7300aa0b6404c907510d90d9604b8f57006237bc26e8f5509b63d240aa87bf1d1d0b9e0188def01d20d9215cc0971eae00c46f782e709aa137426d8f531eaa3d240239055096618542a18fbf05710b9e04b8f5706f23b6431d8f590cbe01f41b888c305cd0dc60188def00a221c2173c53b05ce3d4c03e80311bde02241b88f2501da0d921b8c0971eae0de476c863b0a760b9c7a98f590cbe01f40188def0c1e3ac41b890551e921c7c74781631eaa159c2cd851f20a11c7e021818f20721c7c28f834b148612ba307c0311bde05540ad8e8f1e66063c24981b686e3185430e84a3006237bc6b780731f7e3d540b181651d1e3ccc021818f01fa124c08f8025035a0dc40d18f1c86f314ec1738f5300fa00c46f7804506f23a3c3e78e7300a2183c0b1808902aa05847aa80ed1d623ccc79282611f7e0ad4867460f8f9e39cc7ac80971eae197c03e87cd0fa2203c46688c11e4a183c344437986f221c673987cf85ce43421bcc0450a761f3c1bc8f248f9f00c46f780511eb2025c7ab865f00fa0b5407680890f9e1f4441c88c1063240f4344828f1e9218dc807837d1eb50de66b78d6d056a063c15488e306f20da4829842b1d6212340d181ac901f00c46f78051008a025c7ab8f590f9a20644078ef910db0b64866486b855a10aa173c0311bde))) (q (q (ReplayFast.packedGroup 6 0x2048f9c083167947c601e837e8553182c24082a8a3df2eec583912b17f547368e68bfaa3db10841c351eb906220228f4cadb22ee2d728f3c37505814796078822b05b53e863668fa0a3c72b6c89b8afea3c31c843588796a3bf1a6c3c551dd816630fa8edcbbb17120a048c891d99d1e2c1a8ebd139222f445c86d51d58d563da28c8cf67019e46442d8819c91a33ddc3c742a991a20aa43d051d3976607c45f94f2586460a0c79251d181920b6a8e7c433224947365a981f11775472e58c80cf15a53c963668f2508fe1b548238f84a39312ac2794385838a0e128e3cf9b1465471620c837ea3871df4143842aa32305cc7b388352322213a8bbc5ff22ed47065c59157159946fe032808ea37b2a240678a9aa37703d43e48832a3732d748ab8a9aa33f03848cf4f6f88d2067219fc17d067e3dba06cc0df01b146de8b1915ca36b0f6c0f891b39caa431c76d5161819e11a48b051b190621ff28d7cffb00121d1a8d6c0bb004946ae78187811e0d46a623d91a78c0e46963648faca3471c541c151a182560e827fec44d1ff9467e06d802491a30864468806f20f50aa615488d100e206a28cec13702d5036606c80248df32fdc0998aea86830d0437c519b87020e0c02481e8a333265c4cd8630a32f13a434c5195867e00928c9c44b1ede3dfc1a08630a3230b6c1cb8196a31f319c1c351658e7245928c6c20301be0be28c5c27f0541462618a83131621461e0228386a30b0bdc8bf82faa3070c341898b5ca2f711748bd5181825607bc1d0517f80de412a8becf49074145ee22d8b98a2f30d042155177819e06728bacac3224a30d28aad155070d23264648812a2d7112c8b551739eee3fca8b8c01b02a145be034821085df0bbc8b74f738506112c18c8f73057d45be3bc83ff036e06d419e847b089a182c89780c70856418434b81a922db028c14642ef88fe1de41ff81b7036a0cf4226860b225e031c215906105dd45ae160916986c610aa3d0c60b09021e828b3c11d03250bbe17781a8a2cb1ccc31851639d1e06d28a8c69d22a145862fe819ca257033c895515f838a09d28aecc5522b71ec460d50e5808a43928acc1390bfa066a8abc5e921c1455621082c6a2a702040b6515181660a828a7c2a109ea215c419514d8d7e1b14318453f867a14fa8a5c1d304f94526225832303c2451e14182c0a28b02cc87b417f8d821b1c318407d82fe01f238fc4690e3d44f62f6913c874713341d1511b8cc6446a7d7c5d71f5d3d6e21b8f5aa28719542584c9d86463272837c05720dd441e2fe91069b3310e46cc4eb188963ac2841c06d210521b602a886c902b00e440a50eb806e43aa04dc1770135441621e9104a25b1104896513580d641aa0f3c65703cd410e26c9042854f00dc1534f71887e3dc27d5c5691f5540fe114903ea243182489a50858ca642121b6c36d2241152e32a854aa1bf17bc86f4f6b80ea3daa807c04d201d44162f39104a283179c3fc9104a27f0b2485082bea27b319c32981eb0237046c0c9513b8402401a89cc4310626121a89bc5e321c144962f39124a26b11f407281a8993b08143638f848d971b2c0634c9b993a326c2e950af828e42ba7e6cfcd033544ce0ce837901ed44c62fe81330335227623b889ca25f182c240879c9d1f1b24063409d85ee0bec04e8e8ea25b17a40c5512b8262065a894c06f1ff1449e240847503694496058818aa2470dfc08a8ff2a0f7120483d5085808a0af40f643a38cc200bc31c85910b12421425743a1874610241d0512181fe1582866c0552199152e025854aa003392472682211b013fbe2cc85970b1230aa67bc3c71f3133ae0318cea91b3018c46c4cf3807219140e64cf180323fba675c66d200128ee087810d147531ae31c84ac98cf01148904c639f3e1342493c92719e633b41108c6698bf33ac62f8c63043e31aa675ccf1046e08ac6754cf199ee088467851218ca60af40f451138caa444a88fc8b3039944762ff819ca23718d41178688a2332ccc3d58b5494db29b453587ab150929b63d487b514d9134603a84d0a22f20c442f511582f205ec0d64fd580b63f52020c651008212d26a4c6cd05ed34e6339850e9a6734cc26984cf1a7134ce69984d91a910bf602482fca227150425851118c4e1aba887c06311c1443602b84c0a217077c15f44c3904221cc26148cb89da136c2564869919621a4256431982f205ec0d742d585aa03ac18c51098aca0f1a493c927043a08cc631492799d6089c62f49019326249c0588900a20f04cc0cc48a58bd6113c45241e786ea079a882c0b50315440e25384a30ae12176425885ca20317746cc50ff827e051401245758aea15e428a85a085fb0df417e50fd85120bea87dc6a70d4618c287cc7090e1e18c287bc311010203e2878c5f50bee305a874c6210c2a1c6a873c5dd21c10216188808501f10a962e685c70ae50a7e1528407053d425e30090970a1d438621e80af0315437e22a878c9ed317bc7b450db88620c1486d42fd8cae07b217cc2fd08360be286dc2810541434e36590d2a1ab1c843ce50d388fe3eb2618c7a90f5e30c2868c67f0425041628d8104a19f11247cb50c780de084285bc8df1ed60f1285ac6031f9d42ce21b81c707ce0d82856c4eb014d424e14086b89ecb080c10583fc833f1e5c7b2819ea123213c415829ca117) (ReplayFast.packedGroup 6 0x41c401e8015024146b63ca8bfca32f0cbc225919708e612528cbc031232747540d746d18da243e28bec44b0e1e1ab43c5512380260842885c6ab0dcd34e6058818684931b9c34c8d390c6100c6018824908e2426a74ec0b9014d391e22091249c8b08f412082271dd138769268806849300c489382489b4311047b64365816212ac70e4249a3fa484c018848b00623684239841b0832112c885803108de09247cc81ef1b42084c79990d1218e08448b7867500e211bc239836517322cb457580cf1d390d961b291cb15a62d540988e470f2a39121b2d1231d3a033c84b8b09160602041b2512395c6490458c4e9d861646ca124cda1006211cc20d84190896442c018847308de09245cc8b2d15d62ff418580cf0bfe2cb422c8081226509266d0803108e61064891824924662b8c1ed808102623a748f88db0a2933d4c8cb8630849309240f89200a2473964124510b83a6483a6d0c48d00610d9639681371b4100c61b2803103691b062888fcc80631b048a480309ee717240d446c1864600c21b2c0310492448c8be83f706ca05e436086230cfe19ec10786750f363964190828307ee442c27b81bf01ba02047b98c7f0ea631da7b9c33f235a3dca360c3f707e2412c00c81bf06420a0c360918486cb06bc0d580310642448c8be83f707e2081c33d920a840f05ec141836522fe412c8c281a90032081c8c985c90d2245aa916c72317ed46de8fd8ad2a327464c7f3512380620c843668f84840f0024009844b03c2081a885c44b221523de19e83c280df0a0c47b4031849246dc0379123244606d48fe8249236e01bc891922300620fcc154922c8063488c096922f07621e8c60d80310f41488e1fb83f122de04b4799821100e2488c92887a30f362ef2928c7a30f362d545fe8b090616366e04081311b35493e041859902d949363f7816ca24747f489182490f46469c60d524b81020c2c0f8922500ce1e8c74d8131234e2c22891c06f236e448c12452498102491a891c3f107ee448c92487a3234e2ff2924c0812462491e0499224a4631e8c8d38bbca44b0c2c0f88daea43f1b0c06352018f462ef28ffc2af0855448e3d191a716a937266e687811b9139663d18b54840f02fc15f406fa36e47f4225917d13ca2784900806f03a6396419e820706fe06dc08c91229cb345f40da91fd22fa46dc900806f03a647fc923406fa46239640da806f067a27844f282150cfe487c1e34e5997422ccc18582130422431c33a80711cb2033c8618af0a40347f48be920117ca06d419e83c313c227949125201a2fa46dc92481d304e606d48ffd20123fa27844f281b723fe448e0e9844b224549268fe917d174246dc59981f124670c2c919517da36e112c24a5123a2fa3dec2109122a48f09f433a806f1f4949169108c6d047e31da921c5bb0b7e143a920c08107b604c46ce4e599b02396472a522198d2343c1218d1680df01bc910523180d248c28d9cd81236639661218e58a47f36bc72680e91c3148f691e8d0e80fb01f4073523d99ea08ac634523b95a648e609883df246f395446a8ea2a46b3f5c7fd82c4a3ff019c8ff523387b63b6a918c44b20e241ac04581df06fe108415f520183a6112c01e803b240148be1088071218e430c0da522d8f46306a8dbc32f236d1fc63f287f0a45719fc0378214806300c483d522780ca489c04552298ce21d02913c00b01cd363e8968f5d01e1230e22088c31ed936366c787811b1947c6225806723e2022a912c143243f04f490f81b6a3e3077c8f852238422431c910c0712185487e0bd844b243e3fcc012842b017217440d080a6a43f112c0ef811906fd46de8fe91b72427306c3d18248a36f1e4c8db52118d623eb28bec0bb24253c960338150849347f460c9211091647f460c921107ee0fc42498bfb079628b451482490506487c58381af026205e479286c118aa45f417b521fa3fa30649088493229209228bed1fb0e4a07bc8be521b80760afa885d10b011523de07282f4849347f460c921107ee2d4c5dd830b07e2124c0408bfb04921c9447b916f21a2373a47bd1fd183248441fb83f116a6020424991cd17760c2c0498dae849347f460c921107ee0fc45a98bbb06162fec23183cb051e0d2c62a87b711ee20441245211a3fa3064225921108de4862908d21b160e48445a991fd1832112c5fd921f092a11c45dd91cd019e0c2c1ed91b2a43f47f41978c18a43b01b47eb521ba3fa3064225847324330cbc24a52179eea222c3f6521580ce409c0068150a21741ac88546c18d521b04363919302fd48468fe8c1908960cac24a84732421464e3bd9192a427112c0c780b9232a0dfa908c1d323fa3064195844b092a106420d920f86fe15647bd4e579c4637140748e56a41b004c05f4ff984fa09d40348ff8a417039427b51fd890647f2904c8470fd5481e191914985063e82354c6a922913e8623e8fa0a40b02ec15f51d9825606a28d0c809019e20dc16d48db906a211c16e879507390b86170840d05b60b740648795234206a2170c39b073a04ac3ca81a901920b82124cbbb23b22d4c04091cd240a1f7c41280f10492236c12251d9819e4762902cf671d1e47ba901c131073d47f68fe87ab22c63152900cf7b08420dfa8b3c5ed22cd47fe03290c2a3fb1e9c8db51fb8bfe3f428fcc071212d47de0048210a3eb)) (q (ReplayFast.packedGroup 6 0xe36220844300fa00c41c6833d0706041c7b687fb0fde1e8c5c5926b1f620cc45c28b110b1220961f7808102dd0e3601881b9088601f40d784730f462e2c935830106620e323dcc0af05020a6a2afd26d0309144e0b8877308820e34057828122ae1fdc3fe8831053607141c08335109e469c1bd438d80622c445b5808107b6118c0f8838d066a157c423839d0e4244bc2898b8a8abf11043fb88251eda09141c2c1070709144e2318835108e1824170438d88820e041c181c5020e09147b68f63105106e65dd81af08e648c20b4c475240103362da855e819700c403fcb730f562e2a03ec1b724ca0e3403e807f00622a5c2398443092a030c55e833101662a4c04083ef1c7101fe1c6807d08e61c4422186fb006245d403f80cb015e0c1c7af86ce81972e042f1810d092a2dec1808331016234e458887fd01021f94078407f888600c41a580c9019a032c7d18307050202bc21e8473092a1b3c19887fd0ff61f9441887ef111a0a8414d869b0c7e3e5c2dd85d5035204ac057807f21ee2d2a03fc1b9021a16440b4852b010201fc24f85130f713e8e06484731702178c0868591218604ac24a8b7b066234e458887fb01023e8a8bac38d00fa11cc38884430df600c45ae8bb3015e178c08691370b221ff43fd87e50fde2234917860522ea06a4064849506020cc40788081163145d6095814702d60f7c5cc508b867a2fea7d1c7ef02d10e360d78473234e0e323dcc7b9039d0e361c68f7195961e8c56648e7887e3dc447391509b1f020472c438d9b1e0cc41c6870b015e0a0418380311c1a2d4c04083ef018638e60498d7a9c1b10f48ab87fd106245446fdc7a31881363e0d784731f45230e33e87408e1700c425ccb89071f1e8c5c5438d835e11cc22186fb00622eec4d689b115362d748dc80af0ff6223424a830106622c640408d8f01920e34389870b0f462ef406386bd0d8618c21c6ca9b0bd22ecc917810d0c0a06a4095814711860f6c5cc437b88c611ac5fe43658fee1b3a124c4691ece20d40ce82df0be6484203ec36504921c3c38884430062499c14083070eee030c1bd849506620e345668a89237a2af45499177016620243f2883701e20b6c11582211bee385425c807c871b499c1408307087a02bc36787f70ffa3d9c41a87e510620a6c1c68ad3010a2bda1c6c0cf22ee0b6c078822116a90dee9338307071a2b3454491bd157a45dc059837a871b11bc061926705020c1c0b8843d015e13cc1c786cf0fee20d416d8df516122bac3ba838d109d37d67b3919122ee2ff2367c43d226e45d21c7c17124ce033c5848aeb23c61dd439283dd0fee472c4278331071a0e3c70c8e2904323832124c3650e1e1c2438889ad13622ecc12484078d9e422a124ca9b226e1fdc7b38ae3177a11b42ff819b223a1ff444187e5112a02bc22180310186092424a8331239602145d44249977a17fc20d846f17321c942038bb7049213cc1ee839116320cc470c91e51c5113ce2468e20849318045d789b1135a4534064830109e61a6c7cb85bf049113ce27984ab1751101e39385110afe04e42af436580622a5c06192650062110c5bd80b10e222e042f18b5d15b611a40678709171617fc8bb88051012201c40587e70fca212c47991251a72101408384070662125420c846f06fe2dac29d87250f2e0d9416980f486cb2e2c5b5872501620e743b58df506ca44a41298e3886cb0d945bb4df59bf637d48f2c67f0e81101e40287e7224a101c40488370fca02c40188b5d15b611a4067870f0eee495458880f105b647940f781f1044238846fb8b6b1c2a123447b806d00f949be3ef80f4a4db46c414d526b88ea1252934c33d11ee48ac1e3526788d211ac584526588ea469a931c7a3161149865c480af1595497e56680af171508e66d88da3047236e292ecc2d0f4630ba92dc5cf0b82153a92cc28110620a6a92bce5916a5495692a830706162c4292acb1906222d72037cbb30b2205ba018c03123aa01ba929c69b1ed101be03781b6a4a313d42da852a9f9b1c9c28886d18bfa3f3218fc283063e0b02367c6cf0da149367ae80f8a48f34e4920c8b102dd48362f19240a35b41ac01d920c9e3b46b47628f1d1b8d46b68d6822f04763aca8b9c1a5028604f48b95241821a0622919c06500d20bd21b5c42106d60b0290fc777225e031c305867711a1483e1f683ef1665479689280b1080e4792905c479036947ce0748dbea32f0af40c9517d88e21252037c44b00de0cac7e3c3f7092a074c1fb832b0896106420d8473241d35be6b7849480df00c48cb806f22f9081e3bb844b22d60b042e183750f2101be23883191f8e06bc190847107e2482c037867b040d45f68be8031114a2d2c5a185df232e16441e5848b06323f1c549810d0162061c3fd87ef23e605ba8bed197092645f27e3c777089617bc86f8f6906ee0d9c7e38192a3ff0ddc0c951e788960d8c8ff51ad9b4a088c6d7517da32e0fc4018844b0d5622948be8f690f16479c0d786fb0e120dd40e0828705860a1401d8011001218c490f86c504221aac16180a9219e17542df85bb0b7a3da488586730ce202042d0850f0ade032407987e1111648bc18592471b9646b46e7522f97662a6c5db9219821a3dd28f3c44b23ce1e2a909c47106421252902c12b224147f622581df240947c623a9218a367) (ReplayFast.packedGroup 6 0xfdc34b88a500de06bc92a848b07e20dec09682811e0a02045498b55165a2d2c0b8843d06ca1dd42c8810d226e213c3fd87ef02d618241cb82e09e0b04b445283f709260fc45d9d255018638dc6bc8bb323662a4c5a58e39821a37fa71bc0af20052ece6bc916f236638646ff81f123a60434553412d87ee495424983f117162dac5888e2f0e4a07c4040916f025901be54d8b5d16322ecc040810d226e22c40374d95806247745c446979b2a3a3c34b8d95035638dc2afc55f18a938de34b8d95035638363d1915a9bf741c483581929b2b01f40da848b234e00c403e81b507ee4954249848b07e2495c25c91b10502499c8ab92231bea02040f8924b244a41ac70c8713816637ea34bc1af1d1e3832051c67724aa05ec3bc84811efe0ddc1b386ed0856430434b828d0016004c00f80a3011618c491f871303e22a4c5a591f5021a3652717cb5d16d64924588412d9b5e04b46e74e0d806201f40d781b707ee0fc425c8473079649548d882811bea38bc5668e0d18a938be92a87a324c22d4c8e6860905c21f7c87b4e1f959a04346254df597f61e8c5fe4d6d8e4e35b26c6c5151aff42842a949598166388a473c51b0ba520a63888ffc86ff201c1b8c7ef02d508260b4837106fd05a61bf8657070501f60b49163006205a403e88291ed21a6c1048c1b177a2e2c22e83ed2272216c41690db01663102104c8290f5605a45d0803116e627844f2807d21be1c247b4869b09e643ec60480b311ce2bc486f87091ed2193c4f289e109e6453487d86a3114a303c3bb81790b22082437188f78b423bfa104c609241e0f7c5f2833d08f2082417683c511ee0a3433e81a109d6143a473c28108d6033c8bb8805101220b43f28837053e03c416d81c500f208840f78b330d1609e2414c16922ba1eac0b487a31831157e3d58c1884af095c8bb44f3a30620a45d0440798aa239c620416980fa11340bc81690eee17bc86f84f308ea3dfc3bb9081080d13ce03e844d035635fc0b490df0e123da445280311b1a157c1838f6908de37d44ac8b0912ba2bec575872521f602cc1ef84f3235e12347848e551f023c1478482d90cfe3b6a6fac46f05020c1c9338f69019e3e1c4028809105a1f9441b82db03de123406783070d3637d491c89d1139a2fbc87d80b30d16457c14f4df5860e3e8c05980f1010248ec5964d8da4ce2b6c5c58b8123d21644403880b0fde212c479912b0bfe033c5b581310e4a0f7c0b68797074202041698b11066248da6bfc16900fa437c37d8f69114a11340d58ae3177a2ecc2c8855f08de2e6409891fb0e4a0f7c40387ef10961f1c0b683a10ee201e404081ef0d0a2c64246827a91b73d9c88346c18bfa16043604169a4ca05a212bc80b081d05a603e81ab02d2498c583416984ae1a6c8c8807d1bea11340b488db0662125420c845908de0e040e291b105023e1c402882d053a0a7c21f91dc91b701f422681ab1bea464412b816902e600c446d8335067a46c414092671f0e455c4028773087e1f0246dc3810ca6466a0b4d19100fa11340b44257a32201f46fa844d035605a46c68ae3160e2c249338257066212548d5846f07be2baa12bc07d089a06ac0188ad3010238e424a88db067a0e041c1919b0092063c3268afb01661a7471b8e2f1afe08b412b8e1e91b72b4c57583db15c62b4c57581f1087e0a048da833511b620ac8a88afaa36b2b8c5698aeb03e211341c1919b031e18541098afb0166386a71ccad308de2bac1ed848d2355363603e844d035646440b491b124ce033c6c68331092a11bc7c388090fca03dc041925c9b1b46c4067807d089a06ac93391911bea05a48da8e39019e45dc0cb8f8718aa2d54095833d010223dc93483c70cfe08540348d8ca36b46c4067807d089a06ac9339191050237d40188169083211bc1c0919b1f0e1934404883705be1ac424686e6a36348045dd51a1900e1fbc0b3416986020c1c24a816917754646932870aa2eb02045a9512b88de157a7b6c58f0956149c2da84ee84eb09d413e80691f4937d69328df49c7320243f291f501ed37d67b68df50e1638e48ee82810df6422a7c3d17722562ff271ccf6d00620c1c25c4df5a4ca37d41988301006201f47b686fb03563e1c71c828111ce45d271cd267160e315471c8b52a2eb499c6208afb168638e68bb80cf1c71455e58391ef239a46827c3d26715b62e2c58880cf23d238e60408e389beb01f47b6844d035649ac24a846f24ce455c5838bfb23de31546fa8131100e1c941ef84051f0d455e01884b9087e498c6fac03124ce12e41408307019e37d4937508b91ce37ea7d1cbef15f62d0c06791b49edb3db45dd4f718d2a10aa7b6d265240138e61bc80f09a73125423981ae90530c341838b7280fb01f40db46cf887a02bc18382810d9e06e68d882a080fb01f40dc844f0f1606bc239855f8dc612520dcc1b724ca06e2289c14711ed06e60dc8f7085c311ac41a884705c10e3624181b6837306e40db438580da052a0dcc1b9088605c403e8031071a2e24930843d060e0a042898335070a422c5c48281060e118c427877523b631521c2c43d0fee20ac0c283850535144e21e838107060714083855e871b06e4221817100fa1dcc220838d015e0c1c14091570fee1ff4418829b038a0e0419a8419067a213c231846906f62bac93583310a25)))) (q (q (q (ReplayFast.packedGroup 6 0x43a43a04851907e214244ec46d0bfe0c94238820107ea227440588f3092a104c20a83c523c20bda44ec3f5064a11b42ff812d033603240958e0d1139387e23288471ece0e6c0cb81ef01920bd2706c42122750dc61b887fa9beb080425c4dcf810603e23e1c847109e09fc89080e502560bd40f7839a822301e40794109821204443e14dcb808a366e32681ea9123193416147b9838e1ee242ec85d11210d6e41e835a9b2b17a46cc485d90ba121a6c7c4390bc6044c0c44c91807a047a612c46522b123a630a871680e30a0c23e8070905f1fec41f83588d2b00f400a811e827304e42fe839f1e92066a2bec32922f9157e13f884e88333e2c1ae438f91d23d8c6cc42ed801a005404542a9858a0b0406cc04521d9028e00e800f017d01fe024879e80fb01f49168bfc80fb1c943938c5080df38848f98e54806300c4037807d014630940da807f21be1c3c3848179089e1ddc23e8f7f05523da406c869513c903661938179089e1ddc23e8f7f0bde43ec0bf82050d16036417c819320461d1c0ec827680ff15f403e8c251ed2437c3848179089e1ddc03780a3036a11f47bf80310e1e229420c82ed0bde157c1bb8193015209fc907838f0d360aa4890812b00fe1a5c21882a1105e1fbc8a991188afb01f461290df0e1205e4227877700de028c0da847d1efe00c438788a508320bb414485ef0abe0ddc0c980c1008e0aa460d8c09181e039489090af20c2304c2ce8c010e4615f234ac7ab14651066051807d184a0ffc018806f036a113c86f87091ed205e43bb847d1efe17bc07286090d9a3ddc87d841903261b8c06c44198412101c20c455f80fa028c612920f00620e3c7b488a50dc6157a20cc42108321b8c34a4c25814606da5c0ce2b0ed238b2389c00902411b3e1c180490701157e2d086971dfd08260c78208880f004c00480c086cf17fc236819a841f113c38885eb0f2104b6236911c814701bc7cd806f08e201f42278329092a0fdc1f883cb114a00c405181ab0186157c1b391f51af246cc6ff8e1f025a083c36784071696043454946cf8e4a1b3c0868bf286cf00c48fa836706222d2c549810d226e1644920436797022dec54b810d0bc6164492340a380fa113c3bb83191efe0f2c452806f006206bc2f78f6921be1a9c351870906ee0d9c0c9842b02a60a2406080110012406c02390f902fe028c3898b0917fa366c5aa4713806201f422785ef21be0ddc0c9815306ea01bc16591f51b82372c3ca8dcf208e19f43388daf1b86371c78e84cd19d5028e0518311165a2b4c5aa8b4b026246dc2c888070fde47d40b640a395b62e2c5b580a3170247ec09885911c391a5e2cc859118490bbe1eb913885d3406c7ed42e382f611dc1d882e91ee60b8a08acc7d0f0231e203ec07d036a01bc365836480fb01f4194806e80fb00c408a807d07e20fcc18c82ef022a01f41f8836480fb01bc7cd807d06c912e6072870a871f462408c8b7280fb01bc7cd807c86f704dc0988b0280fb045403e81ab06f60fdc1e5806f071e2fec8ba8c55160e11b42ff91fb0e4a04c4403880b109623cc6ca83a10f2e1a5c0f786b101920be21c7c11507ee363c08a807d0356122c1bd806f00620e3c1e587131bea1e8c584813108ca10fc25c86970f021d84064816d0fda1b34416918b05f51c2e36682f889731e8c6fa8b0908ca04c434b80c90d9a12e234bc0f106f2065a25cc2fb04fe422a1bdc3f700de00c43858f9b1cb20c441c7407d822a122c1fb806f035e38bc03e412d825a12e2107ce27025a373203ec06f1f36045424783f7091606bc107806f006201f45fd926116a645d462a8725080e0dec7138d7909731d7c1c48e24880f0dd42038d791c52384c84f86ed1c321d0411186711c49101e34b812d0012373c82386ed24523c7203ec115091e0fdc2458319035e083c03e437b8d2e010c8c3407d806212e421f837b00fa3244215827f0f4647043fe883105421a6c3c084071b9204b471344078df61e8c2034c91992231a2107c031041e1c2e5c4831116a5083e03786cb0e160c4472c411986222cca08ac1151f3601ba08ace0d06c903667fe8119022a036487e82f9041e00927fec1c1037e0bda7d1c4e914dd3e1e7818ebd053238827b8cf4907353c1610282f89c6f1cb43cb4c91825a324209ec143027a0092717c42100e30394890869500e20bd2706c06f188b110c8be4bb38ef645e2367caa70e4a2b3234ac69505f51a5e80680bd00260a2487e869585ea19ec825455f9c6e2a5c0588b7a86f749843d1925e86cb38342af412da0d600ec00980bc81470204588407d9b1e45d2037c6970eee113c03780a302f206d403e848101973dfc154407d80de06d434b80a302f200c4227877700fa032c19e8479025a10aa170c591188904b62f7844f1ed2437c34a91fe819704b4065837b00de1a5c05185ef089e01f41e58031114a3da486f869b0c9e0ddc0c980a923ae13cc6048c0f0b221b8c6079055180216842558f0c819701bc065412d80de06d434b80a3089e26b409682a98bde05e47b4921f0d22031a096c06f17421eac5de40a3836e01be34b844f0eee01f4018848b063201bc2f78f6921be0ddc1b38f71032501be34b807d114a113c01883f709260fc41e581af00de04b415480c7225e38bc5d9808115262cb436780a323bd04b6018807d0796) (ReplayFast.packedGroup 6 0x198c81e48dd89461df42e8877b085217242e081bd11ba1bcc318867924e21d6c6a35271a11249be3ad8d72a4d335a48448d4091bb194c32b88dd0cc61d9c68348dd91ba1d9c6b54cff99fe1dac6918cf90a0e017465752638cc2198c67e52618eb234c292fc74d1a5933fe67f8d231aa242243b3876f1a6a354c7f08d4a99ff33fc3b58d2a99ff198484486890c6e33fc8648cfa99ff432467f4041808234a267fccf91a0e1dbc7f08cfea09b41346588ca9221e32d2826cfdf103240fc682904d19f949766a68d3f099e31da679c6390c6e3512459c8b319e5023e034803f04a2023a443c8871002441292bc66f0cf609da92ac3732025492e7b584f914dd0dc608683712419190e0988fd107a20dfa1e3d07709a2229c23b84f708020f1a0e8c02f0c7a12ba01ac0350c86074206cc37501b1492601e8fda92db0e2c7e243cd92da25bc1e6896aa48f015411380889fd719b47f5486989da00cc43486a09ba73cb479384d91ba53b560e383e51d791c4e2678ed4802b00543894d6f888a35ba922c41b092948fe6f287811bd148ee0c392399f22183291bc4490f1548c62eb85f520823dd28cbc43903113cbe79784db09aa3c2a885c17923ce17048cb5101865e442a1d1c05707453ff621c9100813b3ff404e4f55886e3d528a0c43d228142de03990b6a45f12ac779434782fa0d1a770ceb71dc148b6232846d173548967e88b2ea44710f40c54b65a20a2d92910c82d0545487e2fb85f90bea2c12908c5f70bf2291a8d1c45f22613dbe0678f6ea29318042b845c58b8a468a72bc6810c61362672b92111b1203bc6fc4dd19ba213346e94f2f9e1e133c78b4f2b9e56133c797404b809612ca143c631050e45228cbc44b06e6465a8facddd23ea378a6e1cdc71b8213346e1521181d603b46be520f860e2dd20a1c1432185480e7cc90af1ed54196832850ea3ff006c00680c0a3c306f48ff47918bde1e428b3d1e1244111362269166a403020c0b651f38bba23ba8f0d245047a09046934f4b894e18b431187410add391672291e09193232434f4f3fa3e63cfc2678f4aa3ff070416051f5899a37828f9c4d509b63cd2602c5d90bae30128f7c6530d5d47b609b87271d5d47a62ee85d90bae2ae2025c04d009547962348b9a86d7112c1b551e392ce0c4c4b751698f522d1a770cec31dc208846e24e459c8a45a4114823f1b6145a67228db9044a375a888c61922213ade75b8db7043a36a275bc233044e3ada774c1bd1dd145568aa8903060a23fa8aac313061a260a46dc8db115142ee30e862b0d5d0bce32982f2957f176c2ee85d9157d29de2ed85d914ed14f6005800901cd14ce29e85329dd306fc1394ecf8ca212c275cc80303350dbe01f91be84770dbc8b442398ef20cf485d4237846e3b3c75c8223047608e2767c237048608b411c4eb99b4e08bc75a42379d723b3c10f823704713b3e77482211bad3ae67678eb9045636aa025c44b008e012c8aa51e1a3c23b6c77182431b5d47868f08dc7045a36fa8f0c22f04563c028efc64d0c920a1416182c1008647b28eec64d2151476e28a8a6f09f215c28ebc5db0bb2302a8cac44d02f23dfc8ca842aa3a7188430a8714986f176c2ec85d7186d468e2e6850e82d30e0c376816923453a967528dc502aa3a02270c08309c147362fa855aa2e3004c8b842d788d205cc16b51cb8c5a186c38d51b9860646e2080c17b020206a28e0c08715ed46e614082dca36f17ac2d3878c8da7083436982f8a33b456c19b915d109110663818418a2eb119c8bc4e598fee20ec21c810b1b320d742ea86fb0f190b5e7b38847109e065c16b839a874b10ac1d282f491a305e446846f9888e39621bdc37b0df123462f788d0a2a711948ba4e6d87be05b272fc6570e2d312672f8c4917b9397e380919c87733ee41dc4e5d9cda397c3b48e5c9cdb1db4736485da2a646dc31843bb8c6200440f64101820210aa1c2d1b907090ae600d83430571032e24081790ef2115406541018776040222dc45b10b91bc6378871aa37b180c7d651b98036005407351b799e2007c0734789917241d43c4410182021bd41a451b5866e04e62328138a36717ac7cb4a438872290a8d8c1c71665290e2f18a429c3f04c470f411b8bda114405d811aa357033c89951a18fbe03da8bbc46b22ed422e085908aa33b1bfc5ea519b917241d43c55191a0e200f400a8124a31746840cd5187a026079401f8d7a8f8711f43e15183828e44828c0c5ed14dd0b36166839a8de719f4379517d821e3dd28bcd1fb0e4a45d6403884b22b545be2cc816ea2bf11942368bfca2bb0a0421b87c0a2b70cdc1e89202a2b310ec3c1515787a20d72081c1030ba521761e6885c883310e420c8d8ea2a7007400b80e6873f0f441cf513b8e063dd2624c703189129562318a54a26f16248ce512b9f163662417c3370ffd1bde21c810b105e366228dc6f70a360d2271bc6ab05521e2a478c4671c6e1cb409b88f0868f1dec1a3842aa23b006c00680bea2330f441ac435f8df60d7a71bc5fb1c6d43b628386e6a117043c561508188e60ff424a50618b423a3220cc1130831412e22d846117f9411e2fe8c50a0371bb43a05003a242460425c4f738bd61e327a4cf8b03093bfe2378e5987ea1252717c70306b938ae33986309c4b1eac5664e21a19e1e2c2f58e0d8dda)) (q (ReplayFast.packedGroup 6 0x34942a0874b1a59232e13d8d21008231b467c8055043613548438637974e19743bb86890c6e34b48e985410ed2349213dccf904f6348c4658d270c72010463684cf0cda015410d903091970104636827b1a46133c67c821b037a09943268d0f198219bc4654cc18efa1dec15b86309197432469542b78eee1de44fd87a313fd09ee3be877b037a128c13d8d270c9a38aa13dccf900be010463681691a6219ac211841f078a128c10d84db04f619e4695903d00aa22ec40c81fb10da0b2c7c0427b8efa1dec0de863103b6232a0b4c77b0ef215b433e873e80bf010410d877b083e1de421183c300be099413d8c6d19f2349c66c8663056e34c466081691a4240f466f8d230cfa05743a485651a49337e3318055117620647ef90b11f8905a60208c6d04ca349c66080550efa174421485c90b8206f425086590de6348c843804118da09946938cc104361dec3bb8cdf1a5a05a40e98e5e99bf198c31b868882d3403c20b877708460bf40ae8d250a8205a2660c4db09aa3484691867d174d0ade020827b18da336402f82651a4e0adc3a68d2d05fa055466148cb8ef61ddc3a68e5f1a590ade02f826504f6349c67c821b19b2406440d8867008231b415b82b51a52325c4658d211982335626e853b1a4a150492f4cc18c6a33e466c9019103222ec4fac6630d11232e01486351195272e27684ac84f7017c132827b1396155c3ad827a93ab056c67149cb84ca01043ad8c76896f140463d427b80be0994211841f078601043bd877904f612dc4618c7e896f25b433e84b692db128c3be877b0ef206f431886570aae272c3a4856512d9272e3b38d7492db1dec2e487790b9e1d042b9455782b6338213dc423083e0f0c020827b0aad1a0e26a84db1a69155e3bd87790aae1d0463f455782b61dec3bc874119d109ee020827b18ca056c66a427b808209ec33b8c7f096f056c674427b80820da402f82650846107c1e187790d0609ec1c88c5d19c21d0c66e84d50c2a19743bd85c90eee173c2aa8571098221bc433876719ce1c542a0851f19b618e4822427b8cba0994020821b0b92173c0fe882110e6155c2aa857104f6010426084b709aa338492e81570a76132e2a18cca896f010463b8c5d099a055c63784b718b509ee66e815b18e1098e0ad8c7680bf010413d868b00bd09465cb87231735017e0de8423083e0f0c020827b0c9a017c3be877b174e18c42e485cf094615e4211841f078609441358263096b31fc6aa84cf1a8d098e3bc826307260e6466c426b98ca33f42678cfa84c7275439189ca84a317242e784a30af2108c20f83c30ef227244fa89ff0e5a34c4684839119d107e60fc8c751a96133c69e41f983f231bc2698d3483f3132c26c8c7080bf1dec3bc922880831dec20f877908460944131826700be07e466083c3096a230c0208423083e0f0c2e487790b9e15c43a14041807e105c211902512da196429d8fe10a860e0c0f6902512da150c7f08427082e337c020869b04d5337e3b38ccf02ae339a653ccf91a5633ac10b496d8846107c1e1896d099a336c690877b0eee1de43b387411a8a185438a81570a8a33124b6c423083e0f0c3bd87770ef2348c66e8157198e1d9c3a08d530c2a151438a44b583f2017c133903b096a25b4653875b1a45329e266875b1a4125b66aa84cd1a8d12d601f8659096921163b587531a61155e3bc874284d7415416241f9998209ac1318d1704ce349c242826b04a234041338d2719c20e4420f842704c600fc21183c321ae0bd468b8cb305a2105c24a8b9280bf09ac128826304ce07e468b821b108a20646938d0100be07de6608ce080bf017c45b8391042e35340fb92711ac507e64228fdf1032099c13182510436107c211896d19820f0c8338663207e49840fc805f21e6085c6578d2b1a4a42342868d2283f31dec2e487790b9e336465381f919d2140c66e857100c61d2410b867719c907e666f83930aae07e2930d03f0cc6498466c8ca724c633a41c98fc503f307e466e82d30a1a3392931d0251fa63372930c66321e6406469890251fa6348a833c251198221147ef8cd52076498c67e8061097d40ee01f90dc9f0323546574cff8ad21cfa675cd2300c633e2660c03f1fb52e563ad87591a4925b640c8cf51a1e419c66b87790eb6347c3b78d15204a15a4689896d0e852116133826304d61ddc4328b951a2e343c3b38d1d0cae1d6c68f876f1a2a3f8468888450c72147c2578545006e33025cac8bb10ca099c128826b043633fc6938d01172a353481d826b04a2086c13388bb19fe34044328b951a9a33ac1358d67172a35341288d0104361dec3bc82d31ac640741c58f80974f1df43bd81bd094219643184b9584d60944680826704c61df421385d10852172420f85c10b9e06f425192611a7e2e546b386f3204a195c0eb8d570a9a3594290902b0066327c81182f519660b445d34b9584d6094413182670946349c3be877b083e108c0de8721078a2e5431886570ea23592938c2d10a1a32ca5cacd010726109c20f8679172949862518d011a4e1df421385d10ef610a42e4841f0b82108c0de86590de618c46b383c50cf20e4c5cac2f71ac60b4c5ca4cff8efa174421485c90b8206f467f84a311ba196437992610ece1dbc3ad8d5f1fc235d2930cd3124c21d346928fe11a59237646e8cf91a42) (ReplayFast.packedGroup 6 0x3fea33dc77d0ef63f9c6898d23082e107c24a848513ad19a66a7877d0ef63264434829709da35444c98fe6877715642a181dd0052353c25f800304a6353431c824d1a261df43bd81bd03da0eec022867b193221a46a845438006093401481dd04a635341278d230082150a31bd039198d15660018253005207746a6824f1a4609c425f824d00821df43bb8559117a219c069815b0a3e058466e86af198e452c0ea8ffe8ab300a40ee800304a6353425f821b0aaf422436c8d50897b07740148003049a094c6a6824f1a46010425e8543a296132e3bd87770ece397c6a944bd83ba00a41388003049a344c0778c99008a03b4658824f1a4640340c7827a8747140c65b41dd837a000c1e08657049e093412981dd1a2e343c3b38d1c83bb06f400183c103b607740eb86570d0212fc25e8271049e094c10d84cb0746000c129824f04e206f41e08657097a1a040ee81db0996142e2ab8d268747142c66c8053074642242808d2a8a171d9c0ad8ce6899717042e78fbf0a9a142c2658d268a17132c69687651a49132e7ff88ca897f12f413880290006093c69a8d210d02056c0b28cdb1f7e34f225ec2710052000c12781bd0cb20f04691805f0c6d0f063be877b0946395a1bec427083e1d1c17d4029805209c6020800304a631dc127876b18d9017e001824f049a105c211805f0a7500a625d8003049e09341298041082e108c1be802909a6497429d8d5700bf15042a1838304e100a6001825306fa015c25d805f097a21d43e983c10052142c64f44bd80be2e9c32e904e80bf000c129837d049e349c02b84bb1a7e00bc1e087cd1fbe015c25f84bd0cd215546b3805f0aad0f06001824d04a6345c1278d27099603bc076816102b6327c6598ccb19c206842ac437d80060df45d3867f07821d9c3b7875b1abe1c746ba43c180060df45d3867f049e2e54698437d89aa198402b8003049e093410d875f06fa343c6908d2d0e9207640e9903d074700bc46087d1011203bc0768c970e8e32ba1bec75f00060f041d1837d1aba056c673875b1aea1f162b4804c86fb000c3a4837d074605840ad8cc919723eac3ad8cd28e931dec3bb8e5e87831d7c6a2816502c2056c69e8cc519b615143e2405f8ef61de433f83c10e9101363bd87790cfe1cfa001c05f00060134132875f1a0d0b963bd877900b909863bd877911850136020805f009a000c132875f18f9017633e85650e7d0136001805d009a135402a82e4809b017440c88bb1036219c001805f04360134164826519e6098401784db095e42242c88d5b0a02352a130cd450eca34f2069c63909b64112026c00300be09a4130826501a601345d38ff70dce140433b856d9aa61d346aa40d380be099402e881b10ce000c67980d309b61f6482240d38ebe351202ec0550006017c130821b01a6136c26a82651042076c02e8d111a6a085c2b6405d894201540de89f5207e085c66f850100b9337e3be85d1085217242e08d711aa21bcc660c74d1ae527d63be85d1085217242e08d131a3a1bcc3a68d1e904320841388d109043085c13887519a6a15b62808d4284e3403c0268427082e09c2069c05f0ef61ddc069821b00aa017c130800305920adc10b903f0cc607f41c590cd059615b43a88d71196e14346a988d519be339a3a8c75f000515b6679821b13e90ade132875f1a3909963bd877701a70dd472f405d8a0e32c2001c0d300be09a40208c771a02098468b821b00aa01746a685010a06358c6598667042e03b44108fd50fa2000a02ed0c900ba09946b140d380be09a40208c771a0201541308d1704360b2469f925d09b2355c2808d6305a6085c40e87db0a0632cc07680d30132327c15b8f1b19c10ade06a819502aa156466542718a163fdc16242658a0e32ca0b1c163199505a646f925c80bf09c4660816900be1df43bd8779037a099415b84a30c62195c6b287510ada1cfa3a8c7511acd0ade1388cc104ca2e9c68080410436353492e82b710e71dec3bc873f0e8215541c5887284cb099466082711a0205a402f821b0ef20adc33e8d4d19d21d0c1c5901d09a6167c6ab44cb9a9a010410d808924ba134c0b0853b0996355a674c56919c705946ab42b7998209c40b487571acd09c634581bd0c9a3354132816900be01043be877b174e18c413882b703f2338c3ab8d5499c71dec3bc8cfe856f1dec3bc82b70e7e15a431b42b799fa107c21183c51aaa0e4c4e4427184e2133c15b48739fca3faa138c21b0ef61de467d866d0eae351c39f87410aaa15a41c581f91f8a40cc8864265998205a402f8041037a31dc132864d19aa31c44398ba704e121ce632866d00c631a410d8427083e1de421186710cde0f1463f82f718f63fc41c982d31042094443990f484e333546388c650ef61de43ab8c7f04e233fc0fc42718cda018c10d877b0ef21cfc138874099ab1df43bd84a31c5533063b58168994f1df42e884290b9217046a38d3509461bca465c16502c2332238ec6590ef61ddc2a0871d06fa0584669463782ca352a13dc161198d05a602f8041043631b467c827b1a42232c69181691a622e9c33c8d2b0ce6349c31b88bb103221b42818cae972b1ddc3a68b951a5a15048e94637974e19cc6938cd50c6d232e13d8d21174e0104636821b0976232c69382650ce219bc6878d310a76329c4108873202e))) (q (q (ReplayFast.packedGroup 6 0x9ac68344ad8cc241ba026cfdf049a010400181bd0cae01342568d471fbe1df43bd89730c6219fc7e98cfa895b195c020877b0eee1c5428f84af0002423a254c0410006105c20f8d3d1a4a357432b82f1199200dc25681db1a2a125411f84851661076e00185d10b9217042e786e303b501860308d5d03b3195c0ec40618cc20f1402084a90d12013600182f10cae19841e2824d00821dec3bb84bd1a62348466180370e2a147c25788651fbe13247d5804d19b2155403084c08993198425d80410006107c3bc842319d633e4260822f0aaa31b425fc74321560f0a25ec003048608b425a809318c912d600182f1096a31fc62d8fab02ae317225ac00304d512a63b58d2c811f090c1168c7d011e341a1e2c24d022a01040018265078a35946ba866119e60f1c68384a911761a24117809318f912a61e38d0700c619843bd877910323f7c26085550e7e1d0c33b838b1ae23f14887822f1a3a40dc63e43c5849a04541e2875f1acd0f1e3bd87790cfe0ecc3a043c5808204541e2875f1a7e332c15388651fbe0f1c33f8fd31a010f1e3bd87790e7e1d042aa83b31fd634021e2c1150082000c3bd877905fe0dcc45386330c2a194c1fe873f07661554049875f1a7e31dc6b08d01005e21cc7f5822710de345c43382b5095a13b464f43bb967e2ce43828b1e86df00fc1b982ed02490936126811506dd076e6ac90e503b50c6e68b8d27082e107c3bb8779092a12141dd8b36849b0454126831a844b349c0018d1722ce08941358d0087772ccc3d28b3486fb0f141158fdc86df09940fd431b8eae349a129cc790dc631a2126c25304990bfe024831a84e334a41218c7884d700fc84e425384ca1c84422424d822a07ee3a9874b1ac9078e0b28d1483bb08ac82441d980061dec3bb82f103b1076e2768c9a822b0454372800300821ddc3bc81db00f2077433a867103c648f468f874b04ca34720f1c6710cea089c11e8d0919f21d2c1328d0683bb1934020877d0ef606f431880811219076e5a087a3167d045636f81db022a31e20edc64d0976000c2e885c9214a0dbc28741d9a4b61c5208acc6f0c7a193402080030dca1b6c6348c7b10d2315c6e58115215231fa08acc6f0b821ddc3bc85cf0f2a077431d83750aa6316c63e81150a4a3132020c003008201ac0ec864d059242a425a81db0e9631f413281dd8eae31b20edc06b059207740ec80410006193485484b5099e076c3a58d4483b701ac16481dd03b20104001864d214a42a425a8417083e0994372849503b5077603582c900820764001864d215212d43be877b0eee1de40de90a51aa21e540ee86750c62408436f8a391aa61e046a741dd80d60b2402081d90006193485484b518e242946a8879504d61b946a88427083e1de417b8d13044e416a0edc779099e350c6888d210f2a121411e8b3683b307640358041059249720ecc04100d60b24084c68318e21334637406b8006024a020c04100e601aa020c109010e010469f85c9094606f42e0877d0ba210a432c86f31ace07646ab81db0e9e35920edc00302c70bc40b141d98212021c0208d3f0cb206f42e484a30b821df42e884290de614ec2a08d650e96359a084c04109ba017602e853b0ea6172425181bd0b821df42e884290cb21bcc6af85410ebe35d202ec77b0ef234f404c805d1a8d02663ad874d1a4209946a2406b80820b246374041837a1dec3be84a300d618c433c865d0b9217042e884290de60f0402084db0c7212640018427083e1de40398c6518fe31ec262850305fe316416c805b013231a41148b170e462c7204cc1bb0dc631e434786b7119e234c45a88230dd207ec63e822d04ca31b2039c003203d01ae02084d709b6013e32b86530c7212642818099009e01cc03a806b18ba319463a8c7918fa3164331850118f61a3c16c810905ca31fa084c1bb0dd20e64309882303fd026630a85030cae194c31c84990952105c2e085cf099214040ec803f009201140f18c7518f231f462c8c7b18b6154c0c98c571f7e159432f868f0a4a13b404c8c5d18fe2ae45e78a0100b21ba4084861283b31854264865703b231d463e85650e9a31fa0ecc003012101060018087008205a680f8c76810f06f43268cd48083136425480031aae0104028805f19c20b946b390771a020e64213841f0a02140c6b182ff19660b640438b1480bf0b9420f84230792140c28082e500063384211815519960dcc1e3405185ca359c1328d650dd2190424c84a9000601cc7df85670f9e40a432e85031a02358c65981bb00aa0b64028838b03fe206c40e88b50fb61a3c6b08c67193e03a485340518b82173c7d985530b35010603c8003084e107c2118d270a1605a40398fbf0ace359c8148681216e140c6b18d0105fe32cc115839305b22c52014d07722123daa001c427083e108c020800304a60934127805100521a047b58ba703b2076c63b84d900be355a0edcf6b0d02109c20f842309b6135c02f8c7483b33dac3408427083e108c6378d3f09ba34f402fcf9f1f7e159467b402980a200a40018253008231c46a684dd09b6352c02f8d3480a300a4001824f04a607746918d4d00a2076c2654051897a12fc0018253005207746a68639049a344c1278d2304e200bc10d85590a860eec0ec86690cf6354484488c10fa202240ad804f00a233741be8cb10342) (ReplayFast.packedGroup 6 0x219c40c88cd056e099404c805318de31f402682a718ae022462d40998006025682f84d080a7099443380050c6a0104001805310da33ec683804d054e322c65e8089856a4952029c0050cbe1a3c02981bb045e01540fe838b10ce001431a8041011209941308d471aea12640e886fd116902461328005008202243af8c7d1aea446c1e38d068113099434281fa80ff00cc0028635006e010469a8d1318e201fc0448867117a446c67e83c704ca15b2044c0410006013464c82b501b2404c6a98373054e331a03fc65f0c6a010400184170846348c121903d117a219c0268c99007f0ad40618209202500ce039802b807e1ac400185d10b9246fc2874001805601cc01583010cbe001431a80410006109c20f800118de090434488bb103200cc6318cfa80670b4c86640018056001431a8041000621a4019807f18ae036463e800110ce22f484480990e9a0f1c63f40018082000c1538c5b05fe013c815874d000231fc4708f9518c901fe020863510d20c0434d80030482422445e886703a2147c03f80d9149203b41d18041054e02242818ca481130104001877706e60eea03fc0410006109c20b82c503ce328c1538c8706e6229a019c04106021a148b3908911762334015865f000a1a3c00180330d6e0b2c16984d118c900ce0018041000a42240158a4901da22ec466865f0d1e00ca029c503195100ce1808427083e1adc2818f9f05a61344654402b800a1ac431a8037008234d44348c990056422445e88bb10ce00cc63881d10a3e014c28f8041000603646a982a7198e0dcc85c40538082348c0ad8cdd00a6354c153863680a7000c178827a8067001431a8041000641ac0328069209900ae01b8005008218d469a88691932000c114824119fa09bc6384005806e00ac69a8d4f0dc6344c36f8d4d000a31c4019823f0452348c67e909f012a15b2019c00318ce326436f8d4d0dc6344c36c8d51000a31c4179828f007e010484488bf10720b548df8cb0800b000c6338c990dbe35343718d130082090407785570c72000c6338c990066010445e88c110ce1f5c3e88115095e0224147851f000a014c05b8cdd0302043403f8cc680570104001877d0ef606f42518087005634fc6b08c670ca61b8c64f83c10c62345c0198d010cba19e46b182d302d2089c077805501a2491a015c5010082000c04886e31ad205640ae815f05ca00aa0afc7791f8505766ac876503b235aa0acc6e30006407c63c8417084609c41178d0309a241dc171886a8123000c213841f0122318c001809919ea08bc80f82528133000c1148241203e3192048c0990122056408a8d6882b301040019089117a219c08a8159005e00cc63c91351941056608a86390082000c257815903d2079430a86571ad60a9c8158ccd1ab20dcc7df8d2913aa013a0acc0410006105c2e08049008a33340c9810d151d026601b81bd1a82194c04c8ca68123128c020877d0ba210a42e485c1037a02440ac92692112194c1e086f311ba35cc132874d1ae1056602090891a350246251877d0ba210a42e485c1037a024468c86530de61d4c68f4091917620640de80911ad2194c1e08d05207e140c65a4091917a219c31c84a30082000c3be84270ba21dec21484170b9217043bb81bd012219f43798f530cae07841628d6b226a31e4822851f0775024645f8839051e000c213841f0eee1de40ac82f7012234241698b1d16361e9c18b41598006109c20f8c628123109c20f82f7010e000c048877920b904563be877723dd03f63c08a1a812334043af876b1a0e099467c408f8f022cfa026c033139500de01b8769009a00dc2bd81150082000c2e085cf1a7e023c2a68d650a422ce2047c1151a7e013401b857b0082000c178925b1996148c59c404d806e0454001804d011e31dc0b18115011e34fc0268c77006e15ec02080030b821ddc2e7854d1aca14848218c2710ca3f7c80b815d1ace33847d38d01044e345c37187811ac1023e02680370af612ec3bd85c90ef2173c3b2875903b231f46ba822f04aa341a026c0370af6076401b857b022a17042e7854d011e01340fb815f1a4d01360488ccb009a0564670408f806e15ec2e785c10a9a00fc02080030cc233cc0478d4501fa42348138ce681fb0104437886721d6333c048876f1a590246001836e811f1d9401b404d807e000c8134037809a1d7c01b40619f261832026c24d022a359c6ab83c500061dec20f87790846013430a873f0e8215a467083c300c209ac63b406182b6349a026c24d022a359c1e28d271aae00dc001877d0ef6013402480610cfe1f146788ce10122098a030cd270082000c6808061012631da030c22b10e619dc6b188d91966056c670856901fa420a026cd271a7e1bec001877d0ef6105c2e084230b9e06f41c18553199607ac1aa8525002200fc590863118ee19fc1158d00806f0f1412681150082000c3bd841f0eee1de4211804d1a7e355c6938d651ace195c1788ccb0e2a00dc28f80611ac218f425788651fbe023c1128d0104563fac63b8555097d08960b084b4811f013408a83c51aca1ddc32b80611ac2000c69f8779011e345c8728c9f09da2d1c3d18b44811f0c0418d406180061b8c112831a809b0f1402686390ed63482026c3c50006018445e88bb10ce20647ef84a9009a34b46a2808f095a31f48558ce7116e)) (q (ReplayFast.packedGroup 6 0x270421c817124d612545058a3308b211bc8828775105e2742062c0c5238d03f67008dff1bfa0d4c14a8782818b03143d18a2c818b1e4c3ba847101b2270421c818102e202dc31180230c5a1ddc22480c512fa0c9477f849513a20d243a083cb01fa0cdc233872519a210ac2af8e58818b112406c89c1030202dc30d80230022007c10d81eb0652282c08a899b018a071c05a811f1bf90456355914681fb008c008811e811f1e8c04740d98696014a05bc0d9016e24fa06cc915020e186c31684a1094e014c018810f143217b42a9871708aa064c068c011003e475406040b78216014a04cc455032502561f890c480ab110c02a40899ba2135426d8f26810f17ac2a9407f866e0f4c393813880d71c941ee81f11ddd017e7658ebb044e36b202bc77702f217bc7bb4055867a0fc41c1404f867a0fc423783c2807303240cc40378dba031a019c10d247500b61908f8c800b0064008808d0942128c01b80390c36188c34680330942128c01b80391a6607e400c801104361b7c37286db012a001404c8509005a133c02b8ef31e823d0c336806a805b128c77a8f4d1e9e0154169866700bd001625084a3006e00e437280950db61b7c10d8033005a01fc12e8087090a02dc06884cf0c8a3d347a781cf052a1a3c409800510721dfc18e804f011200c2068c4a1094600dc01c807f04ba021c05b86e5012a121401686df043600cc7a0863f052a073c409883901060c7203fc037005a128425180390dca025436d86df043600cc06884cf00ae3bcc7a0807f1e85034625184a11e6a3bd47a68f4f00aa0a544598216816f0d2c25084a3006e00e437280950db61b7c01983cb090a0d4c1a880b7099e013c7a68f4f0efe1a3c00240b78c3618b42508f451d163d0438d85490e2e0a548678f9708a6263204cc033006e128c25087131dad025601980370946128478684cf1e29021e01980370946128479684cf1e5101fe31f8295223e085a019c4a1094600dc26980330eda374a019c03709a6136425184a100721b6c79d86e51e161b7c25084d30946136479c868f0c46186c316868d0436097413487611de23b4c79e8055052a00cc039c81b042d00e679f84d309ba136479b40378b3201fc3bf84a3094207e4311861b092e0064008801f00e637746f080870dbe1b9436d868d1ed237946e28de70c7a1a3c04a8dd5000a36a42848db7006e231435080bf1af9001631e8039052a232400240958d1e12846ee863d0946378430d849704ba09a46db8da9006e0a54462869e80ff01fc048ca2d0f621e8c4f2808fa4ca28ca03fc6230c3601fc3468593010d01fe2ca84a10c3618b42538ddd010e1b7c37286db01121c5c91f807f0f6a1ea42a689eb147216ec7e740898f5e1ed43d489eb14720fdc221926a810f128c25091f480ff286c2558a0e80e7128c2508d3318e501ae169805f9f52085a02ec2d11b6501460288a2680a7245401889c080a3440c2518f4b028e2592027c61b0c5a1c5c02789fb0f5e27e2027c0790946128426c8dd30ec63d42026c3ab21310106087810b152100fe590810d151900de46688190cca06ec03182d30f76085c0ff86b504361cac8548dea806718fc46388110d3e072c3bf834b0e2d00be6f18da9046a3712015cf2f1b8500a635d81b4800b0a5411881cc800700c45254001859200dc0008005000635340398c768007000c326808718e242940158d50800b0004002803700821df43bd85c10eee173c0de80291a6a353424c863d0c9a00bc31d8265198e154c6a982a70a4a219401980fd0c6100ce32e866f0ce219d46a88d5519fa1a3c37481bb0f7500be01b8d230c9a0104001877d0ef606f401786e50c62344c11e8972805f348c20f84230ce219d46aa837d19f900a60008087005e00cc693822b1a021a04014808702ca349a019c02f010e000469f82651aca00cc3b08d568067021c020800305ca01446b38ce100be41dc680839901022982017c001010e001402080030eee00bc132808f1ac900be0438d2719c6021c0208003083e1de4211850b1682159c46f8b3b216e359c3968b288053355c7df850a800300dc0008751000200a40178073096d00be01b806b18e100a601b8029005e09943af8d52805f00dc3b58d22805300040028041000600a413285011ae21ddc0178d05045e446c45e886703a21bfc59f402fa0ee0ecc6604029800200bc28086850082000c20f84231a56090c0198fbf00520f0c6728b29072a25b2017c0010a0200ba019c67d24dd00be695876f1ab5000600286350d0a0104001868f0cbe0004019807f00a600bc6888c691a1e459c24c808902b6335c0f187790ace2d044b888df167622d43948d1e805f0004029807f0066197c002804100061ddc3bc804f0112219c3af804d0af600fc1218b3f168201740178c6b0d3a2c3419787a7166101360028635006e01040de804d04861a2445d88190122351432b83c1194e077467d4091808200bc63581651aba195c0ed404d800634846928d2d10c60bc4661403f800a18d40208003082e108c690804d007e325a044c65f0d1e18d40208003117a233c344911b0486025467c404f800a18d40208c6d009e22f434487670eb61dbc63e84bd18e9013e63780050c6a01040018867009a315c872876f009d014e03f80330cbe001434786350082000c04888bd1176) (ReplayFast.packedGroup 6 0x110c07e84ad0c3a18bc0de8717094a0a5c25a82950ec6385225ac69b037a1d8c7c34297837a0a6414b87631d7912962528299052e3b2a256c00f003a02f2252ce17052a389a216c1bf037a38646bc82211c250e3e0e081c3027103f618c8f7f01fa0e3a211c2291b55017e02f84a51dca08846e643c59b7e088476d438f888e110c47c8917120a1ebc2f484a9071e456207ec3191efe111c221842d001e00840de801d017a12b4257811f084612d41e2892312d625fc4b3912d0bd2042c40088eb091e03f225ac4af037e06f4247827288470084007811f037e06f418884230102364410e8d92895f003c00b808c895b42ec221861d0c5e123c78187170ec63c8a254c9bd0e0228a2253c47308923dfa252c233043a36f2251c96b0226248a250c56b20c9125e396839e890b24940598932879f0f3c1f089c6822b0c8c08a445f82f21ddc22a8f7e8853020c8b74423930a042c49243c788f61eac4cf43c592ce02bc49143c38f6a1ebc4f3439f866e0e7a1e0c6a307823eb42dd85c71f2e105434c43c18822106c7cb85bf0d310eee1538fbc87571cdc18b43a3816602c454c4395950a1c945324393806229c205fc013001202fa1c1c57f1f990dfe2f3810d03b612ac3fe87fb1106223427885b50a510df68f582a086df177c7b643559eaa2012178c2f10f390d4e39b873104a90d262fc8f6e863b02bc0dc90e686370a0c05c80dd21590c5e3018798861f0dfc0cd41598bc6044c0ac42bb82661b02157c2af057610aa17fc39507223b9a179cea707263a6a178c6771f2e1a4412b42e581e23d740c542878bf23ae43064005800a0a1a171c00523290b5600291b6827b001409e42b7800a453215ac005233d0a9e0029164813b001404e4293800a3d4a0bfc00502fd09ee00290fe84e3001487d426b800a43e2132c0051f3909860028ff284bf00142d34257800a1e3a12ac0050c6100960028024848309a48ee40d18886034211ac77b0b821ddc2e787170e3219542a7406980d2097c8384209800208d41208c6083ef457442d41eb928e252c181894883c7185439f41dd8326153c2a880471e8d076e086818683971ddc09cc3190855021e22080b51f0501060e3829e807f010401f405780ae2d2c2c28b4880af16342c08b4e80a31ea43da8c0c804722344404005800a082401140338a8a437a00cc47503b9004623883211f09001601181f7000a0cbc00880570d5648dc0e58445050a0dd469c4005804609ac00c800504ad007e1988efe800b076c011826b04ca04e40f5800504c2183445587e721c224040cc8033003e22944ca4005804600642f985f70bf217d40f1825500a205ec043800484df10f4906426b80ae09960fb802284c711b4898426180321ea448e42578f52251212ac01913fd094e0b9877508da095a126c4750f3508fe2388f8e847b0a4c40a423185d601320f5c7770ef207ac01141e9884e07a2113c233043a08d46dc42259d6a3af41138da68413006410440958886025210bc58d006508263da87a913e107ee18881c71c2507e606783071c8107de00c81eb8f521ebc51c41e980020b02043c4a50942129c29a8533010d0426084925c83c717dc2fc896483c30004213841706420b020eec4490929076e2cb802283b317740cc41cfa41a043492041cd8c1a220c45740058b4200120e5c45302ca1aac8d991ca803f26ec4c39105125900662518019094a007c30386c90a1e3a3c7cd80e6833318347c88ffc82d3200c30641398bba176449a40d988d246aa068d1c50929015e7b486e321be3da435584550bde03440c981ab004603642be80570be604e48398004827324344c789f312aa1c7c4d540d9a1be3da435584550bde03440c982fd0356015c311861b003200443169063000a036477f808b121a25cc8108597010200ba06cc61b0c5a418c0028377020e17cc4e489b912aa02462cb8642811f000452740538bc644ea011c053069602440118011003e023c2f784551ed2437c35580c1032604942a2800513f1023e48a8053127e023c21c89e501b20f8c09c885b0fce4494505416588a61aac3c5415d88a639ca0adc1c7061e3af20accd8f1df214aa09cc93f011e27942438301127e023c4f280910c52188c30d80110c5a007c48a830d227226c48cc828308a61aac05f82c4811302247958dd681b31174230845f136228cc365895c818b369c05bc4931b49023e06c81810046004408f81590272023c06280d9138202dc4e8833702b502de4e080b70c46186c00c801107ea25f40f5821502ba05947428e7f043a39e20b2c61b0c5a1c5c38d81638bd6057e35590ce82b7023c1e580d9138210e405b815b02ba0d720adc83f11ca210c7b180d9138202dc0ae815b1b42366451685d5219d056e0ac80d9138210e434d86ab145a17a43c141598272023c1e580c5136203644e08439030205c405b861b004600444cd81ed050205641fa811f13a20cdc231815b02ba0d7441d8843109e3d8c2d48cbf052606320aec4a1094e1bec3808703145a021c50c415b997621441ac41598c3600440f6899b1362270405b802312fa071c181811f1ced023e0478139860203144d880d9138210e405b8331065e25f448a899b14161ee405785e720a1023e0478a2d0892036409c86ab0f16433c2f591ca8273266c06289b10502023c516844901b2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12e767804a800b0adc00242f1885e116a163c3df1ad90a661ef913684db00048f3423f887e4542042c0b3010908ee000823a844711bc37c421d88ca456a0fbc603034f112423a82f11f9d04562298114834707040e1877908ea10aa0cfc66b11ad061e0df81bd044a08741198db0822b1aac8f040a388a60452037c06f00f3114c0e081bd0d560b1c7b480a280df003c00e80c10eee01bc0d38078824f1b8c8674079836a061c03c806f037e06f40db845f029611e40938279090a437a0c3c1b700de0ccc84d845e824f1b847b4411f891a072a03cc06f037e003c00b802100f209b4093823f020e0a640c38031132e26f408f80b308be116424689e1036a0f8c23c81a308fa383c70d8c95192644e44e689ad072e07da0c3c3010bb20c5407c87e10fca1f9c42f8187033e06dc1118924833f117c22c848d036a120417a819f07da44e217ac2f513150c561cc80b308be12340da898b09020bd63d6899e8533049c0378a07066206dc4ec81b508be12043d68a10847f049c007801700de09b403c83010132052c1cc80f907321f843f38299047e26f44c290e712550a66503893313221774911423f8fc21f9c0d98925036e24ec111c44908ae08fc48f892903f317e438f41b388724492093c00f002e01bc1368079060241c404c814b0732049c491897912d6177421c83ac824f003c00b826d20e202648138777024e069e224848d071d049e0df81c3037a0ccc80380e71c36385411186e51c59039e1e789b707aa26d2037c00f002e039c045806e8133070c0de907c80df039c0358315001e00840de806f0bde17ac1cc81b3085a259c4bb81a7089e1e1c09384a303f101be073806b062a06fc0e081bd00de02641cc81b31bfe384c216897912de259c4ba892323e603240d38411089e0bd44b5896906a20a620d3c1ad095101be073806b062a06fc0de84a7036e06d422f8481034e12a4216900101d236bc6d2821f00dd12a64bc896f0f5a260218ad1e3062a0c444c544a780d606dc035920b08bd01be00b80e720e201ba242c37707f50e661cc848480df0ffc03744a582163802247c5310a39115e0bd8777094d0f1e23c8512875f0b1c37182be875b0e64926818a873302bc05889908707020c27242f38f561ec451a42e3860a121a0d6c17b03590b7e0988382852b039c48887b505290a6622e9140852b039c0358908825f02bc0c240e7825e039c3da8030835b1de42408f7e825f039c03589e1001e070400b801d036e06d43d489ed0ef2120417140e781ce12d403583fa81fb1ed43d88a2881cf12d41f980fd025e01ac4c58017003a06b422c8479075e11ec23b895101ce27b44d380cf22ee0c1c1408e5b101220dc3ca82de835b01ac22f89e70f46469c4f6412f80d626dc4c58319037e003c0e08021038606f400e80bd125e06b408f80af0216123c23c8dfd1bfe10ac14a830708ae381c4d3878505ee382c36b875f1c0903f625a83f3043604bc07e41fd869a45720fcce771bfe0a64741412f8f6a1eac7478a2e81fb03f48aa8477073103f603581ad01fa117c3d887ab234e28d207ec3cb002e007422c83ad075e11ec23b83c72272039c42c885b1ece04bc72d80fd019e0bca097c47708f60bcc00b801d08ee039c23d8459071606fc3d589c312c205cc8d180cf03f232ac726812f22ba19ac0fe86eb103e228c3974399837e07046a442ff890e1ed48bd42f38f5626ca0f5c7110241067e3d489ec829717bc04c40fd8f562582035c4a9094a03f4238846f08ea11cc3128017004218bc3a0806b133e25844d9819f029606fc17983f7097a26020cfc307123101ae31780fd08ea11bc312874109521294238847308b206fc00b802100d60fdc0a582ff03d617fc1cc89690e4a04c475082d105a6067a1ccc1bf037a1c940988e99043a3a8217fc2ff0e4a0e6225ec1f102623a6a1ccc1bf1dce3a9c0f8813112950bfe4a3872502623a9a035c62f01fa11d423786250e8212a423981bf00d612f4179c4bf05fe0bcc75142ff87320bfc76d44bf9e120bfc75344bd802e00840a5406b81fa18bc23a846f0c4a1d042548471037e12d425f84bd00d6259a25fc1bf037a25a439283dd1dde087476844bd86060c1c47e44a9895203f225ac4af1dd112a623784750952274a252c0fd08e612d4238894b129212944a6846f0042005c0a584bd060e23ea25ec47308de253c1e88475037e122c76d86251d463c1c1cc901b1e1112d625a80fd08ea11c44cf846f13a611cc00b8021029604c40fcc9b3002e007407381f9123112d625280fd08e212d401080fd08de005c239814b08e20074073847508b218943178741097a26244da8907060e033c1f4848b1ca912f60df84bd019e12fc1839179130912fe7268e5b0732390225ec77502e6241447f8725233912d64c1846f08e226944d1877502e611cc00b8021029604c425a880506cd12d62378471134a0f4419b843708b220f43e08f5b09163a8a254c7a91399129625280fd0df611d420884a90f1a17ac3d489c30e062872254c6fb137a1c0c7b98a14894b03f423a84a90f5e129207ec0fd0ef212d425bc7af0f4628ba25ac0fd0eee1de4256ca350f5228a2252c7a91469123e057810b190d0a5e4c087a512f103f60e081c301fa112409c40fd81fa07040e1848f027103f607e899d0f5e265a07ec38f088e) (ReplayFast.packedGroup 6 0x273c182852707b2224c43082fe804709ec14a82b50f6a008c0e68353071d07362f68a3713de3da486f81ab02be1a6c4b18a13134205cc2fc891b0bb2126424f849d016607342b185450a9634ea011c295056a126424f849d06ca28dc50f8f6921be175c34d86fb0046284a1b2c7b5056a0d941c7d26513d10d9613d82b705290d4e7b490df0d4601ac1a8c6c307550bce286857884f7003c15a8a25144609ec3da89de84f70a542f7827a856b1ebc51892650f62278a14ac93d052a24c493287a912850a563da893c839b176424c849d039a052a131c5db0bca2822030c06106a6285a030c5d70bb2280a007c06104c60a5409982b5126e0bcc007893085e70e3415ac263052a0ad41798263052a06d415ac13306c90a561318061052a0ad41a8836583561ea4932896286a3018413182b5036a0bce3da82f313d21e9474789ee85e7032c3d489ee856b0a5449b800f0f6a24c2007c9210f52250c305800f0f5e2502007c5eb001d0a5624d849f0bea157444d880d02e60ad40cd840b052a17542ec85db06ce284c4ed8a0d04f7181c0074263927a098c518827b1d1e256a13dc5fd04f6226c406891322c23e6c4d742638bf6127c24d87230f56156c4f1889b03562034131895a80c30d94030838f127a256c1a882f3145606ac3d389e285e7147c1794265873209921a8c38f00c2147c2aa839306a6126424f8351111214a41dec10f077d0e4e24c859b1a6d0e3e03085d70bf6127c24d860d1152225439191cc839b02a40e684f080c30d941c78943127a175c2fa83651242127c24d912f0e4201848e6438f871e0ef41e28a3112c61ecc1c943c59d1e256c3d9926512a50f0e0d589e2877f26fc0188912877b257c51581ab0f6a27a21ddc1f107410e3e24c849f071e17d42eb90410a4e0e6637d90de872706ac4f7438f9462032c4ad432d821e0cb21b2c49f093a05cc2fe813304f6226c44c880d0336102c44f85d706a7177c5044351893e12743ba85fb10a90d0e2778887134109e613c849304ed0a5624f849b05290cb6381826485e7450c86f42f18fea21ea16ac4990936138215bd0df1ed2193c35181a31fd9008e27780230a4d0ad62fe827b1f96468a153c13705e105663818158852f21843e58f59090d0a560f588970ab90a4e0b9849f093a16e4406819a84f7127c24d81330ab909c604083e502dd09ae2218fe884cb14b42d2852e84bf0d943da83650f5e1ea460e423b855a08ea12bc03114d509560188a828473020407cc16d0fe203e211bc20f0e22463a112ca6b0f622a0a10fc28308260d0c1608151008a00720fbc5ed00de154a0f5c49d093e214a0e1c0b305020c1c8dd823e83830e4c5e441bf837e042c0878ab0837f2a7c0868bc6834f193c3498020801f003c0d341bd801e07da0d6c00f0775068e0078352800b003c0024187801e0b520bfc00f06a104f6007813c823f003c15b4115801e0ad207ec00f054d039e0078292817b003c0bf4099801e09ea045c00f04e101e6007826a80df003c132406b801e097a012c00f04ad00860078254803b003c0124017877e1e32007c4af001e007408a806b00de005c0df81bd124e24241f5818700de242400b821b038210041ff87ab089e08e448c401d801e03f403584450632068c00e40178042003c00b8295022a03f2010c00f002e0a542228319034601e400ec4b70959005e00b806f11f9005e4bf811f12fe003c03584450632068c14b400f801e0f0c00b83290042089200bc00f1f36003c01083290779003e04c91a9003a0cb405e832f004206fc0078017037a022c1ff86e5046e1ec44bf40bd81320074196832f004218ac312861d037e18bc48489a712de271c0f880bd07ba112c0d6885d12a2033c1ff8e4e817b039c4db89e70c3a06fc317871707f21c047764099803a0cbc01082f3044a279a00ec1bf001e005c0de81eb09260074198809901161b9411b401d801e07ac248848d092606fc00b81bd066202f400e8f7f0116317a05ec3c300420a5c4bf401d83d60cc4007801d017a124c0e180210dc606fc1cc8c8b071e325c650821f12fe259c34e8974878707ac24881a30b961b247e741eb804207ac8b183bd85e6279a0f5c02103d6089617987a313d907ae8518e8f0f6225420e1c021122e070c48487b31221070e0108917091a12443d189190346172c8d24099804225fc0e18099052d070e010897f023f25bc3d98978813305e422381a2804301bc010848d0449008608f806f06020c9c198832d11fe0ef41e58301023e0c9c198845f00de0cb447f83bd001e00840e181bd0786026422781eb07010f0e48483e312090ef603789091206117422f88f92282243a08fc3bd0382070c08f83bd0eee44547bf83c303690ef61de806f11fa003c0de801d0922114c2278455121223fc05e890511f20f840e38e15016a243a1e1c47d00f20cca1dec06f0926089648487b5122103f61e180fd13c1061e0df81bd044a061c1e24071864201c21dbc3bd076e10aa1e7c37521090f361a1810482a30c8c7be400d88aa1e42004c00d001205420c3c301030d0abe00082ae85bf119416f41db8bc6076a043c5e7010d014e089805281cf039c1e643ad888a484a1abc649201500d61ab803483d3105c0f443a5800233ba1c7c00119110d463bb88d0862b11dc1d242f5884a45ca15cc17d0571)) (q (ReplayFast.packedGroup 6 0x3c22481270afa0f3c194841702be47fc203814d031e05e43bb8eff0896027c060803b0b3e115a22cc20504ed115e19486a30dbe09dc102827b05c23a92093c41708260bd42f7815f001e47fc203814d031e433c86f81790562049c0a986e30b3e3fbc752412788921ddc1988eff024e112e24583f70c1d049e22483311dfe00643a1859f0895003e17a84130bde433c35186a721be057c224825902960bf409383290afa0ddc7dd800f07fa024422c8bd9169e2e1422b8c3a88b30ca43d48b87187a165c4ac4457838e02cc709409181fa1b52007c2f50296104c86f8449024e15f41bb8329020e105c77f800f24ca0e4a007c2f5082611241948eff001e499421f87a917b602445fc443f8f522c12093c41704b2049c216843f243e1ea45828b5106862ee2225c6df0eb9049e17a81270826105c22482591dfe10b422580310725112e17a84130892052c0938eff21be17bc0af90cf1f7610b43a1836d0d4605e43bb82590dbe1d74245842b051a45b400580130b2e02346c4412788260bd42f78126887f31445a78b03176e17fc1a1442da4ca104a20fc58d16fd10760408b0e872731445ec8b0322ea2fda07fc39315a1006e00d80ff0911045e7e482708067045c019806e882f06ac20942e18b2e0b82209c1b70826304c0da8c3b04b200c45ec82f5019631442308417240e2e1418980b307c644e442f87e51b9e30aa20bc2f5019631442308c3b04b200c45ec8bb7082e2e1405983e32272216c416925321b5105e8ea82f4882706dc3da82f50bde057412c8c0716e2104c57781f9173e3e6c205441385ea032c205c7a9182d0ffe2eb85d91865007605d801c87f3043c0b543dd8e06043c7d743d98bba176455d43d581020f940b643d3819606d20c5c4390315003e2f990d3243d001e003800e84a32ee43928250878b30f43928bec87871dec7da400f801e2282003c00f000d0efe00787bc87330c643238445075a0a0c27b80110d4a097433a917f00421dec026437f85020c1c15043799eba03ca11fc307050208fa1b2c0b10b1e0dfa182c12d06f203ca17ac365189e0c141cc8c130f4e3a3c628413d88f2430c17a813d0ba2109c74e4365877e0c141b283988783118c1cf43659d1e0d921dfc399060a0efa17ac13d05ea13ac74e43bf982a1eb47478c52877b1ea46294399860a06d21b2c7a50f66305a182c365060a499462843939656015c232838f82620a1a1b3c311038e36921b2c7af060a49946294343819e11a4040830b22650c26366801081a3074c7bd818f01a10c163d487a3189d0bfe17f8b5b06222c5a17fc30706162c3a179cad9060e2b8216acb69060e2e5a10fc0e7043d0b362f7815e852b1b8c7b44265900a201c3e0884b0599098e0f883d506123b6a12cca7f04c609649328a8084c71ed453442598f5229fa0d3d1531fa100ce13090ac801f098c3d4800f04ca069c019829514260bcc91b90cf0bd60b5450f8259138a1c2408f42958d92003e0199265001e098c01982650bba126424f849b0f52165c50982f3246e433c37d85eb143e0a542939101111e1a1443c84df13f90bce00782630bba126424e869b0d560d0a16ac2630f52162c50f4295801e098c2ee8499093e284c50f89a10a4e0a4e77c9104834f00cc30a8617034e099413dc449030d069e13181a70b161ea41498032834f099430b86150066098c22481a7030e01e43d4827b0527499450f427b84c61ea4019825924ca2712132c2650f5e098a132c03304c61ea49328a36834f1a9c91b403384c600cc0d387a9234e27ba0d3c7b504c500ce13187b5083e107420882630f521ebc4f789e9090211fc4a989a904ca00cc2c185eb13be1e347cb8a6f0d921c1c1d581a684cb003c13185f90bba18344548f670692242a131c00f1226098c2f38a0884c7003c01889bf1b32042c3fd87ef07d210a44fb4259801e127c0ac420f866e0f4c20c41eb8d7a0f02011c7a10a2a182c179907a801f008c007859913ed07363028099035100ce2c589dc8047165c007c0230f52008c14a800f144200cc1f483be806700cc12c40e98a2a17b4388820f023a35fc2264033839a256c0198a17077a0992019c1cd12b6244c01889bf006645d44e740338066244c0e6895b08da17fc0b98775093e1274074826310aa07ac1498877100a05548bb89af113a25ec4fb849909361a1c27142638bda244c28a817904f6154c4fb851504c628ac3bb82d50c0229bc274887700d63d9c39e84c506ce04ac2bc427b8bda111c0c98515008e09ec7a38550856b1cf4035427b8a82003413d40e9806617b448981cd12b605e424c849b01d2098c5158777001a1c1c3868a6f09d2008439e84c520da15047444033839a256c0838033122603a60b987750bfe07ac402812d093a127c42a87eb02de21f424c80e909e22822019c107039a256c2ff8265142e04744df8643139e17b40bc826314561ddc3008a6f09d601bc0a484c700663a7a13dc7a3145509962ff81730eea126413d8a2b04ca17fc44488931ece1fd47e8816f139e244c8bb8081135e22744bd427b893e12742f090ef0932127c2f0852884b31eac4f141cd8f560f0a030c2590af1008e14a800f056a008c5158a2100c228c2006c14b0bde363400640618bde06f44f186030932127c8ea835321a601844cc90df1f62285c4d784310df6) (ReplayFast.packedGroup 6 0x1ee02e834507b211140028d39035e122c8579081014e077c36c82c280bb1b6c1ec8445068a3bfc00280bb017e1b147d29265223a02a411e8d390c020c6428084fb0db241a40f4836d038a075c15682c9023e14642e985d5035e07a42228eff04360f2c2aa8473035210ac1e68101089604ac19a857b0b42059428f805d0056480416287ef115a18342fb8a9d0dee2e4202ec45b01f2017403d816d0fda1f9c3d782d480f701ec07681d101a618e443288671fbe22f484786891cd619ac72841d19ce2394c73481d11cdd017620d80ed00b9106e732874b1ccd03e620d80f900f6107c069863910ca219c7ef88bd211e1a2478c866b1dbd107e7718f171e3e3c840e8c66b098240d40e8441b9b823b747898f0b1e1e3c4403d866b098240bc88d42c5858a106c20f82d11b1613346c3441f9b6a13346dc441b81da136c2678e68858b0b1402e8d84858b03b473184d51cc102ee002834507b21b6422282c50586106c0ea80a7035d001636d800507b20b34932834503560c6401f81d3083e02ec28084fb0db2024c0f491810b2e12cc2d0816908b6020c8fa441f800a0d1418c84fb0db2024c0f4918104eb165c2d08d88800b1b6c00241d38bb617643d48c42800b0f641a281ab059a499401f84451dfe1b1430083190d6209d400081d703a6001428084fb0a32460425a85a10e4215ba13ac3d9068a108c2228eff0d8a0c6413a83f70db202ec2228eff0d8a0b3430081e9058213ec20d918103221c6425985d30cb6107a211c3d9068a0c6436c842288c317e43d48460896b17e461b859702d21834454846111da11b43cb4423888a0b3493281e9058a0b0c27d841b230212542d08267084636221a2c32f07b1087e7cb878b0bd643a209cc20b043e04e2016c32105061114016421f868a083410f44af98722f5c0d98ac487531ddc257402187520082257c5eb14dd085e2ee8216895b1ea45a640a7a18604fc0e684eb014d12a63238890894f068429e844511aa4874036826b246a3fec76c44a389a248ac2ba449fa15e47dc0e6449d83aa486a1c1c5950705126e62181b317c100ce0198192893305240a043cd820210b42b74141a15e06bc00e818f02820f32244caa317a602c40ed8aa286db09dc92b8fa485e7099c1b682c2805b00b417982c0890b0cac69c4071a30601c223fd0d9057d11d685781ae8433181410c92030add11865cd81a71721089e040822688bf2c743d28b1a884716342ca8c290f4a309a1a4cf99218e3ccc10890d123f105a62fc8169069108261048c76844f3c7411384231b45116e5d687a51755115e5a087a5167d10fe919906a885b173c28d842a883f146428d8021a386008220ec7af1815105e3d78af287b30f641ffc6ab1ed206da1ecd16304bd0f3e3d78ba2878b0cdc0859156822f043c2c681170c190e4e30190d286db00ec142404b8962195402542ff821a30e217ec53b0585054622985bd0a321e340a88f9685e701147fa42d598422ad40d98bca84c305f447341e1947628f40858a5a814f051404c8261014d00f601e814a8307002c092814a817317148a4401d817200720a8c6ad0e35049e35581508147175c05140ff85060c8c15f40a38bb230e204fc04d041a039c0f040578f521ebc543403f8f521ebc585401981fe0bd4209815f0bd6170c0b2832f0d5611243bb8473092a006414180a3040e10ac32b86f0803309640078413065e0bd40af85eb085a112400c8eff013e02541ec803f00ae0c2c3d48bb880af2d442fb8056807f09640078413065e0bd40af85eb085a112400c8eff013e02540918473092a0f2c170859d1d0200fc09380b1030630cc04081ce824f003c17a841302be17ac1978019012a112477f81230b3a0b84740803f04b2388c05f906b0102371200cc42d05ea104c0af85eb05c2112400783d904b2027c1288019047a1ea40934019803218342fb8c4717f2083c5ed42518f5230f202bc05703322c8a11ec32b03cf0fdc69c4127987a2d440588c4717f204342c6808103b60f6c92040ff801e06ba04fc7a91591006645587e703661ea45ed400f801e0bd420985ef219e1a8c35390df02be105c12c801905fe03fc0938153013e024411e83110f522e1a04fc44905fe15f40f383fd114a167436f809e824f096420982f50bde057c00780ff21be112417f857d03ce11c418090cf0d461a9c20b81790eee052c7dd8377024e0ff4048814d0b2e0c0412c8d891f723adc11ec7a916a1053602683c3017a0bda093c37720e246447b280650e0e02f417c4019801e0c0417a8413082e112477f814f003215f41fb842d0726167c2cb843f024e1ea45fc41278e8611940988eaf050e17641e240ef8dbe09e200cc41705ea104c224800f06023bfc0a785ef219e1a8c86f815f02f21ddc12c82f305aa11941ef813101de47fc15891af0896390c00c80cf0e86094475640ef843617bc0bc84490eee052c083854b05fa3eec1b6812709160fdc00d842b051a45b400580a5024a14e42e985f3231603b40778df2824f3aac7078e951d5216642c8823c813f027c07fcb4f06222e1204fc30107fe03fc188841d083e00ba007c2f50826437c2f790cf02be105c2248259001e063c20391ff029a049c194857d079e027c0a9845700622f645a78b85038e3e2222bc3290b3e165c752409f85ea104c86f85ef219e))) (q (q (ReplayFast.packedGroup 6 0x18415a800c813f032c0db406d96ca2a92024c44f0e1e1e2a022c0050f6a012403683070f5200f402283ce80db1ea403640778b2a02746e7406d800a1ed4024806d00ee01142cb81b701663da434d809d1b9e300a04ec5d90fc21f9443f88af09ea16bc306407784be0f3c74781f9082d01b68b1805080932dbc5ac85970bb205a43d48ad71d1e2dd2022c3d3036d00f69078ba48077007486e403583da0124022814a803b00ec01e40118c020ea46cf400587b201b41908445050600141c980111dfe025471b8056802301b41c983d906320c842228471092a0a0c3669207002206bc00e8035230a188403b83fc81370a0c09c4023828e1cec011406d87b201b40b1800524ca015a036c09b07b2001404f8005013a0f64197809500ba0c6404d844508e606ac036849500ae1aac0b2807b06ee0b0c8d687a9014f296453e8a4114ce293408681f11b2639ec1198e74813b026c1ec8005013a027e0d782cd00ad027604d83d9065e001422286050356015c355816502a2087c2d0809d1dfe051c23a90210ae21434880409d800a0f6419784450356048c2cb81e10136015c0b285a11d02054430281952102383410d8e8d0ade15cc7cc88d51cfa067c71f406da18e01b204dd26507b101ee13683750f1501b68579123093d017e3be8fa280bb0cac2228fc6800b01741ec800506420c642228471075a017c01a8393050601b40d7807707fa027c1ec8309000901de16683ad08e20c8414184450d5200ac88591fd017a039c07f809d00220e6419f868120aa0424618406d87862ecc1fe405f87b2111400283ad08e201740d78309003b3274141824f040603fc18f801d068e039a02ed207000900d614192330069010e1048c68806b0a0c21f847e8067084c79986750dcd001604d8033006a06bc1ec8345012a001485a82cd01f200fc0e985f90b2e0d0c02e81310f522e6a019c09b012600d40d7834506320f6400290b5088a180401980c90a7a0b3407c803f03a617e4281804308de02fc24a805f0b2e15d4306873d004222bc04080e70fca1b9c07980a90951017e03683a700f60abc91a4043a18e0ff472286df1b3635ba019c09b012600d40d7834507b2001485a8445059a010c01f805f08de12540539097076601dc0a08032814f0f642228149093200ca04dc035035e0d141ec844501360fdc92280d081370f6422283451dfe00d40d78005216a0b3401f81d3014e0e1430085030aea1c842cb809a814f00d41ec8005216a06bc166803f03a611141a28eff01de0ba430080b9098e023483c90690236064c2d085970b7a029c2b940ef87b2001485a8035035e0b3401f8445068a3bfc021805f80be02e60e980b9212e15ec053c721013705a4230405f83a604ac2cb805d82d248b414340438c02131c26284f90066064400e82610ef6039c0f4403384ea17b408d8032806b010c05381a107b211141a28473092a06ac3028005216a024c25180350a0604142ba805d044e440407c405d8dbe477c8544035814e068430280430946024c06483d9088a0d142398495079606ac0ca8319000a42d4147855521020e2c2818575017e0da439e802101ce07a437390090c9212a4120827f02ca02a47fa8abf01f2009c02f80810f5203cc3f288af0fc61fbc3f08597027e18340b785af01f6026c09d87e910220efc01a81bb1b45010e05383d9088a0d1423984950356001485a8eff047a010c02e826700ca1aac55f9069023e0eba021c3d90356111411e83451dfe029c0d08473092a0f2c3028005216a040455f8597008609fc20685030aea44a407781c50f521ebc5f086f7159d040685a815f02ca058c2de85a11c1a15ca07cc7a90f5e2d5a053c3d908e642bc2228345092a06ac18c8005216a040484080930f5242bc30281a9028a084409583cb0b2e04fc3f687e702d6229407c80a7015208e418587af177d029e05381df05861b7c11340f9952a2d5c07c912c82d7165c1e585a11b1202a411d816b1d6e08e20b5d169152a2d341b28b40827f165c0b6920101022d02080c3d908e618140d490af088a0d1424a81ab000a42d411e810105e63f6c355849d157e047e2cb811e82030f6400283450356111423984950c0a06a411e812b07960c6409f91e9020217dc2cb860d115a1fbc0b59201037d04fe1ec8005068a06ac2228473092a42bc11e90b502c62afc2cb804304fe04fc3738269058104fe28a84730c0a06a409f90af0632111489f81990ace490c28785d109d6112c0e6855303aa15dc1d7419988e618140d482191b120af40774101835611142398495215e18140d4812b079642d42cb810102be44049218685097606641c182f1249d06665e68beb156e083c61441018b4206ac8f484730c0a06a485784450be2010c13f842d043203bc0008101094103be22280ef0581008639a873d0041047e13f8042820b077c1b18373020a045207cd16901621ea454a40d39fa22e6a05fc46f0ef61cd4253857481771ebc621407b9fae3fec15f405d80ca111491a81ab05e5010e3d487af17c22ffc5678bbf03323ff419b846302e210e42d887fe800b141c002402b83d211148b58494800b1b6c02e80930a0201741a283d9088a001469c831900f602fc0a0834907fa499435f86c50db202ec16082850842010c023838700f2089c22b802b058a117a05dc48b0475) (ReplayFast.packedGroup 6 0x437c7b485ef01661a6c351809d228a04fc0f480ff00d616840a0409b81de0114890812b0d9a0394002839308fa0654165832903563e8425c80c3082a12541e587a90326165c11b81ed0b4238d46fc861111a61f7406a809b1b1108de2cb81d1039a015c61891051162480210cc3d107f1085e1ef8437066e043c71741ed865205ec2f5805f03da12e2109c6510caa48da020c311008103be0228393036a011407780050bb200fc22481af0afa3da486f83cb0d361a9c35186fb040e082405987a90b2e02748a28ad5003e0fdc5768ae9006a0cdc21b82111602043c1ae88411086220c442925084131ea452342078f522b72077c0451f3603bc0da41e9864e1b1c782413f8f6a2cda08bc7a90f6a2dd2077c207008a0c642fc80050bb203bc22481af0afa3da486f869b0d4e1a8c08b80b30f5204fc10483f7006a08442cb860d115222ac7b3887f11163f4427a8bf503d22f0a108c32908e201ac0f686c70d1609dc17c82f700cb0194811828900de052a104c0b30bf217642cb860d013a22a48a28f67244904fe05981af1ed21a8c353869b21be11242be8777065211c42fc85d904460fc40a684210072165c306809d1156451443f888b164e2d340f484f480730f2c23885f900d607b401c873d0792201c09587ef027d045e0d78f690d461a9c224857d0eee0ca423885f9000a17643d485970c1a22a47b38fd116da088c1f8814d16262d8c210811700722e0a077c0450652081c00285d903a206bc10487a901de074a104c5f90bb2088c07c91450fca22bc2cb860c83a31ea40e84207836a01142ec832908e217e400280570eee112418c81af0afa3da486f86a70d461bec0fc87a90b2e183445488ab1ece20f47e88a6707ea02540a68a4d14be10848598039021e29f20fcc7a914a506ee0dd81ae80730ca4238827b03da1b1c39e83c905f204ac01c41ed914a09ec106820507f9026e12d80928003000404d40d181a22aba0f4c5b507b907863d48ace83bf1aac10341499b3244145b140f587e20522069c46303e246e2022c04524ca03d40ec85d901a507663d48bb081a703d402281a3089200143d48a590b2e2d7c05981d9153a06ac7b48ae50d3617e404e860d228a22a458e8f67003e034a0ecc0b30892441408287fd0fce2ed444188ab0bd618347cb85af1bdd068e3d787a9177d03d6022926501ea1764002813b008a068c18381d90356168c3d48afd01b2020c61141a38bb21ea40d141dd8f52028a0ecc5d90bba067e3d48ac082771ea45be41058162043410b81db0b5e16b43fe87fb1106223408240f5808a499407a410589ea067c29540f58f52001407a8b7d14f20774022859705020c1c0b48afd03562b0487081050ff61f9c34d888d1156433c91b860d0bd61bec2d68c3905fe14aa07ac0450f52077407a813b01660c1c0fc81d903563da434d807715f1076602287a903ba04ec0ec80f501660c1c0fc8281000a030c545859702f618140ef85a1156e388c0418331012635f20efc4490eee145445285eb0ba62a8c7cb84e7086e1a6c8a741d981ea0c1c140800503020414061869b219e17ac88285970ffa1f940598dcf228a16845a083311c4504ee02287a903ba03d40ec8a410356291c2348f690d4e1a6c02281ab2422291c86f85ef02f21ddc2cb860d050e22ac095813110fe222c533813b029602a415884f502a2139c008413ba1be1bec7b4869b0bde05e409d8a7d06de29ca09dc7770a8a04ea0ecc0b5220a1ff43fd87e71106223445585970c1a16bc2d684f50d36433c91b85eb0df629f40868fae81eb001452984490b2e05a456e847303562a640c981df01ea2db40f083010616125458983f716c6366410781d90ffa2e0c2d788830bd638ea0f0cdcf16f103d685780c901ea0c041858eff1625077e3f0809d0fce1a6c0ed90cf0bd62e0a0eec7a9017601143d481dd000a015c0e8803f060e077c0d581cc83bf02cc88287fd0fca373c61841dd8f5200140ea41d7a25a44145c641d580ae07e40e8419f8d36067a0dcd105016a06e20e9c7af17fd07463d78b8c839b1ebc56741cb887a073a0dfc3db077502962f583a900be02920dec195035d06ee2f781bc8347175453b81bd14f1067e37d923683331ddc0bf84eb0bd605e402f84c5098e0036035800c83270e8c52080b514a503ee2c780fa8323113c11b41398b9a04e20bfc179230105ae21c83c482a311bc135410988ce0422093c453024d0066002801882930c8462241418c02128209dc60123b504e62df81dc823f16149184109826e125a082c43d0639040622481ca81ff11540bf40b98eee05ec8c084eb0c02051c85780e101710296052828c817b07ac227806d00f216f43c586a70116068c1a0406d889e01e43c640458f6a01b40228b9d15be176405e8fb1172603be23280fe80db1ed403691d7008a105c12f84691f6203fc3d78be680db03bc03687a9181a17642cb816914d903468828b7480db3ec4077846900da2f8c2cb813101a20a1a036c0ef056e01b207fc597071d01b62cb85d91f6211a42fc82870c1a04c445587e707b201b2077c04501de1ea457a40ef808a03ba006c06f001903ee255832c81df1b240f58603062e46f41d5841102fe06c2068c5dd180a0d4c5554045808a02fe747825e817b1ea45d24045813e011453640b98bde1ddc28a806f00be)) (q (ReplayFast.packedGroup 6 0x3be4029402d8a2215fc0ac402b850611c419784450eee0b340af86ab024e05942be85c3005a00ac88e82a9062a112a04dc33708ce1f0a048d17723d608fa03cc0b524da4412009c7c30fed00261b582a8800b026c002800907a6004a01fcf690d4e47542f781eb08aa05e43bc847b00ae024401f40138026002403c409b81363a3c002409b801206c203cc7b5083901b689780790e89015e0f5806d00a3185402840498e6603f4045804880a31b0c0d64009a4ca00160098009014e004c3d4800900ae176c62180a308aa001461e85850b4a168c2ea8afd0266026c5f8811d17a601441f4878d1f2e057400f8a790e1a1c1c5be8b47227a071c188834304722ec437180a90afa3b0c831814a8137119439386d080af004c00480a70026014404d801315fa002404e84550bde3e5c3bb8005187a05e453c805717a6229461c859d05be2fc404a815107e20ca437082ab03b2033c72e40578136004c04e8009000a30f457e81330bde05745be84550f1a1bec2c285f5086e0fa403f8bf1003e015c5a3409b8012004c04d80a78356014204dc09b0b0a004c0f680a6813b004c04e40098136004c06680510b0a004c002809d033e22942ce87a914f20bfc068874317e204dc393800881a302744528c390886025400f832f168e04ec1f78081039500267578e8d00121e7a066c09b002601440098585013a067c22487a917a629e47fe810b0ff61fbc14c882517e2007c5a340bb94c602bc5b340a78f522bf204ec7a90175026e002801304a101ee1f1842f090d0176218845d05c5004e3da80131d1e017203cc0c70d7a1b2c897848102f61de437686f502ca10ac146916d034101de22291f080bb06d49328012807f06b436182b9030e022c1e190c103060a3201ec30324b100e609b872d1ead0066904821880270064002803f0072004c0d590f1022e165c7b4869b21be17bc0bc85d90f5229b4059860d013a22ac8a2887f027e13d427386091fb2022c022803d00ee300a022c327040a12e2009c01900721ea40da8005243e00fc7b486a321be11542ec800f0b0a017445280790b3a004c30688a9115e22b47b387e50fde03bc03d833107ee007c345857d0e8601140ed875d060e2b92009c8a50b3a003c2c28f690d4611540bc8777041229f409982df14ce02541f88151003e0ca414690bf149a004c0a583ef200a3aaa02ec005007e11547b4800f0b0a487c35390df0bb2017430688ab115e22b444587e50fde03bc04d859d0e361bb4053801f029e47b45e1814117e9029e59381411699026e002803f001e161402e85d9243e183445787e5115a1fbc07788a9108e3d9c7b486a7006a115435190df00d601ec00f809b03b62ba4572819115d9026e7b486a321be1154108857c80f7161456a8169184a441c58e8b2f01920ca4369405d800a00fc22a800f0b0a487c86f86fb0bb208240fc8a5f026610dc03f83e914ce007c5268057838e183414388ab08120d6a01cc005003200fc2ec87a900ae17d42c280392472034201cc5850bea001401f85d90892064c01c805d1532290430688af0fca45140748a9480bb16142fa85d92472035201cc5f50b0a064c22485d900ba2a645208aa30c1a22a445588af112a21fc44587e5028245145628a950bd6007c8678aa90d3600e202ec5850bea176491c814880af17642058b87159202d4882859704b21ff43f38105110622ac623860d0bd616bc6f790ce808b081c5c182df16d900fe0e8825f008a161401f85f50356176402e8057039901762ec87a503c2015e91c9104807f097c0e88045243e06bc223803f026616142ec805d00ae075405981a30c1a0a1c19488af08ca1f940e990f71dfe03e202ec1330b0a17640ee40458f5e0ef2019c4ab1d1500660eb8019013605742f581650df61aac7b480330f522abc608810d023d00ce002809b02ba17ac2ce859702ca1bec3558f6908a605ec2ec832f08e634e43d48045012a01740ef807b06ee0a0c1618033235a3b840538a95020a12b2022c5d90bea183445587e7027a12bc022848881371764002825f065e0bd402b81ab0bea161430688a91156211c3f387a9039a026c04a80cc83af464c0eb41ed82660776236828683af00140eb41db9fa2479489841d7a43e176412f803f065e1ebc1de858503b61ebc01f81d70779076e23882830d9a0bec06488db0c19075e09985850bb2068c2348286812307ac04886a71f2d06868b8907a832304dc39383c0807313d409b8038823b0cf408e844d10520fcc0c841418e0645f209eca5f1ffa290208ac40d06b1036e08d85ed027a068407080db022a01bc28b40efa28a020456e83ef026605b2074c33103cd035688281d703b622945c140cda24a391c2018405058e2ffa04dce4709350116087811e80731c9c0664005800a026c022839300a1001602283930136001409d87a90b2e1ebc62184490afa0f2c01c81ab03da2b0461c843d240a0dc201cc0450f520e4c04d87af188611242be8777065229e418c8597000a04ec23881af15fa437c7b485f90d361a8c35380d50c1a07740748223029a108401c40d58afa0ca418c8471115222ac7b3882d1fa22fc404a8223029a2f4c5a3827f01a903a607483fd006a084206ac4370622071c14e409b808a03bc04d87a9036e1b340729121000a0e4c302817b04be29b408b85970eee) (ReplayFast.packedGroup 6 0xcc4180869b018a3da404240c585560dcc0d7803102b210dc0e381ab047602bc08583e5030a1ff43fd8831107e0452030c32f06e20dcc19882ab0602018411f40858f460db2030c03102b2071c059829f10661f2404281ec80a3042c7a483ac809b0b1c1f28246802f111c2f78f970d4601340a590bf002d013622385ef1f2e1a8c3bb848b0036124c083878d0df61a6c1e581ab07fa00fc00b828d001604940268297048e0ab412b82ab049e0aa48bb80b3060e0d5200bc3fd007e124c24584470bde1e347cb864f0d361ddc0d58179002e10ac38d8335009a0a5c12382ad04ae0aac12782a902e611b43ba80b3086e0c1c849404d888e17bc7cb86a30d361e3401a8777035605e40c383fd00a211bc10180c50a7a46bc8df916d02964024080804d0a8a14e41d38ee100c23fba101c77702f20b7c16382bb06e608640b9846d038e10dc18182810eea0a74848882b066a3d9c2159131014a003a062c0350356020404980c506e20d9c0ac40c5861636946c080cf0179029e10d80310bde06ac11582bd04060f94053801d237e03140ae80350422071c19280cf0426056c249870a864b392c2498e4884070c2c188821300560842053c081057a0f942f7815d014d031600e909c814f0af401a8211038e0312006c1a70bfa1ddc0bf84eb014e17bc0bc805f0bfe0f440988465066e0f1412b832503de0e6c426880b032e033c1098203040a0032192c1a70bfe1ddc2fe817f078a082412b83d10262119492787eb1ece065c06480cf04260c9427d82f8834f0f4409883c51fa2069c40387ef079248043928208879b1c9418d43c98eaa069a1e2d26503560b7c1ba82c7043217fc1e1c395034d0f0686a821c877b0c2c15443af830206da1d6c337021644620c9c3ed07d2064c160426385a207b4121826306890eae3d8828487471ec413a4005800a422a036c00500d9035600280d48733001462441c1800a0702001c00500050e56002839486f700141bd4393800a47021c7c00522bd0e1e002904a870b00149334383800a2fda1bac00514c90dce0028a5686e300145ae436f800a2b8a1b6c00517750dae0028c3e86d300145654363800a29aa1afc00514090d6e0028a7486b300143db4357800a2e621a9c005154d0d460028bc0868f00145f74345800a2fa21a0c00517c90cfe0028bfa865b00145fe432b800a29ea191c00518690c860028afe863f00145f9431d800a303a18dc00518950c660028b84862f00146154315800a2b1a184c005189d0bfe002895685e7001457b42f1800a2a22174c00515f50b960028aea85c7001457342e1800a2bc216fc00514890b760028c1885ab001460442d1800a3002167c00516c10b260028bd0858f001452e42c5800a2f52161c00517b10b060028bc4857f00145ee42bd800a2f7a15dc00514a10ae60028b6a856f00145c442b5800a2b6a158c00516f50abe0028b72855b001459242ab800a2c62154c00516210a5e0028ad2850f00145964285800a2cca141c00516a509de0028a9684eb0014556426d800a2b32135c005156509a6002893884cf001455e4265800a2a82130c0051585096e0028a3e84af00145aa4255800a2d2a128c0051525093e0028b42848f00145254243800a2cf2120c005150508fe0028bae8477001454d4239800a2e8211bc005160d08be0028c2c845b001460d422b800a2c22114c005188108960028c54843300145424213800a2ef2108c005171508260028c2e840f001460f41f9800a29c20fac005179107b60028ba883d700145bb412f887a04ba0f0c5e701620b920efc0050f4e3a3c54241dd9e023bec2668efc83b700148c441d9800a2f143818c0e83af00145b991b11789075600284f2817b001405e4119800a2dcc08c8a6a83a700140e88c0080bb445c02e41d1800a1eac6174149800a30045bb8bc902922cf20e6c0050449072e0028254837300c4536409d800a0272018c0050061064e002825680fb001403e40e7800a1e8c542400188a205e418d86cd06460a0c23b83c30326083400080e7058106c61f4842882ff05fc00741ad87c60a5a0d1c1c700820a6c34d840d06be48da0d0c0af03f500f601e87fc833f1dd452a418b9ebe062a0c9c3231f09064637d90b283073a4c74882291d2d00262108008814b1094052413d88c604f20bec5e3243105a62cb869682b711242be40a78bf2029a028c61f00a105660028b8e829b11dc0a640618c02018200dc17d0035005e3bd801682a3084c258414f8c9e1c5a08ac115053505261f0815a817702c405d41418d16116209fc30711dd04ee221813a827b0a04181905282770fdc198926a824f1884474411f82e604c4132819705a20b3c82c411d866e118c8ae90ca80f310dc2f38079081a1bda08bc3572016193c3734113a0ea21c4373410583ea0b7432f8246818f031c082822d048636ea082cef7045637b2063cf311bb208bc77540bd95b602f4573406d9c4a2ab2010c3c90c92008201cc5fb0071015e024844f018e015c361806c81fb08bc3b840f988da1c8c15d40ef887a06e200cc109026e160400c40e98b4215ca06acbbd17fa07c45aa40d18e06044c6c78f8b216503362c482e0817b071c56940a78bfe411a051c3e31ef201ea01ac4550bde3f8c01a409d8f562f7a02bc351017901260f58057202a1ce402440539486)))) (q (q (q (ReplayFast.packedGroup 6 0x8641088031014e0af40d38337086e16c405c800d1076085c18d40d38276051c932821900620e3c19680d3057a03540cb833707a23dc209dc195027605140a3c19502620dec0dd832c8277086409d83c5035d05160a29265065905162328145032e4994069414587be201c3f7924f024f499410440ff81fe0cfc120803122ea0afa07fd2650449027604e82c081a708640678212817311940b9884f04fe387a05ac1b9045d026630c81e2812f0fa41f782ac81130b8c1f2829680bf049c810404b8f460af2023c009082500ee01d835b016a096a01dc0b3015e099a011c6672129004e3d3831a8013008c0258009002617b40ae80351ed206ac05c83fb02f60ea4275819903261b8c36f803b028a0264037801d029609f40238089029100ee01180091ed2034c36f86e30096004c2f6815d006a05ec02f8455030e437c0d580b907f6066428a81930c0a44848a4857903aa444c33f8ff903b9008e00481ab017d004e7478009002617bc06981ab0326012c302817b0b4205a40e990df1ed2020c87480970d4e03fc00882a520da051c01d83fb1ba9004e00481ab04bd0026069804b0012026c85780c9031a004c0118441033e07041648083224a02c41bc419f9b2a1fec3f7819f03731e8c104419f821606c2009c0090096004c1f480090f46026c004818d0216012c0919183036e034c3bf83990e323a1c24983f51d1e3a1412b830b0425063604d80091f62063204dc00901363a3c0c6409b813600240cf81a19b2a1fec41f870102d5067e0048e8f0f460cb20c6c7a304d9062e3d182108137012c00480138f463a3c15e40098012004c13340098026012c04d81b706d60b240048163068e083c191409b8026034c04d80af0561026e009809b056104f608682c4813710f40b8801301a6012c1b582c9021606143fb87fd0ff620c441f809b036e3a3c11487750892068c127801f06620d1c19b83d108ce213c3e18281047d026e74782290eea012c16480d306020c4c18382d5047e460c0ad83470796026a079c0b1016609da009c0d30096004c13282bf1d1e0af40529207001205641a8846b01ce0b0421991cf07ae0c343fc40e782c60b141b281c0814b012c13280d3059e10f40528351230642bc0db81590192112418381e1003e020415640a58096099406982cf220a1f9c42d8e8f057a119c05282ef05810296025826501a60b3c88287fd0fca02c405283011b9e0702052c44908e6012c74782bd08ce099406982cf220a1fdc423843d01861dd43bb80b102e205ec69c83cb01c2213c19a842b014a1c9480140a5859e09940ac80a5060e048c71c82c481c309fc1408fa102b1004e0698021087244943fd87ef01c2039c09e80d3018610e489287fb0fde1ff43f287f70bce02c40b88e8f01e6373c00981ed041207ac1a28281033d004e21c81b70652323c1048013068903ce747810b01a610e418080f3224203940db815b02560f2c0b3808301da08241a28c810027119c00940f38602034c0db8473089234e41e580f30256062c0b340f381a6430c06480f30317020c0a8c1eb060e07b2073c0d301c2030c01085e70162012c8c190af036e03240738449003e466c0c58301027e0dc40d082aa827f0c1c1de40e78bce0db409f82b681c3034c0108439224a1fec3f7810b01c200241f480e6801306dc197844500961aac0b28d39043e0022070c1b701a6008421c91250ff61fbc070813d867e0f4408580e7885208ba070c439224a1fec41f816302ca1bec0b5831f06ca0d12010c38d009609d41b4844924ca09b40738163065e1aac0b2800504c2048c69c821f0b2200241a98e0d0e4a4182004c32f240e11cc0bd90af028e007c07090ed0012085401040e78892034c025819504ee030c05980e7003e031c8cd83e5038e42f40fd40e781a609dc0598437018649941368775089211cc025819506a60cdc1e8846701ce018411d8d392242039436684b905f604ac0f787d504fe0e6c37388490d3621fc3e080f58b6e16ac27a40e788ce0cdc21b877524ca1124183828101ce0cc464686b90e4a1a6c7108e2881cf0b2c22480c70692466c0f881c71c21035e0ef824081a7034c1208e8f01cd034e131804b058e034c12d810b087211241ad85e701ae058c2f582bb0f1a02d437d818d0ff620fc0b590b306ea007c12340d781a6096c02582c70216048c019c32b0b220d6c0fc85a102a200ca069c1ab00e30d8c06587ab0431012e7478031043206e40d5835b01a6035c1ba80f500e20d24123837303e21e8c12088a5065607e402581690b4248ba07ac4430479035e22181ab08e60fc407a90af028e3d841e380e1090a035a069c35b0372110c23980d307e2460c85781471ec20f1c070801f01ad034e0dc81ab04b60aec88287f7108e20d421e817104321dd41ba846707be0bf4140884f027a079c1988247051a034a0f3c375088634e41fb83950776091a09ec281088606ac239812b072e430c064813d05b6091c18081e685fb0dd41b98061072a400a131ce8f14d907760ee8262853f1eac109428d8f2a06fa101c0310581004e0b883d1066e004c6cc419b837e0ab208ecd2f0239049676782fc822b00c415d41018bfe11b470e819a80c30ca403040c784a206ac14b40c5887a41441504061865e0dc4030926504250216407907510e2438c063406180c2) (ReplayFast.packedGroup 6 0x904224849504b62294195810d00ae000c197801506b60a4c15d401b8f46086400d8443006e49aa00dc25b0f46086403b82bb058e1c04085808706b5005612d85e30a3e005437d8f75004d00561f8833d08921ddc239817b00aa1b3c1c080150f3e0484027853f0cfe002404c873f011e189c1008eb1003501e610d8e15117202143c08e3080e71e8c10940719d8e1e04765404586da0adc1b4836b05060c0c019c1c700f10086128830b047500361e6831e8007000c006802100660b7c01dc071036d00ce010800d00060114019803b0bde05740398203069600d41a083d105c2032c15784550bde0fec04f823901420c9c0728e548143075c1428e4b0102037c6fd8da6813f0d04116872506960fec1e887750012104c3a18137023901ce05081b50196027c03940a180620b8c06580a0807700340db40338042003400181b723aa00cc18982b501961eac10840338062437c7b482e103aa1a8c052803b060200d40538047066e0f44065822d003223c418e86b100d646341fd82050065029e1608313059d0116010800d07fe0112050c0310139027e004841300fa0a9a022c021001a06dc14a81b5013e00240db841302f61ddc2f78031008a03b4075819300fa1d0c1fd8e331bb6007405080a5026e3ab40d281031e4902961a0831305710116018804480e71eac196404580fa064c3a183fb1e1100ee0ed8118807303cc01d82b0806709cc00e808c8043003416e8003046e3a3c3d58224801b000c006833f046e3a3c0e582bf048208940d583690872042c01081850fee211c084800906110086058836a801b000c00688a500620cac1ba82df0356015c12d8219021a008408a826f0fee225401c802780120962010c1ab00622294224832f02ca34e41bb8032801b000c01382cd02ca057c37d85d5008a0034178807305c500360b182cd001a0294029826704c24994010826d00320c52052c15f0baa059437d807301ce0b22039d12b02d5011601382cd02be17540b181650df6000c00682e5068e0d441a9831f0366042c3fd888d1eea00241c1402780060114032802705ca06ac1a94065856a06ac13b402780060114029800d00a2009a029c2e303560992028c03b016606ac1744027808a000c00680270356030c028827f050201847d0823a80a306ac21b83d1066e014434d9237219e1bec2f58123000a320c1ae8c85107629540324051835609a421b844900a201041bf82a10546031c11d81c503921b2c136872500a61f7c41d821704c217ac86786a3030e1a2c0f482050192044413c40518356099c415884700a1019611d884f0d96119c136405183564994010826d02120c52013c43707a20034224877705e205e47b490df006a1a6c351805123fe1584013836f217e0a04183837f085620ac245848d1a16343452a402785e23da434d817905d210dc19b84490eee11c4932842b045609fc144877508ce0304013801d00ca20ac419884f10ae03d2032d26504560ca41788f690d461a6c17f84370892010415080c70e4a014c41d8217064205040c3405388ce1dd41e8833711da211c427839f073a16cc0ba8177026a1e5c1df807280a30bc486f86fb086e0f4419b814b020e0d7442187f303620bca022c181035e00340288351068e06cc3fd888d107e1fbc08580bb05720604061926500120e0c02986fb02fa42cc18f82870bd61c1c19890cf0e8601f40458e29036201140a8405388921e342f58053063d01460068051059e0ac40d987f7108e4994004821102120c62028c4730302030c006803b00a20b2488287f70ffa211c3f28065055a020418880f101924994052860903520af4161812b242a1cb40df80611af1019616491050ff61fbc224833100ca043416285eb219e1e3434d86a300d601140708159060e03ba032c29900120b0a028c43d030200ec06181710892120c19b83d1021601440c287fb1ec620fc1ae86fb246e1e342f581231c0232142498dff060e0a44207846706b223d446686110db23822006c44906ea0d6c1e282c704b60cdc1e8810b0872179c8cb87fb107e0d7437d81650f1a0aec2f582170655000e85180ff0006019400685ff0f26034c05381630bd6433c34d80d5068e0d5c1a882b922ee0a0418380b3086e0df206ac3df01d1034e1ba83c3058d029e00680650006034c05383cb01aa03a62ff8fd1100e1fbc0989175249e070206ac34706ae0d4418f9177100a222c07d834481a70354069837481ab17fc7e88807109604c48ba872503360562069c357050e0d4418f9177021e164440387ef1049029e0018065001a11241988d39059a3da486f83c50d361bec053834706ae0ae41a8831f22ee0c1c05983e9021e0d52001c065001a11b42ff8793114a00c4195837506e604c47e888071016212c47983950b220f7c0df83a10f2e000c169833107ee23da032c00d0bfe1e4c0ca815b035e0f2c86f86fb00ca229401883f700060cac1ba83950b2204c47e88101100e212c3e380fd074101960158195035e00d41e28f690d4e1a8c34d90df02b60f2c1948471001a11241fe80d3030e1b1c0f482050d160bdc032827881a71e4c38d8e0d0dde11b42ff80a706a20c7c087859101f20c3c1c1812b0c0203a2053c5ff1fa245d440282c9059e0b1443f80b323920702006c19501a600ac238832902b606bc1e59265065a)) (q (ReplayFast.packedGroup 6 0x3b140118ebf1fc21d7c765402380163b140428ec1204a3b3400587531d89002e0288da5071201446d2859f0b423af400480231cee055c749806720d23f6c0d7800b0bda00a2011c0511b4a167c30085550b42008c76083a519da01a402c85351d663a4c27e84fb0722392476482d900c5016602892491b49014601d8010808b055473b402380463acc03a85471d9a1d5c3a58ebd1d96097432482b2804719cc28186db0dbe3b1c764868f20ae3a4c72480590cce0b6435b88d31046008c0ff821b071640840388002807b08dc3d18117049a08aa019c011000f0cbc19483310602001c01e80c301e601440ca80610922124c019808900f201148cd80971c2a02440e3806b012b042c0324091866200cc04b8251021601aa03cc08901e6179403c82510552042c140869d018901e6044808107ca01e46bd81c705da32442528064808b0a0c15f83e50089022601b805280a306bc01ec3310036025c00d832f03560cc401e80bd06020ca400380610926014404491af244e49946bd808105520ab412b8281086e45dc0488253100a0a0c1a7834d0bde433c34d8f548113033c2348173003637dc65688e302a638f46c181550102065c15482ad03fa2012028c061065e0cc418080b3011100f61808331065e06040d580610926006c01e805101130aa40409265042217fc06c405180c20cc419781810356006c249803d019e001c19480b300a2404c0f290e3114e14f46bb8df102c237da028c00701660184198832f030206ac00d8493007a033c19480971c9646bc70a403d80ca014406380890102461c70a81531b4d001e030832f06620c04158824f06be0a04040926504521dd4235803d03560ba40b980cf22ee006c4028809059220b48ae87e5104e20dc1f281c7086e0a7419c833b01e204141258245202218d405680ab03e6001a01ec2b10072099c21e80370216071c01e812e805700ac11540078d66001a01fc4db007d023e2cc803e8117161c01f408789aa00fa042c4cd007d020e343803e80ff10bc0d640638cda018a02dc2e70249008e02d802280ef118c08f4073885e028a031c063098607fa037c181006e042c01c8439030a1fec3f781b1007d01ae22484931c02048c2f590cf0f1a1b842a28b8080ab060402481ae809b01541b64049806e042c02691970ff61fbc01d804902de162400480cd02c60bd2026c5d50bd2179c0af836a80930cbc2228181079634e201dc083007d00de1d78031030200dc171847300760afc22480030592007c2f382ad012e020474780090c120af416185890e460014167843d21c20c443fd81e10fde03248ec816c800b058c0b2800502461674874907f1d1900ee018804b24ca0eba01bc1810379009634a9078803700c40084015895600fa008c01514da00940088049039a005601280150022006c0e582950129009601b802524ca073201bc02b043100963bf8002802300440da801106c6035c01d8011802a111c01b81ab05be007c123926504321e8c12085ef02be1e247b486a3058e0aec0e3806f0652056c012817921be193c3bb814d051209fc21b869b08da17fc0268073011601ac377832b0b22043c07c830f001e04ac300801109f215e2039c6d321d20324071819d005220140549220804b00941da83b30ce21cf40c1813304b101be01b8015088e007c12382c724ca08643d182410bde057c15d878906e6005c18182951da900a603780288083154c0fb8fc0807f00fc1688073010a07d4932820900ee1fdc0208f67108e0d148fd810900fd01de0fc807304d602140fa843900ed010693281f900e609ac04281f502161fec3f78041088a06e400f822f0486058c0b48270808349940fc808503ea07ac0208243003e112405a404180e609ac05787fb107e1ff4418810b08720c44859804103461e04117408580e600ca03fc31701360bca03bd125040d01ce03f81ed00ee1dfc0398f9b041101de0fc803f05a201fc0308447040e08bc00185ef059a3bfc0f580b300ed01fe01f82d103560bcc10381f90382033c03f830106620cbc12181eb038e02cc21b8281010a0a6c001882b08de3d9c124812d041101fe0fc803f05a206ac1798447040e01fc0f580b3010a08bc00185ef1dfe01da042c03f05a20244093407f807e0b440d582f303f2033c0e08469088e0b34117807f068a021409983171f6206e2042c03f05a2065c40387ef0f4608247d88eff1fde0f54121407f838204c403f87a3032e0c5c10488070c06449c42583c0807f074401f87b1000500fe1c6803f0f6208ba03bc44903820d2c0fc828f048640b418881c707ce07ec75e840720d6020405b40738f4608ba02bc05707d60f941604057850a0f8c1564005800a04f4132404f809e01569328072809f1ec411c4037878a0052019c0310029009e013802b04d9009e013802d865a00ae3d18002804f005401880030342012a00ac1af036e005400dc7a324ca086200ac01500360fc4001401b848200541e5825b058e000c1fa824702160d6c2f38439089206243fd883f00360cac0b185eb057606443c6401b82160d6c2f3843903121fec41f87f7106a1c0c0688591005a10641b082bb039e096420684090056088411990af23a20dca00ac47304b6006c1208449092a005416383e9060209042248003003e0cbc1ad824700660aea00ac4730036) (ReplayFast.packedGroup 5 0x16840b4802e806f11c417d84270022006c04b80930076065412b82ad011e0404099800f212e13e40bf803f0b42043c6c4818f1b2d008e8518329088e007400080210126004400d8097004a05e401d8015032a032428180dd0a0a0bac011803700860ee411883b702b636742ba813305e900de105820d0652111c23881790dbe1a3424a8f690c96192411885cf18fa07dc1cc402586521b34008801b0076005417c80c90226008c11386df1ed2019c02f83111b9201c4005402384ae0aa412780b3060900861948222803b005400d80030096000c21d8011214600741e5832908e21dcc00a803b005a0cdc05c87eb0031007685184470af9004e15e801306361c146ef40198262023c7364015a4ca428a009c31b002a08a2004c04f06d900168d480050026006c0d580110072030c00480110042167c01d8fef1c0600946be4005802606ac00280550021004e00c8011003a0c040098df503a9004e0db80db002500760db8051011e097c00e8023052a371200ec479003a435c0a1808c804700242cf40138022004c0d58005009201ba009c01b002601e404e401380260c740da82d50bbe0024009801b03b2064c18e810f0826485c01b4013836e008c0da801300f2043c1f1825f0bde11540ae878d1ed21bec34d804700fe224c3d58011042208a42ef80b31eea01742099183053d011e008831300d2018201bc011019a00ec0b7402380f201ea00cc057036d004e03c8003003200dc03c81b500060064011838700260cdc00887050f4e043c039920700c1008e01b838700220cdc01187a706361c140878072803306d403c831d045a0d0400c804680f71eac18d4079a4ca458a02bc01b001200440d58057001e01e404084010126022c2cf8dd480f306ac14280790506032c3d5825680f306ac1d54071838e0afa01bc7a70659008601b802080db00ec06c4037821600da010c07106a646a4010806c80e30e2c00183a300430084022d265004d00860d78005a4ca01e40ca807b04a200cc008803100420114004831524ca09b43918589000901160088039018601c2010c021240e011203dc46f003e469c224807984da1e8c1b44075a0ea22e48718dc880e3004404480811af20bb464890e31bfe07ec04a406b80f6121c21a82be80d31eac157406783160ada032c29706220192031c223035d008e186802280c308b4189821080b304fc155831106e1011613b831104a100fe12a8321113a0c6a011c7a70425002e005808f1d85002e0058ec5074a33b40118da5010e00fc7608ebf008a3a4c40b8fbf091e185427f84f91f6e12c2022c00b1d8a008c6d2803f1d7e1efc02240238016))) (q (q (ReplayFast.packedGroup 4 0x373436d803c8003005418580010099005e00a81ab0302004c11b80bd00ca00ec0054015888e06ac0c0877f1ed247540188003006600d400f80130dbe0a5c05e806501063b12009c011003a00840098015000e0cca00ac011003a008400980590126006c01d8195036a06bc00a8017012e36fa00ac01100760074010801300b2006c00a8023019e01b42ff8229044a070c108402380b20aac0ac836d06e2071c005c0750015004e00e81952326002400880cf032a00541c280210126006c01d8023057a095c1f2830b068603dc2fe87e510be004c035832f0459004e112801b002200ec6348d81035e13f40bf871900b6004a011c021002217fc1a187a30505008600881952146001c0318195035e005400d80030096004400a803b003a428c010800308761dcc1f4802d019e04c419b802305ae4682011c33707a201da010c0070446013c001401d832a06bc3668011003600ec851832908e20074000802101260094106820b00460bec87e842700521b7c3468f690c96192401785a102d20e646f4402f82f217b40fb924b0b8900a6011801d21460ca422380010042024c00d8025041608343668015032a15f41d983b1006e11c4366832905f60a2c21390fd012605e4008803b022604a401785ed04f600a49259111029e42842e28040805f) (ReplayFast.packedGroup 3 0x19405e800a801f000c1c580050036007400a81ae800300740078005035e001c111801d001e00140d780310001003e00e9265000600c4010804b0076009401580030062008402581af005a0cdc011800f087600ec00b813100121fac0b3816d020e043c2bd800d0bda046c28a85511e8e153a004c1310efe1dcc00e800705ae002423880b8804b00b400cc02b043a21343f980188047000c018804b002e155403e802b236a00b2010c01d003f06ac013401d836a0014001877f017d006e11b8005067d005e1f483df06a100060d5800100260a5a000c033002a06ac0c080170002004c029823701260e4c04187011b8e)) (q (ReplayFast.packedGroup 2 0x4c000800e8007002c00e800700c6002c00e926500560074932802d00061dfc005801d24ca005401182f50c0200c4025843b002e00ec2238179066e006409880090fd6059c0b68107021e15ec00685ed0a2a153c2a88139046a14da00ac0450039002e00e9265000b001400f4001803a00ec0008031000e) (ReplayFast.packedGroup 0 0x8801d24ca00140d780030302))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28301 : (runProg 6 (evenMask 217) (s28301,get4 s28301 0) p28301).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 6] [60] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h60 h64 h76 h80 h103 h104 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u120 (R u104 (R u103 Z2059 103) 104) 120)
  have u100 := (R u120 (R u104 (R u103 Z2062 103) 104) 120)
  have u112 := (R u120 (R u104 (R u103 Z2064 103) 104) 120)
  have u72 := (R u120 (R u104 (R u103 Z2066 103) 104) 120)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28301 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3458,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z967,(R Z4593 u102 102),Z967,Z967⟩,⟨(R (R Z1465 u76 76) u124 124),(R (R Z5712 u100 100) u112 112),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6906,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u12 Z158 12),Z3674,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u29 Z1044 29),(R Z4893 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u93 Z1595 93),Z6031,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2617 113),Z7231,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z3992 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1201,Z5297,Z1201,Z1201⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6428,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u60 Z2959 60),Z7637,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z671,Z4310,Z671,Z671⟩,⟨Z1355,(R Z5489 u112 112),Z1355,Z1355⟩,⟨(R u12 Z2246 12),Z6736,(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R u64 Z3169 64)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3505,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z992,(R Z4675 u112 112),Z992,Z992⟩,⟨(R u93 Z1493 93),(R (R Z5759 u100 100) u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2512 113),Z6971,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3737,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1119,(R Z5122 u112 112),Z1119,Z1119⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6084,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2757 u56 56),Z7330,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z507 u76 76),Z4123,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1229,Z5345,Z1229,Z1229⟩,⟨Z2150,Z6496,Z2150,Z2150⟩,⟨Z2999,Z7676,Z2999,Z2999⟩⟩,⟨⟨(R u80 Z755 80),Z4367,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1384,(R Z5537 u112 112),Z1384,Z1384⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124),Z6777,(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124),(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3568,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1008,(R Z4767 u72 72),Z1008,Z1008⟩,⟨(R u29 Z1510 29),(R (R Z5810 u102 102) u112 112),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2530 49),Z7056,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3799,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1143,(R Z5164 u102 102),Z1143,Z1143⟩,⟨Z1789,Z6188,Z1789,Z1789⟩,⟨(R u120 Z2817 120),Z7503,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z554,Z4183,Z554,Z554⟩,⟨(R u93 Z1287 93),(R Z5381 u100 100),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2176,Z6552,Z2176,Z2176⟩,⟨(R Z3047 u124 124),Z7749,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4452 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1406,(R Z5593 u112 112),Z1406,Z1406⟩,⟨(R u109 Z2316 109),Z6819,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3619,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1026,(R (R Z4839 u72 72) u100 100),Z1026,Z1026⟩,⟨(R u29 Z1557 29),Z5976,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2578 49),Z7128,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3868,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1173,Z5229,Z1173,Z1173⟩,⟨(R Z1840 u40 40),Z6272,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u120 Z2879 120),Z7571,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u12 Z579 12),Z4250,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1333,(R Z5438 u112 112),Z1333,Z1333⟩,⟨Z2219,Z6656,Z2219,Z2219⟩,(R u64 (R u60 Z3064 60) 64)⟩,⟨⟨Z927,(R Z4534 u112 112),Z927,Z927⟩,⟨Z1424,Z5652,Z1424,Z1424⟩,⟨(R u45 Z2335 45),Z6849,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3464,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z971,(R (R Z4603 u102 102) u112 112),Z971,Z971⟩,⟨(R u29 Z1473 29),(R (R Z5720 u102 102) u112 112),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6913,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z164,Z3707,Z164,Z164⟩,⟨(R u93 Z1082 93),(R Z5068 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1637,Z6048,Z1637,Z1637⟩,⟨(R Z2651 u56 56),Z7248,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z465,(R Z4006 u72 72),Z465,Z465⟩,⟨Z1206,(R Z5306 u112 112),Z1206,Z1206⟩,⟨(R u103 Z2016 103),Z6444,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2979,Z7641,Z2979,Z2979⟩⟩,⟨⟨(R Z694 u16 16),Z4322,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1359,(R Z5501 u112 112),Z1359,Z1359⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6741,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3514,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z996,(R Z4702 u112 112),Z996,Z996⟩,⟨(R u93 Z1498 93),(R Z5773 u100 100),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2516 113),Z6980,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z247,Z3758,Z247,Z247⟩,⟨Z1124,Z5137,Z1124,Z1124⟩,⟨Z1712,Z6120,Z1712,Z1712⟩,⟨(R u120 Z2773 120),Z7343,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z511 u76 76),Z4134,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u120 Z1236 120),(R Z5353 u100 100),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2158,Z6516,Z2158,Z2158⟩,⟨Z3011,Z7690,Z3011,Z3011⟩⟩,⟨⟨Z776,Z4379,Z776,Z776⟩,⟨Z1390,(R (R Z5546 u100 100) u112 112),Z1390,Z1390⟩,⟨(R u45 Z2300 45),Z6799,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u64 (R u60 Z3270 60) 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3574,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1014,(R (R Z4789 u72 72) u100 100),Z1014,Z1014⟩,⟨(R u93 Z1530 93),(R Z5845 u112 112),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2550 113),Z7083,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z300,Z3813,Z300,Z300⟩,⟨Z1147,Z5182,Z1147,Z1147⟩,⟨(R Z1815 u100 100),Z6208,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u120 (R u103 Z2821 103) 120),Z7508,(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨Z558,Z4194,Z558,Z558⟩,⟨Z1304,Z5397,Z1304,Z1304⟩,⟨Z2181,Z6574,Z2181,Z2181⟩,⟨Z3051,Z7761,Z3051,Z3051⟩⟩,⟨⟨Z900,(R Z4476 u100 100),Z900,Z900⟩,⟨Z1412,(R (R Z5612 u100 100) u112 112),Z1412,Z1412⟩,⟨(R u109 Z2320 109),Z6824,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3639,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1030,(R Z4853 u72 72),Z1030,Z1030⟩,⟨(R u29 Z1567 29),Z5984,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2589 49),Z7139,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z354,Z3878,Z354,Z354⟩,⟨Z1180,Z5246,Z1180,Z1180⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6288,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2895 49),Z7582,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4258,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1341,Z5448,Z1341,Z1341⟩,⟨Z2225,Z6676,Z2225,Z2225⟩,(R u64 (R u60 Z3069 60) 64)⟩,⟨⟨Z932,Z4547,Z932,Z932⟩,⟨(R u60 (R u12 Z1429 12) 60),(R (R Z5667 u100 100) u112 112),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u45 Z2339 45),Z6866,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z983,(R Z4618 u102 102),Z983,Z983⟩,⟨(R u93 Z1484 93),Z5737,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2495 49),Z6946,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3713,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1096,Z5081,Z1096,Z1096⟩,⟨(R u80 Z1646 80),Z6056,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2708 113),Z7307,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z476,(R (R Z4030 u72 72) u112 112),Z476,Z476⟩,⟨Z1213,(R Z5322 u112 112),Z1213,Z1213⟩,⟨(R u45 Z2084 45),Z6456,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2991,Z7647,Z2991,Z2991⟩⟩,⟨⟨(R u80 Z712 80),(R Z4334 u102 102),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1368,Z5520,Z1368,Z1368⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6750,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,Z3209⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3531,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1000,(R Z4707 u112 112),Z1000,Z1000⟩,⟨(R u29 Z1502 29),(R Z5788 u100 100),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2521 113),Z6989,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z262,Z3763,Z262,Z262⟩,⟨Z1131,(R Z5150 u100 100),Z1131,Z1131⟩,⟨(R (R Z1759 u100 100) u102 102),Z6136,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2787,Z7390,Z2787,Z2787⟩⟩,⟨⟨(R u12 Z518 12),Z4147,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u120 Z1245 120),(R Z5363 u100 100),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2164,Z6528,Z2164,Z2164⟩,⟨Z3037,Z7718,Z3037,Z3037⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u112 112),(R Z4404 u112 112),(R (R u80 (R Z826 u76 76) 80) u112 112),(R (R u80 (R Z826 u76 76) 80) u112 112)⟩,⟨Z1394,(R Z5558 u102 102),Z1394,Z1394⟩,⟨(R u45 Z2304 45),Z6807,(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3591,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1018,(R (R Z4808 u72 72) u112 112),Z1018,Z1018⟩,⟨(R u93 Z1534 93),(R Z5856 u112 112),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2554 113),Z7098,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3823,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1154,Z5202,Z1154,Z1154⟩,⟨Z1826,Z6226,Z1826,Z1826⟩,⟨(R u103 Z2830 103),Z7520,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z562 u76 76),Z4210,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1321,Z5407,Z1321,Z1321⟩,⟨Z2185,Z6588,Z2185,Z2185⟩,⟨(R u60 Z3056 60),Z7779,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z908,(R Z4496 u112 112),Z908,Z908⟩,⟨(R u12 Z1416 12),(R (R Z5620 u102 102) u112 112),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2325 109),Z6829,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3645,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1035,(R (R (R Z4863 u72 72) u100 100) u112 112),Z1035,Z1035⟩,⟨(R u93 Z1581 93),Z5996,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2603 113),Z7161,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3883,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1192,(R Z5263 u112 112),Z1192,Z1192⟩,⟨(R Z1946 u40 40),Z6358,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2928 113),Z7588,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4273 u100 100),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1345,Z5458,Z1345,Z1345⟩,⟨Z2237,Z6692,Z2237,Z2237⟩,(R u60 Z3076 60)⟩,⟨⟨Z941,Z4552,Z941,Z941⟩,⟨Z1440,(R Z5679 u102 102),Z1440,Z1440⟩,⟨(R (R Z2381 u102 102) u112 112),Z6884,(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3498,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z988,(R Z4656 u112 112),Z988,Z988⟩,⟨(R u93 Z1489 93),(R Z5745 u112 112),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2508 113),Z6959,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3719,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1114,Z5101,Z1114,Z1114⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6068,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2731,Z7318,Z2731,Z2731⟩⟩,⟨⟨Z502,(R Z4046 u72 72),Z502,Z502⟩,⟨(R Z1224 u56 56),(R Z5335 u112 112),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u109 Z2121 109),Z6476,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2995 u124 124),Z7658,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4351 u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1380,(R Z5527 u112 112),Z1380,Z1380⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6766,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3547,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1004,Z4732,Z1004,Z1004⟩,⟨(R u29 Z1506 29),(R Z5801 u102 102),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2525 49),Z7025,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z281,Z3774,Z281,Z281⟩,⟨Z1138,(R Z5158 u102 102),Z1138,Z1138⟩,⟨(R Z1763 u102 102),Z6172,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2811 u39 39) u56 56),Z7495,(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩⟩,⟨⟨Z531,(R Z4169 u112 112),Z531,Z531⟩,⟨(R u29 Z1260 29),(R Z5375 u100 100),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2172,Z6542,Z2172,Z2172⟩,⟨Z3043,Z7736,Z3043,Z3043⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4432 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1401,Z5576,Z1401,Z1401⟩,⟨(R u45 Z2312 45),Z6812,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3614,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1022,(R Z4825 u72 72),Z1022,Z1022⟩,⟨Z1553,Z5960,Z1553,Z1553⟩,⟨(R u113 Z2558 113),Z7112,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z340,Z3855,Z340,Z340⟩,⟨Z1167,Z5216,Z1167,Z1167⟩,⟨Z1833,Z6252,Z1833,Z1833⟩,⟨(R u120 (R u104 Z2869 104) 120),Z7559,(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4234 u112 112),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1328,Z5420,Z1328,Z1328⟩,⟨Z2198,Z6636,Z2198,Z2198⟩,⟨(R u60 Z3060 60),Z7844,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z923,(R Z4518 u102 102),Z923,Z923⟩,⟨(R u60 Z1420 60),(R Z5638 u112 112),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2331 45),Z6834,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3382⟩⟩,⟨⟨⟨Z141,Z3656,Z141,Z141⟩,⟨Z1039,(R (R Z4875 u72 72) u102 102),Z1039,Z1039⟩,⟨(R u93 Z1591 93),Z6012,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2613 113),Z7212,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R Z3978 u72 72),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1197,(R Z5276 u100 100),Z1197,Z1197⟩,⟨(R u104 (R u103 Z2004 103) 104),Z6408,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2942,Z7625,Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4294 u112 112),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1350,(R Z5472 u100 100),Z1350,Z1350⟩,⟨Z2241,Z6719,Z2241,Z2241⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z958,(R (R Z4572 u100 100) u112 112),Z958,Z958⟩,⟨(R Z1461 u124 124),Z5697,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2386 45),Z6894,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3460,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z968,(R Z4595 u102 102),Z968,Z968⟩,⟨(R u29 Z1468 29),(R Z5716 u100 100),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2420 109),Z6910,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u12 Z159 12),Z3675,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u93 Z1070 93),(R (R Z4896 u72 72) u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1606,Z6033,Z1606,Z1606⟩,⟨Z2626,Z7233,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z447 65),(R Z3994 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1202,(R Z5298 u112 112),Z1202,Z1202⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6432,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u60 Z2962 60),Z7638,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z688,Z4314,Z688,Z688⟩,⟨Z1356,Z5493,Z1356,Z1356⟩,⟨(R u60 Z2248 60),Z6737,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3183⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3506,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z993,Z4687,Z993,Z993⟩,⟨(R u93 Z1495 93),(R (R Z5760 u100 100) u102 102),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2513 113),Z6975,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3738,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1120,Z5126,Z1120,Z1120⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6092,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u120 Z2762 120),Z7332,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z508 u76 76),Z4126,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u120 Z1231 120),Z5346,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2151,Z6500,Z2151,Z2151⟩,⟨(R u60 Z3005 60),Z7679,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u80 Z756 80),Z4370,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1385,Z5540,Z1385,Z1385⟩,⟨(R u45 Z2297 45),Z6793,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3569,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1009,(R (R Z4774 u72 72) u100 100),Z1009,Z1009⟩,⟨(R u93 Z1527 93),(R Z5816 u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2531 49),Z7057,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3800,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1144,(R Z5173 u112 112),Z1144,Z1144⟩,⟨(R Z1791 u39 39),Z6192,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u120 Z2818 120),Z7505,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z555,Z4187,Z555,Z555⟩,⟨(R u93 Z1292 93),(R (R Z5385 u102 102) u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2177,Z6556,Z2177,Z2177⟩,⟨(R Z3048 u124 124),Z7750,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4466,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1407,Z5597,Z1407,Z1407⟩,⟨(R u109 Z2317 109),Z6820,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3620,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1027,(R (R Z4840 u72 72) u102 102),Z1027,Z1027⟩,⟨(R u29 Z1564 29),Z5978,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2579 49),Z7131,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3875,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1175,(R Z5230 u112 112),Z1175,Z1175⟩,⟨Z1842,Z6276,Z1842,Z1842⟩,⟨(R u120 (R u104 Z2882 104) 120),Z7572,(R u120 (R u104 Z2882 104) 120),(R u120 (R u104 Z2882 104) 120)⟩⟩,⟨⟨(R u12 Z580 12),Z4251,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1335,Z5442,Z1335,Z1335⟩,⟨Z2220,Z6660,Z2220,Z2220⟩,(R u64 (R u60 Z3065 60) 64)⟩,⟨⟨Z929,(R Z4535 u112 112),Z929,Z929⟩,⟨(R u12 Z1425 12),(R Z5654 u102 102),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2336 45),Z6863,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3465,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z979,(R (R Z4604 u102 102) u112 112),Z979,Z979⟩,⟨(R u29 Z1476 29),(R Z5723 u102 102),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2424 109),Z6914,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3708,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u93 Z1083 93),Z5072,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u80 Z1638 80),Z6052,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u120 Z2661 120),Z7250,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4007 u72 72),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1207,Z5312,Z1207,Z1207⟩,⟨(R u103 Z2021 103),Z6449,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2982,Z7643,Z2982,Z2982⟩⟩,⟨⟨(R Z695 u16 16),Z4326,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1360,(R Z5502 u112 112),Z1360,Z1360⟩,⟨(R u60 Z2254 60),Z6742,(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3527,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z997,(R Z4703 u112 112),Z997,Z997⟩,⟨(R u93 Z1499 93),(R (R Z5774 u100 100) u112 112),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2517 113),Z6985,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z250,Z3759,Z250,Z250⟩,⟨Z1125,(R Z5139 u102 102),Z1125,Z1125⟩,⟨Z1723,Z6123,Z1723,Z1723⟩,⟨(R u120 Z2775 120),Z7346,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z512,Z4138,Z512,Z512⟩,⟨Z1238,Z5357,Z1238,Z1238⟩,⟨Z2159,Z6520,Z2159,Z2159⟩,⟨Z3012,Z7691,Z3012,Z3012⟩⟩,⟨⟨(R u80 Z806 80),(R Z4384 u100 100),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1391,(R Z5549 u100 100),Z1391,Z1391⟩,⟨(R u45 Z2301 45),Z6800,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u64 (R u60 Z3271 60) 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3575,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1015,(R (R Z4794 u72 72) u112 112),Z1015,Z1015⟩,⟨(R u93 Z1531 93),(R Z5846 u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2551 113),Z7084,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z303,Z3816,Z303,Z303⟩,⟨Z1148,(R Z5185 u112 112),Z1148,Z1148⟩,⟨Z1820,Z6212,Z1820,Z1820⟩,⟨(R u120 Z2822 120),Z7509,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R Z559 u76 76),Z4198,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1307,(R Z5398 u112 112),Z1307,Z1307⟩,⟨Z2182,Z6576,Z2182,Z2182⟩,⟨(R u64 (R u60 Z3053 60) 64),Z7776,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z905,Z4492,Z905,Z905⟩,⟨Z1413,(R Z5615 u100 100),Z1413,Z1413⟩,⟨(R u109 Z2321 109),Z6825,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3641,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1031,(R (R Z4854 u72 72) u112 112),Z1031,Z1031⟩,⟨(R u29 Z1568 29),Z5986,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2590 49),Z7143,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z356,Z3879,Z356,Z356⟩,⟨Z1186,(R Z5253 u112 112),Z1186,Z1186⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6350,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2908 49),Z7583,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4262,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1342,(R Z5449 u112 112),Z1342,Z1342⟩,⟨Z2230,Z6680,Z2230,Z2230⟩,(R u64 (R u60 Z3070 60) 64)⟩,⟨⟨Z933,Z4548,Z933,Z933⟩,⟨(R u12 Z1430 12),(R Z5671 u100 100),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2361 109),Z6867,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3491,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z984,(R Z4619 u102 102),Z984,Z984⟩,⟨(R u93 Z1485 93),(R Z5738 u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2505 49),Z6947,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),Z3715,(R (R (R Z192 u72 72) u76 76) u100 100),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨Z1107,(R Z5083 u112 112),Z1107,Z1107⟩,⟨(R u80 Z1649 80),Z6057,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2713 113),Z7308,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z478,(R (R Z4031 u72 72) u112 112),Z478,Z478⟩,⟨Z1215,Z5326,Z1215,Z1215⟩,⟨(R u45 Z2090 45),Z6460,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2992,Z7650,Z2992,Z2992⟩⟩,⟨⟨Z722,(R Z4336 u102 102),Z722,Z722⟩,⟨Z1369,Z5521,Z1369,Z1369⟩,⟨(R u60 Z2259 60),Z6751,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3533,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1001,(R Z4708 u112 112),Z1001,Z1001⟩,⟨(R u29 Z1503 29),(R Z5796 u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2522,Z6990,Z2522,Z2522⟩⟩,⟨⟨Z263,Z3765,Z263,Z263⟩,⟨Z1132,(R (R Z5152 u100 100) u112 112),Z1132,Z1132⟩,⟨(R (R Z1760 u100 100) u102 102),Z6148,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2802,Z7489,Z2802,Z2802⟩⟩,⟨⟨(R u12 Z519 12),(R Z4154 u102 102),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R Z1248 u72 72),(R Z5368 u112 112),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2165,Z6534,Z2165,Z2165⟩,⟨Z3038,Z7725,Z3038,Z3038⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u112 112),Z4418,(R (R u80 (R Z827 u72 72) 80) u112 112),(R (R u80 (R Z827 u72 72) 80) u112 112)⟩,⟨Z1395,(R Z5567 u112 112),Z1395,Z1395⟩,⟨(R u45 Z2305 45),Z6808,(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R u64 Z3280 64)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3593,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1019,(R Z4812 u72 72),Z1019,Z1019⟩,⟨(R u93 Z1535 93),Z5862,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2555 113),Z7101,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3825,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1155,(R Z5203 u112 112),Z1155,Z1155⟩,⟨Z1827,Z6228,Z1827,Z1827⟩,⟨(R u103 Z2832 103),Z7522,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z563 u76 76),Z4211,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1322,(R Z5410 u112 112),Z1322,Z1322⟩,⟨Z2187,Z6592,Z2187,Z2187⟩,⟨(R u64 (R u60 Z3057 60) 64),Z7789,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z920,Z4510,Z920,Z920⟩,⟨(R u60 Z1417 60),(R Z5624 u102 102),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2328 109),Z6830,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3649,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1036,(R (R Z4867 u72 72) u100 100),Z1036,Z1036⟩,⟨(R u93 Z1582 93),Z6002,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2604 113),Z7165,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3885,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1193,Z5266,Z1193,Z1193⟩,⟨(R Z1947 u40 40),Z6402,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2933 113),Z7590,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4276 u100 100),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1347,(R Z5459 u112 112),Z1347,Z1347⟩,⟨Z2238,Z6696,Z2238,Z2238⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z942,(R (R Z4556 u100 100) u102 102),Z942,Z942⟩,⟨Z1441,(R Z5688 u112 112),Z1441,Z1441⟩,⟨Z2382,Z6885,Z2382,Z2382⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3500,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z989,Z4668,Z989,Z989⟩,⟨(R u93 Z1490 93),(R Z5746 u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2509 113),Z6960,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z218,Z3724,Z218,Z218⟩,⟨Z1116,(R Z5110 u112 112),Z1116,Z1116⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6074,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2734,Z7320,Z2734,Z2734⟩⟩,⟨⟨Z503,(R Z4047 u72 72),Z503,Z503⟩,⟨(R Z1226 u56 56),Z5338,(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨(R u109 Z2122 109),Z6480,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2996 u124 124),Z7667,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4352 u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1381,Z5531,Z1381,Z1381⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z6767,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3563,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1005,(R Z4755 u72 72),Z1005,Z1005⟩,⟨(R u29 Z1507 29),(R (R Z5802 u102 102) u112 112),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2526 49),Z7029,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z290,Z3793,Z290,Z290⟩,⟨Z1139,(R Z5159 u102 102),Z1139,Z1139⟩,⟨Z1765,Z6179,Z1765,Z1765⟩,⟨(R (R Z2812 u39 39) u56 56),Z7498,(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨Z538,(R Z4170 u112 112),Z538,Z538⟩,⟨(R u29 Z1261 29),(R Z5376 u100 100),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2173,Z6543,Z2173,Z2173⟩,⟨Z3044,Z7737,Z3044,Z3044⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4436 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1402,(R Z5579 u112 112),Z1402,Z1402⟩,⟨(R u109 Z2313 109),Z6813,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3615,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1023,(R Z4831 u72 72),Z1023,Z1023⟩,⟨(R u29 Z1554 29),Z5964,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2574,Z7116,Z2574,Z2574⟩⟩,⟨⟨(R u103 Z341 103),Z3860,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1169,(R Z5217 u112 112),Z1169,Z1169⟩,⟨Z1834,Z6256,Z1834,Z1834⟩,⟨(R u120 (R u104 Z2872 104) 120),Z7567,(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4235 u112 112),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1329,Z5425,Z1329,Z1329⟩,⟨Z2210,Z6640,Z2210,Z2210⟩,⟨(R u60 Z3061 60),Z7846,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z924,(R Z4519 u102 102),Z924,Z924⟩,⟨(R u12 Z1421 12),Z5642,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2332 45),Z6837,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3385⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3660,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1040,(R (R Z4884 u72 72) u112 112),Z1040,Z1040⟩,⟨(R u93 Z1592 93),Z6016,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2614 113),Z7215,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z3982 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1198,(R (R Z5280 u102 102) u112 112),Z1198,Z1198⟩,⟨(R u104 (R u103 Z2006 103) 104),Z6412,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2946,Z7633,Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4295 u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1351,(R (R Z5476 u102 102) u112 112),Z1351,Z1351⟩,⟨Z2242,Z6720,Z2242,Z2242⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z959,(R Z4584 u100 100),Z959,Z959⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5700 u112 112),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2394 45),Z6899,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3462,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z969,(R (R Z4601 u102 102) u112 112),Z969,Z969⟩,⟨(R u29 Z1469 29),(R Z5718 u102 102),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2421 109),Z6911,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z160,Z3677,Z160,Z160⟩,⟨(R u93 Z1076 93),(R (R Z4897 u72 72) u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u64 Z1624 64),Z6035,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2628,Z7235,Z2628,Z2628⟩⟩,⟨⟨Z455,(R Z3998 u72 72),Z455,Z455⟩,⟨Z1203,Z5302,Z1203,Z1203⟩,⟨(R u104 (R u103 Z2012 103) 104),Z6436,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨Z2965,Z7639,Z2965,Z2965⟩⟩,⟨⟨(R Z692 u16 16),Z4318,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1357,(R Z5494 u112 112),Z1357,Z1357⟩,⟨(R u12 Z2249 12),Z6738,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3202⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3508,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z994,Z4691,Z994,Z994⟩,⟨(R u93 Z1496 93),(R (R Z5769 u100 100) u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2514 113),Z6976,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3741,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1121,Z5127,Z1121,Z1121⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6104,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u120 Z2764 120),Z7336,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z509 u76 76),Z4130,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1232,(R Z5347 u112 112),Z1232,Z1232⟩,⟨Z2156,Z6508,Z2156,Z2156⟩,⟨(R u60 Z3006 60),Z7680,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u80 Z757 80),Z4374,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1388,Z5541,Z1388,Z1388⟩,⟨(R u45 Z2298 45),Z6794,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u64 Z3267 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3570,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1010,(R (R Z4779 u72 72) u112 112),Z1010,Z1010⟩,⟨(R u93 Z1528 93),(R Z5838 u112 112),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2532 49),Z7064,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3810,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1145,Z5177,Z1145,Z1145⟩,⟨(R u103 Z1808 103),Z6196,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u120 (R u103 Z2819 103) 120),Z7506,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z556,Z4188,Z556,Z556⟩,⟨(R u93 Z1293 93),(R Z5388 u102 102),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2178,Z6560,Z2178,Z2178⟩,⟨(R Z3049 u124 124),Z7751,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z883,Z4467,Z883,Z883⟩,⟨Z1408,(R Z5603 u112 112),Z1408,Z1408⟩,⟨(R u109 Z2318 109),Z6822,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1028,(R (R Z4844 u72 72) u112 112),Z1028,Z1028⟩,⟨(R u29 Z1565 29),Z5980,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2587 49),Z7134,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3876,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1177,Z5234,Z1177,Z1177⟩,⟨(R Z1843 u40 40),Z6280,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u120 (R u104 Z2885 104) 120),Z7575,(R u120 (R u104 Z2885 104) 120),(R u120 (R u104 Z2885 104) 120)⟩⟩,⟨⟨(R u12 Z585 12),Z4252,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1336,Z5443,Z1336,Z1336⟩,⟨Z2223,Z6664,Z2223,Z2223⟩,(R u60 Z3066 60)⟩,⟨⟨Z930,(R Z4536 u112 112),Z930,Z930⟩,⟨(R u12 Z1427 12),(R Z5658 u112 112),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2337 45),Z6864,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3467,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z980,(R Z4615 u102 102),Z980,Z980⟩,⟨(R u29 Z1477 29),(R Z5724 u102 102),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6920,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z3710,(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1091,Z5075,Z1091,Z1091⟩,⟨(R u80 Z1640 80),Z6053,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R Z2678 u100 100) u124 124),Z7276,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4012 u72 72) u100 100),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1209,(R Z5317 u100 100),Z1209,Z1209⟩,⟨(R u103 Z2022 103),Z6451,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2989,Z7645,Z2989,Z2989⟩⟩,⟨⟨Z696,Z4328,Z696,Z696⟩,⟨Z1362,Z5508,Z1362,Z1362⟩,⟨(R u12 Z2255 12),Z6743,(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3528,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z998,(R Z4704 u112 112),Z998,Z998⟩,⟨Z1500,(R (R Z5781 u100 100) u112 112),Z1500,Z1500⟩,⟨(R u113 Z2518 113),Z6986,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z259,Z3760,Z259,Z259⟩,⟨Z1127,(R Z5143 u112 112),Z1127,Z1127⟩,⟨Z1735,Z6127,Z1735,Z1735⟩,⟨Z2778,Z7351,Z2778,Z2778⟩⟩,⟨⟨(R u12 Z513 12),Z4140,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u120 Z1240 120),(R Z5358 u112 112),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2160,Z6524,Z2160,Z2160⟩,⟨Z3018,Z7698,Z3018,Z3018⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z4402 u112 112),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨Z1392,(R Z5550 u100 100),Z1392,Z1392⟩,⟨(R u45 Z2302 45),Z6803,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u64 Z3274 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3578,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1016,(R Z4798 u72 72),Z1016,Z1016⟩,⟨(R u93 Z1532 93),Z5852,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2552 113),Z7095,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z306,Z3818,Z306,Z306⟩,⟨Z1149,(R Z5186 u112 112),Z1149,Z1149⟩,⟨Z1821,Z6216,Z1821,Z1821⟩,⟨(R u120 (R u103 Z2823 103) 120),Z7510,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R Z560 u76 76),Z4202,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1315,Z5402,Z1315,Z1315⟩,⟨Z2183,Z6580,Z2183,Z2183⟩,⟨(R u60 Z3054 60),Z7777,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z906,(R Z4494 u112 112),Z906,Z906⟩,⟨Z1414,(R Z5616 u100 100),Z1414,Z1414⟩,⟨(R u109 Z2322 109),Z6826,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3642,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1032,(R Z4858 u72 72),Z1032,Z1032⟩,⟨(R u29 Z1569 29),Z5988,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2591 49),Z7152,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z359,Z3880,Z359,Z359⟩,⟨Z1187,Z5257,Z1187,Z1187⟩,⟨Z1943,Z6354,Z1943,Z1943⟩,⟨(R u113 Z2921 113),Z7585,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4266,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1343,Z5453,Z1343,Z1343⟩,⟨Z2235,Z6682,Z2235,Z2235⟩,(R u64 (R u60 Z3071 60) 64)⟩,⟨⟨Z934,Z4550,Z934,Z934⟩,⟨(R u60 (R u12 Z1432 12) 60),(R Z5674 u102 102),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u109 Z2362 109),Z6869,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z985,(R Z4654 u112 112),Z985,Z985⟩,⟨(R u93 Z1486 93),Z5741,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2506 113),Z6948,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z3716,(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨Z1108,Z5087,Z1108,Z1108⟩,⟨(R Z1654 u128 128),Z6059,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2714 113),Z7309,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z491,(R (R Z4032 u72 72) u112 112),Z491,Z491⟩,⟨Z1218,Z5328,Z1218,Z1218⟩,⟨(R u109 Z2110 109),Z6468,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2993 u124 124),Z7653,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z724,Z4344,Z724,Z724⟩,⟨Z1370,(R Z5522 u100 100),Z1370,Z1370⟩,⟨(R u12 Z2260 12),Z6752,(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R u64 Z3216 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3536,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1002,Z4730,Z1002,Z1002⟩,⟨(R u29 Z1504 29),(R (R Z5797 u102 102) u112 112),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2523 49),Z7018,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z267,Z3767,Z267,Z267⟩,⟨Z1133,(R Z5155 u100 100),Z1133,Z1133⟩,⟨(R (R Z1761 u100 100) u102 102),Z6156,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2809 u56 56),Z7490,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u12 Z520 12),(R Z4156 u102 102),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨Z1254,Z5371,Z1254,Z1254⟩,⟨Z2166,Z6536,Z2166,Z2166⟩,⟨Z3041,Z7734,Z3041,Z3041⟩⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),Z4422,(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112)⟩,⟨Z1396,Z5571,Z1396,Z1396⟩,⟨(R u45 Z2306 45),Z6809,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3595,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1020,(R Z4820 u72 72),Z1020,Z1020⟩,⟨(R u93 Z1536 93),(R Z5868 u112 112),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2556 113),Z7107,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z324 u39 39),Z3830,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1158,Z5207,Z1158,Z1158⟩,⟨Z1828,Z6244,Z1828,Z1828⟩,⟨(R u103 Z2833 103),Z7524,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4216 u100 100),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1323,(R Z5411 u112 112),Z1323,Z1323⟩,⟨Z2189,Z6596,Z2189,Z2189⟩,⟨(R u64 (R u60 Z3058 60) 64),Z7825,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨Z921,Z4512,Z921,Z921⟩,⟨Z1418,(R Z5633 u112 112),Z1418,Z1418⟩,⟨Z2329,Z6832,Z2329,Z2329⟩,Z3363⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3651,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1037,(R (R (R Z4871 u72 72) u102 102) u112 112),Z1037,Z1037⟩,⟨(R u93 Z1583 93),Z6004,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2605 113),Z7202,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z3887,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1195,Z5267,Z1195,Z1195⟩,⟨(R Z1948 u40 40),Z6404,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2934 113),Z7598,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4278 u102 102),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1348,Z5463,Z1348,Z1348⟩,⟨Z2239,Z6704,Z2239,Z2239⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z943,(R Z4568 u100 100),Z943,Z943⟩,⟨Z1444,Z5692,Z1444,Z1444⟩,⟨(R u45 Z2383 45),Z6888,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3501,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z990,Z4670,Z990,Z990⟩,⟨(R u93 Z1491 93),Z5752,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2510 113),Z6961,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3733,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1117,Z5114,Z1117,Z1117⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6076,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2754,Z7321,Z2754,Z2754⟩⟩,⟨⟨Z504,(R Z4048 u72 72),Z504,Z504⟩,⟨(R Z1227 u56 56),Z5339,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2133,Z6484,Z2133,Z2133⟩,⟨Z2997,Z7671,Z2997,Z2997⟩⟩,⟨⟨(R Z748 u16 16),Z4362,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1382,(R Z5533 u102 102),Z1382,Z1382⟩,⟨(R (R (R Z2291 u76 76) u112 112) u124 124),Z6768,(R (R (R Z2291 u76 76) u112 112) u124 124),(R (R (R Z2291 u76 76) u112 112) u124 124)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3564,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1006,(R Z4761 u72 72),Z1006,Z1006⟩,⟨(R u29 Z1508 29),(R Z5806 u102 102),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2528 49),Z7042,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3794,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1140,(R (R Z5160 u102 102) u112 112),Z1140,Z1140⟩,⟨(R Z1787 u39 39),Z6184,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u120 Z2815 120),Z7501,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z550,(R Z4171 u112 112),Z550,Z550⟩,⟨(R u93 Z1281 93),(R (R Z5377 u100 100) u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2174,Z6544,Z2174,Z2174⟩,⟨Z3045,Z7738,Z3045,Z3045⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4450 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1403,(R Z5580 u112 112),Z1403,Z1403⟩,⟨(R u109 Z2314 109),Z6815,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3616,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1024,(R (R Z4833 u72 72) u112 112),Z1024,Z1024⟩,⟨(R u29 Z1555 29),Z5968,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2575,Z7121,Z2575,Z2575⟩⟩,⟨⟨(R u103 Z342 103),Z3861,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1170,Z5221,Z1170,Z1170⟩,⟨Z1838,Z6260,Z1838,Z1838⟩,⟨(R u120 (R u104 Z2876 104) 120),Z7568,(R u120 (R u104 Z2876 104) 120),(R u120 (R u104 Z2876 104) 120)⟩⟩,⟨⟨(R u12 Z574 12),(R Z4236 u112 112),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1330,(R Z5426 u112 112),Z1330,Z1330⟩,⟨Z2211,Z6644,Z2211,Z2211⟩,(R u60 Z3062 60)⟩,⟨⟨Z925,Z4527,Z925,Z925⟩,⟨(R u60 Z1422 60),(R Z5645 u112 112),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2333 45),Z6841,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3390⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3671,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1041,(R Z4888 u72 72),Z1041,Z1041⟩,⟨(R u93 Z1593 93),Z6020,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2615 113),Z7220,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3986 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1199,(R Z5284 u102 102),Z1199,Z1199⟩,⟨(R u104 (R u103 Z2007 103) 104),Z6416,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u60 Z2949 60),Z7634,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4296 u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1353,(R Z5480 u102 102),Z1353,Z1353⟩,⟨Z2244,Z6724,Z2244,Z2244⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z960,(R Z4587 u100 100),Z960,Z960⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z5701 u112 112),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 Z2395 45),Z6903,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3463,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z970,(R (R Z4602 u102 102) u112 112),Z970,Z970⟩,⟨(R u29 Z1470 29),(R Z5719 u102 102),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6912,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u12 Z161 12),Z3679,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u93 Z1077 93),(R Z4903 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1627 u16 16),Z6036,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u60 Z2648 60),Z7245,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z459,(R Z4002 u72 72),Z459,Z459⟩,⟨Z1204,(R Z5305 u112 112),Z1204,Z1204⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6440,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2978,Z7640,Z2978,Z2978⟩⟩,⟨⟨(R Z693 u16 16),Z4320,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1358,Z5498,Z1358,Z1358⟩,⟨(R u12 Z2251 12),Z6739,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3204⟩⟩,⟨⟨⟨Z35,Z3512,Z35,Z35⟩,⟨Z995,Z4692,Z995,Z995⟩,⟨(R u93 Z1497 93),(R Z5772 u100 100),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2515 113),Z6979,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z244,Z3756,Z244,Z244⟩,⟨Z1122,(R Z5133 u112 112),Z1122,Z1122⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6108,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u120 Z2771 120),Z7341,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z510,Z4132,Z510,Z510⟩,⟨(R u120 Z1234 120),Z5351,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2157,Z6512,Z2157,Z2157⟩,⟨(R u60 Z3009 60),Z7688,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u80 Z758 80),Z4378,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1389,(R Z5544 u100 100),Z1389,Z1389⟩,⟨(R u45 Z2299 45),Z6795,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u64 Z3268 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3572,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1011,(R Z4783 u72 72),Z1011,Z1011⟩,⟨(R u93 Z1529 93),Z5842,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2549 113),Z7066,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3811,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1146,(R Z5178 u112 112),Z1146,Z1146⟩,⟨(R u103 Z1809 103),Z6200,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u120 Z2820 120),Z7507,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z557,Z4190,Z557,Z557⟩,⟨(R u93 Z1299 93),(R Z5389 u102 102),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2179,Z6564,Z2179,Z2179⟩,⟨(R Z3050 u124 124),Z7752,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z894,Z4470,Z894,Z894⟩,⟨Z1409,(R Z5610 u100 100),Z1409,Z1409⟩,⟨(R u109 Z2319 109),Z6823,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3633,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1029,(R Z4848 u72 72),Z1029,Z1029⟩,⟨(R u29 Z1566 29),Z5982,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2588 49),Z7135,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3877,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1179,(R Z5242 u112 112),Z1179,Z1179⟩,⟨Z1871,Z6284,Z1871,Z1871⟩,⟨(R (R u120 Z2888 120) u128 128),Z7576,(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4254,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1337,(R Z5445 u102 102),Z1337,Z1337⟩,⟨Z2224,Z6668,Z2224,Z2224⟩,(R u60 Z3067 60)⟩,⟨⟨Z931,Z4546,Z931,Z931⟩,⟨(R u60 Z1428 60),Z5661,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2338 45),Z6865,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z981,(R Z4616 u102 102),Z981,Z981⟩,⟨(R u29 Z1483 29),(R Z5733 u112 112),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2491 49),Z6921,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3712,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1095,(R Z5078 u100 100),Z1095,Z1095⟩,⟨(R u80 Z1644 80),Z6055,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2682 49),Z7285,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4014 u72 72) u102 102),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1212,Z5321,Z1212,Z1212⟩,⟨(R u103 Z2029 103),Z6452,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2990,Z7646,Z2990,Z2990⟩⟩,⟨⟨(R u80 Z708 80),(R Z4332 u100 100),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1363,(R Z5516 u112 112),Z1363,Z1363⟩,⟨(R u12 Z2257 12),Z6745,(R u12 Z2257 12),(R u12 Z2257 12)⟩,(R Z3208 u128 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3530,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z999,(R Z4706 u112 112),Z999,Z999⟩,⟨(R u29 Z1501 29),(R (R Z5782 u100 100) u112 112),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2519 113),Z6987,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z261,Z3761,Z261,Z261⟩,⟨Z1128,Z5147,Z1128,Z1128⟩,⟨Z1736,Z6128,Z1736,Z1736⟩,⟨(R Z2785 u102 102),Z7381,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u12 Z517 12),Z4146,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u120 Z1242 120),Z5362,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2162,Z6525,Z2162,Z2162⟩,⟨Z3025,Z7699,Z3025,Z3025⟩⟩,⟨⟨(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),(R Z4403 u112 112),(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112)⟩,⟨Z1393,(R (R Z5554 u102 102) u112 112),Z1393,Z1393⟩,⟨(R u45 Z2303 45),Z6806,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨⟨Z88,Z3589,Z88,Z88⟩,⟨Z1017,(R Z4807 u72 72),Z1017,Z1017⟩,⟨(R u93 Z1533 93),(R Z5855 u112 112),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2553 113),Z7096,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z308,Z3820,Z308,Z308⟩,⟨Z1151,Z5192,Z1151,Z1151⟩,⟨Z1822,Z6224,Z1822,Z1822⟩,⟨(R u103 Z2827 103),Z7516,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z561 u76 76),Z4206,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1316,(R Z5403 u112 112),Z1316,Z1316⟩,⟨Z2184,Z6584,Z2184,Z2184⟩,⟨(R u60 Z3055 60),Z7778,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z907,(R Z4495 u112 112),Z907,Z907⟩,⟨Z1415,(R Z5618 u102 102),Z1415,Z1415⟩,⟨(R u109 Z2323 109),Z6827,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3644,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1034,(R (R Z4862 u72 72) u100 100),Z1034,Z1034⟩,⟨(R u93 Z1580 93),Z5992,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2602 113),Z7158,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z365,Z3881,Z365,Z365⟩,⟨Z1190,Z5262,Z1190,Z1190⟩,⟨(R Z1945 u40 40),Z6356,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2927 113),Z7586,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4270,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1344,(R Z5455 u102 102),Z1344,Z1344⟩,⟨Z2236,Z6684,Z2236,Z2236⟩,(R u60 Z3072 60)⟩,⟨⟨Z936,Z4551,Z936,Z936⟩,⟨(R u60 (R u12 Z1433 12) 60),(R (R Z5675 u102 102) u112 112),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u109 Z2365 109),Z6876,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3496,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z986,(R Z4655 u112 112),Z986,Z986⟩,⟨(R u93 Z1488 93),Z5742,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2507 113),Z6956,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z194,Z3718,Z194,Z194⟩,⟨Z1111,(R Z5097 u112 112),Z1111,Z1111⟩,⟨Z1659,Z6060,Z1659,Z1659⟩,⟨(R u113 Z2720 113),Z7314,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z492,(R Z4042 u72 72),Z492,Z492⟩,⟨(R Z1223 u56 56),Z5334,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u109 Z2116 109),Z6472,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2994 u124 124),Z7654,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4350 u112 112),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1374,Z5526,Z1374,Z1374⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6757,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,Z3237⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3540,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1003,Z4731,Z1003,Z1003⟩,⟨(R u29 Z1505 29),(R Z5800 u102 102),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2524 49),Z7022,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z268,Z3773,Z268,Z268⟩,⟨Z1134,(R Z5156 u100 100),Z1134,Z1134⟩,⟨(R Z1762 u100 100),Z6160,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2810 u39 39) u56 56),Z7494,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u12 Z522 12),Z4163,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1255 29),Z5372,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2170,Z6541,Z2170,Z2170⟩,⟨Z3042,Z7735,Z3042,Z3042⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),Z4426,(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112)⟩,⟨Z1400,(R Z5572 u112 112),Z1400,Z1400⟩,⟨(R u45 Z2310 45),Z6811,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u64 (R Z3288 u56 56) 64)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3613,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1021,(R (R Z4821 u72 72) u112 112),Z1021,Z1021⟩,⟨Z1552,Z5956,Z1552,Z1552⟩,⟨(R u113 Z2557 113),Z7111,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3854,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1160,Z5211,Z1160,Z1160⟩,⟨Z1832,Z6248,Z1832,Z1832⟩,⟨(R u120 Z2867 120),Z7532,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4233 u112 112),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1327,Z5417,Z1327,Z1327⟩,⟨Z2197,Z6632,Z2197,Z2197⟩,⟨(R u64 (R u60 Z3059 60) 64),Z7835,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨Z922,(R Z4516 u100 100),Z922,Z922⟩,⟨(R u12 Z1419 12),Z5637,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2330 45),Z6833,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3373⟩⟩,⟨⟨⟨Z139,Z3652,Z139,Z139⟩,⟨Z1038,(R (R Z4874 u72 72) u102 102),Z1038,Z1038⟩,⟨(R u93 Z1590 93),Z6008,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2612 113),Z7203,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z3888,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1196,(R (R Z5272 u100 100) u112 112),Z1196,Z1196⟩,⟨(R Z1950 u40 40),Z6406,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2939 113),Z7618,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4286,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1349,(R (R Z5468 u100 100) u112 112),Z1349,Z1349⟩,⟨Z2240,Z6713,Z2240,Z2240⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z957,(R (R Z4571 u100 100) u112 112),Z957,Z957⟩,⟨Z1450,(R Z5693 u112 112),Z1450,Z1450⟩,⟨(R u45 Z2385 45),Z6890,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3503,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z991,Z4671,Z991,Z991⟩,⟨(R u93 Z1492 93),(R (R (R Z5756 u100 100) u102 102) u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2511 113),Z6966,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3735,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1118,(R Z5117 u100 100),Z1118,Z1118⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6080,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2756 u56 56),Z7323,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z506 u76 76),Z4122,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1228,(R Z5342 u100 100),Z1228,Z1228⟩,⟨Z2136,Z6488,Z2136,Z2136⟩,⟨(R Z2998 u124 124),Z7673,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z750,Z4366,Z750,Z750⟩,⟨Z1383,Z5536,Z1383,Z1383⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),Z6770,(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3566,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1007,(R (R Z4763 u72 72) u112 112),Z1007,Z1007⟩,⟨(R u29 Z1509 29),(R (R Z5809 u102 102) u112 112),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2529 49),Z7046,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3795,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1142,(R Z5163 u102 102),Z1142,Z1142⟩,⟨(R Z1788 u39 39),Z6187,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u120 (R u103 Z2816 103) 120),Z7502,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z551,(R Z4172 u112 112),Z551,Z551⟩,⟨(R u93 Z1286 93),(R Z5380 u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2175,Z6548,Z2175,Z2175⟩,⟨(R Z3046 u124 124),Z7748,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4451 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1404,Z5586,Z1404,Z1404⟩,⟨(R u109 Z2315 109),Z6818,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3617,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1025,(R Z4837 u72 72),Z1025,Z1025⟩,⟨(R u29 Z1556 29),Z5974,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2576 49),Z7122,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z343,Z3866,Z343,Z343⟩,⟨Z1172,Z5224,Z1172,Z1172⟩,⟨(R Z1839 u40 40),Z6268,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u120 (R u104 Z2878 104) 120),Z7569,(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨(R u12 Z575 12),Z4247,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1332,Z5430,Z1332,Z1332⟩,⟨Z2212,Z6648,Z2212,Z2212⟩,(R u64 (R u60 Z3063 60) 64)⟩,⟨⟨Z926,Z4531,Z926,Z926⟩,⟨(R u60 (R u12 Z1423 12) 60),(R Z5646 u112 112),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u45 Z2334 45),Z6845,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3392⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3672,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1042,(R (R Z4889 u72 72) u112 112),Z1042,Z1042⟩,⟨(R u93 Z1594 93),Z6024,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2616 113),Z7224,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3990 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1200,(R Z5293 u112 112),Z1200,Z1200⟩,⟨(R u104 (R u103 Z2008 103) 104),Z6424,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u60 Z2958 60),Z7636,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4306,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1354,Z5488,Z1354,Z1354⟩,⟨(R u60 Z2245 60),Z6726,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3158⟩,⟨⟨Z962,(R Z4588 u100 100),Z962,Z962⟩,⟨(R (R Z1464 u76 76) u124 124),Z5707,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u45 Z2398 45),Z6905,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3456⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28301 ok28301)
