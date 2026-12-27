import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s40833 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445881521099734106334) (lf 57349) (lf 57349)) (node (lf 1315106070263537668) (lf 109960827043856) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 117111747322053) (lf 1130481580922486792) (lf 117111747322053) (lf 117111747322053)) (node (lf 106390194929471084095537232) (lf 1098987171132375110) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 9731907719) (lf 3522845) (lf 9731907719) (lf 9731907719)) (node (lf 1062944631225090188) (lf 105565330604086) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13758980235) (lf 1130485979371716622) (lf 13758980235) (lf 13758980235)) (node (lf 16577781927) (lf 972852292208689160) (lf 16577781927) (lf 16577781927))) (node (node (lf 10671480967) (lf 3342673) (lf 10671480967) (lf 10671480967)) (node (lf 134702591025317) (lf 123155772080156) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610133) (lf 1130522263792844822) (lf 64327403610133) (lf 64327403610133)) (node (lf 110621361578709332567834670) (lf 1107975676206120996) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10256632915856606773254) (lf 3539325) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 2056363) (lf 7822239241346715402292) (lf 2056363) (lf 2056363)) (node (lf 123159866687688) (lf 138001997414448) (lf 123159866687688) (lf 123159866687688)) (lf 134706483601589))) (node (node (node (lf 2483101701) (lf 141304359002353) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912193109417990) (lf 109961632350236) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12027736550504451858438) (lf 85221278613512) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1925349) (lf 135247849717787) (lf 1925349) (lf 1925349))) (node (node (lf 24740957888523) (lf 3309863) (lf 24740957888523) (lf 24740957888523)) (node (lf 91277957943850287122137102) (lf 112163608428616) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306960629957) (lf 1130522263255973902) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175145161) (lf 1098955282677366796) (lf 16175145161) (lf 16175145161))) (node (node (lf 26939175837705) (lf 3408225) (lf 26939175837705) (lf 26939175837705)) (node (lf 65424633159703) (lf 131951999451166) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002018649834406084) (lf 882795697320525860) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16040911023) (lf 1108015258624950320) (lf 16040911023) (lf 16040911023))) (node (node (lf 1269787) (lf 112159850332176) (lf 1269787) (lf 1269787)) (node (lf 16980123837) (lf 131953610063926) (lf 16980123837) (lf 16980123837)) (node (lf 1826971) (lf 138005219033136) (lf 1826971) (lf 1826971)) (lf 13798700558169410289718))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (node (lf 15637880969) (lf 117658348077086) (lf 15637880969) (lf 15637880969)) (node (lf 44535120453641) (lf 698136016963354636) (lf 44535120453641) (lf 44535120453641)) (node (lf 6778560549) (lf 1071984265065775208) (lf 6778560549) (lf 6778560549))) (node (node (lf 95117487743109) (lf 3424567) (lf 95117487743109) (lf 95117487743109)) (node (lf 35737416622097) (lf 131955623329876) (lf 35737416622097) (lf 35737416622097)) (node (lf 130856783528134) (lf 1130494775867523092) (lf 130856783528134) (lf 130856783528134)) (node (lf 68727060930605) (lf 1107963581577953294) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9731932296) (lf 3244397) (lf 9731932296) (lf 9731932296)) (node (lf 9076653869361651826838) (lf 100067101294636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610110881991) (lf 1107975678689460260) (lf 122610110881991) (lf 122610110881991)) (node (lf 70926084153425) (lf 9076861042636729712710) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 990895282651873428) (lf 7379409277394614468624) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8523341855) (lf 9372081002112122585152) (lf 8523341855) (lf 8523341855)) (node (lf 8389369885) (lf 1130537659237564472) (lf 8389369885) (lf 8389369885)) (lf 2072827))) (node (node (node (lf 11208302727) (lf 3293449) (lf 11208302727) (lf 11208302727)) (node (lf 24741897609229) (lf 139649520484396) (lf 24741897609229) (lf 24741897609229)) (node (lf 110514274869385) (lf 85221547048972) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274535) (lf 1153059509154873452) (lf 7047274535) (lf 7047274535))) (node (node (lf 25840603766799) (lf 3227973) (lf 25840603766799) (lf 25840603766799)) (node (lf 12282388627) (lf 139654889193596) (lf 12282388627) (lf 12282388627)) (node (lf 12396716465226405969936) (lf 1130537656821645332) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 139104396091565) (lf 1062931982679932950) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117108525670547) (lf 3342709) (lf 117108525670547) (lf 117108525670547)) (node (lf 516139) (lf 7084369475098456277038) (lf 516139) (lf 516139)) (node (lf 9076798001593970114710) (lf 1130531060959739942) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 7986913395)) (node (node (lf 4362330129) (lf 7527055287578597376016) (lf 4362330129) (lf 4362330129)) (node (lf 96718788228421268288241712) (lf 123159664394326) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8523603999) (lf 1098986071620747332) (lf 8523603999) (lf 8523603999)) (lf 9445872513900345131228)))) (node (node (node (node (lf 155659) (lf 9408965512754617893054) (lf 155659) (lf 155659)) (node (lf 12148056197) (lf 8855401004873196158992) (lf 12148056197) (lf 12148056197)) (node (lf 117111478853765) (lf 738675560167014408) (lf 117111478853765) (lf 117111478853765)) (node (lf 1153045214564942040) (lf 1153030366660919366) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 13490004101) (lf 3211553) (lf 13490004101) (lf 13490004101)) (node (lf 1433647) (lf 123157516910646) (lf 1433647) (lf 1433647)) (node (lf 44535388921925) (lf 1130494775464869902) (lf 44535388921925) (lf 44535388921925)) (node (lf 13282160193960349040712) (lf 1062924286098538504) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1187857) (lf 3424599) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424759972) (lf 139648446742556) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311307530389) (lf 1130533258909286422) (lf 119311307530389) (lf 119311307530389)) (node (lf 140203907735787) (lf 972868784883367974) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 100615985488019) (lf 3441023) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575917) (lf 105565196386356) (lf 4362575917) (lf 4362575917)) (node (lf 778315) (lf 138003205521456) (lf 778315) (lf 778315)) (lf 1135041812513980628))) (node (node (node (lf 2483200005) (lf 141304358904001) (lf 2483200005) (lf 2483200005)) (node (lf 12282290311) (lf 131951865233436) (lf 12282290311) (lf 12282290311)) (node (lf 13490512007) (lf 1044920334828765192) (lf 13490512007) (lf 13490512007)) (node (lf 1990891) (lf 140754333728848) (lf 1990891) (lf 1990891))) (node (node (lf 42334217707533) (lf 3440941) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015105872015) (lf 1638472) (lf 105015105872015) (lf 105015105872015)) (node (lf 990904631520952460) (lf 1130533258372415502) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 109412288176133265261412394) (lf 1044912086343876620) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 44533509398541) (lf 3195235) (lf 44533509398541) (lf 44533509398541)) (node (lf 135802102669479) (lf 7379481350381815316524) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002017000365523092) (lf 90170356006948) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129856946281) (lf 9076770962947600744504) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1302683) (lf 1179664) (lf 1302683) (lf 1302683)) (node (lf 12684992669) (lf 8855355995265201438784) (lf 12684992669) (lf 12684992669)) (node (lf 2056395) (lf 1130511270958104632) (lf 2056395) (lf 2056395)) (lf 135805995245751))) (node (node (node (lf 1543577607) (lf 3285391) (lf 1543577607) (lf 1543577607)) (node (lf 127555698213000) (lf 138549069316126) (lf 127555698213000) (lf 127555698213000)) (node (lf 48933703852101) (lf 1130485979237498892) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241445) (lf 1108013062084804712) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552868493) (lf 3309881) (lf 112711552868493) (lf 112711552868493)) (node (lf 62126769446957) (lf 123159664394326) (lf 62126769446957) (lf 62126769446957)) (node (lf 130856783495310) (lf 882790749048438804) (lf 130856783495310) (lf 130856783495310)) (node (lf 110016824881924623630630956) (lf 1062927584633421838) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 12013707411) (lf 3260783) (lf 12013707411) (lf 12013707411)) (node (lf 1405158271937331252) (lf 8855337969871575646252) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 119311441649815) (lf 91269867372582) (lf 119311441649815) (lf 119311441649815)) (node (lf 111225344864161882050265136) (lf 1153051255569743952) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 2080563215) (lf 6420241635954756255760) (lf 2080563215) (lf 2080563215)) (node (lf 17114341567) (lf 116561655005256) (lf 17114341567) (lf 17114341567)) (node (lf 15101304989) (lf 891820488761327684) (lf 15101304989) (lf 15101304989)) (lf 2072701))) (node (node (node (lf 13355835527) (lf 3162383) (lf 13355835527) (lf 13355835527)) (node (lf 59926672416781) (lf 112161863598126) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107668906181) (lf 1044920335097200652) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986798663) (lf 1130538762373087342) (lf 7986798663) (lf 7986798663))) (node (node (lf 9961448981879765196806) (lf 3211591) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 1482805) (lf 6641602571436743295004) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 1130493676490096662) (lf 1728595) (lf 1728595)) (node (lf 9298240007368016167116) (lf 9076870023447705403414) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 117110136348821) (lf 3277175) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548467) (lf 8855256906177794457646) (lf 1548467) (lf 1548467)) (node (lf 53332287332425) (lf 1130534359494672422) (lf 53332287332425) (lf 53332287332425)) (lf 16577880275)) (node (node (lf 6509797393) (lf 7527082309176361648144) (lf 6509797393) (lf 6509797393)) (node (lf 1153027620231151800) (lf 138553498501216) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101321375) (lf 1153029267149291588) (lf 15101321375) (lf 15101321375)) (lf 9335178535360133824700)))) (node (node (node (node (lf 1204357) (lf 70927023841345) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 138548129792016) (lf 125906229502117) (lf 125906229502117)) (node (lf 954875284611965060) (lf 85221278351368) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 843877) (lf 127553751547984) (lf 843877) (lf 843877))) (node (node (lf 1006739467) (lf 3227941) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994319) (lf 109964048269376) (lf 34637904994319) (lf 34637904994319)) (node (lf 59928820162573) (lf 1130504671069667342) (lf 59928820162573) (lf 59928820162573)) (node (lf 1621357445551800392) (lf 639588116121894924) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 44531361898509) (lf 3277145) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002857885867424645268) (lf 7084369466302363254814) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134705007239381) (lf 1130538756467507222) (lf 134705007239381) (lf 134705007239381)) (node (lf 132507192058031) (lf 972885277557686320) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118209782210711) (lf 85771570872336) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074909) (lf 116560312827956) (lf 4094074909) (lf 4094074909)) (node (lf 1827037) (lf 129752774836272) (lf 1827037) (lf 1827037)) (lf 9298262528114529304756))) (node (node (node (lf 10000343173) (lf 141304224555201) (lf 10000343173) (lf 10000343173)) (node (lf 11208532105) (lf 94568603549726) (lf 11208532105) (lf 11208532105)) (node (lf 1035945575462789254) (lf 1071941932593037320) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7852597349) (lf 1130533263338471512) (lf 7852597349) (lf 7852597349))) (node (node (lf 81000834017453136398098436) (lf 3178801) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 855780147877691534) (lf 117661435084876) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1062970472097415308) (lf 1130537656418992142) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040943787) (lf 9445795892225754628108) (lf 16040943787) (lf 16040943787))) (node (node (lf 5436219409) (lf 3178857) (lf 5436219409) (lf 5436219409)) (node (lf 105015642742935) (lf 7084360466799689891884) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106488855) (lf 1044925283906158628) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856913489) (lf 972885277557784644) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1946329101) (lf 6346382602065745772560) (lf 1946329101) (lf 1946329101)) (node (lf 4362592311) (lf 116561118134336) (lf 4362592311) (lf 4362592311)) (node (lf 6510321749) (lf 138001057972280) (lf 6510321749) (lf 6510321749)) (lf 1144050111280365750))) (node (node (node (lf 2617368583) (lf 3449251) (lf 2617368583) (lf 2617368583)) (node (lf 11745468587) (lf 105564659515436) (lf 11745468587) (lf 11745468587)) (node (lf 48933166948361) (lf 1130494775330652172) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547845) (lf 1071986464089030764) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552966797) (lf 3522875) (lf 112711552966797) (lf 112711552966797)) (node (lf 11216124835161333678124) (lf 131956428636256) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 44535388905489) (lf 85222083919892) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057873101) (lf 9076861011850404134926) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7748434236364146507923) (lf 3375473) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288719541) (lf 8855355984270085161004) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804653068487) (lf 1130511269750145062) (lf 135804653068487) (lf 135804653068487)) (node (lf 141303419363561) (lf 9445840970003470270552) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 855771350710796430) (lf 7527046280379342618640) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819226783) (lf 139651399532616) (lf 12819226783) (lf 12819226783)) (node (lf 16980353229) (lf 972885282054144068) (lf 16980353229) (lf 16980353229)) (lf 114852675792889672121417788))) (node (node (node (lf 1122313) (lf 3162391) (lf 1122313) (lf 1122313)) (node (lf 90673421238059478307651596) (lf 1425454) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1044953874296258756) (lf 1071941932861472780) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040927463) (lf 1153059509691744372) (lf 16040927463) (lf 16040927463))) (node (node (lf 87420906365063) (lf 3342663) (lf 87420906365063) (lf 87420906365063)) (node (lf 64325255864341) (lf 6715398554930970476572) (lf 64325255864341) (lf 64325255864341)) (node (lf 14295916691) (lf 137998776008726) (lf 14295916691) (lf 14295916691)) (node (lf 9298226494919463764140) (lf 828752496758816804) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 954862087519248530) (lf 3187075) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1564851) (lf 7527172397661583638574) (lf 1564851) (lf 1564851)) (node (lf 1549291054346960968) (lf 1130538757541249062) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 2007157)) (node (node (lf 1297089471254331408) (lf 7379562399781945344016) (lf 1297089471254331408) (lf 1297089471254331408)) (node (lf 140750441906360) (lf 139654889193596) (lf 140750441906360) (lf 140750441906360)) (node (lf 2089183) (lf 972886381565771846) (lf 2089183) (lf 2089183)) (lf 115457138711704186634616894)))) (node (node (node (node (lf 80273610948740) (lf 70926889525345) (lf 80273610948740) (lf 80273610948740)) (node (lf 1324087980348203014) (lf 95667980976156) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1630279) (lf 882790748243132424) (lf 1630279) (lf 1630279)) (node (lf 942183) (lf 130852286480464) (lf 942183) (lf 942183))) (node (node (lf 11476787339) (lf 3162407) (lf 11476787339) (lf 11476787339)) (node (lf 61026049777679) (lf 131954281152576) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939107644646129676) (lf 1130512367651176462) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638257865) (lf 76971183046668) (lf 15638257865) (lf 15638257865))) (node (node (lf 3288473615) (lf 3490139) (lf 3288473615) (lf 3288473615)) (node (lf 31339772698647) (lf 8265042151815214858270) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704738771093) (lf 90170355744804) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114718443) (lf 134148203872304) (lf 17114718443) (lf 17114718443))) (node (node (lf 963870386419851410) (lf 98965710602256) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8389107741) (lf 7896107283534492270646) (lf 8389107741) (lf 8389107741)) (node (lf 1810587) (lf 134150821412912) (lf 1810587) (lf 1810587)) (lf 69826975031351))) (node (node (node (lf 11074117765) (lf 1157564759124213952) (lf 11074117765) (lf 11074117765)) (node (lf 15637733513) (lf 105563719991326) (lf 15637733513) (lf 15637733513)) (node (lf 57729259987013) (lf 1107970729612066824) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693637) (lf 1130538760896692312) (lf 7315693637) (lf 7315693637))) (node (node (lf 95118293049483) (lf 3375413) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176664227982) (lf 138552156323916) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040845511) (lf 1130485979774369812) (lf 16040845511) (lf 16040845511)) (node (lf 68726792478797) (lf 747675608838094862) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 79724123619464) (lf 3309929) (lf 79724123619464) (lf 79724123619464)) (node (lf 7010591510958326464662) (lf 8264952087519248678956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151126) (lf 1071946881670430756) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129722695761) (lf 9076861041537218084932) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 121508719730837) (lf 85771570872336) (lf 121508719730837) (lf 121508719730837)) (node (lf 4228309023) (lf 123158187999296) (lf 4228309023) (lf 4228309023)) (node (lf 6241820749) (lf 1130531062167699512) (lf 6241820749) (lf 6241820749)) (lf 9372058511608756486326))) (node (node (node (lf 4765048839) (lf 3178761) (lf 4765048839) (lf 4765048839)) (node (lf 15772016811) (lf 117659287601196) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874249) (lf 882790748511567884) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 1108015258624950299) (lf 1892455) (lf 1892455))) (node (node (lf 7527046286980976582794) (lf 3522881) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3691421747) (lf 138554572243056) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192777) (lf 1130531059751780372) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104396091621) (lf 9076861015148939018260) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 46732801187861) (lf 3178869) (lf 46732801187861) (lf 46732801187861)) (node (lf 105565532897460) (lf 9298167914032467279916) (lf 105565532897460) (lf 105565532897460)) (node (lf 8191327264458147414166) (lf 137999850012710) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140753663541484) (lf 9445831973799331790956) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 8191210140077751713934) (lf 9297933711458680799248) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738222010417) (lf 131955086458956) (lf 35738222010417) (lf 35738222010417)) (node (lf 8523620447) (lf 1062957274601717828) (lf 8523620447) (lf 8523620447)) (lf 141304224653533))) (node (node (node (lf 9740205138888510980100) (lf 3326231) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130303739076749) (lf 117659824472116) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044953874296258696) (lf 1107970729880502284) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16577847527) (lf 630578719991365640) (lf 16577847527) (lf 16577847527))) (node (node (lf 10671497359) (lf 3178833) (lf 10671497359) (lf 10671497359)) (node (lf 101716973740181) (lf 105563585773596) (lf 101716973740181) (lf 101716973740181)) (node (lf 1089988771796639890) (lf 891797948437413910) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 69826572574823) (lf 1044925280483409956) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1237015) (lf 3416479) (lf 1237015) (lf 1237015)) (node (lf 1466539) (lf 8855392014166615818286) (lf 1466539) (lf 1466539)) (node (lf 123709622493385) (lf 138001057775664) (lf 123709622493385) (lf 123709622493385)) (lf 13724936101522781798452)) (node (node (lf 55528894341157) (lf 9371810759746200797200) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953868503918762827780) (lf 129752774959212) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 70925010280529) (lf 1062958374113345606) (lf 70925010280529) (lf 70925010280529)) (lf 141304358887647))))) (node (node (node (node (node (lf 90117) (lf 9445881521099734106302) (lf 90117) (lf 90117)) (node (lf 12148121765) (lf 8855355968876922372112) (lf 12148121765) (lf 12148121765)) (node (lf 125907840344261) (lf 698139315229851656) (lf 125907840344261) (lf 125907840344261)) (node (lf 141302345474265) (lf 1130537660177088582) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 110510650499207) (lf 3359007) (lf 110510650499207) (lf 110510650499207)) (node (lf 1062952877763674252) (lf 109963377180726) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1925323) (lf 738675560569667598) (lf 1925323) (lf 1925323)) (node (lf 15503777959) (lf 7969876220142187741192) (lf 15503777959) (lf 15503777959))) (node (node (lf 11745222791) (lf 3424597) (lf 11745222791) (lf 11745222791)) (node (lf 134702591025301) (lf 131951865233436) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135043605) (lf 1044920335768289302) (lf 64327135043605) (lf 64327135043605)) (node (lf 13503521126143666995246) (lf 1153011673150914596) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10256777031044682629126) (lf 3359103) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 2056347) (lf 7896026217641687826484) (lf 2056347) (lf 2056347)) (node (lf 123159866671304) (lf 10402529328) (lf 123159866671304) (lf 123159866671304)) (lf 139104664461525))) (node (node (node (lf 4630585349) (lf 141304359002337) (lf 4630585349) (lf 4630585349)) (node (lf 12282355879) (lf 112160655638556) (lf 12282355879) (lf 12282355879)) (node (lf 1468229559387742214) (lf 137997836746760) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 1990885) (lf 135250333057104) (lf 1990885) (lf 1990885))) (node (node (lf 42333143932939) (lf 3326247) (lf 42333143932939) (lf 42333143932939)) (node (lf 96218744414351) (lf 117661166649416) (lf 96218744414351) (lf 96218744414351)) (node (lf 121509793800333) (lf 1044920335231418382) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080992019110461640) (lf 8707691942095406694412) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 44531361882121) (lf 3490145) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730989123407855638) (lf 138549069316126) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8117540287063797563540) (lf 1130511269615927332) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114718383) (lf 9002893914660080746552) (lf 17114718383) (lf 17114718383))) (node (node (lf 237595) (lf 116557896908816) (lf 237595) (lf 237595)) (node (lf 12685058221) (lf 138550679928886) (lf 12685058221) (lf 12685058221)) (node (lf 1728715) (lf 140747891277872) (lf 1728715) (lf 1728715)) (lf 13798732086115580952630))) (node (node (node (lf 7231862348606289805445) (lf 3195139) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101166211170440) (lf 123155906297886) (lf 101166211170440) (lf 101166211170440)) (node (lf 57730333745223) (lf 698139315498287116) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906709733) (lf 1130534363923857512) (lf 15906709733) (lf 15906709733))) (node (node (lf 112709673787525) (lf 3178809) (lf 112709673787525) (lf 112709673787525)) (node (lf 62126769446959) (lf 1736788) (lf 62126769446959) (lf 62126769446959)) (node (lf 122059348295822) (lf 85222083657748) (lf 122059348295822) (lf 122059348295822)) (node (lf 62129722466349) (lf 891790796914212878) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1204243) (lf 3309933) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 7527136367765052981292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653084887) (lf 1130538757407031332) (lf 135804653084887) (lf 135804653084887)) (node (lf 70926084153393) (lf 1071975465952673872) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 990895282651873420) (lf 7526983229984559317008) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575607) (lf 8855355999663247949896) (lf 12953575607) (lf 12953575607)) (node (lf 15101305045) (lf 1130538758749208632) (lf 15101305045) (lf 15101305045)) (lf 2089211))) (node (node (node (lf 13355786375) (lf 3326217) (lf 13355786375) (lf 13355786375)) (node (lf 33538393350181) (lf 100067235512366) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107668906183) (lf 137998105182220) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986864231) (lf 1099009161364930670) (lf 7986864231) (lf 7986864231))) (node (node (lf 25840603750411) (lf 3293509) (lf 25840603750411) (lf 25840603750411)) (node (lf 16308953267) (lf 7084261378811794538524) (lf 16308953267) (lf 16308953267)) (node (lf 12396716473473078755344) (lf 1130538756333289492) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 132507057627309) (lf 1107967979624726550) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117110136283283) (lf 3162487) (lf 117110136283283) (lf 117110136283283)) (node (lf 417835) (lf 7379517380278345973806) (lf 417835) (lf 417835)) (node (lf 1777753) (lf 1062940781927301158) (lf 1777753) (lf 1777753)) (lf 16577896691)) (node (node (lf 6509813777) (lf 8264925050528321617936) (lf 6509813777) (lf 6509813777)) (node (lf 141300197744825) (lf 139652339056726) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101321431) (lf 1130537660042870852) (lf 15101321431) (lf 15101321431)) (lf 9445872513900345131196)))) (node (node (node (node (lf 1161938600137375748) (lf 2105473) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 15369412773) (lf 123154966773776) (lf 15369412773) (lf 15369412773)) (node (lf 125907571875973) (lf 1130493675550572552) (lf 125907571875973) (lf 125907571875973)) (node (lf 140752589668572) (lf 1153059506604736582) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 13490069641) (lf 3244321) (lf 13490069641) (lf 13490069641)) (node (lf 61026184060971) (lf 1490998) (lf 61026184060971) (lf 61026184060971)) (node (lf 51132727140421) (lf 85221681004558) (lf 51132727140421) (lf 51132727140421)) (node (lf 1621357445551800420) (lf 1107960283043332104) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 9346855575561) (lf 3490135) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002857885867424759956) (lf 9372080982320913285148) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470319301) (lf 1071941933532561430) (lf 134704470319301) (lf 134704470319301)) (node (lf 16175194347) (lf 1062940778772955174) (lf 16175194347) (lf 16175194347))) (node (node (lf 118208171532435) (lf 3473791) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575901) (lf 7527172400960118521908) (lf 4362575901) (lf 4362575901)) (node (lf 778267) (lf 127553751547952) (lf 778267) (lf 778267)) (lf 1135041812513980596))) (node (node (node (lf 4630683653) (lf 141304358772929) (lf 4630683653) (lf 4630683653)) (node (lf 15503515783) (lf 1277980) (lf 15503515783) (lf 15503515783)) (node (lf 127008023060679) (lf 1130531058946473992) (lf 127008023060679) (lf 127008023060679)) (node (lf 133056612319460) (lf 1044953871208480856) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 42334217805837) (lf 3457325) (lf 42334217805837) (lf 42334217805837)) (node (lf 131404458746023) (lf 138551887888456) (lf 131404458746023) (lf 131404458746023)) (node (lf 1062962225558880396) (lf 1071941932995690510) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040960235) (lf 1062926485121794060) (lf 16040960235) (lf 16040960235))) (node (node (lf 3288473609) (lf 3309923) (lf 3288473609) (lf 3288473609)) (node (lf 135802102669463) (lf 7527055302971760164908) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002018649834291348) (lf 137999715794980) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 62129856946257) (lf 9003056044246666379320) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1269907) (lf 138548129792016) (lf 1269907) (lf 1269907)) (node (lf 16980091053) (lf 112163071557696) (lf 16980091053) (lf 16980091053)) (node (lf 1663131) (lf 891813891691561016) (lf 1663131) (lf 1663131)) (lf 140204310323415))) (node (node (node (lf 2617319431) (lf 3318163) (lf 2617319431) (lf 2617319431)) (node (lf 127555698196616) (lf 139648580960286) (lf 127555698196616) (lf 127555698196616)) (node (lf 57729796874309) (lf 738675560435449868) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443613413) (lf 1130538761970434152) (lf 16443613413) (lf 16443613413))) (node (node (lf 95118293049477) (lf 3359035) (lf 95118293049477) (lf 95118293049477)) (node (lf 62125695672337) (lf 1753174) (lf 62125695672337) (lf 62125695672337)) (node (lf 1071978770662473870) (lf 1130511268542185492) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 110016382146554406048989228) (lf 1098956382189256718) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14161191059) (lf 3285391) (lf 14161191059) (lf 14161191059)) (node (lf 171527639580724) (lf 109962706092076) (lf 171527639580724) (lf 171527639580724)) (node (lf 135804250415255) (lf 137999849750566) (lf 135804250415255) (lf 135804250415255)) (node (lf 111225898279995991998988336) (lf 9076861052532334362712) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 86441664369572064459407374) (lf 6641602564839673528336) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819292335) (lf 117661166649416) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 1130512371275055172) (lf 14832804045) (lf 14832804045)) (lf 70926889558125))) (node (node (node (lf 11208417415) (lf 3244303) (lf 11208417415) (lf 11208417415)) (node (lf 59926403915789) (lf 116559910174766) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502109321) (lf 1130531059214909452) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986798631) (lf 1153052356893474926) (lf 7986798631) (lf 7986798631))) (node (node (lf 87420906365067) (lf 3227975) (lf 87420906365067) (lf 87420906365067)) (node (lf 31339638579237) (lf 7379472334386467536924) (lf 31339638579237) (lf 31339638579237)) (node (lf 5839167571) (lf 747682760361295894) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007368016167084) (lf 9445840933719586553878) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 117110136283269) (lf 3309943) (lf 117110136283269) (lf 117110136283269)) (node (lf 1548459) (lf 100067235512366) (lf 1548459) (lf 1548459)) (node (lf 1549291054346977364) (lf 1098969578946330662) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 16577880243)) (node (node (lf 6510092317) (lf 7822230214356251344912) (lf 6510092317) (lf 6510092317)) (node (lf 1153027620231151800) (lf 139653010145376) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1827031) (lf 1153059506470518852) (lf 1827031) (lf 1827031)) (lf 2089087)))) (node (node (node (node (lf 1138823) (lf 70927023743073) (lf 1138823) (lf 1138823)) (node (lf 1026919682631049348) (lf 139647641436176) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1026932878649892996) (lf 137997836484616) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 876645) (lf 138004279394384) (lf 876645) (lf 876645))) (node (node (lf 9597722763) (lf 3260709) (lf 9597722763) (lf 9597722763)) (node (lf 61026184060943) (lf 112163071557696) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551661581) (lf 882790748645785614) (lf 59928551661581) (lf 59928551661581)) (node (lf 1621357445551784008) (lf 666609716033650700) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 1140973577) (lf 3293529) (lf 1140973577) (lf 1140973577)) (node (lf 1499191) (lf 100066161770526) (lf 1499191) (lf 1499191)) (node (lf 121510599237781) (lf 1153059503383511062) (lf 121510599237781) (lf 121510599237781)) (node (lf 17114734831) (lf 108857020432432) (lf 17114734831) (lf 17114734831))) (node (node (lf 118209782145159) (lf 86871082516496) (lf 118209782145159) (lf 118209782145159)) (node (lf 8389107765) (lf 138550545711156) (lf 8389107765) (lf 8389107765)) (node (lf 1810643) (lf 138004547862576) (lf 1810643) (lf 1810643)) (lf 1135041811574325428))) (node (node (node (lf 11074084997) (lf 141303419248833) (lf 11074084997) (lf 11074084997)) (node (lf 15637733541) (lf 95668115193886) (lf 15637733541) (lf 15637733541)) (node (lf 1646665) (lf 1130534357481406472) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 1071975468972752984) (lf 7047258181) (lf 7047258181))) (node (node (lf 86321394720907) (lf 3211569) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071961176664260774) (lf 123158993305676) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16040681671) (lf 1107970730014720014) (lf 16040681671) (lf 16040681671)) (node (lf 9224444023324234301610) (lf 675618014800035854) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 82209907429028706310520840) (lf 3211625) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 135802505322663) (lf 7379508371979579588652) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426915254295) (lf 1130531060825522212) (lf 65426915254295) (lf 65426915254295)) (node (lf 62129856913457) (lf 1062957271447371844) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 85837127663780156267462668) (lf 7084252365015470014480) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592303) (lf 117660629778496) (lf 4362592303) (lf 4362592303)) (node (lf 6510321741) (lf 972878684984377400) (lf 6510321741) (lf 6510321741)) (lf 1144050111280234678))) (node (node (node (lf 4764852231) (lf 3482023) (lf 4764852231) (lf 4764852231)) (node (lf 11611234443) (lf 109962706092076) (lf 11611234443) (lf 11611234443)) (node (lf 57729259970569) (lf 85221546786828) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 1130534364192292972) (lf 16443547813) (lf 16443547813))) (node (node (lf 6346382602072256233604) (lf 3350935) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11216124826914795126800) (lf 1835104) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62128917192781) (lf 137998642053140) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057873069) (lf 738671708118220820) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1220629) (lf 3408241) (lf 1220629) (lf 1220629)) (node (lf 12416639157) (lf 112161729380396) (lf 12416639157) (lf 12416639157)) (node (lf 122609976533143) (lf 891803996086911014) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303419347177) (lf 9076861061328427384936) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 999886538786652302) (lf 7822194185559232315408) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114325167) (lf 9298113888429124780108) (lf 17114325167) (lf 17114325167)) (node (lf 14832738461) (lf 1130522266879852612) (lf 14832738461) (lf 14832738461)) (lf 114852565098911132447113276))) (node (node (node (lf 40133315338247) (lf 3211543) (lf 40133315338247) (lf 40133315338247)) (node (lf 90673421238059478307602444) (lf 138550143057966) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 972888033719779464) (lf 1130534357749841932) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16577798375) (lf 1153056754939986038) (lf 16577798375) (lf 16577798375))) (node (node (lf 96216999387271) (lf 3391821) (lf 96216999387271) (lf 96216999387271)) (node (lf 64324987297813) (lf 95667980976156) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309215443) (lf 1130504671606538262) (lf 16309215443) (lf 16309215443)) (node (lf 9298240007367613317292) (lf 882795692287361060) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 954862087049461892) (lf 3219847) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564843) (lf 109962840309806) (lf 1564843) (lf 1564843)) (node (lf 123709622509781) (lf 1153012774474874918) (lf 123709622509781) (lf 123709622509781)) (lf 68727329415221)) (node (node (lf 1297089473536049168) (lf 8265006115321614434320) (lf 1297089473536049168) (lf 1297089473536049168)) (node (lf 1613893) (lf 85221547401228) (lf 1613893) (lf 1613893)) (node (lf 1826975) (lf 1130522267014070342) (lf 1826975) (lf 1826975)) (lf 115457138711704186097745982)))) (node (node (node (node (lf 1089541) (lf 70926889525313) (lf 1089541) (lf 1089541)) (node (lf 1324114369164197927) (lf 98966515908636) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1468229559387750471) (lf 1130511267736879112) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 942187) (lf 138004682096720) (lf 942187) (lf 942187))) (node (node (lf 13624270987) (lf 3211559) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 1572928) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939109294114897932) (lf 85221681266702) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789388489) (lf 972854491231944716) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5435957263) (lf 3539291) (lf 5435957263) (lf 5435957263)) (node (lf 65424767508519) (lf 112160789856286) (lf 65424767508519) (lf 65424767508519)) (node (lf 134705007206597) (lf 137999715532836) (lf 134705007206597) (lf 134705007206597)) (node (lf 140203773485231) (lf 135247849717808) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 963870385950048390) (lf 100065222246416) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559221) (lf 109963377180726) (lf 12953559221) (lf 12953559221)) (node (lf 1827027) (lf 138005084799024) (lf 1827027) (lf 1827027)) (lf 13798732086116386390102))) (node (node (node (lf 13221601413) (lf 1157564758318907584) (lf 13221601413) (lf 13221601413)) (node (lf 12416491657) (lf 109961766567966) (lf 12416491657) (lf 12416491657)) (node (lf 40136939708425) (lf 1130538755527983112) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693605) (lf 1153059507812696152) (lf 7315693605) (lf 7315693605))) (node (node (lf 112710479093899) (lf 3391797) (lf 112710479093899) (lf 112710479093899)) (node (lf 35737416622125) (lf 139651667968076) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966907023) (lf 738675560972320788) (lf 14966907023) (lf 14966907023)) (node (lf 68726792478765) (lf 78070694674446) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 79724123619464) (lf 3342697) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076653869361651925158) (lf 8855247897879028072492) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441748167) (lf 1130534359360454692) (lf 119311441748167) (lf 119311441748167)) (node (lf 62129722695729) (lf 9445795923012080205892) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 121508719730829) (lf 9371648630159615164432) (lf 121508719730829) (lf 121508719730829)) (node (lf 8523341879) (lf 131954281152576) (lf 8523341879) (lf 8523341879)) (node (lf 8389369941) (lf 1062950677531951160) (lf 8389369941) (lf 8389369941)) (lf 2056315))) (node (node (node (lf 79187223900077411688054791) (lf 3211529) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1053937981860438154) (lf 131952938975276) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 57730333745161) (lf 1130511268005314572) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449944167) (lf 1108015261108060268) (lf 7449944167) (lf 7449944167))) (node (node (lf 7527046286980775231620) (lf 3547567) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282405043) (lf 139654083887216) (lf 12282405043) (lf 12282405043)) (node (lf 62127843385361) (lf 1062934734143586324) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507057823949) (lf 9445795896623801139220) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10182981046450943836164) (lf 3195253) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 516157) (lf 131952938975276) (lf 516157) (lf 516157)) (node (lf 9076798002144061571222) (lf 972868789379727398) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140753663541480) (lf 9445840980998586548332) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 2080612369) (lf 6715398548333900709904) (lf 2080612369) (lf 2080612369)) (node (lf 4362543153) (lf 138552156323916) (lf 4362543153) (lf 4362543153)) (node (lf 6510338079) (lf 1130533261996294212) (lf 6510338079) (lf 6510338079)) (lf 141304224653501))) (node (node (node (lf 1188989884648439812) (lf 3375389) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 130304812884109) (lf 123157382692916) (lf 130304812884109) (lf 130304812884109)) (node (lf 1044953874296242312) (lf 1153006726154289164) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040911047) (lf 9076437670186895654920) (lf 16040911047) (lf 16040911047))) (node (node (lf 11745239183) (lf 3211601) (lf 11745239183) (lf 11745239183)) (node (lf 103916265447589) (lf 7527172387765978988572) (lf 103916265447589) (lf 103916265447589)) (node (lf 1744981) (lf 1130512368188047382) (lf 1744981) (lf 1744981)) (node (lf 69826572574767) (lf 1062939679261327396) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 30238650327059) (lf 3441021) (lf 30238650327059) (lf 30238650327059)) (node (lf 1466523) (lf 117659421818926) (lf 1466523) (lf 1466523)) (node (lf 1008925627905638600) (lf 107762541953072) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 13724904574675183108148)) (node (node (lf 1315079681447600132) (lf 7527172381168909221904) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 11953940561512800755716) (lf 698134917183275016) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 6510288977) (lf 1130533262130511942) (lf 6510288977) (lf 6510288977)) (lf 141304358887615))))) (node (node (node (node (node (lf 155653) (lf 9445881521099733975230) (lf 155653) (lf 155653)) (node (lf 11611185285) (lf 9298077826646756917264) (lf 11611185285) (lf 11611185285)) (node (lf 112713432342661) (lf 698140414741495816) (lf 112713432342661) (lf 112713432342661)) (node (lf 1153045214564942040) (lf 1107994370387132486) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 13490004103) (lf 3408159) (lf 13490004103) (lf 13490004103)) (node (lf 8707709974640019669132) (lf 112162400469046) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663115) (lf 1130493675953225742) (lf 1663115) (lf 1663115)) (node (lf 9076870068535266164902) (lf 7969885227341442498568) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11745353871) (lf 3490133) (lf 11745353871) (lf 11745353871)) (node (lf 134702322458773) (lf 9372026939125384740892) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632852) (lf 1130531059885998102) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13503584177088541573166) (lf 8707908128071660404772) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 10256777044238822162438) (lf 3383707) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9224227824150015983770) (lf 8855256909476329340980) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778333) (lf 16844980272) (lf 778333) (lf 778333)) (lf 139104664461493))) (node (node (node (lf 2483134469) (lf 141304359002305) (lf 2483134469) (lf 2483134469)) (node (lf 11745419399) (lf 117658213859356) (lf 11745419399) (lf 11745419399)) (node (lf 14430052551) (lf 972862740790706184) (lf 14430052551) (lf 14430052551)) (node (lf 1925351) (lf 138005219033168) (lf 1925351) (lf 1925351))) (node (node (lf 24740957921293) (lf 3375405) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403384971431) (lf 123158724870216) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886822541) (lf 1130531059349127182) (lf 130305886822541) (lf 130305886822541)) (node (lf 1925227) (lf 891789697402585100) (lf 1925227) (lf 1925227))) (node (node (lf 3288473613) (lf 3514795) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091735) (lf 139648580960286) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002018649834406036) (lf 891802896575283236) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9372026984762366017710) (lf 1071957873766563896) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 253979) (lf 123154966773776) (lf 253979) (lf 253979)) (node (lf 12685058205) (lf 139650191573046) (lf 12685058205) (lf 12685058205)) (node (lf 2056403) (lf 140754333728816) (lf 2056403) (lf 2056403)) (lf 140204310421719))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 127555698213028) (lf 131951999451166) (lf 127555698213028) (lf 127555698213028)) (node (lf 48933166964745) (lf 1130484879725854732) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443580645) (lf 1099005862830047336) (lf 16443580645) (lf 16443580645))) (node (node (lf 95118293082253) (lf 3211577) (lf 95118293082253) (lf 95118293082253)) (node (lf 62125695688721) (lf 138552693194836) (lf 62125695688721) (lf 62125695688721)) (node (lf 130855441318030) (lf 137998641790996) (lf 130855441318030) (lf 130855441318030)) (node (lf 68726792233005) (lf 972855590743834638) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1543675923) (lf 3162479) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 7527172396562072010796) (lf 1515577) (lf 1515577)) (node (lf 122610110881943) (lf 1153011674963247140) (lf 122610110881943) (lf 122610110881943)) (node (lf 62129454063665) (lf 1099008059235991632) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 8117414155484147122316) (lf 8264852992934283558928) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575599) (lf 112163608428616) (lf 12953575599) (lf 12953575599)) (node (lf 15101305037) (lf 1153022670079524920) (lf 15101305037) (lf 15101305037)) (lf 2056435))) (node (node (node (lf 10134610055) (lf 3195149) (lf 10134610055) (lf 10134610055)) (node (lf 26941055082509) (lf 105564793733166) (lf 26941055082509) (lf 26941055082509)) (node (lf 119310502125705) (lf 972862741059141644) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449927751) (lf 1130537662861443182) (lf 7449927751) (lf 7449927751))) (node (node (lf 81604190059559036492267526) (lf 3342661) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 16308920467) (lf 8855148809891132719132) (lf 16308920467) (lf 16308920467)) (node (lf 12396716473473078722576) (lf 1153059503249293332) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 130307497500845) (lf 9076770944255903072278) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 99516339626117) (lf 3211639) (lf 99516339626117) (lf 99516339626117)) (node (lf 94905178124558540946620442) (lf 7527091332868290822190) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 53332287348821) (lf 1130533259983028262) (lf 53332287348821) (lf 53332287348821)) (lf 16443662547)) (node (node (lf 6510092319) (lf 8855220860888101011472) (lf 6510092319) (lf 6510092319)) (node (lf 141300197728441) (lf 131956428636256) (lf 141300197728441) (lf 141300197728441)) (node (lf 1843423) (lf 1107993270875504708) (lf 1843423) (lf 1843423)) (lf 9445872513900345000124)))) (node (node (node (node (lf 1106053) (lf 70927023841393) (lf 1106053) (lf 1106053)) (node (lf 15369281669) (lf 131951059927056) (lf 15369281669) (lf 15369281669)) (node (lf 117111747289221) (lf 747682759421771784) (lf 117111747289221) (lf 117111747289221)) (node (lf 140752589668568) (lf 118757658394704) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 900799099506311300) (lf 3178789) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941189316623) (lf 138550679928886) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928820162629) (lf 137998239137806) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282160193960349040712) (lf 8560262102494514708488) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1140973581) (lf 3178841) (lf 1140973581) (lf 1140973581)) (node (lf 9002839869819446395028) (lf 94568603549726) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 117112149942421) (lf 1130534358420930582) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203907735783) (lf 1153012772662542374) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 100615985488007) (lf 3506559) (lf 100615985488007) (lf 100615985488007)) (node (lf 8389140541) (lf 109963242962996) (lf 8389140541) (lf 8389140541)) (node (lf 679963) (lf 138004279394352) (lf 679963) (lf 679963)) (lf 1135041812513849524))) (node (node (node (lf 4630814725) (lf 141304224686305) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981531652230) (lf 138548935098396) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15503909063) (lf 1062934733338279944) (lf 15503909063) (lf 15503909063)) (node (lf 1876069) (lf 1130531064315183192) (lf 1876069) (lf 1876069))) (node (node (lf 81000833945388945089052676) (lf 3359023) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131403384938639) (lf 139651399532616) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062970472097464460) (lf 1130534357884059662) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15906726091) (lf 1098955282677628940) (lf 15906726091) (lf 15906726091))) (node (node (lf 5435957257) (lf 3342691) (lf 5435957257) (lf 5435957257)) (node (lf 100617327796375) (lf 8855220876281263800364) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761367) (lf 972867689868099620) (lf 1761367) (lf 1761367)) (node (lf 62129856946225) (lf 9076861034940148318264) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1269899) (lf 139647641436176) (lf 1269899) (lf 1269899)) (node (lf 16980091037) (lf 9371864829330008408128) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956932425629850) (lf 1130512370469748792) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 140204310323383))) (node (node (node (lf 4764803079) (lf 3326211) (lf 4764803079) (lf 4764803079)) (node (lf 1400875) (lf 98967589650476) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 1130493675819008012) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 1153049058358591592) (lf 15906676933) (lf 15906676933))) (node (node (lf 112710479093893) (lf 3440955) (lf 112710479093893) (lf 112710479093893)) (node (lf 62126769446929) (lf 138552827412566) (lf 62126769446929) (lf 62126769446929)) (node (lf 53331750395977) (lf 891797948303196180) (lf 53331750395977) (lf 53331750395977)) (node (lf 110016824881924623227781164) (lf 1107963581578215438) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 12013723795) (lf 3309935) (lf 12013723795) (lf 12013723795)) (node (lf 171528109367350) (lf 9371846803936382615596) (lf 171528109367350) (lf 171528109367350)) (node (lf 135804116164807) (lf 1130504672680280102) (lf 135804116164807) (lf 135804116164807)) (node (lf 132507192107241) (lf 9076897081329353392216) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 105014031999119) (lf 7084324422609508073488) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819292319) (lf 131954818023496) (lf 12819292319) (lf 12819292319)) (node (lf 16980353237) (lf 107762542051396) (lf 16980353237) (lf 16980353237)) (lf 114852675792889672658419772))) (node (node (node (lf 13355901063) (lf 3457297) (lf 13355901063) (lf 13355901063)) (node (lf 90673421238059478307651620) (lf 117659421818926) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128106595131529) (lf 1062934733606715404) (lf 128106595131529) (lf 128106595131529)) (node (lf 6912794663) (lf 1153059509289091182) (lf 6912794663) (lf 6912794663))) (node (node (lf 96216999387275) (lf 3260743) (lf 96216999387275) (lf 96216999387275)) (node (lf 31339638464533) (lf 7527046286976412385308) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430150867) (lf 1130494776001740822) (lf 14430150867) (lf 14430150867)) (node (lf 8855504637150434525356) (lf 747687703466000420) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 810733704834072708) (lf 3342711) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1548443) (lf 9371765740242601426990) (lf 1548443) (lf 1548443)) (node (lf 1549287205854937160) (lf 1130537658029604902) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 16309182643)) (node (node (lf 6510092305) (lf 98965710602256) (lf 6510092305) (lf 6510092305)) (node (lf 140750441922748) (lf 138554572243056) (lf 140750441922748) (lf 140750441922748)) (node (lf 17114587351) (lf 108862053679174) (lf 17114587351) (lf 17114587351)) (lf 70927023792239)))) (node (node (node (node (lf 1204359) (lf 70927023743041) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 86871887822876) (lf 1368103) (lf 1368103)) (node (lf 1026937276696404100) (lf 828747552714588168) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 942181) (lf 129752774836304) (lf 942181) (lf 942181))) (node (node (lf 11476770955) (lf 3309861) (lf 11476770955) (lf 11476770955)) (node (lf 25841409253391) (lf 117660629778496) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827885064449117683724) (lf 1130511268139532302) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132506789404873) (lf 675616915288408076) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 26939175854089) (lf 3342681) (lf 26939175854089) (lf 26939175854089)) (node (lf 31339772796967) (lf 8855301933377975222302) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704738771141) (lf 747687708499165220) (lf 134704738771141) (lf 134704738771141)) (node (lf 140203907735727) (lf 118753162035248) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 819742003734659206) (lf 94567664025616) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4094009373) (lf 139650057355316) (lf 4094009373) (lf 4094009373)) (node (lf 1810635) (lf 130852286480432) (lf 1810635) (lf 1810635)) (lf 2023543))) (node (node (node (lf 13221568645) (lf 1157564759124345056) (lf 13221568645) (lf 13221568645)) (node (lf 12416508041) (lf 98966650126366) (lf 12416508041) (lf 12416508041)) (node (lf 44535120453701) (lf 1098963530357309448) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258149) (lf 1130534362850115672) (lf 7047258149) (lf 7047258149))) (node (node (lf 95117487743115) (lf 3244337) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071952929991475342) (lf 131955086458956) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 13624729743) (lf 1130538755930636302) (lf 13624729743) (lf 13624729743)) (node (lf 1941613) (lf 738668407435853838) (lf 1941613) (lf 1941613))) (node (node (lf 79724190736521) (lf 3228009) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802505322647) (lf 7527082324569524437036) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426780905495) (lf 1062939682415673380) (lf 65426780905495) (lf 65426780905495)) (node (lf 70926084202545) (lf 8560262135479863541828) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 103914386137229) (lf 7379400270195359711248) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523358271) (lf 9371909865326282195008) (lf 8523358271) (lf 8523358271)) (node (lf 8389402717) (lf 1130522266074546232) (lf 8389402717) (lf 8389402717)) (lf 1112522164304265398))) (node (node (node (lf 2617434119) (lf 3547567) (lf 2617434119) (lf 2617434119)) (node (lf 15772000427) (lf 112161729380396) (lf 15772000427) (lf 15772000427)) (node (lf 57730333810761) (lf 137998104920076) (lf 57730333810761) (lf 57730333810761)) (node (lf 15369543845) (lf 1099008061853302892) (lf 15369543845) (lf 15369543845))) (node (node (lf 7526974222789667537028) (lf 3375425) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11216124835161333678096) (lf 138553498501216) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 53331750395921) (lf 972862741596012564) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104127639757) (lf 81369229557780) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 29139004465171) (lf 3457393) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953526455) (lf 8855446056262632734764) (lf 12953526455) (lf 12953526455)) (node (lf 135804116066455) (lf 1130512369261789222) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153054011731837160) (lf 9076870070726705397868) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 999903581552459926) (lf 8855211853688846254096) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325151) (lf 8855446073854818779212) (lf 17114325151) (lf 17114325151)) (node (lf 16980353181) (lf 1044942876092203076) (lf 16980353181) (lf 16980353181)) (lf 141304224719085))) (node (node (node (lf 1188959098322862084) (lf 3277079) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 130303739125925) (lf 100067638165556) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044945627757707400) (lf 1098963530625744908) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638257863) (lf 1153059509825962102) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731956871) (lf 3457357) (lf 9731956871) (lf 9731956871)) (node (lf 93091568025198314593337364) (lf 7822230220953321111580) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 882790749182656534) (lf 14430134419) (lf 14430134419)) (node (lf 1957999) (lf 891802891542118436) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957683957892) (lf 3375485) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564827) (lf 8855355985369596788782) (lf 1564827) (lf 1564827)) (node (lf 119311441764553) (lf 1153059504457252902) (lf 119311441764553) (lf 119311441764553)) (lf 68727329169461)) (node (node (lf 1297089473536032784) (lf 8855301925681393827856) (lf 1297089473536032784) (lf 1297089473536032784)) (node (lf 46734412161093) (lf 137999849668635) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587295) (lf 1044943975603830854) (lf 17114587295) (lf 17114587295)) (lf 115457101795695841518534718)))) (node (node (node (node (lf 872488965) (lf 70926889394241) (lf 872488965) (lf 872488965)) (node (lf 1324114368627269638) (lf 100066027552796) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1468220762355195910) (lf 891797947497889800) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1594336947366314084) (lf 134150821412944) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 7453250302387237781643) (lf 3227943) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957880799342247591950) (lf 138551351017536) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 130305886871749) (lf 137998239399950) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175145189) (lf 1062926485121531916) (lf 16175145189) (lf 16175145189))) (node (node (lf 44533509398543) (lf 3318163) (lf 44533509398543) (lf 44533509398543)) (node (lf 65424767508503) (lf 116558836432926) (lf 65424767508503) (lf 65424767508503)) (node (lf 121510330671253) (lf 828752501791981604) (lf 121510330671253) (lf 121510330671253)) (node (lf 16040943791) (lf 140746078945328) (lf 16040943791) (lf 16040943791))) (node (node (lf 963870386419851398) (lf 105562780467216) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953559213) (lf 8855401025763917086774) (lf 12953559213) (lf 12953559213)) (node (lf 1827019) (lf 135247849455643) (lf 1827019) (lf 1827019)) (lf 13798732086116386390070))) (node (node (node (lf 11074183301) (lf 1157563658807279808) (lf 11074183301) (lf 11074183301)) (node (lf 15637880997) (lf 112160789856286) (lf 15637880997) (lf 15637880997)) (node (lf 48933703852103) (lf 1153006725885853704) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852564549) (lf 1062977065811017832) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552835723) (lf 3424565) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941189365777) (lf 117661971955796) (lf 26941189365777) (lf 26941189365777)) (node (lf 16040648847) (lf 1130493676355878932) (lf 16040648847) (lf 16040648847)) (node (lf 62129722662957) (lf 1044913185855242254) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 9731948684) (lf 3539307) (lf 9731948684) (lf 9731948684)) (node (lf 9076653869361651925142) (lf 98967589650476) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415315) (lf 1098968479434702884) (lf 135804250415315) (lf 135804250415315)) (node (lf 70926084186161) (lf 1062958370958999622) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 846763051944411276) (lf 6420178585559972954128) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228243487) (lf 138551351017536) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 1071957876786708536) (lf 6241820701) (lf 6241820701)) (lf 1024123))) (node (node (node (lf 9597689991) (lf 3227913) (lf 9597689991) (lf 9597689991)) (node (lf 1417261) (lf 1409068) (lf 1417261) (lf 1417261)) (node (lf 119310502125765) (lf 891797947766325260) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986815079) (lf 1108015258960576620) (lf 7986815079) (lf 7986815079))) (node (node (lf 7527046286980976582788) (lf 3178821) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12148170899) (lf 2064508) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192721) (lf 1071941933398343700) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057823917) (lf 738672807629848598) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10182981059645083369476) (lf 3277173) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 499755) (lf 138550008840236) (lf 499755) (lf 499755)) (node (lf 9076770979996205891734) (lf 1130522264866586662) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 140753663525096)) (node (node (lf 4362330141) (lf 7084333429808762830864) (lf 4362330141) (lf 4362330141)) (node (lf 70922862534705) (lf 8855446078252865290324) (lf 70922862534705) (lf 70922862534705)) (node (lf 8523604055) (lf 1071964473856475204) (lf 8523604055) (lf 8523604055)) (lf 139104664527069))) (node (node (node (lf 1188989885118226438) (lf 3391773) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 846771849111306380) (lf 1474612) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1663051) (lf 1153059502712422412) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 738665111048454152) (lf 16040911015) (lf 16040911015))) (node (node (lf 10671480971) (lf 3244369) (lf 10671480971) (lf 10671480971)) (node (lf 103916265447573) (lf 109961632350236) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327403610181) (lf 85222218137622) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826438291503) (lf 1071946878650286116) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 47830836371475) (lf 3473789) (lf 47830836371475) (lf 47830836371475)) (node (lf 2056371) (lf 131953073193006) (lf 2056371) (lf 2056371)) (node (lf 123159866687700) (lf 138001863180336) (lf 123159866687700) (lf 123159866687700)) (lf 139104664576213)) (node (node (lf 1315106070263595045) (lf 7896107262643771342864) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 11953940565910847266820) (lf 1130480481410842632) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 8657838169) (lf 1071965573368102982) (lf 8657838169) (lf 8657838169)) (lf 140204310388959))))) (node (node (node (node (node (lf 90119) (lf 9445881521099197104318) (lf 90119) (lf 90119)) (node (lf 15369347237) (lf 116557896908816) (lf 15369347237) (lf 15369347237)) (node (lf 125908377215173) (lf 1130485978969063432) (lf 125908377215173) (lf 125908377215173)) (node (lf 123709958095064) (lf 1130538759688732742) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 9731907717) (lf 3178785) (lf 9731907717) (lf 9731907717)) (node (lf 1062952877763625100) (lf 117659958689846) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1679437) (lf 747682759824424974) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 972852292208951304) (lf 1908841) (lf 1908841))) (node (node (lf 6420178585566483398790) (lf 3359063) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 6936804533563976614036) (lf 138548935098396) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311307530437) (lf 1062934734277804054) (lf 119311307530437) (lf 119311307530437)) (node (lf 13503584177088541540398) (lf 9076861023945032040484) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 10256777044239291965446) (lf 3408255) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4362575925) (lf 100067638165556) (lf 4362575925) (lf 4362575925)) (node (lf 761931) (lf 118757658394672) (lf 761931) (lf 761931)) (lf 139104664330421))) (node (node (node (lf 4630618117) (lf 141304358904033) (lf 4630618117) (lf 4630618117)) (node (lf 15503581351) (lf 123155772080156) (lf 15503581351) (lf 15503581351)) (node (lf 15503794375) (lf 1130522262853320712) (lf 15503794375) (lf 15503794375)) (node (lf 1990887) (lf 140747891277904) (lf 1990887) (lf 1990887))) (node (node (lf 42333143965709) (lf 3391789) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403384971407) (lf 131954818023496) (lf 131403384971407) (lf 131403384971407)) (node (lf 1062970472097464516) (lf 1062934733740933134) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7449976939) (lf 972854491232206860) (lf 7449976939) (lf 7449976939))) (node (node (lf 5435957261) (lf 3162467) (lf 5435957261) (lf 5435957261)) (node (lf 101717107859607) (lf 6641611587432091074604) (lf 101717107859607) (lf 101717107859607)) (node (lf 9002984002601856041108) (lf 1130512369127571492) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1974385) (lf 1098979471933440056) (lf 1974385) (lf 1974385))) (node (node (lf 1286299) (lf 131951059927056) (lf 1286299) (lf 1286299)) (node (lf 16980091061) (lf 109964048269376) (lf 16980091061) (lf 16980091061)) (node (lf 1728667) (lf 882806692436803640) (lf 1728667) (lf 1728667)) (lf 140204310421687))) (node (node (node (lf 1006706695) (lf 3227907) (lf 1006706695) (lf 1006706695)) (node (lf 127554490237064) (lf 1294366) (lf 127554490237064) (lf 127554490237064)) (node (lf 57729259986953) (lf 698140415009931276) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241477) (lf 1130537662458789992) (lf 15638241477) (lf 15638241477))) (node (node (lf 112710479126669) (lf 3277113) (lf 112710479126669) (lf 112710479126669)) (node (lf 35737416605713) (lf 139652204838996) (lf 35737416605713) (lf 35737416605713)) (node (lf 130856783528078) (lf 1130504671472320532) (lf 130856783528078) (lf 130856783528078)) (node (lf 110016824881924623630630988) (lf 1044913185855504398) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10134659219) (lf 3244399) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558581) (lf 7822320301741961707564) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415303) (lf 1153059504323035172) (lf 135804250415303) (lf 135804250415303)) (node (lf 70926083956785) (lf 1108015258624950352) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1302559) (lf 86871082516496) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 8855392028460266979400) (lf 12953575583) (lf 12953575583)) (node (lf 16980386013) (lf 1153059505665212472) (lf 16980386013) (lf 16980386013)) (lf 2056427))) (node (node (node (lf 11208351879) (lf 3244301) (lf 11208351879) (lf 11208351879)) (node (lf 59926672416805) (lf 109962840309806) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595147913) (lf 1130522263121756172) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927719) (lf 1108016360619688046) (lf 7449927719) (lf 7449927719))) (node (node (lf 9961448974183116652550) (lf 3162439) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1089971177462849682) (lf 86871887822876) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 101553901350691461164236816) (lf 738675561106538518) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 139104127393965) (lf 9076861016248450646038) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117108525670533) (lf 3252619) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564861) (lf 7896026214343152943150) (lf 1564861) (lf 1564861)) (node (lf 53332287348809) (lf 1071947981182058534) (lf 53332287348809) (lf 53332287348809)) (lf 16443662515)) (node (node (lf 4362313745) (lf 7379508356586416799760) (lf 4362313745) (lf 4362313745)) (node (lf 106115624304824) (lf 9298240000213807661152) (lf 106115624304824) (lf 106115624304824)) (node (lf 17114603743) (lf 1130538759554515012) (lf 17114603743) (lf 17114603743)) (lf 9445872513899808129212)))) (node (node (node (node (lf 1138821) (lf 70927023841377) (lf 1138821) (lf 1138821)) (node (lf 99517413499013) (lf 9298239956233342550032) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026937276964864197) (lf 1130494775062216712) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 140752589652184) (lf 138003205521488) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 1138699) (lf 3195173) (lf 1138699) (lf 1138699)) (node (lf 61026184060967) (lf 139650191573046) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388872717) (lf 828747553117241358) (lf 44535388872717) (lf 44535388872717)) (node (lf 1621353597059760200) (lf 9076861008551869251592) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 26939175854093) (lf 3211609) (lf 26939175854093) (lf 26939175854093)) (node (lf 9002857884217955877012) (lf 6715398556030482104350) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510599237829) (lf 1130537656955863062) (lf 121510599237829) (lf 121510599237829)) (node (lf 16175194343) (lf 9076861025044543668262) (lf 16175194343) (lf 16175194343))) (node (node (lf 118208171532423) (lf 3539327) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094074925) (lf 112162266251316) (lf 4094074925) (lf 4094074925)) (node (lf 104576584825608356753915930) (lf 129749620228123) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1103514964915290292))) (node (node (node (lf 9463472261) (lf 141304224686273) (lf 9463472261) (lf 9463472261)) (node (lf 12416508069) (lf 139648446742556) (lf 12416508069) (lf 12416508069)) (node (lf 14430036103) (lf 1130533257969762312) (lf 14430036103) (lf 14430036103)) (node (lf 7315726437) (lf 1062968269717995608) (lf 7315726437) (lf 7315726437))) (node (node (lf 81000834017446539126980612) (lf 3457327) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131404458745999) (lf 116561923440716) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854107422429315212) (lf 1098963530759962638) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726059) (lf 9076861010750892507148) (lf 15906726059) (lf 15906726059))) (node (node (lf 44533509398537) (lf 3539303) (lf 44533509398537) (lf 44533509398537)) (node (lf 135801968418983) (lf 95669054717996) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426915254343) (lf 1130522264732368932) (lf 65426915254343) (lf 65426915254343)) (node (lf 70926084202601) (lf 7969885260326791331908) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1286173) (lf 5829873768000938803216) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 8265096213702441074752) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 101165472284728) (lf 1810525) (lf 1810525)) (lf 1144050111280365782))) (node (node (node (lf 1543626759) (lf 3350935) (lf 1543626759) (lf 1543626759)) (node (lf 3154485291) (lf 100067101294636) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745221) (lf 747682759690207244) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676901) (lf 1153059508886437992) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552835717) (lf 3473723) (lf 112711552835717) (lf 112711552835717)) (node (lf 11215908654132681342992) (lf 139652339056726) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 62127843418185) (lf 1130512368053829652) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104396091627) (lf 9076770939857856561166) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14161207443) (lf 3342703) (lf 14161207443) (lf 14161207443)) (node (lf 171528109367348) (lf 8265060173910305767468) (lf 171528109367348) (lf 171528109367348)) (node (lf 118211661586583) (lf 882796796832153638) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303419363565) (lf 9445831962804215513176) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 122606218043535) (lf 7379472327789397770256) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325175) (lf 138551887888456) (lf 17114325175) (lf 17114325175)) (node (lf 14832803997) (lf 138001863278660) (lf 14832803997) (lf 14832803997)) (lf 114852675792889672658288700))) (node (node (node (lf 13356032135) (lf 3195157) (lf 13356032135) (lf 13356032135)) (node (lf 90673421184014633310388236) (lf 131953073193006) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 128107668906121) (lf 1130533258238197772) (lf 128107668906121) (lf 128107668906121)) (node (lf 108203214782563847118569510) (lf 1130538762775740532) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 9731956875) (lf 3293511) (lf 9731956875) (lf 9731956875)) (node (lf 64325255864357) (lf 94568469331996) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309199059) (lf 85222217875478) (lf 16309199059) (lf 16309199059)) (node (lf 9298240007368015970476) (lf 90165322580004) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 954848892909928580) (lf 3449251) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 2056381) (lf 7379562416274619760686) (lf 2056381) (lf 2056381)) (node (lf 1549291054346977352) (lf 1107976778201088038) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 9224480056519836713138)) (node (node (lf 1297071879068286992) (lf 7527091316375616405520) (lf 1297071879068286992) (lf 1297071879068286992)) (node (lf 140750441922744) (lf 139654083887216) (lf 140750441922744) (lf 140750441922744)) (node (lf 14967038111) (lf 138001997496390) (lf 14967038111) (lf 14967038111)) (lf 115457138711704186634747966)))) (node (node (node (node (lf 1204363) (lf 70927023611969) (lf 1204363) (lf 1204363)) (node (lf 30239724199943) (lf 94568469331996) (lf 30239724199943) (lf 30239724199943)) (node (lf 1026937276964839556) (lf 1130504670667014152) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 876647) (lf 138004547862608) (lf 876647) (lf 876647))) (node (node (lf 13624254603) (lf 3326245) (lf 13624254603) (lf 13624254603)) (node (lf 34637770711055) (lf 123158187999296) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939109294114947084) (lf 891797947900542990) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175145191) (lf 738667310071709708) (lf 16175145191) (lf 16175145191))) (node (node (lf 44531361898505) (lf 3440987) (lf 44531361898505) (lf 44531361898505)) (node (lf 65424767508531) (lf 105563719991326) (lf 65424767508531) (lf 65424767508531)) (node (lf 119311307415701) (lf 1130494776941264932) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175194287) (lf 129749620490288) (lf 16175194287) (lf 16175194287))) (node (node (lf 963857191810515078) (lf 95667175669776) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8389107757) (lf 105565330604086) (lf 8389107757) (lf 8389107757)) (node (lf 2056413) (lf 138004682096688) (lf 2056413) (lf 2056413)) (lf 65428660084791))) (node (node (node (lf 10000375941) (lf 1157564759124345024) (lf 10000375941) (lf 10000375941)) (node (lf 15637880999) (lf 100066161770526) (lf 15637880999) (lf 15637880999)) (node (lf 48933166964805) (lf 1130537656016338952) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852630117) (lf 1130537661385048152) (lf 7852630117) (lf 7852630117))) (node (node (lf 112709673787531) (lf 3309873) (lf 112709673787531) (lf 112709673787531)) (node (lf 1071961176664260750) (lf 1671244) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16040681615) (lf 1153059502846640142) (lf 16040681615) (lf 16040681615)) (node (lf 62129722712109) (lf 738668409583337486) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 79724123619464) (lf 3260777) (lf 79724123619464) (lf 79724123619464)) (node (lf 135801968320663) (lf 7822230229749414133804) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151174) (lf 1130533259848810532) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 62129856716849) (lf 8707836088069808390212) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 121506572181645) (lf 8855139796094808195088) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228309039) (lf 8855446067257749012544) (lf 4228309039) (lf 4228309039)) (node (lf 6510321693) (lf 1044936279022436408) (lf 6510321693) (lf 6510321693)) (lf 1144050110474928310))) (node (node (node (lf 4764917767) (lf 3424519) (lf 4764917767) (lf 4764917767)) (node (lf 11745452171) (lf 116559775957036) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852041) (lf 828747552983023628) (lf 48933703852041) (lf 48933703852041)) (node (lf 9003074085041038983332) (lf 1130537662727225452) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7527046280383705464964) (lf 3408193) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11216124835161333661712) (lf 1966192) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 62127843418129) (lf 1044920335634071572) (lf 62127843418129) (lf 62127843418129)) (node (lf 130307900154029) (lf 1062930883168305172) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 46731190509587) (lf 3482023) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953526453) (lf 123156845821996) (lf 12953526453) (lf 12953526453)) (node (lf 9076798002144061571270) (lf 91269867634726) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132507124990184) (lf 9076897092324469669996) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 999903581552459918) (lf 94567664025616) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1581121) (lf 9298167931624653324364) (lf 1581121) (lf 1581121)) (node (lf 6510338135) (lf 1130531062973005892) (lf 6510338135) (lf 6510338135)) (lf 141304224719069))) (node (node (node (lf 9740205138888510980100) (lf 3293463) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130303739125901) (lf 105565196386356) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262138234951729288) (lf 1130537656284774412) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257831) (lf 630578717843881992) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938927759) (lf 3490125) (lf 96217938927759) (lf 96217938927759)) (node (lf 101716973740197) (lf 8855301932278463594524) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309182611) (lf 1130511268676403222) (lf 16309182611) (lf 16309182611)) (node (lf 69826572574827) (lf 972867685371740196) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 954862087519248516) (lf 3391869) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 2056383) (lf 112161863598126) (lf 2056383) (lf 2056383)) (node (lf 123709622509769) (lf 101165472088112) (lf 123709622509769) (lf 123709622509769)) (lf 13724936101522781798484)) (node (node (lf 1351717) (lf 105562780467216) (lf 1351717) (lf 1351717)) (node (lf 11953940565911115726917) (lf 10402881584) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 1843297) (lf 1130531063107223622) (lf 1843297) (lf 1843297)) (lf 141304358953199)))) (node (node (node (node (lf 1409359877) (lf 70926084087873) (lf 1409359877) (lf 1409359877)) (node (lf 1324114369164140550) (lf 105563585773596) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1468229558448218118) (lf 1130512367248523272) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 1892581) (lf 138005084799056) (lf 1892581) (lf 1892581))) (node (node (lf 1155085) (lf 3260711) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 139650862661696) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 112713566560397) (lf 972862741193359374) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638241481) (lf 1071933684510490636) (lf 15638241481) (lf 15638241481))) (node (node (lf 1140957193) (lf 3375457) (lf 1140957193) (lf 1140957193)) (node (lf 65424633258023) (lf 117658348077086) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704470204565) (lf 1130504672546062372) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114718439) (lf 1108004263508508720) (lf 17114718439) (lf 17114718439))) (node (node (lf 7896026205551422750854) (lf 109960827043856) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953559197) (lf 9298122883533751631926) (lf 12953559197) (lf 12953559197)) (node (lf 2056415) (lf 135250333057072) (lf 2056415) (lf 2056415)) (lf 13798732086116386258998))) (node (node (node (lf 13221666949) (lf 3162371) (lf 13221666949) (lf 13221666949)) (node (lf 15637717129) (lf 116558836432926) (lf 15637717129) (lf 15637717129)) (node (lf 57729796874311) (lf 1153059502443986952) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564517) (lf 1130533264412213352) (lf 7852564517) (lf 7852564517))) (node (node (lf 86321394720901) (lf 3506485) (lf 86321394720901) (lf 86321394720901)) (node (lf 62125695688749) (lf 123159530176596) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040845455) (lf 747682760227078164) (lf 16040845455) (lf 16040845455)) (node (lf 68727060930637) (lf 1098956382188994574) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9731948680) (lf 3195245) (lf 9731948680) (lf 9731948680)) (node (lf 9076626847213796245654) (lf 9371756731943835041836) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441748119) (lf 1130537657895387172) (lf 119311441748119) (lf 119311441748119)) (node (lf 62129722499121) (lf 8560262136579375169606) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 990878240020267148) (lf 7084261372214724771856) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8523341871) (lf 139650862661696) (lf 8523341871) (lf 8523341871)) (node (lf 8389369933) (lf 1130534360702631992) (lf 8389369933) (lf 8389369933)) (lf 1040507))) (node (node (node (lf 10134560903) (lf 3260681) (lf 10134560903) (lf 10134560903)) (node (lf 26941055131685) (lf 138550008840236) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147973) (lf 1130512367516958732) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274567) (lf 1130538762238869612) (lf 7047274567) (lf 7047274567))) (node (node (lf 1171471) (lf 3195205) (lf 1171471) (lf 1171471)) (node (lf 16308936883) (lf 2080894) (lf 16308936883) (lf 16308936883)) (node (lf 12396644407632368042000) (lf 1130534358286712852) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 139104396091597) (lf 1107967979624464406) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 99516339626131) (lf 3309941) (lf 99516339626131) (lf 99516339626131)) (node (lf 516147) (lf 98967723868206) (lf 516147) (lf 516147)) (node (lf 9076798002144061472918) (lf 1044926383417786406) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1990771)) (node (node (lf 6509813789) (lf 7379481334988652527632) (lf 6509813789) (lf 6509813789)) (node (lf 8657575985) (lf 138552693194836) (lf 8657575985) (lf 8657575985)) (node (lf 6376054815) (lf 1130534361507938372) (lf 6376054815) (lf 6376054815)) (lf 139104664527037))) (node (node (node (lf 1188989885118226436) (lf 3473693) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1062952877763674276) (lf 139650057355316) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1679563) (lf 698140415144149006) (lf 1679563) (lf 1679563)) (node (lf 16577781959) (lf 74772159791112) (lf 16577781959) (lf 16577781959))) (node (node (lf 11745222795) (lf 3293521) (lf 11745222795) (lf 11745222795)) (node (lf 101716973625493) (lf 117658213859356) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972254741) (lf 137998776270870) (lf 48933972254741) (lf 48933972254741)) (node (lf 13503584177088541573222) (lf 1098968476817162276) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 47832447049751) (lf 3506557) (lf 47832447049751) (lf 47832447049751)) (node (lf 1400987) (lf 139649654702126) (lf 1400987) (lf 1400987)) (node (lf 119311374647496) (lf 108862053597232) (lf 119311374647496) (lf 119311374647496)) (lf 139104664576181)) (node (node (lf 1315106069726666756) (lf 8855337954478412857360) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 11953940565911115702276) (lf 698136016694919176) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 8657838161) (lf 1130534361642156102) (lf 8657838161) (lf 8657838161)) (lf 140204310388927))))))
set_option maxRecDepth 524288 in
private def p40833 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14947ce816d02920e143fd872507a20f1481290208edb42a413e837906e6431c31584f1208e1dba157c74f0c9a129413c827b04ee105c37487c90f821f543ec876d0ff63b048228725055e3ae2760c4fb1d6a024c06a801902c207023b6cebd09f61db41c28eb521923afe04980d49d7b06b40d380d49d73105c27d8eb50ff61c941e2883a9d673ae47668ec51d863acc2978321150d1db61c2862b05ca0b7c3b690c902da149275ac6590cf23ad475e81191d6e3b1c76690cf1d953af675d8f1b1e2a3bbc78c8f1300a61d84297863f08421ddc86688e89d6b046c0988eb51d7a3b0475f90cf8c7e1d843478777126643364b9895aa19712fc25b85ac9d23046c09381311d21432605c81c102920062823c7f70ed6411c39250c784a600624d2c9931322077c4d2504d8b56169c2d0837f06f60dd40d681ab209a1fdc3b750c5883e430e840807ca183013484250bf8636087a85ec3c507cd42ee07a813ea17301340109084a16f210442c50b58cda107a859c03f0a4942c62d084c2a15f016421050ad912625764a5895ca15720f441b87f90c0d42a61b6837f04f9429e33e862a9097228442588ef0845429619080752147087c850c8d910b1427e0a7853f09f142760d88990a1330ddc84c509b906a41dc33d85e5098542663fd88350bca4262837c5ad0b0e053c02f801904a608ec13e48419082239c20f506b8fee19e48379077035606b41ba837f0b42010483550998b5a181c2839072a12f01e484ac88f212725cc42d5091926a22d64b388b4a11f1a34846c21d2117236449848ff923a23fa844c9711161421e82f88f8a10b107c841c0792103239c83fc97110b141f622c843f183d41ee12882b0a0f337041768ce0a0ef20dc392839d1fe941d602e84c2920725bc481507388d641c601a8414a0df1fdc33c88350bca41b631587c50ed216b2835d04d0c5541a623486a2a0cf00fc20a5065930a232a831c3b307c14186446905f92e2239a82ec5990b5612a23e6c7bd0f993aa609281311d51416e02f808ca0b3047c096812b1d31415e4c981dd1339415602e905380c6130a828c0672095413e33886a2a09b189c392801902060ac4825c06f0985410e3e29042a09318cc22583faa08f09441c250458bca181a821c7650b5941061768635207f00a4100503d8c66113c347503b869622644b888c2a073094404c8106a06f1e1c3f25035828e05ba819c5f507aa201a06cc0d9001e0372818c5cb080212a23c1c7830efa18aa815c3970d8a1f422c3c1a903a9126e2f3902a892b12542c3849aa05f16c42b48600a05b16fc7b6c6bf1ed940ae3e1882b20530f2440350278b3216440eb502583d2078c50a502395a22b5440d8a96a043289c0f38a968fcf17443f341778f821f943f387630c9618aa0b8c171002205da1f8c3f106ce0fba80fc03f082121160058845108540767b5891e87cb069c018816902c20d641f183e5010a00642e781c32037066c04981d0a0330f4c40450178c8e103a80ac7330cb61a42809c63503fd200e1e78802a023151c218500f8cb61cbc34848499186231c420884912c624dc806c7a10c2a1a3a7f1c0011fc5402e2e584aca01300fc0b950079fd623127eec1a71fb940160a3819a90131f0c40450039296231a800c7ed17493ffe02080189ffb13b42d64ffb8c9a12842074ff98c9a128420b4ff78b9616b27fac25104f93fce4b9886e928b25c44a2495f9096257a655ccad195616b27f8cfeb12653fbe32a804108253fb648e88e29fd725cc4474fe98ec61ed27f3c2e906b13f960a48384912f051c01e830502e5213e4278896813b06b404e4fe38c661a3c7f0cf9f07f93f7e4a5891097230bc45c84fdd8b5a0dbc0e24fdb8cf61a0c1594fd98b8a3f5e23f84a89fab081400c4fd38cba3e827e8c7c3045a19f434088089f9f1dac3154fcd828e06527b0c5c91ec13f2e08282b69f93059c7e3c16100313f16314878a9f87094415b4fc18b96148a7dfc723098d3ef62f981a9020a075a7d5c1a71f553eee3e185f10e46201a7dcc68304593ede1cf83ec90cf259c4334fb587420fb27d4c1a71f5125064b389409f671d8c3c44fb18f821f9a7d7c97311bd241e4c289069f5b25e4453490b924a242a428c85112113e8e0d38fa29f57174c7d4c39f03853e9e471891d11293e961ce8f849ec7174c7b14fa38baa3e72401c7c310053e86000863307f61a3c7cfc8df12e624ca7cec3ad03853e6e35586ea92a325443a54f99917a25bc4bd4f9784a20aca4c1c61f0f61255633c87b092a3260c4c2895090a7214c4aa45c1872a17027cacf6b12e93e4e1ce83e69f2303340e14f8584a20a0a163cf8513fe0b1c5a44f8f8f820eac37387e89efb0ec47be487d92f221f27c6c203074609f27c5c14f03a922ee4bc88ba9f1313ac29c4f878d8209c22e0c5c10d821f427c2c2c9059a273a7c1c97711ad3e0627485ac9eff070c0df83a502e53df616c83229ef7194420a48d992e2226242ac85511b1249e42089270c393de63f9898b115f255c4574f7787a60f1441b4f75853e2544456c98511593dce0a380189ee306a40eb4f6f89da14927b6c74b0fa2254c4bbc97912ed220e4c288829ed726144c14f6986ae3d9e1cd83e69ecb18744988971124d3d8e0d380d11ec30ea40e141c1834e07027afc6b306fe16b27aec4830981) (ReplayFast.packedGroup 6 0x24c2f781d685cf069c3db87ff156605cc0e085930b2e155c1c2876b05cd2ace20084ed01ae156404981d703291ffe0d3859b0b22167c2f781c1070a3f34173876b0ab91ede0d3801709ea035c25181c1028e05242ac859f07091ece1bf8381012a006406b80d3093e128c0e0814b0b5a17cc762460f8ec61e3a2d7c7b30c4e1eda126c46108da0214044808b049a16bc1ce860f0ffe0f1c1f683e704760d54568872720d62acc710827f0702431c1298eb49f1717cc75f4ad1873a0f1c1f68ad11c422acc8354f6d86ca41944ba4f4992f2261a568c75704fe0e0486382531d6a2b440f48a289d7f06a47c585ac9d6b3d8c83781a903821fa40a388350bea075255fc161157d388632684a504ee105c71081a901aa3afc00b81d103ae17bc0cd4e218b9e411a56acad103c62912559cf63034e06f40e1851d1ff2105c32a82868fff183c76247fb8d0208b2307c5af08d60224045860f0ff31714822460f873a183c82247db9456076c523460f8b92170c27b8ff90caa3b2a129c59104a516be2358f1b049a11842f2860704a71654260424d88d60214044824d0c42094c2d78ec1034e3d8c1d484170b9e1fec0e145af89ee181c75a85a11ec60ea47b080b903823f1c20b4253849a1aac358862108d60214044839d04fe0a0c11d83e7078e094c75c904509ef170c2e2841684a702e47ce424d88d6118423680850112093413a87f90cf2094c1ce83f10c1e0fb411d835507920f1c13f827d0f623ae425280b90ec613dc00c425384ea1bd47608ec5034e3d8c1d4906f0ffe0de41b98253218e094484d8f9d0b2216bc3ed85d503aa3fe40a3830f0eba38845688ab315aa408c26b86bf1e9138860f68a93153a3e3c5328a7715321ef41c982c510323db23ffc3a91ec61ffc3ed8ff9082e195413f47ff87523d8c83781a70cf2070c0e0904701720f343ff8019028e052c27b85f30ab21ee23fcc46b049a09d404280890ff2388484dc37306d60dfc863860f1d823b140e081470be60752710c46b04ea388478d5047834e0ea40e180b903820064864814720430e142cf81d49e372a6c0f68ad29c4311ac13a808501120e741f883ed04760f1c13f827d0c9a129420b8eb90ff7070405c8fc68ff311ac126827508da021404487f91e363b043ed87fb1c420ea47fc8417017219541424f1b88d609d4044839d07e208ec13f8ff90b9e41aa710cec10fb60ea47ce8ff904fd1fe62cb859106e60944402860f0fb61fec7fc84170c3e1d74392460f86d60dcc1f642758c1e1644306424d8dea11ac23080850112022c13a87f9073a40841268373218e09447b483e704760d548238f6320de13dc83b8e211e2717248224e21901629f45698a8b156e29c476282d909aa0edc78d8acb0bae3c4c56b882f10522b7456f87bd07261e643f98e212133263c468c36511b6234278dc4f50bde155a191c323131223064b788c09e270b1426b8f1b1e2a14bc78950778cf21fdc3d844f78c4613dc20b85cf02c21492837c651082e173c28f81c0a08f0e7414390c71d96100425190470c0e41aa823c5f3208d41ae569904d83d228aa823c17106f20dfc2cd8151033a178c76250218ff20e7413a8461010a0224045827f050608ec10183e7078e408405c8093012e409426185e5144e076c5215021873a0f9c1e383c51ffe041c7ce80d50802127c0b884c3078e0f0c1ba83710b3617ac0ce81509f3b19547b184171f3a2afe2e781c08ff309d4235808501122afc75a81a71ec60ea40e081c301721fe413f8f9d8caa3ffc0b084168ff33ad41d481c11ec60e048638161082e19443f48f9d0ff2411441c4f9da156181c3898838957f09d455f8ec29d9709fc143825301a93b1e1e88fbc957f02243ed87fb082e1954328861f0b32164c23680850b920ea413f828706f2431c12881b7061e054476583791d8e0542420c841126129ee7c781ed15aa29ec3ba8abe9f1f2a4c26a8a969d8f3b1c1ac4ecb848a08b4763c1891d8b291c0f18ad29d8728ac0f38a9a8ff73d8c2e28ec08fb7173c2e18ec0855f069c0e142758e9e1934235846108da0214044808b08660abc13a87d50dd210047b184a11d6a0e743b683e706e61fec7c686270f211db61ab879284eb10cc0458089010a11b4230846b055e1d3c3268275082e3fe47c78f63093a3ad41ce87db0ff60f9c11a823b215209f483b906b06f20e0412990c704a21fe43b647fb8ff60f1439247db88d6022413a8ff90c9a105c7b18eb5093a3e3c219808b010a11b423082af0e9e1f6c1ba90988fb70e743ed83e69d6b3a447608eb38bd2181a748ce9103c2079c50a4e91943e076c51c47db847642a433c867d08d611840428089011609f41bc838104a6431c128876d0ff212fc84d476da0de16b4083814f09ea0d0c74842758866022c044808508da118423582af0e9e193427d84010dd21f243e087d90fb61db433e867904ea42a413e8eb5048a0dcc81c84bf096e41ba13ac7db0fb21f043a7846b08c20214044823b040609d475983e71d8606ac278838502921492761c019035a3e740b685250b36181c760d02103da07a457c4eb38f820dd43fd8f9d1d6605b4292859b0c0e20ec1e38eb9a04a2b4a759c37506e213c42928147067e15748658e919d223acc08c810d1d311db63ed87d90f821d3c822876d040609d431584ef209a)) (q (ReplayFast.packedGroup 6 0x1ed28a7cefb1dea453c776804d22b5458e3a88efca2c33bd477b804d1e02430c8a8515f8fee19b483b85af0c5214b439284210512457647791390439456e03e915990c6455e46988f12169453e11b86771dee3bd402680711de201f4431886111a6247447888b722a23c048aa8edd066e08b41448eef07b6453c16a813f0e5a0ab477e51559dea3bdc8a9c53108394546334852f0841453e33b8337045a444c500514da20a3bfc0308eed00be3b740068015063245048668ed31132145c4b8817311860ba41a5514b87aa45262fa8586a28f43e410e51458ec21e828a1c9390d1d43e687c88a2a2830c64178903b2199440e0069102a27f3fa477f513d9f5e23a2888d111114544ee0a28ed2a27324744505137843e43ec10e83131e020a2433c87f720ee44d63148724a26718bc3474f799a523de2898c06b1dda01b477a866d00be39f422280651d6e011408990c48a8b151429fc53f0b5944be4a78702a25b1a3c895d05f126143660358eed00da3bd433680651d6e000c000828d21b208740e388a311a623c4210852d0a5e0664894c32b1e01449e0958eeea24b185c891c28f043944863ea911f8dd644763148788a2370b54167872d0e6a097477d8f030faa1bac3778629090e1e2427d83f8a23318f427e83fca22f1bac3778629090e1e2c1fc911589fa3bfa889c22308e611e4306ceef1cfa10cc22f84691dea01343068efd0cca04ac862511191a623c420f4a0b85e20572306ce7d009a3bbc1568eb7022a01f443188d311e239f47778eb7022a013409f841d1dee14b42978f010b5e1fdc3fe860d1e0617f450550718f621c6c315455f88c241c22aec55d0b36157a887c7630ca218aa886c4ff07f943c687790f10309442e28887ed1e06180c884c583084a15f2883c0610286051400c8ed302de02340db80ef02794416328851520e543fe4b190fd1dfe43fc219845b08a63bdc77991038a2a3dea87fc96310e2197487f87a10c2a1a3c49c891d10c201240c2800500f54406011807aa1ff012432e852d0a6a14cc77a8ef700de1a0c218845d21ee3bcc49c802321d543f632e87610f4214b429a85331dea3bdc0378683086210cc22e90f708ca3bcc49c8e7d123a0124011886100f543ee19090cca1f3234c49d868aa1ef10cc22e868f0c663bca87ac021003a3a5a879c421030643c685588ec954714c455150ef8cd214d421050ed849a013449c90eb80f643a648e8860868319fc0318430867f0cfc1b88340a1cf00bc09a8ab2a1cb013c0e48182a1c7013c048800aa1c3018c33d85410861437e3c482df0f1943760cd8199002203e404650db8636087c8458690a1b30a3410e80e521af227486ac96710d5434e2a48430a1a300440068194a19f00340cb50cd8cc2015410f50cb828a0c6410f90c9830a227c855c94b10e90c46104816b061b0c441b4830ca0d717ac2128556a0cb170c2f18606a04f17943054fbb8be21c4c4004f8b87a63eea0cec5970b220f3c4024199833a00540cc4f7f88fe130a78cc14702d91e4e2e185790c0d1e363c986230f191bce00b80bb1efd1bbe37986210ddd3b562e3882d0c153a863de85bf015240ac36282711d3325f4455c95711553a4e0df81471efd29ee26484c10136041a126c65f0d1d06e6127829e81bb0374126846b08c211b40428089011610cc7498f8b1d8a17cc0dc43e38caa084a0ddc337065609120dccec1074a0eb4762836f06da0d9c2c381d703720f8c0dd80930032035c24f8ebe87c73b040df85cf0ba63fe420b862d0ca219541f18e99024e29ec7504e999d323b5478a8f191e2e3bbc28082f304d62cda0dcc1470372026c00c43e3824a0f8a0dcc3a506de0db40dc81731f3b14342d64f8b873e41aa789c6ab0e493ab604980d29d2703741b3846b08c2022413a8e93105620cc1cf87db1d6617a4813859509ee187c31081051f393aae3b18ea78ca21e2a749c46b1e2507561b683670bd2075a06ec24d08d61184042808901ba0754789488f81fa00621f1c131111e3a9c74b8eab1d263ab4133850114ad0756832827507c620ac1aa8f8b03523acc2f481d50b26165c27b86230c3e18843d885570336005c0a683851f7a096a84dc6f50981419678983e7078e3e2a823c3cd07a208b2789cf131d8540861e58338a037291c0f08a9a9f8f051c0cb4f9d8e4a13027c7c61f0c421c927c5d0450b921f6a7bcc5f303ad3d262cf84c29d6b0a7c3df8f789d53234c49d48a79e92229a752c64d1f353a5602c8e2190821a3a0e1c02504d607fa06ec08901ba070c762488f824a3aa474b8ea71d4a3aac32f873b04ce1a34499893112e625c444788e703fe07f400082e9084205cc29881471d29070e83581a9037a070c2c885cf1e3606a41e38f6903aa1ece0a3817281bb037478d83c71d890f96049810685cf17ac2d640dd849a11ac23080850112022c3d9864d094a105c06b80dd0b9e02540e081691e360fb41f3835505ce0f947624ab38126035a3d9c7b315652b460a3809300312ace1f68f1a8fff07b454d47b38f663b0476287b70ffe035c00c849f09463e2a3ffc7b7034e02ec049906f03ae16442fa87e910711ede3e187c110711ece7b483e706aa1ecc17387b71d8a069c3ff80d70802128c0e08173028e052481047ff802e406a3dbc0d31d72005c0d6901a85cf0b9c0698eb9035a) (q (ReplayFast.packedGroup 6 0x430c1898fb905123bbc8ca91ad08be3bcc01183fb22320ff42438eff09f609ec78183dd059e446c12e8efd0d561bb213dd07122421f5413d827721be3ddc1c2511380fa000403f50c390b621844b9891d11be23241a5834d05d2469433a86430d46117c7798eef004644641fe83dd1dfe13ec78187d50f193de64ad8ef70cea190c7bc8eed009601f442d886310c225cc469891d11be253c45088c921863bc48cf8ef308be1a8c393874d1dfa3bbc3339125051e1c0a861d19b009619d4321834b043e0ba433391871dfa3bcc3a6906788be1a8a7bcd17f12b63bdc7bc8001009201fc76e885b0aaa0cdc4b988df23113de64ad8ef70cea190c03e885b10c621844b988d3123a237c48a88c9116e3de47dc9189051214b4777856d235a13ec351845f1de6008c88c91871dfe0ba43d191ab069d3de677b807d10c22474464885b12e6237c189834b05d2460a5e8c02307f9256e33a84630862151c78086431a561a8c3a687531f763bf478187ed17a11de61968ef90ef23bb477a866d009a190c4ad8ef12346006c011801f21ea45c47798ed31dee4584252841709f63de483390c30841419e2968531200a3b727bcc04d06260cac8b98edd114614c4469906692b73bd4336804d21463b748d1801b003e43d48b88ed322c2051c03e886310c2234c48e88f1114210848b9852d062616bc0cf801907aa024c7bc47799df245fc77c86771dea0134196864300e21de477b807d10c62184469891d11e222dc4ad822d22260a2477791ad0d45256e8a891671e011de677c8677065a3bd4026864322e201e442d886310c225cc469891d11be256c47888b723520c4c11682891dde46b48348ef307fa0fec27d84870ef245f2838d1210faa09447c6878c8ef30a241898d2b20e23bfc3bc87b50f6245942a183d31e06201c1ee86ab059e46be12e86ec8ef318a43af86ed0dd209743e482cf068e1de28d6c7270ea60b548d5c3dd1e0546a677a804d22e201e4430891d11921e5a8d3c3db069941c63b187a30f6a1ec4838854307a6201a8d2c7531e060f7477751a38cda43028a7d11d0dd11e8e3b187d50f111ade3da83371db90cb677c8efb0d6e453c77b832d1dda012c3d18ef100fa218448e88a110c6234c4a7891510b625cc46f91a30626469c025867508623bbc8d28f010cd608748ced19d051e3bf28d2c52d0cea467c77986470ada1a8c27d91a5082a1ec401f87631da6140477f51a788be3bcc01183fd07f6446427f919f09f6124c77f8ed31e023a5c1818321006e1ecc76e51a58e4e1fac3898efd0d4e0a3c38251a38096218448e88a12343087c10c8667233a3bf28cfc02307fa446427f91871dfe0c0c769519d897a3adc1468eee8f4746748a78ef7009601f442d897311be218448e88a111921e8c76e919f06363c042aa9188a33f012c10f834b173619ac174845f1e02461c77947a3a29e012c03e885b12e6237c430891d10b225c443888c910c6234c48a83190f4546768a78ef7009601f442d897311be218448e88a111920c4c10f834b0cd60ba478091839552461c8c1519b86260c648c491998aaa3b728cbc675043e199c77e87510fee1a8c21287ae865b45fc1968efaa0cf24542b6460d89fa140477990671da50cb61968eef1f7201c48ca845f0d3e3bcc011807f10b621844b9891d116e237c30651959402464607d813ea31b09641c251898cea10c43da845f0ec63bcc8c78efe865b453c77b8313231a3b741968331232246247795193897a04fa8c8c023232201fc849d09311bd46466958d2900460ff41fd84ff00fe13ec2498ed310c23a5c0a3891d006e232400c834b012a0ba41c281b502e94636189914f009201f442d886310c221644b988d3123a25c446f8915119221c43d1c34d06960ba48c6479f8f4618643cf518f804644628c6c0491dee462477991871e0214cc2b7918b83ca061a8c4c45f1551461e01183fd223213ec77f86450c1d46163eb8788a307117c779514f8cea118c21885490a8e3b74780804900fa216c431886110b225cc469891d12e2237c4b688a1119221c48a78eed230319ac190821ea29f19d423184310a8e3c042a48edd229e0c748bf514fa29e45fe11b8ef0a29f19d423184310a923b7402485471e0214b48b8834b030e061417481451da645ec8a787a10cc63bf425e81c91d6d453e3af87611dfe19143c746b79df63be477a86b7229d45be01f916ea2fb3c048bac669218145ce336821e8c1b0f6c33b8eef045a0a2416a82cf0e4e1b0c351860d07f63bca35bd1731dda1adc11b8ef1009a45c403c8861123a23248ba517b89f6145c1fe8ef2a2eb0c4c3cbd17906991ade8b98eed0cee45d478082371de208b41448eef009a45c403c8861123a22dc43188d311e219a421088c910b625cc49483db069a0b5416787970d6e18728bac04d22e201e4430891d1192218c469894f116e45cc77688f122ea0ca47788313069a0ca4778917987b63bba8bac677045a08dc1448eef1de21cf478191750cca3bf43fb85af22ef14b420e5175884214b42d787eb0fee3bf4353872d0e011cf639e83dd05a945ce026916d22e3006c011801f1da63bcc28b864722df11a420a50a38632428c03e516da2b201e28b5c75f0c3945a6146821ca2cf0cdc8a98edca2cb1ed483b852d1dfa1994210515b8cda087c21083130a5a) (ReplayFast.packedGroup 6 0x46ec0058763045208943da8a670a5a038c0c150f18a6a0c74878517d9da645f477f91b58c7a140c1fe517d8c8a1d8c3c787890f6a0b6c1d38306a2bf01ec85082a49e37191c3228ef322fa3bfa5c8c66d23960a9238dc1151ddd0a9618c917282b73be41528e7d236e056c120867508ce10c429681091de21c6c86985551dee3c040468239006a00c47768ef31da6466433591ce8e373bc433a8467086214b40848edd0e363bdc11c8eed011a466402a803500623bcc76991b50c22432a38dcef10cea119c218852d0f3a3c0412c8ed307df08e477680550cd6432a12cc0310119056e8db82a51cfa3be41208ef51de2056c76e810904723bb477780590cda474c046846f08da1a7c34c86a11dee46a478082590e361084477891d114245cc10e8313051a0a3c7e68eb71dfa07348af827507de3c6a38dc1471dda0164777852d03360c4c8b98335913225c446191a684b33bb477b8ef30cda016476984ff23a23bdc7788eed23523c042968eef17222b5c3b1862b058a1ed43d78a71066a096438d82b2a3a700bc0928e9682b7015c08482391dda19b418c91731136228c4b988d311be21bc47884210a5a14c477b846f0afe023427d801b006a00c40178ef31da63a5c1fc8145014e056a8e8c42111ce25c4486856c97233bdc7798ed309fe3bc477f830d0a4e2e4288ad1150ad9455e02c915722e544be83887610f42257c451452b91463bf44698667051e44ba293c5270b2614aa8e7c4ff005615b4487891312e6247446f896b07fa18543d051a980b246a28abd157114546ee7698ef11dfe0c348dd51298a5a14bc894819aa36f0a948db8e7ca1e7014c29881c9084243cc475800912ce21ac07251cd8e9a3bea8e5d11b084125368b990710626253478051c981ce435447551c78b9e06fa8e2c5a30b3a155a8dbd1b71551470e7788eef07b62a441f38f69073e288478c81b11da5470681083cb06f20ac28dfc3db15211de646f897300b21de28dec1c9138d46ee1788b8ca373087416a9089a11222628dbc08b135146d601584ff028a0ff40c288dd236725c443842a5a24e0a928d8c7ed1e0546b618c821ea357129420b50678076419a3b3c5170a321d9c77942fd8a960cac0cc42f985fa0be41c251a9a2a2446c8385159a2b201ea8d2c47f098d45fe8bf90f4a3330c6c18c91991e01466e35386caa32b14b42d75189828a06128c2c0371ee5434e33a90d2a2ff19d46958d290036008c00f8ef31da6191c22f8413082a128c24f84310a1a0b9a869c46321a5456e323803b08be104c20a84a3003244e627885aca24b13d42ad5121864243bc8b9911ba27223ba88bc6430076117c833c4a508254046251849f0b593dde323906695fb15342d6494d8a96066a3efc5031dfd1e76339846320210cb6332841e854b3be4152832c8ecf18f477f473da102444a2bdc04d083d0cbe33b84310a5a1e841898fb905121cf477742ab809a4542152c61115fa44942bd8afd0cea08dc7788eef2226218448e88c9116e448430986110c5a15ec57e894d1dee19d419782371de2444c430891d116e232443188d312da216c4b988df1e023bbc6958d290d46117c77980230c7a3bfc3ce83131f720a247bb8f0307ba0b3c88d834f04ba3bf417486ab05560a9488b862b0fbe1d9c1c24f778046444c43188d3122a216c4b988df0faa09ec7bb84fb07f215c424385f70dd220d435585f110111e7630a86110f3a0d343f583d707ba3c0c3ea8836865f184457e832f224b3bb40259124865f3bbc8bf857b15fa444c430891d116e232433a832f224346948d68333851208b4189834c865f218448e88b710b625cc46f86130c2218b42bd8afd129a3bdc33a8d2b1a521a8c22f8ef3004618f477f87630c561aac35686af1dfa44841978fb923121ec4144854d0aa20f4c88d88070b5a0f5c3d187d50b8620f2197c32f06660e12890c62d0fbe1e2c3c483a309f61bbc24383f8929b19d423184310d46151c2a487270e9a1d4c7808edd1dfa3c0c024807d0fda21844a686fea18b18448604afd9dea013430890c48af718b430a86111df618dc31c8eff1de615ec33a845f086214b457e8f012242012c776915b12d245864a5885f2225448603e886310c2234c48e896d1142456c8908eeca2b701c43d08313232a3ee257ec67508be10c42f586a31a5634a42a686b78ec6443c241870b0b5a1d6428d91848af73bec31c8ef30c6e3bfc3168d291dea15ec313867322c211a428a916f082a405c3c4878f1da600ec2e883a71d2e07140d88afc8af7013477d86391de618dc77f862d0c2215ec77b911310c6234c47891511e021d8c308886310c2234c48e88f1114210848ad852d0a621adc776457b809a01c4694917108d214548b78079082a405c76988630076234c74b88f1084214b42bd85c5037e06c40a089b4a2fb01248be495f91a625b2471c95f11c5461e4b88962a307216c03b517d804644648b3d09300ed45964b989290c393de600180e6929b24744a6495b8a3e0c0c3c7477991d242d2196cef9065a256c3bc460d89f618324adcf791e02256c77882371dda012c335912580fa218448e88a1224308748ce8eeea1870a3485fcefd097a3ada4adcf791e02444c430891d1142256c776804b20e319ac85f495b92b63bdc8898861123a22dc42d897311be190c0388d2b1a52)))) (q (q (ReplayFast.packedGroup 6 0x23c445088b7001645cc10e808f06260c841478f011dfa1d443a68efb0ffa00ec74b826905ae0f5c1ac82e902ba13ec8e9857e8ffb3bec7818d290826105424385070a2a3bfc3e586370d8e00643528fcf02a10cce3fe85ae81373bd404d8ef900fa3bdc21b8ef30c8e10cc2228e7d006a10541998eed0cda0164778916d0a3e3bfc8b186a30ce63c04297831b225d458e03e8433011a042477c87271de23bbc1ed91b915360a3c8b183f0a2db3bc41998eed1df23bbc02c916d0ce6475a8b6cef106663bb477b807d086e3bcc77c864708663bbc33680590d46475475b828d043a22644b888b122d9475603e84331df23bdc21b8ef30c8e3b4c2228e7d006a105420985cb1a52023409a8e97037e06c4515517b80b245ea04dc09b1de9467e38188a311a6253a4c2c647130925367698ef10fbf3bfc186814d85e229f204dc3331dda19b402c8ef100fa10cc77c8eef1e3639f48cf809b0c863bec0a68eb7051a470410e889b113222744b9897112ce237c458886b129a1f7c76981470062006404780e68fbf191c779862d0fbe00ac1ff494d87b60b3c36182d4829b3be404d86431df6191c77983331e3639f48cf8eed1de23bbc03e8433029a051c0188259129a006408481351136023c74b8973004e09a42498865015d053677c809b0c8a3bfc323861f0c4618b48cf83331e3639f47768ef11dde016403e84331da61f7c178814d1e0241c43b0896191461dec4698960829b3b4c02c854b0afe16043da85f70b860c4c294917309e2228c44c819711a625c40e388f1110e47541ed810903e5026e1998f1b1cfa467c7768ef11dde19b402c807d08663be404d8eb7051a08744518899113a234c4b8896711e222c443591c122c21a8c339842301d214b40e38199032e053419d83c3079647661ed8a64a3830424087808d005e3a5a04dc3331e3639f48cf8eed1de23bbc03e84331df234ac69491c1028e00c412c810907b6253444c89711162449c351867100323bf404d80eb051e3f1c16a85450e6a144c8e8cf030c06160a4a6c059129947061998f1b1cfa467c7768ef11dde016403e84331df247048e891d79e020c6c19a9070a3ab0234008802f1d2e47540e383db036204940f751d58cda01640cb91d38a5a108a8e8c6730a961a8c2bf85810b8647443b187690a5147463d791cf904e47362f3860aa3833b4c7788d29006a4414839808d1dfe0c34287813505e206fc74b81b11435467e1998eed1de23bbc02c8edd22f70c6419a82a4a2f30724074516f84d2124c057516d82324586393915f87b60b52893c727021204d474b83db05aa0b5c1478269239a3bf278dc07104850cce77c91271dee0ccc0268f1aa24f01f477c84451e35056e75b8eef1df23bc403e8433087645c408a8ef300ea191c42d8973108621bc0ad841522de00ec7698e97028a438a199ceef1df201f419986471de610ec78dc2391cf90cce77c807d047239f421d83331de5261628b916e86673be403e84330cee08e473e91710d461c9c7788f1b082a00ec74b812100ea218448e88c9116e0f6c19982d49197261446583649e373bc428b85151da63bfc17883db02560d3c03a81838306231a505c8750307252c42f415b89f6145c28a8ed31dfe0514505407d9df2056c0c1912700d23adc0318e7d00da3b740378eed008a0034777807d1dee045414690f31e36444c190885b10c62184780897311a6247449f88df122a228445b91690c2e1844333919f1dfa3bcc22f84131eee105424387270ea21d3427d82d51e063bec363881d0ae101f677784630cea0454146807d10c224744509169043219ac33383131e023bf42a385af0f6a1c4c31186a2a24f01b4031806f1cfa01140348eb71dda3bc476e831921e63bba7bbc6751eed43ce08a828d2226088685082188307056c77c8ef503060184776805d1d6e3bbc146866d00be3b7408c822121e63bda110ceef1d6e3b740e4828d1a5211bc51d822114cd43663b390731de51c6e280856c83073be40ad81831cfa1c6c7768ef50cda449c77780651d6e011408a9169113225c442c807922e2436477b51599dfa1a9c77d51278e363b7477a8eed0cda01148938ef70a621084473897110b23bbc73e91458256444a898d1451dfd449e73e91271cfa45c438d8ef51dda01148b64b918ec61eba2fec5fd0ae11f7e32386450fbe3bca38dc237030508861e881d083073bd40c180611dda19b4778805f1dba0c6402e8eb7008a2e4477b85310e36108404188ef11da24744a588a110ea08840c380e113512e46030805d00be11bc38dceed1de23b7418c8eb715063bbc14691c114cd060e7788ef5008a39f40c18ef70e363bb45c891311db94556174834ea26344c477b4b918a622e4238dce7d00ce3adc38d8ef51cfa060c77b806b1dba14c40338eb722aa0014872916110e9455677a8e7d030601ac76e804500ee218c46988f122a9060e022818300d63bb48b89158830745c477880451dba457c7768ef11dba45c4022800d002a019c75b8113039201dc42d885d030625cc4b388df111645ec0b781af22f207ba8dbc64322fb1aac3a686eca2f71d9c8bd41838cee011442d886310b225cc469897111be210c478887121de3c040c184691de646dc296917d09f60ff48e5c611083d46de43188d311e210720c1ced3028a019c75b8677008a) (ReplayFast.packedGroup 6 0x3bc40ad8eed23321ab47809071113225c446187968d5b0b8c77c807d0866026c33a86451dde3bc40ad8eed00c610c48cc85550ec63b7402a852b1e060f741a688c71296227c10f82190cce430a295c15b1dda026c77c867500fa10cc17180630862155476e80551dde1a8c3938ef12332465c3a887010a550fbe0ad8eed1df2026c171806321a63b7402a879d1e0219ac778867500fa10cc21891990a5a0fbc8978efe87df056c7768ef901360b8c03190d31dba01543ce8f010cea01f421984310a5a3bc432286a307de41c47778ed3113209644b8810911624584893860d851a3ada301c03f082a104c28e84c885c7056c1214183a2b63a5a0adcef90472026c77c867500fa10cc03784311a5639f40ad8ef708a23bcc3238f7703061c2c2598717214e08b427987a905c61adc3b741839df239f403e815b1dee11447798647013610cc33a806f086217ac7788603062608b40c18f01063a3b742a787d70d5a056c77b809b1df201f42288ef30c8e10cc77f860d1dde19d403784310bd63bc46958d29096a03fc07d85ad22b63a5c0908a070a3a3b4c18682f113d91f5e77c809b0cea01bc189822d05123bbc7bb87270c8e39f48bf807d086610c42f587d71d6e131c023811508fe120c03a8413202e18ac430803b0f02247409d89ed116e0d1c16a47d79df2026c777807d086619d403784310bd634ac69484b5054603fc07d85ad22b6146c74b8ffb02423bec140826913ad060e77c809b0cea01bc7788e7d02b6180c189822d00fa3bdc2288ef31eee191c21984310bd634ac694854d03061ab473e8eef025603ec4d446039dfa3be404d8e7d00fa3bdc2288ef30c8e01bc2198675086217ac2968d2b1a52180c78086630fae1adc77f87610f42258c4b888c306960bc4769803f082a14747fe47d79dde3be473e807d1dee11447798647013610cc25a847f1d6e104c08a803b027626a235bcef71df2026c73e807d08a23bcc7bb84330cea10c42f58d2b1a521adc2d6851b202e171456987598ad22b0a35bc6470b2613b43b28789082a405c01d86df09591ab6263859508fe104c85990168c07026c77c807d086619d403784310aaa3b740248eef22fe04ac30141838c8e1adc88786ad0da216b428d901682b73bbc77c809b00de434c76e80491de21e74780831d0cea01f4219843122fe14b40ad862d0c8a190c77f8efb0ec2060c77e84bd1d6e0454301c07510c2247446491a68307198c35387a122ca25920adcef11df2026c03790d31dba01243ce8f01063a45fc03e84330cea1a8c0ad86631dfa12f43a88eb71e0604541ee807503060d32197c91d1191056e03e84331df2026c33a86a31de201bc8698edd00921e74780831d22fe10c4296815b1d6e045403a886310c22164469891d12e225b445b886910e2061400480e705263bf438587510e9a429c7818efb0ebe0cba0adc07d08663be404d86750d461c9c778806f21a63b743ce8f01063a10c429d917f0bd614b46958d29096a12f42d68efd0eb2056c77f87610f4225a44a589490e061c1c38091b082b73bf47788edd1e020c746958d2902b608b415482a32032180c8008f028c07144430187d70f1a437c41c839b07091d667788edd00923c0418e8289045a056c77f87610f4225a44b1894b12e2217c461807505820d320adc5110eb2180c0ad47599dfa3c047788d2b1e063eec3ac83dd0fda1f745df90df07860cf20adc7d721be0cf41e183cf1071026e0ad8e7d01363c6e1208ef88f9722744b3886b22f1026e0ad8e7d1de23bbc04d80611dda017c76e917b1de91c063a8875322b1056e04d80451dea01f477c844508763bdc7799171130a3b4c0ad86590cee19c43398eed1dfa3c04777828f0ffa087476e889900ca25c475b88590667045403a415b9dea01f421d8ef3088a3bdc04d8ef9130a3b4c8b8804502b608dc7778eed0cda0ccc78087fd1dba019475b811522d21b3644c89710a87216403a43338136011403e8ef5088a3bdc21d8ef31df210cc32386a302b63bbc11b8eed0cda003420a85070826172c8818eff0e023c0c3368727090e45c46958d291e3645cc10e8313051e3bf43a68efb0c6e1f2c3668e97093e16b42a183328d9b048413480750d9a216c49fc973127d3c6e8b891628e031c9c24386471a561d443a98efd1df60a3c3538637043a226c451897311a624fc494894f0d96187438082690ebe1fac74b87af0c56127c2a18f5e82b701f477a84451dee026c0228f1b00d6019c0ad8edc899311fc2d644c5898a1674264503b8c7a140c3bd41cf863640ec838409b9dea01f477c809b039e3bdc22282411cf9475e07391d592e221a24a3c967128d073e77c8241039d45b613486390926466a0e7ceef1df239f40269171039e196433b86711dda3bf4147821d22c722644b888591f9f04ac03a47fd809a051443741cf9cfa3bbc0958eef1cfa1ff477c807d086610ec7798647046e3bb433686a30e4e45c40268d2b1a5201d4430891d114222dc8b4821d1d6e0a3c77e87510e9a3c0c77d83df05ae09a474b803b082610542e5849f0a0e3f3c0e785aca19342241694fcfa2e60c4c0cc847f0a891ff609587fc90df0c8429a90c922e51ff6026807d08763bcc77c84330c8e1a8c11b8eed0cda3b744c28ed3028a1c9c8b8807510b6218c430897311a6247449f884310de)) (q (ReplayFast.packedGroup 6 0x116c6958d290c2a3b4c01f914510c621644698971122a24ec27b8f010cba14cc87f868f0d2244cc2b683130c5a18c439387431df613ec116871b9dfe09ec78146158092001422d801f00f6218c4698915127625b427b8f010cba14cc347869122661c6c2b686150c5a1c9c3a18efb1dfe13ec3cd8f030faa1fac3b6883689ef253c27b4a83800a1a1c12540ff81fe006238ec005202a1a3c77e86310e3a443c77f4a679dfa259680a895b926e252c46391a6929314c4210492d8e861a42494c6830cf63bb48918efc922f19ec21849098a2e15fa29bc5370b1e24244b78916919319848b44871812e16b2435c6330cb61ccc346400980123bda3eec12100f11f5e318824c8f531d8c328895a8307060c2104009800a1a1c12582471cfa002476e806b064e1e5c34185491f7210c40cc8289020a10cc22e81c71d6e3bcc0238115004603a403c907f10d11e5e73e8ef5009a0014223865f0306107a3b4c12b00f11d9e3f68bee80fb3e7c12640099cfa012400286870496091c004843300fa01bc22e8ef3004601ec43188d31276253c3b38f010a8e13da3b3c0050cba43da293c6ab0faa1ba227bc00506521fec2d782890e461fac77e865b0e661c1a03ec009086639f402480050d0e092c1238ef508ea197c0c190ef08423c04296868106521ed47f485af0c461da477f86310a4e001432f8183084214b46958d2900fa00fc2be84170bce13dc2d6849f093a43d477d807b0e760fbe4318ea90d19002673e80050d0e092c123800906260fbc77a806f1f72464409589a88d6f3aa443145518e4640621f7c049000a197c223818321de1084780852d0d023fa477f863107de149e769801f21d90fbe03e857e8307001422388e712e221648a2409b8e761a3203ec005088e13ec28b87671de6008c1fe909300f50026024807d1da6007c0a280091dea01bc34184310a5a061443a894b10be3f3a03ec0091dea01bc34180051a5634a421885eb0a762aa42298ef30a2e407c2c185c5099100260248005088e2a0c194835504463c045488a6721de0b0439e40058012001478d8e7c800b0fbc0258ef9013619d403e8433000a3b74036861b086245fc8698f010bd6153c77b866b08a23bcc77787970d6e1b3410e4005800a0c4c1f7804b1df2026c33a807d086634ac69483211e02149c77b84511de6191c7bb87271dde060c0068069082a104c75b85cb022a0a343d487d70aa22bf23ebc7b51fd216bc3b485250be2180a3d4c49f093a3a5c87a8efb0a9b01d4134886105a6247445b41839df2026c03e800507de0c8478085271dee11447798eef0c8e012c33a84331a5634a4218917f0bd615343018ed3028a1e5c35b807510b621844b9891d1086228410e866700163bf404784bd09663adc87181828d6f3be4323809b00fa10cc6958d290d6d1e5e1f7919d0135149e002831307de012c77c809b0cea01f4219879d0a8e01a43da85af1d6e188c35187131dde149c77e828d0e03199c10e460d91461874469892c8a5701b486940059df23bbc00286471de6008c1f7804b013614ac0348eb7022a0a3436682188ad714242d6452b80fa3be400286471de6114477b83ef0096026c3ce856a800b0fbc0258ef9013619d403e84331a5634a42958f010cd6087c44c897110b2183477b84511de6001476e806d086245fc2f5854f00ea1ade08a81211d6e3a5c25a803b0b5a14362518412800b01f42288ef307de012c335821f113e252c43a889912e2216404d84331a5634a42998185000a051403a8ed3022a048401f8eb71d2e1054209849f0a3a1434356c4bb0b5918361f7804b0a5615ae780866b043e3be48b8889912e221641f7804b1f9d14ae03e84331df2026c33a83ef0096186c76e860d1dee1144779852b00d23adc14682191132227444f897112ce252c42c886b10ea15aa295c07d0866026c77c86750c363b741f7852b10ea252c44f91a08c1b0fbc025809b1df21e7429380690c1a086230dc06d0aaa10c22b5c07d08a23bcc1f7804b013614ac0348eb7022a0a347bc80748a573be404d867500fa10cc6958d29086214b42f5854d030a180c89d4527913225c442c83ef00963be404d879d22e201a41998eb687df3bb400482371df10b8e02a90ca82b73bfc7788ed3061a149c1788b80801300247808ef102b63bb404d8ef90cea01f421982e300c610c48cc852d0cd6186c77f87610f4225a44a5889f043e086c7778051051e42fa004cef107de3bdc30d8eff013601f42198ef90cea0b8c031843102b63bb48cc852d0aaa3b7429586471de613f42b586671dfa12f475b8eef00aa0a3410c889d113e259c4a5886b10ea06148e0800901cd15ae02a821f1146226444f88d312e2252c48a88c310ea15ac8c5834c8a573bc40ad8eed01363be433a807d08660b8c031843123321a8c777852b0cce3bf425e87170e163adc1468b6b0f5218aa295c2e31df201f4219809b0cea3bbc3518ef100c610c42aa8edd02b63bb402a854d0c363bfc2f591990a5a34ac694821f2196226c44c8ed312e625c4301892911863bcc1a6863d07ba3c0c380916b0a55186e778815b1dda026c77c867500fa10cc17180630862466429686450d461c9c77786ad1e0219ac35b80511d6e12f477e828f0436228c469894f12da1c0c30d87a08d6f026c77c867500fa10cc17180630862) (q (ReplayFast.packedGroup 6 0x3bfa85fc7f720ee16bc3b1852d2229423600280091552118477986331dde018c3438f0307ba1d0c56b86930eb624dc4a588c7069a0c4c38b8fb8a0cf03ec09e4f9d84f600245b5c465155124b623285470681239e2c888758b2a130a3d1c64d20cd1c6e17481728dab002400286310c663bfc8828ef28bfb234c45143538fee16ba13dc0051dea0d4c77b8443001217f432f868704f62aa4238908d0daa001422180090cbe017c0a3912912591b5600284431de246a478090bf000a110c32f824d0fae44cc36a862d1dfe3bec33c851f0f463e7229ec21f08420c4c296819a84f7002477690d906a600143438ef51dee110c55484711dda17f432f827b1dba14c42108acb11de157448e868112721b5213dc353000a1a1c77a8ef708862aa42388eed0bfa3bbc0a3853d11de247449c800508862aa432f80091a5634a447387d722661a44316808b1dfe3bec39387431352147c78182c504f629c229ec00900c20014221865f084245442968f01066e066a1a9c0090bfa001477a865f0e362dac21984391de6145c80f90730c9a43fc76e8583158644ac776853d1df600248828eff000a1a1c777873b15ae1a2c3ae882d12622b744b88775113229f487d835321a63c0229ec0090bfa00c477a8b6b0866001421c8ef30a2e41cc326858322563bb42bf85e30a5a407c2e290ff1dba34ac6948ef1063239f4545889f067e252c29e8875229a16b40c2848102860062895cefb0012001434382351de23bbc39d8ad70eba20cc893c3db153543fe018805f011a43de0a390350032031c2e984810959436611a8ef09d2714b43fd8a8b0b5e05fc1e99149148d239e0308aa90cbe1a3c0458931126e26a44b8894b11ce231c210852d033621be1898223069a0b04538471b80120014316863321b117f60028ef510de110c7498eed0e363b4c32f80090bfa423676e8531125b43dc21045fda1fe3c04777832b000a110c32f8009125a247447784210a5a16bc8468efd0cf21fdc7f48f031dfe14042fe508da02a0a3c84650ff80120014221865f22a243de477891d1dde24b649c88a115521a4410e808b058a26a22fec0050886197c4968937129624442fe50d3801200d4002821d051e0a3477e8eb7226e41dc3a7805d0c4602348398413026a143c865c47f0959257e3b085350642257a437c00500123bdc77a90d308723bcc8828eff0c6200d4219871b1d263bb4769865f1dde43dc76e814510de3c0487f831321963adc146821d1146234c49d868b0e661d0c39d8efd1e063bec3fb864d0b5e104c888c5eb1efd432e004803500ba432c04650ff9dde001421c8ef30866197c54590cd06aa228c54d88d312761a2c39d82cd1df626a43269067219604f287bc0091dde00148828eff0c6200d402f808d21963adc146821d1146234c49d868b0e763bec32690670279432e00480351da634a409a8e970362432c51550f1851e1ccc84750d39dee2dac77a41db83b626a285fc84100093fe632f911096d7001432f8b6b0012001432f91051de618cc7104e938e3608d400448418cbe210238dcef5217e3bdc002871b11db1a1c122471d8d5618aa38dc0051de2110c769865f0012018438d8f010d023a4c76e8531084223bc476891d129624e443a918906261fec38e8eee9d273b4c778871b1e021a0400284430cbe1e5c77788410e392436015903d1f3e3fea38dc00508860024297915111de239c48e8971127224342b684fb0a0213fc77f8ef30ca200d420a871b1dba0514878471b89f6002401a80050cbe34a404580dd0e3644cc74b8efb03623fe47498990a17f1f7c85f495f830a1e844af88788fbf3b4c7788009000a3bd421c8ef3220a1f7a865d1c7037e174c20850c3a1161a3a85fd0bf1de63bd4002900f8c66197c71041bb800a1a1c2a581bb0d02403a85fc009220a11ac8dd50b3a08e074283fd12b0d194066319824ca01f00ac00286330cbe1a3c499897311be0ff4281913ea00346cc4984ffd8bd6156a755c47f09811bce2e986f282bb19443d187d509f63aac174815c9ff718cc8864bcb8a5e2f2a7cecf03201e3bf278dc68106523fa2430c91d023e21848894ef98a3a3e7236ac03f000a1a3c899862d0c623bec77f87630a3e443c20b86d50f1101fe32e807e9d5318c43474e7d8cc246b25c0c11f00f11c6e01d871a96d73bfc57ec6311c412a0e32f90b68f37042c03c479780d60cdc3fd400980123bba38dc0050cbe0934899862d23563bea30ac64b0f45060e32f841e80ff24ec4b6900c80132a0c73e800900fe14b40c18ef5000a1a1c12386151dba15540028f010cba060c77a806f064e3ee422d871b11a6218c8a2471b800a34ac694891512761c6a30ac00508b618548a2471b8d1e1a44899856d0c5a18c439387431df613ec38d46158a5a060c77a806f000a116c43188d30c2a3ee4144885912e221a449d8049202a3bf41568eb7022a45e238ec005207a1c74779461592da24ec002831306523c0432e900c89ef01243b68a0b2311060e002845b0cbe01340c1407f95061e5c0028e7d0012116c2b18687048e01bc341843108f6185476e8327045a13dc4698863200a3b4c00f812b00fd1db600f807a89ef00146958d29127613dc780865d0d1e1a4489990150c5a18c439387431df63bf477f8f030d561f54374840104f518560378683000a) (ReplayFast.packedGroup 6 0xcbe002815b00fe061c341861b1e021974004805f0862152477b852d064a3bcc227903d121a24dc769894b0062051c488808d003215b427d9035016604f2192c15b00fe1a0c004805f0862154c2a782351a5234ac01a84c9011a25340a38603003219342428ef921ee10420ebc0eb0031061e0028eed02b601fc0eb852d0a92153c2aa85531dee3c040c38eb7064a3bcc2278aa8864b12f477e8d2b1a5212d42d6800900fe056c02f80050d0e00d404680fb1dde40341478a6f0eae19342508412830f0144004807f000a19840ad805f064a0c4c0c38ef3089e40f448689311da625c47778fcd10d20a348e081c701d1061e0288187000a1984777828d201a451a192c187000a198469480091a560cbc192821e8683113c4864325889e228c77988d3099225b489841d7800a3bb4330815b001201fc02f84310cf63bf40eb8ef70daa0c9486e8eef06260a3c39990f904350c96004807f00be10c433d8efd000a198475b80511dde1ccc87c892883af056c004807f00be10c433d8efd0c3e0d0478080051dda19840eb844f1de600d4209847f0a223adc2638051053217942f885f3064a3bc418d90711146226446989711276253c461834d07ae2594393872f10763c0a3cfc6130e050c960cc8325057229c2288c00900fe017c218861f006a104c23f855f0b9634a469584bb0b5a053c285428781de02320ebc15b1551061e6948009000a34ac31886331dfe1324779415b801201fc02f8d29030e3bb4341815b0062051c00c84251f8e411c2f980fd03ad056e00484651dee061c7768683050e00142308ef308663b4c27f8ffb11be25cc487856d0a5a144477b8ef31da613fc03f8009000a197432d8f011dfa08d43cb83370e46056c3b187b88a2324340024187886600242308ef3000a0a1c319807f00be10940c38031028e3f1c1978051111e3ada197c6612186087a0c3c433000a00242308ef30cc211940c38ef6850f0a1c776807f00120c4c02f8fb90d0610940cc90471f790a1e00484611de6119477b8433084a00143308313001201fc02f819b028e061e4868ed280ff00243e580611dba34a40028d2b00fe015c0278ef51d6e1a0c7778187086214b42f584b5097a3bf432d8733050e0cbc77b86d5125a14ec78085ad0d1624c44b8896321fa1e7c8858efe865f40047788edd00fe015c77a80090f96013c75b86831dde061c03084310bd612f477e8287065d142e04680ef00310cbe00287330cb634a40048d2b065e3bcc2648eff0c62256c345432f800a113c48942879dba01fc02b8ef50f961a0c0048061030e10c400290011de2013c75b8eef06260c747dc8f0101f6151c77b808d217e00d42278ef2830f061c00290011de23b7403f80571dea10cc0278eb71dde12f453341879dba01fc02b8ef50012400477884651dee10cc3e5831d10dd01fe8008ef100121f2c0308edd000a09ec03f8683086610c429685eb12d63bdc36a892d0a763c0432e831d030e3bcc8828eff0ec23bbc3d0900d12d221243454187a0023bc4004827b12d63bdc4968f011dba0c743e5868300c201fc21984310a5a0a1c777850b1d6e07241ed8187069a0cbc43b450b8f960024800807f086601844b58ef71dde00c40028ef104f624b47808edd063a197434184310a761b542f5852d1a5234ac25a84bd0b5a3bf428991070e66142a143c00520023bc4004827b12d63bdc4968f011dba0c7432e87cb0d06018403f8433086214ec2f5852d1a523b4c0a2802b030a21cc43c897311a6210c4b687a10f3e1d840058eff011e0a1c75b90e31d2e00bc00c90b302a207241708a36850f00244968f011a5234ac25a84bd0b5a3bf428887ed23a10a06140836b050d25ae4b58eb7001234a413d87cb0d0601847ce8edca1ff1654263496b8f960024030900100fe10cc002844f1de600d47778d2b1a5209ec34184310bd6132477f8631011a14b476e84bd01f603bc77e8fb90032196c39983130286142e4b5868a899300d4328855f0826146c28584c8a1b31c5c3ab500d801200d469480051a561cec3998efb1dfa1934259855f1fee104a800c009046a1f2a7cec1c92166291a4b5d00103091f2e76e8eed12d63adc002805504f600243e584611de618cc21986611dde0a34861821c92d7015413d80090f9611847798005086618cc3308eef097a43c477e47cb80aa09ec00286611dde1f2c75b84bd1dfa1ccc147821d1146234c49d894f12cb1c0c309868a8f970014004805504f6018c33091c1051a1f2c10e49158e661a2a03fcf9d1dee3b7413d8009000a3bc403f8eed0cc20c6486688a311a6245449d903d0d1e3bcc31684610abe13ec2b6852d0a660d04780491392ca0012424c94b126d01fe0028ef11f3a3bdc76e800921b21974299831d109201fc1a588d305d221e48c481851da6050c018817309f615b448889131296247449b896b20194366778827b1f3a3bdc437c86f1e01434e04880e6a17f0024002899f011a470401a80311d6e3bcc76982ad121a196c77e508d8e2e1d6a7fdc02b1ff53a4e00b80d290df0014777800900c62aa4045846113523bcc319908d1d26196c77e87f710de10942d7486f844621bc53888c7058a252c49b86929d27001476e80091dde2aa404589a90d0e40f449b894b118e244443790bf1dfa1ccc56b8e930eae15b427d84fd0c2a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d1479050b59e8e3ce476889791e4142ce783871b805a0ff410084fb0e3525e63308978a14b10cc22c890d1ea512c6025876c895712ac2ca84b0a11719b402c828f12ad3f860158fe080fb18cc03e895a9deb197c21f841f11d6417c40389311de9421e156867d045941fe00c8189020d289e513895a8ad7006408382e1079a0cf2289c5130ad5252602b89488d131d143444a67890e1ba247cc027091e138447d88f91f5e417c533506980a60cb414991c8a0cb166c2d184c6a08f3e7c3484fbba0be3eea81bc5a10b56130a81ac51f082d40ce0279178a05b256c2478edca0570f241f65029878e0fb24b5c5fb12d523fe3a288fea01b14840b950018b8641124e2caa310ea27127fdc48d20913b7676e84e09fc313fc1fc4fd186d60aba7dec0551cf93eee498896e92f323243a289789f731d147be86909f3b17ec272469391921d1446c869282fb05f44224f93883e1cc483f4f91863a3e1e2998a869efb24c47bdd05f0c353d86319868e9ebf3f7c2b84f05a0be24c41264f038d56443a47fc4e511fe1a42780c16302a1256e013895a9dff236410f4efd8a2e105277ac4e10d1a121c77a4a3b954628ea552caa51d6e28ea074c1c901d1258e01a8647082503a64b180e8830305140c040e7851a039a51bc3191546072451b4efb873e070277bc3c703a13bd631684129de70f340e84ef185ba0542777c7510d452e463398b909ddb18441fd4edd900e238258cc1c90bf62c62769c41308221944292469392621a4634986110d213ade2f481d29d4319348654e978a3e3dea695c063121934a62fa81d89797349469385ac954717cc0e94a97891e0fea533d1cb07f5289e7cf896e92f3422c4b7497392de18cc0158fe092d725ac30d48c980a223224b8c661043923fe47f893892df18cc346496d8cbe1d1420f896ba10e13924b4c051051a087486b80e892cf446c36a4963a1ae08624adc48f209124a6029892892af457430d494d8c621a4a4a5c64d082524f63a2873f1e0924ee0a38910925f166c2d184c2925702cc00c49298c3619b4146915c924b17a47b840e781ce435c10e49238b86409a48ec5e51efd246e2f983d51ee1246654b8a4303ba289a489ca2903d62a62488c19703360f342f98f70921f1a0c218490d8cea10c2071c0e3108921d682285e510e9241602490a491fb019486e48f78cc2436a47ac44721d923ce3de902c91df1984878409b8c5e026a46fc1a92165073e02581ce91b7111455148d3872e3a82467c7c71ebd23361cb8f86918f011c46448c38e5a45b245ec04b22d1228e02c9120854b016415248998f7a40aa445c7c1206d2206323906890f3174c7c847d38f7a1f4a0d9c1a3036521de1a38f7c839706940e547ef8f7e1fba3fac7bf0fe91fc63df87f08b831ef42e047cf8f7a1f3a3e8c7bd0fa11fce3df87f290e7113c7fd486f91b622023f4c9250fd121b6492892290d324944824865924a23da3f1c8d30fc5218e469886290af2474477484d92ae23d2424c95710d9016e4b7805a908f25bc45e484392f223ca41fc94b12d1201e4b388fc900b259c445480192e621923f2c9710fc91aa649e86a88cdf24bc337461d925618722c7c91b0b1d1fa648c858e86cb23341b247e7919e0d9202dc85700b5002e423800a8fcb20fc00547e3909a002a3f0c7d50c96447a3efc6290dd51f2e0d391c6865b014c196476f8b923aca397c57320c91b5602c91728557111415541c38c76070a359c7c31f75186e02c90b48c071f043f34553878a3e4a2a8c7c3205114460d38f6082a306ac0a8450b8f8a1dba264c7c31001106e3e18804869b1f0c40341bd834e06f20dfc1a7037d07160d381c486931f1c35943318f821f92197c7c10fc509ee3e087e083a706a40e941d9835207620e8c1a903a106ee3e087e8830f17c42a8415b8cfe186a06ec7c3206501fe0378fb8800b061c219815b1dea001432f807f0a5a106c477891d127217ac13d80591dda014c75b8d291dde0cbc3489133202a18b431886330e4e1d0c77d8efd1dfe3bcc78187d50cfa12dc35586e90c561284821407f800a056c77a865f01ba3bdc36a8187086609ec02c8eed00fe002411a8ef10d1e24dc4a588c708d63bcc7f184fb1dde022402f83db03763b4c0a3817303360c961748313069106ee0ad8ef504f6016477680091dde08d477883db000a197c06e8ef70daa061c219807f0d1e24dc4a588c708d63bcc19780531d6e017c0dd8f01069a1e6418981990be604140e68fd115bd03760c3815b0012022c00286870ac611c406e89a8830f061c2f5852d02b63bd413d80591dda014c75b800900fe017c00283251dee1b5419784391de600d404680ef0032051c11a815b0fbd0cbe32f912d08350c96296800900fe056c77a827b00a63adc02c8eed1dde001432f85630886106c477891d1272093481e90150c5a3bcc77e8035055a10543cb84ed0aad061e0ad8ef504f6014c75b800900fe017c86e81871dee01fc0ad8ef504f60164776800900be014c75b90dd064e0cc41928087026a03e474b8fc70fbe470a192c00900fe056c77a8eef00be00140468035005e3bcc74b8439024a267a0c3c07f02b63bd413d80591dda0cdc780800508862f2a0adc15b001201fc02f8005030e1a0c218861b0a923c0477b865d065e0c94779844f121a3b4c01881470a15) (ReplayFast.packedGroup 6 0x14ec2a48ed109663b9c02785ad028a1f942518e7c95a300d40198f3912da3c1a47fc8ff04723d4a47fc1f311fe441479c82e912da2a961188f0692db18cc790802d04023fac896893321c61a4247fc2e900c20d140f98f211eae08c4783863f04723d4c47f89631e821a0c896890f0a7615042a48f4712da3ce4016844b040228ee7f8869092db01840f9830d04b204240188f571e0e18fc1748f211cbe396c28b901f08fe16b425185d31d5e05bc012826502920804184889106ce22d419e82d3051208b24b1cf0704723d4c883865f049a24cc4988feb20be435a47fc1f3086611942358f411e72093401690f9126514f645a915e88db0b4c848869083e707cc7838f4b047e3d4c86e8f2108da14f404581f31e0e08fc7a9912d04623c3c348893111b2232476884bd0eae2a9a236cf4b1e8211b447f81f3047e3c1a47fcf5308862aa2236c08b0a7907ce29e8f4b1e4207dc0f988ff026a3d1c7578281004a09944b18f41087a25b42368f530c6a1d14809865f138b3fac499868c92db3d2c29e88ff03e604d40fb82811e423abc1328aa492c700d423084bd12da191c4b189c5082925b67908f471eaa1cdc7a9875708aa2d2247fcf4714763b9c76881f31e9617ec29e81091e963c844b680511e1e08e447f8f5292db14f4084896d00be3ff45688f529ffb14f40848f4b1e4223fe22a88fe963324e43484ad1806a3d2c7908e5f1cb6191c4b184150b9611fc173890d1e8210f449490aa85cf13b41734a3b9da207cc01a853d02123d2c0bc804f1e8e17ec4b68a3b1ea6191c4b184150b962b4421e8f411a5613b47fe4ad182f22a8c8228b18947714f408481f31da2013c7a38f4b0bf625b40e4817908aa28ea4b6cf21086611842368f4112da3d4a552cf4714a6115421e8f531e82191c4b1855f138b172c86548c58b36181a0f9cf471e723d2c22481f31dce14f446281351da207242fd808b1549231679c81f71e423abc14084ab0abb0994192c48f14a907ce79c853d02123d2c790805f0aba271475781351da23d1c22485fb217e3cb41ed90ed1112231456881f3035e071c89083251db144860168641221a0bb4878c8e5109e0802192cf19064a3f32876c02d0c823ebc7f5910d07fa080476c84fb05d21eca85fcf391e963d1c22490bf046a3c3a85fcf2112f23ee61208f5295a30f6c0fa49c59e4200b4320826503fe22547f690f107f6123c7a3455d810e14f67a58f21138a3d0485f8f070a7a006c01a8031005e3ce476c8eaf086e13fc13291308a7b3d2c4e28f410a7a10f47a3453d9e9615744e28f41217e2b447a98f070a7a19048768f388a7b2b447a98f071f7243b429e8f39028e00b476c910d11ca213c10082ed22413ee65688f531e0e0ba47dc511580b219b48914fb980be023411c846d1e1e3ce401682011ef6223229ec05f1f72226c47482391e1e0164336853c9f73017c7d791151f723ce288ac02d07fa13ec27f81731db143b602f8fb988da0232568cf070cbe110c31a8ad11f723cb4347893312623ebc7f5905f20823b640a3871b1e72435c17482ef02e6147c7ab50d78402000420f4ad19e42006c01a8031005e3ce476c8eaf09fe09945684fb9846a3ee47874f7d8e8a3df434650bf938a3d047a5823f1ea63ee41188f0e9f73110c7908fb91e8d27167a58f21138a006c01a8033006200bc79c8f071db23abc27f826521da44c2568c44f226127162ae8f4b138a3b4402f8f2115a23c3c82d843308c2119c79c8f531e8e18cc33087450d1a289c4998eaf1f5e024c43990b59ee63b62859d003069d2b467908ad104723d1c7a984bd0e8a11543ab813113fd2b4602f8f21086611842338f391ea63d1c3a2869112663ebc439895b1db22b4475749c58aba3d2c79080df20b610cc23084671e723d4c7a38633138a1d14787869112663ebc7f588731db2051c11890b29e0b01441468661237139f60488eae8ad71c9c351455da2563abc017856b1e82018c2ae8f5308ce02322aec55d1da23d2c7908f470e8a11543488f210e8a24d44039114938b10cc85a456b8aba3d2c7738ed1138a3d1a2aed12b1d5e3b9c7a58e7d1e0e44e4219855d1e1e08d411c8f530c6a15ac7a080570a62197c78284208ad710cc049805d005e118486b8f3921b6196c7aa9087055a15aa2aec4331cfa3c1c2ae8f4108c2119c79c8f5321ae198486d455d842a39f4783866d0aba3dec12089311ea618d434690bf1e8d44e68958eaf00ba44de017808ca26714c421e84209ddf19c4777512f851e430c7a050ab84723c3a73ec09300ba397c72d823b046208fc7968f0f1ea601543308e7d0632227c46c90ab126240f479c86551ffe050c0c285311e8211842af84b509763fbc2e59138a2573b9c790912b047608c411f8f2d1e1e3d4c19ac0551cfa0c6419a512ba25e027c8958f20a26319040ff8fa707f944be0928f20a25b1d147a3512b9e0e0a04894c265132944861208f2ca23f42643f7400b90ce002a88ac11b1f39442e4c28f38a20f10fc7a350fd8402009475750f99fd608022aec56302f210642ae85311e1e3cb419f8319150d42d623090b4938b17ec08d81c902f2158c20c89c4a1ef17cc2c350f19e9643b62248f46a1c7112c7a350dd88aa3d1a86dc02d0c6a1a344998faf1fd60fec0ff848704ba439a86bcf470e62430e25e8f54a17f)) (q (ReplayFast.packedGroup 6 0x405228dcf47009e04b4747450f8cb63e4a001c04f1d1e3c84095800281cf1904886400380063d040738f5500063d04790850f21163c3a287cf5500063d04332804f1d1e08cc85c8f06836b00fc74b400380063c847aa804f1d1e3d1c39b81b5000201240258ee71e1e14ac7a584572226216c28d8faf1fd63ce485f8f47009e3a3c2958f4b08ae01a481f87011d5e3b640499184836b3c847aa80031e8e1cdc0348675009e3a3c72f8e5b036a3b6400f807510b2217446c91b3116a0aa478790c30866429422b844d0a5a3d2c79c852b0a76191c7738543028a06142878313082a08b401d804105123abc783826505a5430e7aa8f21009e3a3c0da8ed9003e01d442c88d905523c3c42d8feb00063d1c39b851b1e721c0485fc2331e0d1c0632089630d5b08dc796451b90ba201c42d8feb1e8e01a472f8e5b0c8e117c48684b509c2121c80b8fef067e0b9c783803b0a363abc7ab863f112506d60018f4700d2013c7478e5f1cb60b840da801b0042008c00e8f071e723abc324845f082a3fbc486851d093e0b9a170c04f1d1e115c226910b1e9506d67908f5500063d1c39b8069009e3a3c03c885b10b221747d788d9116a201c1708eaf012600dc0da8019028e3b9a170c2e1007a00fc783903f1e710b862708487091e3ce4323833e836b05e47aa8f2105523c3c0018f470e6e01a433a8093006e06d411680190466052c17082370d5a0cf41b3837304fe138424380da8d5b397c72d81b70a8712d435642a98cce448a0dac0371e423d540018f470e6e397c72d828905a60b5412e83d70a860f6c79681b505521c020dac1b5006e024c03480190292057c1c282a306860d622a1c0fb1d59000e7908f55009e3a3c76880031e5a150c46c90bf046e3c3a382c4e1100e21722a1c0031e5a1c140278e8f1e42045402385428e0b013c7478021047a3c1a001c04f1d1e3c8408a8f550e0a000c011801f1e723b644c28f4b218621645529112a187013c74781150526011c8eb50bf8cce22f2842c2ef21091c1e32286a28e0b3c847aa8293009e3a3c08a80472166217445a915f0e6e3d1a30bc7050c2e1c1a859c04f00ea3a3a855c487212319041fd4fb98cce00740858fb8a10b18fc100503f8c822a5a803d007069540ce0a385868e031c047875009825a01e27fec6670096045c7dcc2991d2b01e473ed0a1043938862288f4a954b115c7a348ff9e7211347a3433f88be104a0f9c665009a0074091908481cf013c74784411e8d01f686a9032809f07cc552807d1e82018c017804f1e5a11940468f4704823d4c790912d046a3c3c33088ff026a3b4446488d912621a342258f39220a3d5c44e90d511363fac028828d04763c1c08480e72066000c77382010a920bcc49d8ed880fb013c796807d0cbe3ee203ec04f1e5a3ee479088ff00fa018402e8f0f1da2232446c89311c4101f6552802f009e3cb4790807d011a08d409a8f0f1e8e3b4421f892880fb23fc0f98f21086611ac7a38f39162201f419f89309c433d1c588c745087e1a32552caa51d5d2b4640384e0954b013c7968f210476090411a8f071ea63c3c31a82650cc2224c44688911fd6236445a893311923b447a3874502521a34169843f225d25b60e48b1092bb121c20f913d07f518661fd8f9f0d190cfe7bd8f0e80fb112c03e8f2082870174074c1350119013e0f98f21009e3c3c0a18f53067e19b43338f411eaa14ac25e8ee71da2015418c8f47051a0474074433f8c320cfa449c02504ca07fa30cc1f311263c1c31f86410c31224e0a1823f1ea50cfe027834511263b9c19f804f1e1e0c64545489382863d4c790804f1e1e07cc2958f4100b2224c768916911363fac4ae8f39047e3c1c4b1802d1db20804018814705d20bbc0b985191ead258e01582ed040125760a18f5303e644144c28f571db208fc178903f1e0d224e0a18f5303e614ac7a0846f1e42013c787895d12da44144c2896307b63d5c76c889305e242ca4aec05900be3c84046801b006600bc7838eaf04ca07fc44688d920be1b54189895c92db3ce40f9846f026a3abc2558f47091e10d45e2496380be07cc0a18f5308de00d48828985011a3d5c76c823f026a0bc487e8f0692bb474c47e44a380aa46b20a1cf21009e3c3c0f9866102863d04232912d11fe1a2c49888d91192128c7688055097a3b9c7aa8549051e086c18988fc91ff07cc31986310c333ce48828f5689471984464821d1da20a3c8614143a20e07cc0a18f39220a3d5c318804f1e1e198474a4143809e3c3c02c86610c6610e4710404f83e63c8411c8f53009e10cc232846b1e823d1c79c865f00fb1d1403e8eaf201e014c76890db1549013e11c8f5311fe07cc1188f07009e0bbc1768f571db2441401885191e7205cc0a38ee70946050c7a044a38872015c807414384623c1c02782ed1db200c40f988ff05de3d5c28c8173028e3b9c0a191051e72018412c8f2104723d4c896890f0a5a3d1c2258691126624c47d791b312b63abc09a90e51da1013e11c8f5304623c1c31a88ff00c207cc72f8e5b12da3ce40278ed912c6145c8048f4102e2407c0a5890f0ba611fc2a085ac809f07cc1188f071e4208e47a9896d1e7244147ab8ad10c6a018472f8e5b0052410444688931fd625744998f470e8a1a2c30c865b0cbe1dec7aa8f4109f6438448b84bd0822) (q (ReplayFast.packedGroup 6 0x11c72c8e5d015a0b1c7a589851ea60f7c7838021052e1ab440242978c6a0084330804710b621647f588d9202608044638971043e0b641c78295052e232c452827087bf07bc7878181007e0b1c7a58517009e3a3c76886550cde10547a084331e8e186c08b873c85c3218c88942c783023b440278e8f07be3d4c7a3811705c20b1a1efc04f1d1e3b4422d8113058f163c0f78f0f009e3a3c768885911b20b1c7a988c71e410b1e42c905f015a3abc0c0803f03de3c3c0018e5f1cb6191c7a382e10c363d0422f833f082a127c25c8ef8815b060401f81ef1e1e3b440278e8f058e3d4c33083df1d2e3d5c31880ad1e96116c85240ad858e3d4c0c0803f07be3a5c7ab8631009e3a3c768810b012200740238517082a104432a84871e0e02b442d8804815b013c747801d10023fac0568201035e1436174817087bf10cc0f78f0f009e3a3c76882c71ea619843cd885911b222f479042c79da2013c747810b003a06040f78f0f008e26147a582c71e8219b422283df2106430a1efc1810c8e027c01f8415082614742568647030200fc23f8412858f191c0c0803f067e11fc0c08647007e117c20a851d067e027c256418183de3c3c0278e8f1da2011c0018e5f1cb63b6400f83df1e5a0604084807510b6038c7d78ee7058e184433686611e823d4c036852b1e960b3c79c864708be245c25c84b30a9e16b409d803b0a190b3e00f845122190b1e768804f1d1e011c0f78f0f1db2007c0c081091eb5060676c804f1d1e07bc787801f1da2011c7a3811700ea216446c89f11da2013c747804703de3c3c76c801f07be3cb47a3811700ea038c773885b1f5e184433686611e823d4c2958f4b08ae0b1c2a040e390b246cc46c885b0632051410c80e303010b1e1638f53009e3a3c76c801f03de3c3c76880471e8e045c03a885920be186c7a0845f133d0b1e0278e8f1db2007c1ef8f2d1da2011c7a3811700ea217c801885b1fd60b3c16383d720823c1c020915507c50b3e7a3825d058e0f5c76c804f1d1e07bc787801f1da2011c08b807510ba22d4790828d059d0b1e76c804f1d1e07bc787801f1da2011c16386111e8e045c7adc07510b223644f8d1691e41279e17681fa858f3d1c76c804f1d1e0f7c796801f1da2011c08b807510b2217446c88b5058e3c8439381ef1e1e3b4400188c9051a3d4c16a875107ba3d6a163c04f1d1e3b6400f81ef1e1e0f7c7968ed1008e045c03a885911b2216c7d78f931ea63c841469169043219b418c8f411dce14ac7a58457221a3ce422f89f104860d1c163820313cd3e4e0278e8f1db2007c0f78f0f1da2011c08b807521d224e433084590d1d0f7e1ef8ed89dfb1ab47684aa58ef20fea1efc3df1ea62a947904e218caa435a552c1ef1e1e013c747801f1da2011c08a88c9114243a4402d0bf00f10f7e0278e8f003e3b4402383df1f2601d21efc1ef1e1e013c747823d1e0e007c768804710b6216442e8faf1fd6236445a88071e420454146916904be18443368f5711263d043228eaf07be3d2c552880487bf000c33884630d463bbc39383df1eb520160278e8f003e000c8868f3908be3ddc01d8eef0e4e3d1c19f8f5b090e139e2fc84e68d5b013c0898e8e8a83443479c41ef8a823d4c0f786ac84bf18fc1798efc83df15047a9825f009e3a3c7688f21022a000c33e8047225a3c1c01090b310b621747d78feb100a42147ab910b1dce44ac8838f3905d20bb43208ed91c4207bc0b8510b80d615047a9804f1d1e3c848968f0700423b4402381152166216c7f590851eae19147d7825f000619f488382e905da3b640a386a30866442c757828104ca04ec4ca510ba21600dc79c871b8c821c6a897c5ef1ee144b62a082331ea544ae0278e8f0c8e04540238021220e0bb485982ef1db221647ab89850a3e00fc82f8f4b082a10cc22f91531e8107be0d781c907b607ba891c13f01b138860278e8f004613ec28c8e2107f9442e01b851f0032105c05d8174a20f013c7478021022a011c03a885b1fd642147ab864510b2417c10086110c823ce486186a2a1fb0f741a750c3809e3a3c023845f0866430a77ec201112a43a403a46a98e8a1a4229bc5d709d614da2a0c04f1d1e3b4479081150a81187601d84108a8315047a387450c3919be22e8efc84bf013c7478ed11e42045412f85410e4e187658c858f809e444c747448b8c6a224a148c6550082105a131cb1900f1097e393804f1d1e045410a804700061bd472c8e5d1ea61a8434e8751046608dc7a38f5b1e0e3cb401083dd2166216c42c885d10be43a47d78feb20be22d44039003210a0b5c16a8f5704be099413182911d5e43f479c844d0c820ff410083fb09f60ba4175848b09121e3c468875f0d521874337841d09ca175c275858ea1fb00ec74b8ed905da0d3a1efc3df05a92c668748b18a1f3197c223802121db18d41f750e584b60e12358c6b104b5438e39386908c4318a4310878ea1c318d432d8733138a224a852d0a50f370074023879aa1bb047c88950db8a92117448750d780821052861c41f1e813d5600e865b02461cc41f7c3ef00f1150602790bf1d1d14ee2a0853b0b59000e0018f53009e3a3c7aa90bf88b23d1a85cc48707f5429687491428a37013c747851b00f13e4e08b8f469eab3c847aa80031ea63d1c0278e8f025e1c0688990e91272) (ReplayFast.packedGroup 6 0x15a62b48a008db71b4436d862aa3eb3e8c01b918aa3e707ac4c851f18316063c00c51ef84ae0ada8f6c6d90d9e18aa8f5c77f0f0a18aa8f4c3cd0bde06442c34bb58bae17645da51e78c4e187c3c7506f9f4617541d681c1006e105c83786d9037526fe1e6818d03a109ce23f84a70ca206d420a80cd038909be139835d04dd26ce4d981df137d2b8e0f481e315c5479607a842f0989478e30f86250de21d5a8f0c081027d477e29d84c2a3bb0eb419851618baa45828c5c5d52315476e2c8859522b547361c482bb2399475e329821285731c8c15ac2b906e60ad28e8c0fb0e2e0ada44cc5b3214a22628e6c24f04e1472e0e48538a393410c27c51c18e2a47028e3cb8d068e2e6a8e1c0df027147061e9834ca377031c7d151b18b8e179c411860aa3170eb40e051558b8e45520dfc0c7037d234e2e3918a857b093c15e88d2a35b13d40a851ab885e3dfa8d0c3a11f6146761d0883107d925ee8a9897aa3331bec8cbc3c10bc21fca787c2eb11952546242809c90df134c4a847d3872a3c3c3ba886f13021f4a2a0c64b0a821bb28c5c8311f6144d63139134a30b16fc3e8517f8b9245b28bdc32700d63f328bcc2bf216945ce2e38831204d45c61cd83eaa2db20ac8e64ee78be2154245fc5c9204d22e62e18ee68b13125c2c4860090d3031c7d5458d85ea22e445f88cb10d21634282516b89a618028b1c24f057e09c23e9c6c50b7e1f4a8b0c3ad1f61211e2df889886c711fc253435f87120d8c46b83e106c20d7c13882f5108e22a21b1cfad11760d8a8aec7751eb5456e38b915981f6131a1b1c27106c60bd28aac82d204d454e4818504a29b05e429c46d38dba1b4c3155147876a1fc28a2c0fb0561401e1c987750f9d254e4a8874b0b12401c4a9514386aa0f9a89fc6fb11e5442e1d5910aa27b171430340b5818202d289dc6fb0fe502d605a8018a273193420a5131904e09d2896c5e7104618227adc3931eb61f3a885c5c72215441e1d49106a25713c40a8510b905a42ca883c5c91da143ce1ce8f4aa1af080c86b87d504fd435e1018308a1870e747a050bf818a3e8a85bc5c7204d42d637d89509f5317247d450b38dc23ec2852c97f10da1802840c6e301920a0a4a8c9510fe5401e42184969f5320cc8134f999d3209b27c9c3a11e813bf61e88efc9ee7410c3c74f5b9f320bd27abc30f1ea70de413f4f4b879220ac1f64f4782d207027a0c3c507d93ce62e48efa9e5b1e643f84f2185b2232a773c5e31dcd3c3e1c785b901563c1e0ac81b29dfb03dc4924ee78ae61822485c90b13193b66432897e9da303141574eaf8a4200fc4a54e978c961e2c31486e89d1f0f0c1a88f669cbf14643c64e5d84460ac272cc5c91f5134ae2e482ae8b1f012c222866d00f6420421044b98c82224a233c4671a550cce84282ef200d06de023833281a3258c84a9112815b00dc0ba81a7036e16b2027c0651ee5000e2c780d1015a000c0278e8f1cbe396c25f84b70972006c0108023003e3c1c79c8ed90c923be420a44b99cb2000c05684bd1e82013c7478f47088212e48044e59800602b42c784bd1e82013c7478f47088212dc25f84b901a2397c72d885b10b23ebc7f5905f0c36107c787861100ce08cc11b8f211e0e3cb44498021210a07fc1008eaf1eae097417680931db200dc74b8f3907f6121c06d81b70b5a052c00c458f89720344056804f1d1e10cc2c7845f08d23d047a58e5910b621647f5905f0c36107c20e8f0f0c2214c40338233046e3b9c7908f071e5a224c01082011d5e0bb4049803b216939667a38433009e3a3c7908aa5825e444a51bc06513e3051c7ff469f8cda08722c7cf21009e3a3c79c802301a21a7c21984b9015a000c72d84bf097a12dc7a38f41025e01e4860885b0c2219b47d78feb07f60ff47878487091e13ec11982371d5e3c1c796809303fe0804842896304ba0ba47ab8ed90f1e00dc82181b701b5146e4498121212d12e600180ad009e12e474740d1815a000c0278e8f01a212e602684b881a302b400184b91ea6197c0278e8f088e146c00d80231e72007c76c801d1d5e107c0278e8f1ea6111c32f88571272163c78386551ea63aa47ab83050a3e0a4410980d102e1146e0278e8f1ea6111c32f90b70a3523fe03390868fcf18d4010885b10b23fac46c9013040225c41c7824f0e79163e0278e8f1ea61f9c7a084470cbe00842c748058042048484b848a8fcf02b425e80028e7b19840258971043e0b641db829f115e1f9a344c6610c6a1a222c7c58f1e8d1ab626b8aa48b1f04b486044b9897a3d021efc9390d1907be87489390303198434740ad83de3c3c0278e8f1da2011c1ef80ad1e72008c77e807910b223644f884b907be013c7478ed1008e02b479c80231dfa01e442d8feb1f5e06040f78f0f0c2219841fd8f53090e08f478381ff04ba3c844498eaf006e1c6c00b813f01ad153e330903c89733cb476881ef1e1e153c25c8a371dcd12e61ef804f1d1e02b479c80231dfa07bc78784b923463d0225cc04f1d1e153c0c0814707be3b4402380ad1e72008c77e807910be3f7c036819b0a5a15247a584b90add153e0278e8f07be3b4402381ef1e1e0c4c8798f208a8318a43c7451d806e04e225cc5fb1e8d127e56b8add101a2b7a1efc04f1d1e02b447f42c782f62112056c18103de3c3c0278e8f1da2)))) (q (q (ReplayFast.packedGroup 6 0x341c9098e3d21ba01d4223804b1bf2436c6b1521380364864683852b242637e290cc04900e9483686e84571c29230e636885b10b23fac46c81ff0916279c308862d0c7e38f46dd8e55241a38bc4618df9046e358c02591690552329c25e8e50a41b16ac2cc8515095a103a461c44514a5102e01a8c2d0242010469a801b08161024461885b10b23fac82f81ff03f6122c31f82e91c7a395422f84691bf238bc155878f0ec6396a461c433222511b6048810f015d0ffe1b6837f050647dc1ff846d04d216ac2cc88c3095a308424881292429481628a830e918711b413481a7006a00c44618cc90362285a461c5990b5600d42578269241911b62d5859917f600d401984af15c6230a1ffc46d23ee006c0d581ad18c21cfc09783ff1ffe31649028639089a3b741fd43ff88da487462e83ff23ee006c625863b2432225487484bd036e310290ec46d23ee006c59583ef18d23184220804d00f2430442d86110cda3fac627823324332b8c0ff8c4a965704bc63043ef809a1cec31784470cbe0fba236c46d07fe47dc00d8b2b243212449028e111bda0104002921b8916225487484bd036e326a90cc5ab0b3212b4090826900e20db41bf82832429485e22c84bd1be921864308894965716ac2cc84ad08da0484134807123ee0db41bf8283165648560a089d0965701340908491240a3844020873b21f20012236c12107fe47dc00d846d0c76224c44a90e91656484e0268074965718ec449889521d22244433812104d2006c03a8007008e02bc2488c9b097a37b2236c3ff04d20db41bf82830b5606ac2cc81ad08da3ffc25788c3a40a2d4a236c12104d201c41b6837f050616ac2cc8b2b095a0014236873f16a21a8425e8b450882349237ed16707f511b61b6837f050616ac2cc84ad0276001424889d087ff0dfc1ff828923ee006c1b6828308da1bf446188b704ce18ec0ff88911282484c61880351bb9484e45b863b04ce1a9c39686cb242a00d490248c386da0dfc14182890dfa16ac2cc83f3095e230c909921597f604a461052138066049462548c38c72006c13381ff11222504461920d18e1230e31c83f30d4e1cb490946fd80361bf439688c317f600d40198c5915c6312c31c82d303fe45be7f588b291871cb413482d3116624fc7f588c3038622de45b8041006a302245bcc190066348237ec5ab0b3231c46188269006a12bc6ee8493010e2742236c3ff051247dc00d846d15c61bf431d81ff112222d42a682d30e5a1cfc70c446d86fe0dd41ff82b323ee11b42a6c12f02423182236c1ad03563ffc144801b116e11b4396916f0a9a2932907ccf51b4e467e19390d0a2df1cb40d681ab1ffe01e442d885d1f5e22d48cf446d851231c46ee82690466390439d845308d922de0d681ab1ffe001c45b911310b621747d78801116a483c638916f1bb9483e396919f85a609a462c8639240a0fea45bc007149a22dc8c4d19f1bb9293662c844d18c122de396826905a622cc4009205015d1bf600d8ae3189634e4090872d05a622cc45b880121d201d40038b2b015d0ffe1ff8a4d0dfa0db41bf828315c616ac2cc84ad000a2cfe2488a54965712440024b278d6e01e2526c63b0dfa2cac1b6837f050647dc1ff920f0e5a1a9c57181c311222504365849118421bf41b6837f050647dc1ff920f0d4e2b8c396863b038622444a086cb092222d409082d3051e355c9028ae323ee0db41bf8283007e296c668836d06f61d5c467c2371b5e0c1c3afc2ed14991bf6595836d06fe0a0c8fb83ff241e2b8c2cc85a10b56169c467801b18962fec31d81ff111a236437e8c4f00960aa237ec6a70e5a312c31d801b03fe22444a086cb1fd624cc44691b3231231a433b8237045a481462b8c4b06da0dec01f864718860c1c31582ed0ebe2c9c49386630dfa31e43d38b3ea313196c346843308a6111c22d8c5918ba319401f90db121e01fc6218c470a5a0c4c024918896570db41bf828323ee0ffc9078ae31656312c31d80350e5a1a9c00d921503fd2cae2cc85ab23ee00d4257836d06fe0a0c1ff920f0e5a1a9c5718b2b0c76070c90ac8911282484e90286caa4230a4c08782d2965700d40d681a91a42124c5958293010e041c641520f95c631c42d58599241e00fc66e84ad1c321244576c1a715d9483e63885ab0b3212bc6ee920d892629528cfc44d1c310ffe8fb836d06fe0a0c2d581ab034e16640d68fff007a12bc1ff8ddd18e23374249826915db06c457643ff8b3216ac0d681ab1ffe12bc8fb836d06fe0a0c396803d006606b40d58fff003608248cf826907fe3064090920d1a9e0a3c333804b05a6422410e520d835a06ac7ff82331baa196c4a1809b24171adc86e494388b237321ffc269034e124c31c88c316562bb459a8943051e3fb41fd83ff02b232fc601823308a6335a8cfc72d0d4e00cc0d681ab1ffe006c62c8bfb233e313c1198c6908a6196c04d8c6112663ebc7fd519f851e199c025919f04392b8e9058ae318d9482e13282691a6932ae6558293051a359a655c5ab0b4216642d38c87051e32aa904cd4f051a324a903d0a100f148169028491091a3162902cc6109263732901c43b218148067d791b4a3ff197c86051fd891e38524e2c9c5202547ee80991f99fd624cc34551f7835606b400c4ae384ce312a445c5cd074e222a500c1ed15c5) (q (ReplayFast.packedGroup 6 0x18547358d7302bb1aac853410b9c0a382430a8e00814b070c629810b1b1602940ae8d7708ee304400e845b21ba216c8748faf1fd624e43528d7b0c66446481e8b371b32196432d8d9f0c961d8c38e8d948d4b06ac0d687fd003111de352810b1b16029423b8aa88d4b06ac0d680890031183e2128aa882bb02940858d8b035606a40ae8197032a0cac2d3856308ee41ac554415d82ba47da23bc4551b050576052810b1b16314c0e1815d1a9211dc22d844f182200d46bd44778cc23f4c629868f126624e47d790e90d4a2b8a0aec23508ee35fc3418d8b1fa6006c67785630b42169c608845b02ba35ec307855b08f6243a307c22f21ba346442d8faf1fd644641fe82011b3213ec174864b0c1d0576024845b1fa6006c2d08375008200fc68c8cc3028a1db442d90e91fe63fac49c820105e6366459b8d9f0ec60ca40ae910f0f621aac1a64477803633bc2b18d8b034e16842d384190cbe110c298894900ae156447488f11f5e218c3528c1111b6289403b8477080a029c55846a5806a00c46bd8873198502960858d8b23ee02943528c1108b2360a352c0351af6112c6c1450d835606a42a48196814b47dc62985ab0b32029401a8d7b1b0612a42478089154102960858d8b23ee3f4c052801b1b0e314c60886a5170227ac2868d769fa718cc31a8d7b00823462286c85b1fd63ebc00d8fd31b3e2e548bd8d7b0a1a00f466191b51b321d8c180878e8a1b006c0d38d190a1a010a8bdc01b008200fc68c8cc304020ba4179860f1b312e567f58faf003613ec1fe8d7b008234645ca82009fa743a449c8b378cba1a3a57ac7d506fe0db43f0878d041e09f24f5c85b1fd63ebc3fe8d7b12b6360a3fec041007e34648208cc28d4b06ac0d4804d009601246bf8d4919de436c2a4819f066e35ec6c18d9f091e3f4a052d1f70036042c6c58c5303860dfc1b681a90c5a1934327864b1af609f468c8d99014a304402184530d4a13ec1fe88e510c6213c8428d77023e01e402580490ff91a966c58c1108a634640d386a5112a143628682008d4b3fb435240a59b3234646bd836d034e16641bd85a70062330c294830f0a060bcc57a8b37010e02944f54b958a2e145466182f31b31042e0d581ad02160062430c04d00f51a9681f8d828b1f1a9449343258c4a1bc2085c3250386190c2d5837f06da16642c7874d0d56042c608803304fa47f2085c58f0386190c355874d02160c940388d871af6314c6c1905d10c22e522c7c10b1b0e0c946bd8c530b1e30442288d83091e2184661920d1fc12186228801b007a3464906903e8ffb33bc8bd8d488b1f0c946bd803100662182085c3251af6006c629837f06ea1ff432c86710cee19d41598d7f0216304401980310b1d042e08592028ffb0c946bd801b0386314c1bf836d0ffa00c401e8c1104fa34649098d951b06048c22681f3207e35fc472852b10c633bc90fc04900f1487621984631afe07cc6c152138c8616ac2cc874d0d5647f625486ec8ffb0c940e186430ffa1d34355917d08de41745cac04313d3081437647fd99860c946bd801b18a636544f480331822360c091844d03e635fc23187fd046635224f4c325008635ec430cc530b1f360c82e848f1a32330c1bf836d06ea0dec0d681a9010e08e412082b31aee0c1c08382ed191604444f443258036070c3218c5306fe0db42d0837506f6010401a803f04fa34646088cc3064a11a42c78d83024621846a4917d0d461d4c1a682371aee0c1c1f482ed172a14543c686df202d2e566d1836d0b320cc45c48b9310222e528bec64314171d3435148618ffa35fc425c66d088243023fec04b0a5624343ce8cef0a5a367c0a292190642282c0c2458f998630440d486590cee19d43398d491afe367c02587fd19de102c29690d10626212c36a410b835a06a4084810b020e322a205c1ab0352065a192c40b064914be297858e881700d460886430866101422f8d831afe07cc8be8d94864b00d46088d871b06115c55441c3a3ee0c946c88c53081635ec43080411a3209ac01a8c110036070c448889510ce43a48fe8d8b1b0612440918459015e001c03c47298e521a2a8fec041007e11a46298d911a3209ac661836d06fe0a0c2d5859906f612b46c19017092214546cc830f05e62cd2430c0351822361c43084571b05218601a8c110082346443081c288170c946298d9123ee18e4249840b04d647f468c520d91ca218c86e51fd8066304400d88c307f62394431803315c7437460848c3889a360a205c5990b560fcc257832518a63644249836d06fe0a0c5a943ff8252123c4e8432587fe0db41bf828323ee102c6ec88c3185a00cc57185990b5612bc63683251c29230e1ff836d06fe0a0c8fb840b1bb231b400d8121242634d401e88c31c7a114c8fe920d1bf212f472887330cb6289c70a520d88a647fa8fec3ff06da0dfc14191f70816376400d8c6d242634d401e88c31c7a114c653879b10b63ebc4ad8e14918737644618dd9242634d4906885b10b23ebc46c905f243e47f46fc861b243947f68fe879d000608cc11e8d6320e236ea8feccdb1bb238bc8fe8fe0a43f012c90ec2331ac54836090920d243201e47178d07009a14ac6fc5213897222547f688c3207e3852461c44d1c29102e636801b008200d401f8ae31a6a30b466d81210816230c9068e2f2432) (ReplayFast.packedGroup 6 0x19d40d581ad02aa006401e8b4d009601e442d885910ba3ebc46c8807055238646ee8cdd091e46d47f08e631c66118c383872709c12d366ab8d671a9e1cdc24787052225055600e81551aae353c68a86ff89723e9c81f4155803a012c03c885b10b23fac46c82a91a7212e46ee40a3814a15344f5867503860dfc0d5836d0b420dd40d68fff08be09f470e80a3009601246ab8d671a2a33ac39b826502b62d244048d6f0ea62d343f68d72814706b40d58fff003a190c03c885910ba251445a88070146355c6b38d150e6e099428d84e505ae2d2430986110ea61bfc40b8d728147007403c885d100e216446c885b1fd606b40d58fff034e0aa469c826503f62bac00c803f19ba1a8c0aa8727108a028c2708e189c3b1d347bb49eb88ee02940d581ad18d230a47088d5f13d637547ff824693d73874720804b02420074247844d00f2216c42c8faf11b20fec30888bd13d538760258121003a06ac0d68737051e0aa444e88a1116a43a4169807904ca11346988fff1ba92b8e0d581a7007a0bfc0b649f5a33e340a4f2cc4f1ace354c5718c8693bb00740118c58939b27744f289cd057e27d24f2c2bb058627524eec9c913ba27925f9cfc50dd5277616489dc9633008400e8c4a93d712f465149e9809a420c155477d88661df421d904f1be91df6219904f1ba91a9660e8439183111de0e186a50d5611dc21980a506fe06ac1b6837b0b4e06b44a1864d1ffe09f44f48bfb181230841328025091610fc22a8891183a3094433867b097a245c5ff854708da121c315840f0de21df428549e9835a06ac23b89431ffe1a940528459088e318487a8005243637b2352c477035606b43528fff128727a4229894293d330842258c188d4b11dc05281ad03521a945fd8c31181230843998265091604a444888b524220b4c5ff828911b7050408346a588b6114c22c84470a9a37347068c6121ea38640028ded0e6609942458891112a22d487482d3051e355c86d921919f914de8fc848a8a1b38cc4358dd08913121c8d744778a1a02943528477038606842a689e917e63194630874513d639cc20c8c4b0c6a008476e885b10ba43a47d7880712721a3432d865d18e2236c2a3891708ba12f462c84e509c204ec1fe85b1091214dc50449e98d0e06ac0d68b191ffe27a464fc475155127a62d58599035a06ac58c8fff0952070c327850d0032327c35589e8993f029423b86a50a9a2c6464f8745035a06ac00c85ab0b323ffc254850d034e2ad451482050156296a64fc1ad03563ffc7068e191b9a1ccc8164b19814a1a942a684771c3a421c64f90691631327e05286a50a9a387484384771a5a00143a28c9f22f634e264fc0a5000a1d1423b8d2d0d4a153470e90870a1a3fcc42d8faf12b6348422e8aa113fd143605286a508ee070c393854d1e3600742868c9f23fe421e34385ab0b4216642d38bcb100a43840258047009237f46a98c9719f2421c193824aa40737244748d20993f00742a681ab035a3ffc64f91ff1b91327e00e8c9f1bda197c0268b268a1b1a940e180a508ee3c6c0d581ad0a1a383458c8d2d1ffe374464fd20d12b52c6640290e1008e38cc25e8c9e8a1b070c05284770d4a3c6c39390691632143469c800522f7196c5138d2108ba2aa287cc0a10fc914360e180a50d4a11dc78d8b190e4e153483481ab035a3ffc8168ddd202a007449989391f5e43a490c850d21f140b600e902d126624e47d790e912b648642868cfca05b21ac8168e1896331c9c2a68b191fe543e60d581ad19ce33f47ff895b19e93fce00e879b00f201242868ff2a0d320148708047009214346858ff3897a31fa78dc54d0e4e31944f58e731896008476e90e91272438a76ec07900923b72739c9eb035606b43278fff0032316400d803d188639cc90c8edd8a1a311a739c85b21d23ebc49c91b510d625bc63a8c710cba19843558c79189e1d8c85349eb835606b462e89eb0cbe01347ff8c5900462c9e593896e9c3b00748ff49eb98963174474c04d21f11a964f58c31014a1ccc3528c1917f623a46104b818b5616842604b2b80b223ba571c091021e41a24f5c1c313d61d3c3528c1917f61a1c05285ab0b3230842548745091e04a45e18a0308ea2a8625e813a93d72fec3528c19014a30f4610874311d3256c24781291db91a965fd80a5035606b4352471d8a8e3c6a23bc0a5035606b423b871d17f63064352cfff1812122c7f589330d491c76052871d18b2482c34887451b991c7605281c306fe06ac1b681ad1ffe09f438e88e9127243a429348e98d221d14630471d8c9a1c740d681ab1ffe437487489390d221d14002471d82420074132848b100a438444888951fd6001c026886721d224cc0578691090e1c9c3a286ed0e3a1aac6fe48db98f2350440290e1009a011c7338e05097a32ca23bc0a508ee070a3fec7fd0cfa19e46b747fd9cce1a046b3471d98c238643cd84bd193511de31981ab034e11dc3478341126624e47d78feb21d2149c5fd8c03004e12e41fe9119181213ec61a803d060a05d223bc47710b624cc29386a58d2218563a28c2088ef06ac0d68faf1fd621cc23b8691127243a42938bfb180612e4604803d0031149e88990dd165511de330865d0cb618cc39387450e863084011918f07f60ff424384fb1c3a192c23b8e670a4e39ca23bc64b0ec6))) (q (ReplayFast.packedGroup 6 0x1de6348c291c2237d42a68155009a110400e85ab0356069c2cc81ad09ee34c47ff84a908ea375457d8b45003200f41078cd71716056403b909307f113de0268441003a028a0aac04d088200740d581ad091e37547ff8d310147431428d400b88ee02940e1837f03560db40d680a30032006c0aa8c69185238442a6800b1c821cdc37f864d1ffe00fc13e8d3119ae0994382875f0f3e38ac293885b10ba3fac45a89e705a636dc144807f06260c9c1948d031c9214cc27b479f88ba294a3afc487035a06ac00c803f19ae3ffc698836d06f610cc22b84cd121e103c71585150ae6391418782f316711c1663481ad03563ffc6988265003200fc66b854d1c22006c3af84571c56436c681870524311d7e63481ad03563ffc6988265003200fc66b854d0036149c382c85b100206c405846ff814a11dc0aa8e110016390439b8c291baa31a4708848f089a1534382400b814a11dc0aa8c291c2231a40d681ab0146006400d81c30b56166400584a91baa123c2368d310d56193c1b68375045e08143768db70e9e1d7c726446d889a1bfa005c1c30d5611dc0aa8c69035a06ac05180190d0602941bf836d0b3219347ff90a704fa34c4132800b0dda1bc43a781771c9a38442d0859906f6169c2858783081e117471586050bf22d5a005c03f19ae30a42a68c690036069c243840d097a04ec65189d31362011c048846d02ae002a0aac0a303860dfc1b6864302aa1aac3a6823304fa1bb47bb905c82ab028c11b81c30c86028c34187e3086622dc05181550fc616842d588db0b3212a4052836d06ea0d341f487ed184230c460c8c15187a112424783dd184a2eb43ce879e8fdb0dd42d0834d0b56131c341854d2312253c3ce8809045a03ec4dd844d1b5e389c3f68e229377369c6f48de50fdb0f743f689f8929f253c6e8844d1c19253e22884571b99236e5268bfa8fc72aa435080a50fc6153455484630b5616640aa84a901460db42d0837511b60fa4302894f137636bc6de8da71b8a36cc24787370bf22f524ddd113034e217445a89eb1c32389c39a83dd137527ae4f587370e8e39aa4f5c85d116a216c7f581a713760f746f484b9046635124ddcaf7175202ac16b494f8b3216843028c6118e2315c6328c7b0e6e0f742fc8bb691b71f8c55484630b5616640aa84a9035a06ac00c801b014a070c2d388db18b23194293885b1f5e446463a87d515ea3a5c0b5852291b71f8c0aa80a3014a236c6e6852710b63fac25c82330009236e05287e31552118c2d5859902aa12a40d681ab0146006400d81c311b6369c293885b1fd608cc1bf836d04fa348437790850faa378246dc0a506fe0db424788db1c661cdc119827d1a5a09945a848db891e006c0528bd90e6e149c42d8faf207e3f8469c803d19b91f8e2d5859902aa12a40e180a517f630846188c190e6e123c3f18bd8919f09f437747e3982a0db41ba8753187a1d7e1f483dd17551c16382852682ab117c55480a50386028c1b6837f035a06ac7ff827d02aa153422f890f0a5a006401f801b0ebe3184621845718ca1e742958c79188e01240a2921910b246cc0c28237063a315a3afc5a10b56131c0d681ab003200fc7ff836d06f61d7c0028cd104ca233a3afc1ad0356006401f8fff06da0dec22b87e300fe08dc18388091a5a33546d982650ebd20261ba837b0f3a14ac19e47e3835a06ac7ff80fb0fc644a469c47e38512117c0d681ab003200fc7ff864300361a0c0d385a106ea1cdc4eb82651a5a32ec3ce852b101235046738049028a1f8c3f68d45116f1d4c35147e38c2e26ec4a780a10fc505560d681ab003200fc7ff83f300362fec6108c31116e04a439b826502a91e7e3f68c3882ab300c1b6837b046e305418389e705da224459d88b50ea60b5c1ee8c3c814702941bf81ab06ea06b44f580a317f63084606812911b605541598c31051e199c39b8b4d1ffe3024012826505a622cc4588feb128a1e7c0ff4b4d981a30845fd85ab06ea16641bd84a9183211242478c250f3a14ac61c8343180a0c845b2415593d6055478d905c91b727ac2d581ab0b3206b446d8b4d1ffe12a40aa4b4d838627ac46d874d0d56190c2d5837f06da166413e8e1d23f9236e0518c0d18422fec4f580a506fe06ac1b68375035a0acc618828f0e6e236c7ff845f04fa30241328b2891b730845fd85ab0b3212a460c848f16e21a845ba40a3814a15344f581c30c8616ac1bf81ab06da16640d680a3189e012c46d8edd0952277403c885911b20aa45a68c709dbb236c0518c4f009602942a681ab035a3ffc78d8b1918e2342e03c90a10551236e0518c4f18c202942a681ab035a113462c8fff1e362c643668c70814702942a689eb0cea070c32181ab035a007405184331dba3ffc46d8d571a2a115c1328d5b130a14ac65f8ceb0092486412f885b1ad63fac383851503f6103c17486df0f19236e052854d014627ac76e8f1b003a012c46d8e1908ae38cc3ce852b00ea399c68588590cd60c8477f4f1b93d638740e148db86fe06b42d585a106ea06a437a88da9dbb16ac1bf85a106ea16640d681a90952055446dc2b311b6131a739cd57089a353a366c04b0d9a0aa20aac1c30c860dfc0d5836d035a2d32051c0a50a9a27ac0e186430b560dfc0d5836d0b3206b405184a902aa2d36355874d0dda3f5413e4155803a) (q (ReplayFast.packedGroup 6 0x1a460e8c1100ee01142d085a7023230c43a680a5184a156429880f514110296051810b0866029208cc28f21920aa2052cc210146002c0448bff00ca30140338c0d00d230745fd8c1100ee0114451908b187230c4339874d110223e460c40a3801602245ff8069183a019c606866d00ca30145fd8c1100ee30a4051828f186230843a2843f1146289c61c8c190cf20294355910f186a18c47be40a5984230445fd80770b560dfc1b68599050630b4256826909224852051cbff00ce3044614824901ea2ffc0338c0d008a01a460e866d043a227445a80a5185a226c7f5848b1812193c00681a70146097410982ff213a300a051cbff00ce30340228069183a19b410e889d116a185416940898016028c60e806d180a30440378c0d051a0dd406f837f05620222052c2690e760b4a051c0df021d022606f8077035204dc0e489bc80ef002c03b8c53023e0434608805d191501de095812502322fec02e8c408017002c03b84f7011231842d58599095202941bf81ab06da06b411a823104fa07ec00c80051b5e0db40d3837b0062021c668830715da0bb457480a7139502262d58599001601dc27b84a9014a0dfc0d5836d034e06b423b8129047208c413e8019010e02242a683ff0896028c4ca43ff9baa34c413283fe897310fc2258dc888ef002c03b84f718b208e4634844b0e0907ee63082650009028e23b8c5880ef002c1bf8375035a06a43cf8077056612e203bc79f014a002c03b80a30efa07ec3f144b98972041a3f1c5ab0b4216642d384bd18ba2f2c6fa848b112a3fb44ad84f71b911e7e1b6837f014609f403b800b014a070c3cf87e31956200442288b7091622547f684f712b6482245bcca3051a357a422cd15051a320a400c5ab0b4246dc3a6905d1eee130a3f1c077014a1e7c094837506fe0ac41b680a304fa002c0e185ab035616640d684f709521f8c00c8801108a0994690844b1a61211604389c8900316ac2d087ec8fc701dc052879f02520dfc1b680a304fa002c2d581ab034e16640d684a90fc600623f6d1b7098d1f8e04480870a991e7e1bf836d014609f403b800b014a070c2d581ab0b4216640d68c4f1882131c00c8035095231643cf91b712f231a23cfc5ab0b3212a462c91b7089631a23bec41900ee002c5c081fb09ee1c1421f875f886a3752382d1f701122aa22a6c9fb136a02ac4e744f7835606b427b41fb83860db41bf80a304fa07ea27bc035003111de1328d20821f16ac20c90b0814711dc005407789ee028c6f68c61014a149c64d810f00ed149e1bf8375035a06a408384bd0565028e63080a5024a028c27bc00b097306ac0d68087003111de01991f68147355c00581ab035a06a403b81070512028c0198018814719b402c8c61001602940d581ad000a087400c889b006a3fac25c8dcc80ef355c630800b014a0dfc0d5836d06ea06b41588c9b051a0064019827d000a09944e4402788322e02005c0271842002c6f6804d09ee02942a68c6108ee01dc2d585a10982149c8d18d570466028c00245278016029423b807703860286219810a804f070c0528477001601dc32185ab06fe06ac1b685a1035a009c24380a10a9a13dc260874d236e09f47ff877d0466149c2478dc90dff468c6a7452798ba468c62744f7835606b458c8fff13b902860138487014a11dc0058077038616ac1bf81ab06da16840d68bfb091e30647ff827d09ed009e0e180a508ee002c03b86430b5606ac2cc81ad01422fec60e81290a4e30247ff84a91832009c21a8b810d561d348db86e904ba1bfc3a38c3d0faa30d431e83fb11ba417c30d823318191bfe21a802709c223e447d8007015f20040574527801616ac2d084c106da0dfc0fb827d014a070c23b800b00ee07ee32187048217190c0fd40a18386029423b800b00ee190c05084330882042c6fe81fb8e9a413a085c5ab0b42426a050c0a50a9a11dc00580770142317402681ab035a042c6258fff13ba31640abc07910b63ebc86283fa821701340e18643014a0dfc1b681f7004209f403c885b10ba3ebc403909118b20554638874d0dfe46da050c0a508ee002c03b81c30b560dfc1b68599003a042c0fb846d04fa02842548dc9236e07cc6ee40a18142042c1b6837f03ee09f452a81ab035a00641b6837f03ee09f4052801d0a9a002c0d3803f080a10345758b4702ae33340ac9113212a07ea0abc01d009a028a085c0a508ee002c03b81c30b560dfc1b685a10b32169c085827d1796190c0f9875e82170074052854d038611dc0058077035606b47ff81571b9208cc11e8d531b56012c03c885b10b221747d788d9100e0fec1fc90710c7a13ec085874709c1055e00e80a50a9a0134841804d035a06ac7ff801d014a153423b800b00ee01e442d8faf0466186c20f8eed1a9d055639b84e08143028442c88d9014a099412e81c308ee002c03b864302aa055c0f985270ebf34e4382c74d236e417437fc671035606b400c84050d45149e12e85ab035616842cc81ad1ffe12a427bd1b70981055e132825d0b5606ac2cc81ad1a4a3ffc25491b71bfa0aa41198d5282ab029423b800b00ee01340258d5304663492050c527014901de2d581ab034e16640d68c69185238446fa801d0a9a1104026815500ee09946988fff095211d46ea8afb0142006401e8cd723063ebc422815707f1) (ReplayFast.packedGroup 6 0x2c038806f02f6091a3cdc6670552087414c8c8a8e83357c6b3886b1a9d05ee038800b00de01a4036804500ee04ec3a0879b02f6328c22c8c9a82f71f9c22c8cfd18c2355c00e8091051a05ea3f3cc691a06357c45b801d012205ee0bd885924311e6e034806d00de01143cd8c691a06328c6af88b70fcd1e6e022806f00da01a43bc85ab0b421e6c2634779993633f46308d5722260074048828d0ef11e6e05086ab0c9e19ec315806900da01bc02287450f36321c63f8c410cc2007403c885921d2236449c90fb0d1a32cc3188763195d1e6e036806f0352444c42c88d9119246f4675474186ea002c034837f00de0ac403680a11a92322c6c58c5319de360c330801d08b23ff43cd8d9510b6216487486ab0cf63ebc46c893912b643ec6bd8d9f221e3664318868d0e4e1d0439287f71b4526f64f28d4893770c847c348e391c640ea3afc75f1c2126d609a800a9363002c01791f68ebf1d7c6fa49059d2224124d2c00d005e002a482d057132123ee0d481a711f33ae44d248db86da166437786ed0c960cc2440c05d206d212e2d585a120a902860508e148fcf00743cd80910ef305ec42c42218cd624120dbc28d063208840db411186fe0db40d381ad01aa036401c827e81c71de484840a18b56168407184c30142044463687e7007606ac0d680630031028607180a1022231b41bf836d04fe04fc2364845835606b403780188fcf02842cc85ab094e038c0888c6d0fce04fc1bf836d034e06b4017827f01b51f9e050811118da0dfc1b687e584fe11b23cfc641005a183e84b81fe81c736440d581ad01c601a400c80e3014234d40888c6d06fe0db413f846d026a30b4084803b006e376466d844d0c822aa4889885b21d23ebc49c82cf1c5e118c71e84bd10d63942071c0a11a6a0444636837f06da09fc2368135185a04240d581ad1bf2110455480e31ac6019c00c803b006e376423a8cdb0c82034411b8dba81c70444636837f01420db413f80e308db16ac0d38599035a0364069803b094d038e0508d35022231b40848135185a008442540a1822231b40d581ad007200640508d070f3e3642050c46d0b5616842618d9100ba30b43078d6308da37e4071812f1146396c8898aa90c1e358c2368df901c6422c7288679014219b4022885921d2236482f8939043e108442283130a5a38f47f487450d1a18c472a40a188da0114071860f022231b401c85ab0b32129c75e81091b221e7c0408c2d01422aa411e84748f3f11b46fc80e30c1e358c0328929194d11b602280e30c1e358c031806900da30b46538d07022e11b46ec80231b220a344bc80791c7a216446c8219063208f46dd446d80da01a40318c2d008a329c08b8d0701c6183c6b1811118da00e42368e3d0cc2428c6dd8d91051a231c3a2889d114222d487482d300f2097400f83e305fe336a236cd07194e358c1bf837506f6117c11e8d91056236ec19c828d06322d8a071c60f1ac611b4022879f185a110422c844d08ae1f946fc8e3d1bb238bc6838069130a329c66d8117003e08f490c80e31b751e7e23680631bf210fc11f8e3c8c1f16ac2d0905108db044463681c3807247da088c09f0222329c307888108da1e7c61681230222329c04f87e71c7a070c025821500d2019411e80a08fcf1e7c6168123003a012c03c885920be236442d8faf08da044465381ab035a06a4330895b043e37647ff806900ca37e4683842102fe291a236c79f185a0074091811117f2068469a846d1c7a116431a88db1ac6012c7aa8079100a1f9a46dc111194e027c03381c288db0444653809f08da22066b18067001511b669a846d1bb22204307c79f185a027c30748818f3e30b4025801d024601e442c905f1552211622f861b1bf111b63cf8c2d003a11b46c8479f8222329c04f879e8223044461680df0b56027c2d084c300c6070a088c0df0b56027c2d081112096002a088c09f0222183e2d58599095a110422c844d1bf238f46ec8647067e00340e14111812204440238d630c1e341c00e879b10b205ec1468d908c1f358c00e80470fca1e6c42d88591f5e417c30d8df9108a236410f83130c1d211630886610cd638f472d815b08be2a5c6ec47e58882116422b8df91c7a14ac717460f90b2417c0d581a90c3637e4036860f033d05ee8ea88d9043203940bd87e49003116433090ec8fc70a344f0479f80ba070a3bec441242d1c16317868c8c2b250c5938dcc8bff360c70c82a91aad15366c185ff1b4514de2d585a120a511de2d585a1098d0ffe3308536823f122c8b782d2814b11040f940a387ba31ea050cd631a0e37e46dd8e150cda1104851408998220db41bf808905062fec61682690b56166461084ad167d022660880a5011230c439b8c2081131aac0518671014a1c9c321800b01122ffc0328c0500ce30340348c1d06fe0db42cc80a1047a09f437586a30866228c61c811f02ed02860328c0500ce30340348c1d182a0c64050915683f71aac315800d06da16641bd85a70dd6084c8f583310a16047e3fb81030e490296051800b01122ffc0348c1d00ce30343368065180a2fec6088077008a16841ba837b0b4e047c1328c09047a305419c831903f61d340528c250ab214c45ce41fb981a30441bf837518620acc14791b916d20f743a98c3c823f028c005808917fe01946028067181a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3447338dbd06521fec144850d11c2239445a884f05aa08041eb8fe68a1b21ac8da88731cc61c74286480195d224e239ec1a91a42332431a8ddd0cb61a3449989391fd643a48209219241d0cde3a2803b0d1200e401b80a1066e34846648c930c6a011c03c885b21d23fac49c82010d1a0bcc32e865b1bc2379439e8ddc866f1d1401d8689007200dc03880a1034e0cdc8248487027e036412e911310b643a47f58939202621ac4b78cbb0cba46d44004337835223947d78863126601e44b780470092197463f8cb3066e4342400cd391a8234f439ec6ab0ec6192c853454d8d263f4c0bd80391a3200ec6bd80c104c61a2401b8cc300e202840d385a10b322aa423d911310b63ebc7f58b9507fa46d41008d9905d205643c687d50a9a182c58046898142069c084812f022e35ec64584bd1b2a196c398896f12663ebc7f58a9714ce03620d0c693001a03040d08109025e045c2938c8a8343444c0bd8693007200dc01d82630182027c8748939100a1a2402581a08d1343a449c885b1f5e02846a48d4f0e8232fc3a286ab0cf646d44b78d6b0cba192c6b782978ec618aa0d0c63510b63fac1009013071e43a449c885911b20684344880112e22fdc398824f052e1cf2402cd211a32345431987450cc21a32349c263018205ec05081ab035a21143498487094a2bdc571895d00f2216c42c8faf11b22a5c8248d4f118e0064034880495c705ec131869315ee03044228ae315e92bde05081a7035a042409780d314ce3e9c54b4af592ba01e2571c0a1094a121c42d90e91f5e24e454b90490d12353a4aec1ab035a23aa349c0c104c605ec0d581a7035a036c75e825d02121a4c809889521d201e4475c04500311a4e75e8109014206b40d380db04f209744228d191a2a1d140258661023201e469c885921d2236449c88c712de2572131c0c102f601c405081a7035a000400d80230042007c3f38845025e1d1413184a501b6097413c8d15023223ac349895d897a2012131cd211992193c13c821305fe0922060c17b00e202845c086ab12ba030400d80230042007c13181a7035a036c13c8d21197619343d184170a2e11e24fcc0db04f20022060c0710142069c0d680c115c62bd408480d501a62bb412e827911ca27e40044af595c647fc6f64aed890e27ac4db4ae3818204bc571885b22252b8e7f58769025e01c405085ab034e16842cc85a7035a193425287a3082e036c23c851504ba09e48098bcb1a7a013432f863100f21adc588476980e2327a060c0a10d56003401d803901822b8c24380c30ed23ebc4f58dc9136e34840978aeb8e8a23a2060c039001a16ac2d085990b4e097406087691fd6404c5e5812b23fd1da6575885b0ed12bae0d681a9009a012c0238d53192e0ab40834ae3807200dc01d81a7035203640848ae310b601e4026804b009237246668d251aa633e431980d1233e36aa571c0a11fd62b8c66492031a421c9c31a82010dda0bcc3258de095c73fac7d780a10c660ff427d91ff199a34948da82011c020ba432591130f1e1bb487487630e4e24e4702865d12dd257605081a7035a35fc026865f12ba1f9c03c885b21d23ebc7f5893914ce2a5c06d803b006e3f4c6bd8cc30d1a0ff48da872709f636643f088da952f121c2528d83209235ea533c0a104ba09e48098d188fcf069c0d687e692bb013405081a7035a04244ae801b004603542528d7a92bb042405081a7035a257406a80d3090e12946c1825d04f235ec8248d1911ca27e6427901292bb042432f81a7007234644fc803b1af63f4c32f895c93f3036412e89d3a026418420f49cb84ba036a4dbc4a51b991ea62d581a70b4216642d381ad17961ea46e448eb834e06b46ee87a91a7120160d381ad19261ea464147e78036008c0108d7b1a321ea6252827901b51df600d90c084c72aa4252847482f7002c0bd87e700ce098c4e5877d189e354c6b381f31aad1df600587e700ce098c0bd89cb0efa019402280770cc220144ee801d003e314c62e8c4713f231c46218b2b214618c462b87a918e92016330800b008a01dc03c885911b225c4402828f218235fa402c66100ee43046fe477d8016011403b8d8b18d2357c720801d1a15098e00587e700ce05ec03b877d04c637d46348d5f003a468a131c17b0fce274c3be880501421aac005806500ce011403b836d0b32098c32f90c1083e277400e88eb0c9a314c63089f9100e1d1433c89e502ee299c270426382f6002c02280771afe37b43a28262900b002c0328067008a0a2407988051bea354c5758970900b002c0228077100a31a46af801d0cda3a52402c00b008a01dc03881a7152e2bac4b88d49189e33ac4028745003a34544db80790492216442e8ae3116a32fc169814521f12bae03b88a115d343a48894a9798c2355c00e920712e11df63be8e11088e37b24fccc69188e313c63c84471145274e393800b0fce0194033817b008a01dc13189d3003a007c58c8c69188e313c62184470cbe428c5718c5693a701dc005804502f61f9c033872704c627e44e991a31abd098e6fa8c5d1bda007422c8262949b28244f28176941316841ba837b0b4e142c3ea841a93f3197c2238077218127ae31983fa93cb1aac3fb874f0e4927867818e449397272c22389d3888238424e5cdf508b237b245bcc83065a34e23f3d03702f7) (ReplayFast.packedGroup 6 0x3041f98d7f059e08dc6bb912101a2361c024852b19dd0b3e03983f31afe0034005803b1af600e468c8641006e330c00d80c1014235246c1804b030a36547fe8c8b0a4e042403c885b15523ebc23182cf1b0d061633a800d00160dfc1ba8185097a0ac21f9c00d001600dc0398cc30072346401d8d7b00360284060804d01a235dc11b8d49004e19c40c282890341034616a90eb112901ce03980d11701098e0f581e51429039e0ef8a1e81a30304068867700e6003400580a10b5616840c282ad098503460688073001a002c01c803b00360284060837f034e0dd46a78d151aa6013421d8b810ce206146ab82b101f604bc03c879f10b609747d790ab01b103460258073001a002c00d80a1018203445c08671030a0a2407381a11c0a37b4335812f1d290686336895681cf028403980c101a22e0433886430d5618ac006800b006e00ec00d87630256012c03c91a310b6372466692011c010346006800b0076034421d844d1bd903466e484411b9901ce006800b0076006c06080a10b56168433a8073042a0344231917d098e149c0848aa90d9a4622068c04b0cea00e401b803b00360284321894f01a2039c65d8cd1025e01e43cf885b10b209747d788d921220aa424391b719b9039e01d894f009600e400d80a10eda216c42c8faf11b20aa4073812f03420b3c1fd8d2d1c66121c3cf825d236d068601c80a10c22190410e8d3905120612073c00501ce38320c2c64306da1664355874d0c561c94526817b8dd2033c37540d1929e012c0508cc91a423734097876d0d9a097c42c8ddd1bc22364355862b0ec6379433588bd097a324a039c18500e60304006800b007200dc01d817b01a204bc11b81a081a30304006800b007201cc0c2817b0076006c131823701a2444c42d885f1f5e3fac80183f31b4e039c68e43f3801a002c01d8037007206841b6837b060e169c2cc8523003602841f98d2109fe46d47f08d3d090e14343a987d51d2d14361b685a106ea16641f486051a8a0f742fc8bae87e7028417682d513ce421412e8de1065a43f46f4432d8ea61f82068cdd11a5a36cc32080d085ab19044b14263818200340058073006e05ec66a800d001600e401b8cbb007633243208cd100360304050911310b621747d78feb100e42440ff848704ba46dc66e87371f3906866e68cd1000a36bc8908e0c830b01cc060800d001600e401b803b0036353c65f8d150c82355c097911310b63ebc8868d5b02f7118c5544073818200340058039006e00ec0bd80731ce60304006800b007200dc01d801b089a253c66880050a5608dc3208cfd1b5e486484a896280e711346ab8cd100e61134219890d0a5a253c002879d0a5619047118cfd028a08dc6d78963063a22348d9818482f70034005803b1a9e05ec0978dcc82f70034005803b006e332406084330036253c486852d0f3a14ac6f28cf5009248640a288592366061411b831d1b4d030603880a102f6030421987a3128603040bd80a108661e8c6ea844d1c2103060608d8b065a357c1f98df5034204ac336877c834303041968d5f009605ec6c581a11baa008c03880a104c60b5403c8d3110b6193c13c82131f5e092417f830119ae46d472243f381820cb46af804b02f6362c0d08dd5004602840d381ad07e60034034826305aa328c03c8d3110b6216413c8faf11b2036c8b484871dd90fce060817b035606b41f98d31007200621f9c17b065a03046af8d8b009606846ea802304c601e442c88d90552390442d8faf00e2069c3cf909104ba121c8c980d8865b03040bd8d8b034237540d4832d108a00dc01c8cd71a62190413180d107e636dc02489f487e703040bd8d8b034237541968845007234c4320803719ae008c05081a700f21e7c42d825d1f5e3fac1fd83fd236a080424384fb1c8a0ba406c864b0f1e1e3431487d50dda01c48c9875a865b06843b442d5834237543208023034e06b413180790f3e216c12e8faf2172036a131c12f1c21068605081ab034e06b4326803b094a1e8c20b80db1d7a097413c81091a6200840d08d5f108a00646fa804500ce01ac03c8ca31a06216c42c8feb20be07fc19690ef0c7e390472487fd13c10686010810900e2012c03c885b10b23fac46c81ff0552184431f8e41117a39146518515097a11e2060c17b00e202840d381ad0342030400d8023004226dc4fc40c1834203040bd826305aa0fcc34442d582f603040d0826305aa0fce422803b1b990b5606081a104c60fcc0d581ad05aa3ffc0028e191b06355c31a850c85ab35ec6a782d5009635ec649811500f235ec655861487e70114037854c84c70684060826307e601142a6c0691b0615346ab43f384c6068406083f30d13355c0258d83097a153664d8115240e231a1f9c2630c660fcc0d080c11b060b54655854d008e185408a80788c2b216487488d9127225c43a0454d990e3864286c04b11dd0b5603885271c32042432d87331aae012c30a4263834203040bd82d50a1a042442280390142069c13189331f5e3fac57680d904ba404c002450d897a360c19bc11519350b56060884502f600e440081a100e202840d3911310b63ebc7f58aed04c612f4002901304ba448a131ce1910d6360a0d0c0c102f6098c349800d007600dc01c81a10d1215343a28337097a1cf4319880110d625bc69c8cdd0cba)) (q (ReplayFast.packedGroup 6 0x41c431e8dfd1c0a38043558671052d04ee04880091aa6012c0be8ded025e009c03980a10182190c692802100f2216446c82a91bfa1aac3a6867101a2038e6e484a50dd2102c31540d1804201e442d8faf034e06b43cf80d12121024603981ab035a006401380c10142445c039884502fa069c0d6804500da01a40ab80a31956024413c823d01b6121c09d802300f2216c42c8faf11b225141fc83fb0bfe038c27d8611065a08746b98d670c261d1c381413b99ea353c6ee8da70cce428a071c02307f6184431e821d1ad5028e33a86430e9a10a4351409182ae028c0488dcd0bfe008c90340a3834e06b469c8ddd00421e7c03c825d10b6036c7d790aa8123069c0d687370122097406d848701460aa4568889c814734546a7802122ce4242048c1191a2a1e7c6a74027801205f403980a1018216ac2d0800b00ee028c01380e300d2024485487ec81c701cc0be8009001601dc0518027008a0284060864318ba007403c885911b240dc0338d53055237f4355874d0ce21ba40f9862a812301cc0be8009001601dc0518027008a0284060864300e20dfc1ba884500da01a419f82b10276277403c885b047a02446278c47188206dc62b409186f60dd419c81a901c6353c6758c87091e02444e182c713dd038e0ba80e319ea055463f41759b4e323c0aac48f0fc5038e1ba837b068a0c640db83391926123c4f740a3808a37b4422806d00d21de2013d05d090e002c03b817d00e60284060807106fe0dd40518027108a01a4158813b13be387465540278016011403b800902fa03040508c5d0216007403c885d100e009a051d05d090e002c0228077001205f406080a108be11a462e8df1003a01e442c885d11b2201c0138671206e019c0328d5319f2028c704868923023812051c74709cd009e0aa8dfc801305f403980c1014206ac0d38419009a002400e801f004e002c03b89dd1632310c6308985047a319462b911310b2217442f905f100e400c8a88c790ce6038c1488175090e0ba40aa8c710d12028c1a740e38182009c004801d003e310c4ee898518ca013403b911310b2417c8a88c790ce6217c7ef88d901423184005841902fa13ec2b685710a6217e46238c7b00ca01ac34483f2804f0284060807300120084011817d0c86009c0028d21025e1e8c23484a51a5a105c27d85fb22263d7c42f4027814203040398009004601340be81ab034e06b413c8233047a036c06984a50212353c6d3866d1252428c6498cf500ca0062004c027059e10640be80a10182190c2d086ab0e9a107437486eb090e129412e8279019200247bf82ad066e04bc6ab80e3136d0cde026879f0dfd0ab60d681a9055a019c0834157825e0cda004c04d00e20024690812f02ad107603982cf014203043a68671083a137c026810900f22174403885b1fd63ebc20c840b02fa190c0d381ad0e46468c86086110cd2143406d8487094a0fec6e68de509c227943a38de88a1b0284355825d04f207fc8538d1489bf028435584190b56168439280fb098510760d381ad01aa1b9c069440b8ce21d3435581f323ed0b3e20c80a10182190c00582cf0d561d34338862b081607ce0f986ab06da166450487f702ed102e00580a10182106455482cf206e019403386430d561d34026807700f2216482f86e9009a468c20e905d19d614c42348d5a859f013403b807910b2417c46c817d01820b3c1f990c10c221994638851b046622da167c0770016019c16743f3883226f4655869e859f468c86086651acd07ce2d585a10c2a1c920bec50d1b0601cc0be8d7f07e603040f984691af6008c16786730a9a47da167c4df018207cc2348d7b004605f46bf83f30b56168420582cf09820284321836d0b321aac3a686890c5605dc3b186e90dd63664243825d04f218f468c869387f63e9c0ff440b82fa16ac2d084c102fa35fc02683f303e6360c06084691af6008c2a6840b1b3e19a426f90c10352042408b8c8b055a0f92205cd9f0cd206ac0d48d49114633bc205852d0842065447883130bfa1b522a6cd9f0a9a045c645806700ca35244518cee8a9b45d46cf44df818207cc2348d7b0046360c050817d1afe0fcc02686430b560dfc1b6859900ee314c2548079243a123c42d88591b2a3ebc46c86ab0ce246dc1fd862b04fa18f411e82331b3235dc6a4876320e2367a0f9cd83014205f46bf83f3009a0304321807106da16646c384730a9a002c03b8c53003a07cc03c89e91b2a21746cf86ab0e9a19c440386891b4605dc2fc86e9090e137a344c5ab0b42279430ac10309851536050807302fa35fc1f9804d034e06b43f384a501b63af412e82790212346403c885b1fd643140ff450d82fa35fc55483f38882360a0bec17d08660b3c0348c8b00e621146a4804b018202840858d950f360a6444e90d507e601dc8698c5287e7445c4618d7a82fb0b3c0348c8b00e621146a4804b018202840be8d8708c6042c6ca8fb918a61f9c7fe8d8282fb0b3c0348c8b00e621140368cef1a92012c03881a907e601dc6299113003a024442d813b085e10a44fe817d13810fce1678073108a01a46a4804b018219d405087e7222e01ec6bd885b10b23ebc46c91190f3636646ca874d08521c1a167c07323ed034624389ca80e70034005803b00e635ec461800d001600dc0398cc30072346401d8d7b0036) (q (ReplayFast.packedGroup 6 0x4242286c0590d3d13fe2dd900689cf11448c744df805646d225cc3a91da112862e78f46893b171c8964489807e19ba23bc05721dd11be1e3892488d3069c43c41d98be607620cfc64f033d04ee328813a88c70e84469441d8baa4772205c06f121d0f8e02083e287f33fbc3d1827c87e70abc8fa80d686f7070415780931f910dd61e087f0869f088c810433f8bba3cb20ecc3d1020a076219bcea10951089e11387111f2d0cb641e8f8a863f319c63285ac8323064477942d59ed61fcc3f7858b063e232a167c82f1f690b1e2f982ad81f23dc214bc5651f11090e1e58e5c843b17d41ea841a83f71c4c06e41f787463d4c18441f386e60d9c3718282836f00fc77c9138835b174c15741a187aa34a20cfc03904f2084a0c2c49d094216b20bec64b02b905d6010863511e9055e025897082ab3ebc7f5871a827700fc81a410f8b9611fc173410b80be4012068c9492236128a056c5470b5d0226325914e810b0bcc100407385d21e32029c0590a1d009e27e8bc8801302842d581ab0b4206b4004808501a2014c0568c1d004e02240398018811316ac2d08185098d009e0138009010a30946108053011202840568c1d222e3064224813a815b03440874053810a002461080d117fe009c6128c1101120284614874508aa02b460e847900a6197c3d1841f1f763062056c027001202146128c2118521154608874501a22ffc08e80890142069c0d680ad108a303414689791192306444e84a5116a036c12e82d2815b30946108c2908aa30443a280890b32169c006803b006e306423d8c030a4625e405684ff181a2f1c4b9865d0cb630e4618871706521fea068c009010a03440348c1d004e30940328c050a62019c606866d0b42169c2ac8045182202842cc8c21087a422c89988a3186223c461c85fd0cf21a7c14489e50c0a30f42fc8be081a3009c0048085184a022405085a10b32308430380d118321124554847308f6042c09dc845046608dc01b8c09182a4484601410b984a30642248aa90bf606ac0d686a1003230646128c11011216642d38037030a300c2918c3109fe1cdc5ee40d1835606b401d8018810b021406880d580ba26d2068c537136102164d291f7010a2694425808c8123190406a4027804e024403189b0804f024400480a1034e022460880270866118c22e8c21185230643a286330216211400d80370072300c60480d1186a192c09d8155126621ac3468c310cba1aac8538763187105567d78feb2092028c243825d01b104ee0508009004e10cc048845d1832118c61486330216211400d8089006e300c01c8c0901a230d4325806f182230843a281ab016a030c09d8c310cb621ac4b9893309f63fac10082e90f1a1e3c3ea86290eb6236a09dd1930121042e22e8c1908c630a43198c1118421d142198c0d0cc225e44b78bff1262236425e8069181a19842198c11035606a461888ef051e015410d8425180a0c4c0cf40278122002409d8c290a5619d40508643004e0424608837506f6042c03484bd0f3a30c42b580fb02aa08dc19e807e82ab30e43318c05034e0dd41bd81a9181a0d0c02a828f064246e458781dd15e1042e00480a1027630a42d585a10216131a09dcaa90012022405087a31285009e5548009011202843d18091004e250c61440278112190c33a813b004e1a8a09dc089001a042c01b80390f3a30e46048c030a5630142d5836d0b420dec2638527046e30544048307063a0bb453a40ad811200e41254091801202840568091027602243d186a5155104ee04880ad0142220400587a3155212e46f684391b9902460488009185202b405085ab0b4241d400587a30ebe2aa2056c0ad134a16ac2d0907523ed038e02c81a081ab00b434940d1a36a0bcc87840c1826a130a056c091001202246148c1d0cbe10cc05081ab034e06b423a864d0076129400c841701b6011428b825d04f2300c604802913a5024605085ab0b4202443a684c081230024060846f08d2306460e8c110866028432180d1181a02443559037015a08f4604802d1ef6223446e80a309124242056c67101421aac004846f08d2306404484330c8606ac0d680d5015a09e401c81fb003103560448643048609e401c821323d61baa068c009018211bc2348c19183a022421980a10c8616ac2d08233046e034405684c10ec60572056cc15181200b432083830b5606ac1b685a106f6169c1848c35210a22547f683fd236a13ec0568c0281a308dc2378009187219a4237800908d230640508233181200b43208677184210cc3218c1501a203543ea80e311ca213c05182d504ba300c28c832c81c700b4320909107fa121c27d914e81ab3054608836d06ea0fa461e874707ba2eea068cc15187230241bd85a7186a142c3b09085111a163c31540c18142042c5c040a3805a19040ff4091983a30846188c19181a10d48454027834e06b406986e301a9002605080c1001210cc0858027170101ce05184c6804f01cc0d581ad004e01a400c4027801210cc05080c10cea190c5058476801316ac2d080910982024400480a10182009c09d82331a4a19dc0be80730c861aac3a680e31bda04bc0d581ad11d6034209dc17d001202446f6812f004e01cc05080c10c86069c0d68d53009604ec0fb82790f5208f406d80231b56121c03c885b10b23ebc46c83fb0552) (ReplayFast.packedGroup 6 0x69c41c87b70baa16b2021c16b041248140214c259fde0c32021c16b0412010a610cafb01b53076061801898330b7478043258c3e0c92083c1630031003e007800d020d3056045813e98232f546024c0d87463d5a131c2631471302607c8c0584c6039e0738b16881f193420747118c9a1c42601c0230d990bee2498b4485ef0bec17b4be1959615945614bb1846a15f423d4a018ea61a7420a84aa896312c45f049b397622eca42fcecb050209fc01b885e935f28044d981eb03ca26ba5ffc4cd11312f965f2882917f32fe454d4a078ed20e122b4c569140d2fee57d89f521be192c3228756835b031c0d64bf983ca291a5fbcf151d0211347884b1386422c4a5e9c5b50b6616c45e94bb18aca2ec25f9c0c502812fa62fb8ec517d12fae0e280190b2605425f4c99303ca2672265c5a3099525e6565856715511fbe4bc87ee97cf1a8480b470780261c1a5f2cbd517ba20a45ea8be18ffe27da5eec1ed13512f662e784b8914f458c453856a97af0f341634bd581f2246a5e4c5cd0f060cc25e3c08121752f0e2b58f950d250ab62f983c705592ee61119144976f3e543e84baf873e40aa3d4c7a915112eb62ea81769757194c3c54ba98b9e0aba461c05d118602325cec6530f21253e1d6894e972b416473c81251cfd005600b8015020d11c625e847097170d9c19845bd82f2072a1c8c3910b7a3c1a5c0c64b0f212dd61c6834709fe2dc67c190628feb0e74814432382fe0c8a3f1c35722e10eee2f787e286c30f1c87b42eb87761fd2130c38f04c20bbc175836085eb0e1c17a460d8c1a086a5b2c38d0fa12d662468bc296af19fc8364b55873e40a25a7c3ad205129d67cd86ab16311de63bc8bd716b21b0c5f3477994ea1afc3bc4a7594ea2d525a6c14f0b590c5634e8314968f0edc7904b3b8b2243fa172c7c505ca0e1259cc3c322851fd62ee87f496570e4c3494b27840a033c1404b198c3e1c92588c39d07d92c3e3b187b0939719d431548d18ba21b7c23f89ca869f20840fd42a78ec6479c3d8424384860de41a74099854e0262191c3bb0f320c8c19f436191a226043e642a18c962fca14ec2a106c20a72580c6450f152bee01c8037060d2bde4128f8a95eb0f1416748a395d2228c06b4af18c6a0802576c38904e12ba6009800d01ad2b8e1d387870b9a06ea568c695084e11d2564c4951db2211a54bc73d0c5529d63628bd494cf11fc7df4a4d81ae0712430c4250bd62182521c6290c4a1ed2200c4011f81289e32586ea9417120c17347f58f321fd2504c7c7231927f631286ea93f306340c480188e7b1f1439e49f5806e00e418649ef8b2a27a6242875e92c7174436f90ca8d63258c20e409981321ac24f3c9e717d1253e2ea9161129e1aac06e49e797d620445dc49838ec6260c3c449e589da14a429285750f45278627a85ac909717cc42549df89420e940d385d308d215c42d5c5ab0cc525e6183865306151ab623f84c70e1625e216dc2db0d5927762e886df0375274e40581fa85ab0efc45682d492e70f244b949cba196129c4e1c03b1d5925c64b88bb8853f0efc37d829e93830f1c7b849bd8b96129a4dbc3c71ecd26d633f87b093631a043d849a58c9619143aa4979898e1c3c31586db0ca2129a4b9c829100925c64228bea92c70c0c8c5495389ae0b141df86fb12a525762ea918b060606ea4abc05d00c20ac24a7c21d01ba19e40bb49458f820e8c37f827f0b320c040dd494381720272494c8091545243e21384c48edb1db431548f588fe234a475c4d7092d23962c380651ee1238e1d18165019606f246dc05f03290c5634b862a852b0c5414a48d3884a232e2f584c0918f19cc3d848c3801e041a45ec4f90b590a561db831b052a447a45bc05f0335228e008819a911f0f1c1f34881878e3da23fdc24b048a01843fd48798bba15aa427c3d1109d1bce2e786f290c324bc2ac485f86f20c3a42ec38d0f9d213e38b8fca909720247b84845902a2f92239c42508e5201638988048c071b7c301483d884a131238ac71501b90b5616a829a84db1b04127826c9013040444748058be20d3207fc10301fd1a8e2ce86a28ffb3be418547ef8f120c2a3f6c15f02ca0062382c5cb0e091f9e28189728fc747c42c347e1813e47323d4cac902fe290a3cdc5871d7e066a3c7c2df0a151df647184de8ef31b045a7476d89060d223b4c2dd00311b9e3d686e68b57057c00c446d8b3216ac23684ac8ebf0704157803701ad1d1e15781c1006e2aca3a0d03907ca3e3239ec2df07091c76311861f0f691c6e16f830e8dff0e8c37f47118076105a383c01703351c1620084a68e07026412d46ff84fe0bde17b83848de705a40e246e78f4e18aa1bdc5cf06f51ab61e683848d4b22ac8e646a384aa0d22250c3a509411a7e2d184a68d271afc8c246898416092a337c42909891996385870f0c55198e1d281c08c2b080c12546138bd6131a302c25104fd17fe1df917889b7136c356425f8052097a2fec4351081034633680d080a710fc02945f98cc21c122d3c44510c1143e21f850e8b43197c588458f8896289a2c5c439201d15c600786f28ad70efc89d433788fe0cda14bc5d7052d15363188b36810b18fc042453781e64782258c1ed23e5116e22d84b08a6301448b443758bc20dd219fc3bb067d149e2f291a48a471714865451b805a)))) (q (q (ReplayFast.packedGroup 6 0x92c45e83a506f220e4747807f045a239c57482ae86f317548c58305181907de107870b0e1e1c5c3a8874f02de11e40fb8e8f00fe0922107c16f001e1314107819107360b7e1f38bb1049108462528710841f003c59d806717d20e6c45e8663055e00dc350820f08fe23d2107cb3b055e13144f78ae90c262432104c37905be1db20fbc5f717ca019c61489ae8323019c5f4416f80ce0d5c5f4406782de17cc0078be50bee019c10485f717ca003c0c8874f0e161c3c2f989c11072310488488e683230644104816f0e9e1c2c38785f3001e2f942fb89c110722fec62091eb0b261754473885f04221994616878e832308240b783a30e9e1c2c38787510be606a40078be50bee11ec23c84b3032207dc20386650f8a0b7c3c087fc83ef08243a885f717ca003c0b7874f0e1e1c2c23d81910746223c41c8c4123d617440fb4191874617cc4e08839140e0644107406780ce213a104c00f0be6270410446278c4e1b42241c6e10cea131c2ca848318810826007820909891b4674186d11d1908260b785f717ca20e4370800f0be6131c2ca8483181a1b843ab867523d505be0078be50bee05bc104874f15c617cc4274209801e1c6c10485f7136e1312526cc250a5126de2f985810a92074a46fc61f08611c6e00785f302de082438d8be50bee213e4e088388e372b8c3c385cd0dbe1d3c26385a31d5e1c6a104c16f001e2f942fb82088e37168c2ca8524841317cc4e081918be620e457187870b9a1d3c26384c50b46109421481910a4a1174294419182c62444551416f832226dc2fb8be5001e05bc38d874f0be6131c2d184c510721f54104868300de237c8f6815b0f1d08260c88c0302dd064600785f3138205bc3a785f717ca1c6c26384850b2a13143a988390faa12c41d385f3234a064442782b506f208bc03787ed061d06460c8824705fe0824526471b8e9e17cc2638483234a1d4c487871b08f61d3c88484c48e37193437887d5074e30f4148803f0e3647b2616c15b03a530361d381ba8f2f0dc41b38308832301fc0c8840a82df05bc0078be50bee30343a887170e1e1c2c1248689110220e48f58c410b26239c03790a711be1e5c3c74c2990720e9c5034c0d82de17cc00784c7098a1d5c2ca8483136e19d45f285f7188220e25fdc70b0e1e07362e88c4082df003c2f989c1096217cc0078be50bee0e947b8895d078e20e206bc0170022035a007c16f001e1d440e683570c2907de14881f6839b003c0e687510c2a05ba42fc3a310bd083e1d1820f23d62772107c3a3052209fc7658373007e083a503ca07107123462ea81ba82df003c3a8874f17ca23440b78ae3080612fe2fb8838881311e423a85170a2a10243b4830a82df2344007875102de100e7478bfa82df234400784bf0e161c3c25e84b70e2e1d443a78be50bee303400a89af10720e9c5f38c29185a05bc2798402981b17dc41c83a70f6e026416d8bfb91fe0922201c475080618aa503c5d518192806148847491a30d5c0e6c00f0e9e2f942fb8839074e257425841058b3e16a42604101873642f2007c00f094222f40e689b7001e04140e68be50bee20e43db83a715c61e1c03386cf0e060c4408046f3874a1bca3a0c4a1117907361ab800f094212c2080c10101fa06a44048a0709e2073460c42db83520b6a033c6e115c5003e500874100ce003c468835717f6300e3a9824897f70e8c1ab83e706e62fae101827e8e83003c468874106ae154a559c7ed03811d063a0800e9403220446849fb8fda198a313c6271e6a10ec79f48d197d217dc5f2883901fa040425887ed23151b4621c8e848c4f111c2298f2e8ad3164c2c882530ab610c2207c3a50fda1da45f543e584921d5c192822c85471a0c36d400f8da20a8c5f285f7081e11fc007816f874e174446889dd0dbe09ca007c83907363a3c7b48371078e0f14007801507ca2fec0b78a010fde0924313806704590f960078fab0ba60f9447a80670491103e20783a7105e2f9c258440f881e17dc41c839b1d1e3da455983c50ad2019c116869723c515a62fb8583024e15a44fd8c311e863a1c7988c031e112f9e2ea8fa301260fca207cbe7081e1d5a5fdcbfb1d592fde325911d0de12ace5fd8ab2972b1914324830893f73c547888bf71d023a6c247812313f51b462fb8be506ae1b424a2c945082123d63a984a70c8e1052368c83909620e9c7d191f523162acc18189dc85472f942fb86a10546080c3ab824b0dc212ee1ab8838861b00fc18642dd958a159456642a38d4217dc151847508f20b741ab824b11ea0a4216ec6a1054611d43ab8be50bee20e461e8b9509610a8e35087570d6a00242fb842705ba0e6c1ab824909761b4436d8bb10e7a0a8c3814bb187860f1403f44bb86ae092c1488bb085bb17dc5f286a10eae12d425d842505ba20e461e8bb1a21211ea16ec6b500120824125824706ae2ec441c803f074e1f643ea82dd061d313e4d48c4b8bee3b12623cf5d0c5523d647a857c988741344d44c41874e30368f581ba972b094c0b28662917b409445e4945874a059401d81bc824f2e5482c8127026239da45ec9c703be26e212ac5d1094d083e107894504aa47ac60642dd85ba22f261ec6d90dbe105a45ec37d05be22f261cc3a50ed21fb41854c358ba6129a618c131135130b60d38839185217548e481ba9853) (q (ReplayFast.packedGroup 6 0xe0c2cf85970e82375c3068e4b16ae24b4316864f0ca638b471f8e4709fa0fdc2468e128c1b08fc118823b1ac236e43e387c506ee0df43ca866b06360cec3be862b0c5a193c3298e3f1c8e1d843068e430f021e5e14684bd19491e066b0831b07020ddc25e82b114c5183614786a70c191df66b0831b07020ddc33d82b31c861dee1478a628e8335846dc87c7070216a43e283830b3e0ddc2cb837d0caa11845ab862b1c960cec33d831b0566390c1478b62849b1f1c3e2824d0ef61954315867b0e811dee3e387c50ef618ac32c867b1ec240546ef477b8c9e194c3b486611aca35b439d894c8ed3026c7548e56849b1d043b4876d049a0a243bd8d551aa218cc2d08d588ef7038c6e5896f0e8a37ba126c24d1b5a36a431985a11b611db632f86611aa909363e387c3049a19e48718724849b09343b68de71c0e18cc2d08e248edb0c6c0c0863322ae372a126cd55049a35423b4c7c70f8a195431586590cf21da434887451ab11da63b4876d0d221d1471291a91bdd1db634887451b611da63b480590eda36d46e191050a9a37023b6cea90eda383c71c874511ed1db68828e6f11ee1d1470f47699be63aa48828e028e8340543548e1a8e3718cc3188de28c4f0164313471180a20a34313470ba2de0b5a368c817228d1a863508a0f0d8a280a350c6c30d822812126c6330872093234dc39f037919f6338867d048d18f627e863d0ef51a5621a848d0c72107c00083fa8d130bc43be46278cc2423a28ec0310a3918562e290268b5717a41e385868b4f11fc7fb459b8e6e04622ccc3130da90b4602c828f05524224168458180ba02322b8c01d0fb915a6010807889df012c03c44cb8cda42ba25fd0ad040112ee1cf8ba8896b2ad452d80ab1451120e2e185731edd11d616483e084f71b7c410827a82df0e84417860281330d1c1f0404389fe1dd44bd400f8132010c2fb8be51072003c0b7848288bf205c42244098042169a201c1a70ae10216014808487cb0dfc00486b506da0a0a188c5eb23bd0b961d190d68523019483f42558cb62592104c05912bd05be05985d5074a04fc07a8ab280870d5c0214099801e02640e6406783560b92021c00f00862fcc0078067105e0732033c16f00cd0736602819181f204fa0b7c00f02de1d441568209027d05be007804317e6003c02181910bee2f944178c0902dd06465f285f7107202660b5800e80872f942fb80430e9e1c3c3858255074e20bc50380430e9e0954385870f0ea2003c0c880ef013205040e6829084ab010c0078be50bee04fc41c8751080508262018c0483ef152413940c3876a0ecc1d88b6c8087003c0218141027e03d407784b503ee0e9c06185d51565030e06186df0faa27d406d40c38eae2b8c33a820904aa030c323845f082908261d380db184227d43c2820885bf17cc07c91a48087010c0078253098a03bc07a80f913f630120fbc04300cf2f9425f40438736019c3a982df00ce1d4c007819101ea03ec417804308f2050474787a307ca11fc26085eb12f2132a033c00f00ce072e434816b855a043e523810783be28aa033c7570d42003c3ab81070cea064407780f501be0ab4417839b00862f94405814107ce3a3c1b883af18422bec250894518721dc45878ab30ad205e4554875917a6019c5868b23163a2c6c1fa86c51e6d019e2ed81cb110a220c4bb891f0c02133455c806714a9041e0078757032203bc07a82ad0736094c083847f21960d8c260803b0b3617ac747876903321a8447a8c191ffe0c240da8306820f003c129819101de03d41cd848307ce0dc457d85ab1841019e1cb87ce8087003c5f285f70322010c35a800900ce07dc2fb800f0322010c033875304962f943a98839074e1b7c3ea81071402160a083c0ef01ea05ac0a084a11841019e3a9868904921ad400480ef01ea03ec1cd882f00ce3a3c03f4067820a019c20485810bd613b40878325020d07de25a88390f6e44243ec854305ce13bc283858115a247b20b5c253081216042768a4d02d61da2033c5830afa11d4469847f03ed010e5f285f70eae010c41c806715c6094c2c1857d181a1a5434d85eb0efe311a021c00f0eae064407780f50bee0e6c34b86a10d3a160c2c085eb09da0824083852b1832006457d8042820f094c7ae84c10c5611fc3c08a4d0622041a241c141001d11ee127909885230e9c61080db06e20e9c01d8c41007247ac2cc8657152d064609f800e8027004c00680da82df120c370875680cf20e45719108801f05bc0078be50bee019c3a886270322128441c91090b060a4483784748323189c033875102de003c2fb819109420a4688491110af906461ab85f7074a12841f391090b06239c23a8663052204ec3cb411b825a046c73d41139d16044c766406782de019c00785f7098a1d04884416f88f605bc30a816f074611ec0c883e706e61d4c5f544838976120c41c46a38b3e16a4263447b88f6189e03388bc89071d4459d86750ea6120c3518c408997189c55444bb8ea2131223dc16f08f62f942fb84ba88f70e8c370895c880f17ac2ac430d8b36132a139c06d0861034e009800d01a5083e341862a83ef1934148841717ee0c320b7c16f00ce1d020b7c1f7041e1c3c38b87510e9e05bc033800f17ca17dc2038bfb10720e6c1f388bd08fe174c61a82731c421e5a203c5f70492) (ReplayFast.packedGroup 6 0x38c46c80571b7235846c680551a0a03946fb808f125a1194725833b0efa07da072c057047e038c1188f7b1ac1023e02b823f01c6236411d8db9046235846c680551a0a1f143e1808f194a0a340288531043241c432c83130526392a047c23f046208ec02b8d8d0e82038c46c8db91ac21f1c1c085a90706167c1bb8597097a0acc7218667051e086c047831b16ae392a047ce431bae38b46c685970b4a193c3298e3f1c8e148427e872d0eae2de202ac055054a0c641548df70432016e3cb8e4280af038c82f88d9047608c41bb837d0a9e09344998faf00b60ce402b86611192023c072805509460aa46488dbf1b6a252425e8dac81cb1f142cf87c30b4a33cc6408d0101ca34441458cfb0ab201643dc82a90cf23432145c7c70b520e0c2cf85970cfe2d5c3c0864f0ca633dc6848d0f0c6e33fa072cd01063646a4145408f919219840478cf319020394688831b0daa0a2e10d8cfb051e12f468640e5925a186c67d408f8cc2128c87d8dc3125a186c6d640578462016c071905f19da023c3b68d5500ae107a047c05b046233b411d8d4d06fa0ddc19c80e30a9e093449b8fdf230e167c2d2808f0cfe35c45b58d5d0ab63e42047c0e500c61f1c3e287810c5635443298d6d011e35c418e87610f4214b4299843108ca3572047c7c50f861ee4496852d011d03963e287c30cb219743d88d70811f357427e856c80b708c411d80e30a9e09344998faf00b6196433083170ed9016e118823b01c6153c12689371fbe23643e287c300b6023c464821f06260394145867f052715543dc428ba0be2364154821f06261f143e1828b0f7219e430d8dfe851714b42a584211be615bc2fd8dee81cb038c46c82a9047603946488dbf097a3dec6d640e581c62364154905f20e232d473484bd0c36381a047c05b0462038c82f808f083e3552047c2310476016c071854f049a24cc7d791d500660ddc1be828b06760c5c33d808f198203946a88461155103961a08d5d0ffa1a8a047c67b1ad2017c0858fcd23e210ac0e3808f011a04240758c890526039218bc37d06ee08c411d828b067600cc3e387c50b2e16943c0862b1aa2194c1058d6d09be330408581470a924032145c7c70b520e0c2cf85970cfe24b45ab87811aba193c3298d511ab2359431b8d6c80b708fc118823b01c6153c12689331f5e23643e385a90f8a0e0c2cf85970f86000402d828b0cfe24b42aa815b16ae1e043dc808b0c9e194c1038313062e35746a891191ad90c5e464821b05120a3c18b8ca1192a4464658431786de0ddc23887571c360f9c09889cc8517016c00082310476038c2a7824d12663ebc46c828b00b20c5c1b283d9051e37fc33c87811b9627ac03884871ff6256c6fd8c5f04f2439a1ecc217076f0dbc1bb83e723b10d961c087c506ee1f0c14482b3043619e418987810f72372c2a5863307fa37cc27d88732232333c44b8e02851708c411d80e30a9e085c1b7837707ce0f6c548808b133a04c46ac405b846208ec071854f00b60a2a18bc8c900b23262145c21706ee0dbc1f39126842f36b402c8d4c80e3356402c8dee80b70df41bb823104760cec0bc80e30a9e01c41b787bb083216643ee80df0ffa12f44278217076e35345fa8d7100b635a4422831705160d941ec83e7174d213e1bb838105660df419d87fd109e2dcc422cd5d1a9a35641b7859f06ee165c422485f8c0e1eda427c7fd109e2dcc6da8db10b3e165c04586070bf604c44f1484f8ffa0dbc2cf83770b2e0c6c71c8e2516e6211604583e70c0e17ec1ed813113e51f762cc82310476038c2a7824d126a22d446c87dd108a232465a831b192121166a68c891ab21d1408e915e8fbb085c422459986fa0ddc118823b0676038c2a788d90f8e0e043e2859905621f7442288c9051e32b433d87810c5632543278fa11952123464e48458f8e1f1464482931ad219ec3c0862b1aa2193c7d08d65091a35623eec21b16c632240458d59023a276a2ccc37d06ee08c411d833b01c623642cc821b0fb916661be8377046208ec19d85990fbb1ff46ae859f0b2e356430385fb15111666118823b01c6153c147837d06ee0cec3fe85a50b32118483584bd021638d46ef834119bd1666118823b06fa0ddc19d8b9a8a9f23641bb837d1a9635e43308fbd19e2153c4998faf0b320cec6d0831b20e21b540288d81191a1f743fec4650a9223f23eecd890fba35f42308b9a8fbb000401983411fc6446466284fb1b360c143d9459991b235e42a789331f5e417c3e385a90706167c2cb85991b12186c6c0867f16ae1e0432786531afa36146c986371b35166682f892d0c3636022a7cfbd19e21f0c3ee8da10a9e3624496854b1b0216642d740e3847608c411f87c111ba24c40718d8d1a9635e43308ea91b36194c3ee8da10a9e36248828d7d1f6618cc27d83fd0a3200ac662454f8cc23aa46cd87c70a9e35f4348910f0cf2365c3988d848fbb19847548d9b0d221a3c3198d7d0f0244146c48d8523521f663988d810cf6365a071c931047608c411f837706fa09346dc8d6101c61e5418d833b1b720dbc1bb860d87ce0f6c54040e3847e08c411d8931049a23743068df70fb2038c6b047d9847e392c3068df7046235843e287c3051e390c8ab831312a91e063e387c50caa18aa31bc63709fa12341fb460d847e08c411d87c70b52))) (q (ReplayFast.packedGroup 6 0x130c146867b0f0218ac6eb864f1c7e0d8c2468b768243016c11e80331856048418b8dd68243016c11e8033185604840388df682431e0402d823d1ac200cc6158d8d024219ec1f18e4305fe04ac66c801f0d99048612e87810096363433d8e43024231ac13c8e3f1c260826396812f023104863c0867b1c8609740258d8d0242046439b8e1281c71f143e187af0f6214b4189833480e31104709405b80b600cc124405b81c60d9401982090d2e19cc34c867115520df41bb833b0c9210cc02d8e2100e208fc703407186fa0ddc19d836f088a110402b83e91c5201c44c28515061611c410b8d4b19820f746b644719b42338c73783dd87ba0bc45c440719c72085c6ae405b86fa0ddc19d836f00b601c402b83e9042e08c4705433592ce132a071c33506ca00cc6158649029a303c609838106ee0df43398671067630ec15980e3186510de2a587ae88671f1c3e289ca884312f461943d9888e013442043b788b2373a1b2c3651b521e043e183351b721a5c33986711af2370c6df80571b8e1cd43b34365806609240198c1706ca36b421d8d4d0c9235e40a68671211636fa1b2c7c70f8a0cd46dc864913950cd6019868704910c5e2268e1285c7112c61142a588a64402143c62f0e5108fe1c08377056636046aa80e31bfd085e18d8216846337ac21d8c3e842f1f043e18b97174620445d242098c9205363e387c50c5501c661d8e070876379a02dcc0f1aaa10ec6a8405786de0ddc3e087c307ce20da02ac7c50f86231a019c7c506ee1f0c1be82310476015402b8071067200cc4da805b06fa0ddc19c859f0f8616942ac85ae817b36d42218dac80b710cc49680bd0f023884882851700b636b46aa828719f5016e49680bd0a2e441421f808f0cf21db41be837706721f0c2d7852d0906016c6a58d79198a0b8c678405b8eda1f043e1814d11b224c43458727106a016a0a6c36f06fa0c2c10b8209198205346b642179a9a36fc10b82a8841301641528cf10552343205ec37d06ee0ce405e843919ee35446d483191afa35441c087c506ee1f0c4aa82b30ef6377a05ec76d06fa0ddc19c8dad1b02355467d8dcb1f7a18cc46c8931017a1a2a0a2c5190f1102f63e287430e66382c83b8dfe806701c402b8055086608ec1188033017a0a2c2cf85a50ac2388488284fb0a2e05146e18d711a22338c8a08e6e828b0dbc1be830b0eda0ddc19c823f1a9a33cc6d68cc71b820514104423f8eda08fc6768d55198235b418e853505e22e0a11fc31b047e343c65c8cfb0c620bc43b089610da908fe7de889f107e08fc29a82879c064504667423f86361f041718b9f17061e843b98ce0817b167c2d2856106fa0ddc19c823f1be636b46aa8cfb1c0e0c647c34033846208ec038805700aa10cc2cf85a500c600cc2ad891706de0ddc1f3838106ee0acc1be8339066a11546ae8d891b6a38e471a83db06360a3c5b0403380c601c402b8055086608ec1188033070216a41b7837d0b4a0cd422583650caa104c8828317061605441098019017a0a1c04e433599fe36146ac83351b610d9667b8d511b520cd46be43178caa1222072cc05123101c602a8433047608c41bb837d00be01c40ad833b01ca15243fe89170d45039602a805701ca095612a844f08aa373a12acdd30896383a072c23104760154219807102b6015c3c086590cf603946ae8d891b6a38e471a831b0e660a3c10d889d11b2251c498825481cb08c403887810cf60154219823b02b6015c22a80e485272d6c5be82bb177503961c0837705660df419d8e251b0a35646d88e1b01c70c6c3bd407180ae015411d823101ca10cc01980e30516388482d854b0a2e01c2071c43300660ddc1be80e30676042c072905b00e20a2e145843f0896372a145cdef0872373a038c76d086600cc1c0836f06fa19547108413220a13ec185821321020a2c21f8e25011e36c40388d5919a6387c18d8761043e0bc44b0428b86de0df41858377067636b46c08d551c0e333c7018def06360bc43a28b8481c7038c072424d849a10e42218dd2849b37cc2278dca81cb039411fc443043310fc70740e59be611546f740e38eda10cc01987c320b604240718dad1b02355407286791bfe1ccc14785af0626086c29e889c81cb1f143e187ae81c710cc3e287c3087210fc3d7803320b604241b7837d0c3e19e42bf8d8500e2356470d8dcf0e66441428b811906160974109408f8c62387a02dc7430e6639b202bc055047608c411f87c31b7235846c680571bee0164336805b01c60c4c18d8e4b011e19e472182a91142215c8e985ae811f1f143e18781011e1ee2071cd8d1b720dbc1bb860d1ac237dc1c0837706fa0cec07186790566390c6c6828f076e36e2071c7c50f861e043d7808f9bae152c21b8e2c80b708fc1188d6100ae37dc11d8db91a0a0a9418c889f200636348d38db880af08fc6c682311ac208ec02d80571ac236e4682831906fa0ddc19c838101c612f4159808e81c735846dc8d0506320df41bb83390702039202dc23f0462358411d8db900aa10cc1c0837706fa056c725833b0636016c07180e58562023e6c68db906de0ddc04740e380b608fc1188d61047636e402a843302b6392c18d837d06ee0cec6c6838106de12f4159808f87ce0f6c5b0405b847e36341188d6100af0a3c02d4055847608c411f837706fa) (q (ReplayFast.packedGroup 6 0x364c3278b568247007411987c51b1a38fc39b864f02ba390a038c0710e7e1ce46c6407180e2375c6be8121825e0456400869080e31844011848d07f623847d7880712661a446c6812f09c1010600f801d046600cc3e385a90f8a165c6158c13183e1a0c3c0862b183618b43278653040e082c6178c370e761a44499893f1f5e308c253848d07ee01043638775171d01063e08bdb0eea1aec59a40278a42009a00fc033003e01c460d8c23003a08cc019801f185618cc020865f18261d142d0858f126624c45fe8faf20be1a5408a864f185d045632f87c70f82060c34a8001185e27ac13c811480e3007420c87c70b521f142cf8655214e1302020c01d046600cc00f8c2b08320d9200fc01d0466007c038801d0466007c6c6804111e2218c889812f1c25010602087810cb215ea020c01d0466007c0268dd70046010400e82331f9e3632020c04d10b2417c0208e4b0cd2107a020c04d22ee010208ac4870de1007e00e87c70f8a111c00f8655214e0f6434880ad1b0a405470d40ad8e8a1cc46cb401f809a162c00f405b8a96010200fc05b1bc635f4223865f009a107c478885710c624e403d90dd0136007c62d8ddb19960c140cf405b888e197c0268afc80831f143e186810f5d0076019805b024200746a58c0f0082354422980ad1aaa406400e81210066303c0208d5100b6352c0568d55009a080a056c453004602b46ae81231ada023c6b8854d126624e47d790e9066a137c27d8cc1007a0bfc0b98d59028e04bc90f8cec811f1f143e1808e815b114c3e385a90706167c2cb80ad1ae22d5c32786531aca35b439d904709cd02b6229863300461f143e0865d166e0d044998cc11f5e0bfc19a911909f62e746b64041806600746078d4b024201046aa8d59025e11643c0867b0e0235a2020c04100660074607805b1a96048411e8419009a02b423c8d590e8a04bc77a40ad9ab2048c6b68631088e01343c080410a1e16840978d69126224e433c905f21d235c423b807919da007c66082ff0a2e1eca00ec0330242198400e805b1826045449888d9119230040c0831320be24cc0918c370c6202b4613832b183e08fc22a8c22847f30dc18983dd18761d846138faf0f8e1f142cb87c10b4a08fc3c0862b1836148432784fd185e45945ef86b907ed08fe18983dd1876304c1c083770cf60acc619823f051e10ac5b943dd8f8a1f0c4da432b8f86016422191510996465461d40ad824200cc00e805b0cc2304c08a893111b22324600818120be02b461d90fb180e0cac60f87c306ca132c3cc8ade86cb41f4611432b8a9212f411fcc1307020ddc3e182b318660a3c5bf879916f5060610d86d5051e108460f40ad815a0c4c19590cd180d02b63e287c3015a255460f91151865045600e803300b6304c0908661022a1a2c3188123186d04563a28c22811f19fc2a387ae803b048400e808f088e012c7fc408f803a236449888a121d2226c7d781210cc2016c3e287c1022a08fc3c081810c62023c6cd84590d5104560918114866b18cc2298bd08303060422c868d0e8a1f620c0cd851bde19ec48a8e1a822b1c6c08a845908a6373a08ac6610d1a04546be87451b9d0456330868d0096008c4f5807909ae36146f788ef022a060470d430b84f21bc200ec04b0242007422c84470603361446482a9043f386c6f78181897a327200ec05b0f8a1f0411f8121003a087c0c0893921d20c040258121003a087c49882a91192377c64a84bd1ef6372a180c023025613ba0c0c71b0301087e330804b1afa18cc3478203927243a415241238f8a1f0411f401d8242016c3e385a90f8a0e0c2cf85970f821954101801d02462d5c6d0854d047e366a091c01d009636043eb8d9b150619543e287c106021e4428f8515198a116c6c4401d8f02012c498905f003a365c33d81831b0100766c28731127243a4499893f0caa012c33087c70b520e0c2cf8597043e0f8c12e812300f2007400f8c55198a067c6c9862f0d4e143c36591651b02121c5ab813b1b421d846cd412387c609743c0812318aa067c6c9862f0d4e143c3658d81090e109c7f7421f85fe331400f90088407012c090866100b608f415482031c361d14097821f06020bfc7328cdf0c62007c124c68d0d6e13ba10fc04b05521954330821f06261f1c2d483830b3e165c3e182491cd22d5c6ff911310b2417c8ca84ca8493012c15488c9195a1e043e287c10f2a43ec3428d0d00d20924639857121d224e42a6830a8493012c0cf80931ca63ffc2fc81471272337c874801f00f1080e09087810096016c3e287c10cf20cd4541857106ca0f74124854d040611c40cf8bab18ed11c63e287c11756395a101c6550f8e1f0418082031cae31dc25286f087bb048402d804b10820cd21b2caa51c490cd63c086790cf623243e287c11932381c6f790fb025e33ec19a90e91272153411f8e02866b0194025857100f2317c00f809313e2333a185cbab1cc9092639d85f8847f0c045d542178cf637da090c12100b608f40198c2b1ac2012c6c687c50f86384c0978217047e390c25e8df722ae468c1898023003a007c4aa8dd718d633647258093064228dc682423f8f821f0c333828f05521cdc8dc889d07ae201c4a384e50c2e17dc40b88391c9d085e02d823d1b1a358470987c7070216a43e2859f06ee165c1588ca50d46) (ReplayFast.packedGroup 6 0x38a204dcdc70702167c1bb837d0b4a369404d805d00c2018c02f8cb7056235d47058d1306720a3418c843d1cea158429a8b668137371c068809b0696085411c87c506ee1f0c1be833b067219cc21b4145803a1f141b787c106fa05121a5c01d1a8e1f143e082e905de2c0473842158136034400e836f0f8a1f041be8215028b19140a28b00842b015473a8dc7003a0dbc1be8309047235d418d8b868137371c068809b02bb00746a387c105d20bbc1768e711cbe339204dce4f01a205744968e0b0cbe00746a386351b4a1f0410a91051bd600b421c8201112a3fac7f6893305c60fec346809b09f6121c39380891cc1085672780d102ba24b4705801d06de0df41848b8d02fb10fc714415d803a091472780d106de0ddc1f48da50f8a08547058e2902fa1d1421f8b73179a2e9c15d875d0eb62d2c36e815c82fb393c00e8dc71b4a0dbc1bb83e90f8a0df47148745087e2f345d3875d0eb6088c8e3817d061108567278e751b4a371c1bb837d0d0607dc689833d063a01fc7148745211a2e82068c0d11aea08e410a8e3b0553393c10dc4551c5108566e38da506de0ddc1f491be81c7191c31540d19c76371c0718d13042a382c15480d0842b0ddc1be821506720f7410a801d0b3e16942ad890d0489038e10a8e3b003a371c6d2821b113e20fc071815b1cea19ac18d82450f8e1f1448686750a5a1e843b08e710c8a18aa071cdc71b4a38ec10d889f200608541b7837707d20e04705834b01c639b4159828f05520f6c5b7443d803a1f143e188c70ff50d2e10a8dc7003a351c2cf837706fa169473a833b0aae0c6c0858ce505da0d2a071c67901c60aa621e8e2884371f1c3e1821b1c16016428682a920e20a247368e750cf21c943938e29087a04c44b5421b82b639d4335821b0a6239b425e8cb685f7112471442859bd6398400e8d47070216a41b7859718fa0a14257826b05f518360a58ebf06ce070229fc1a90b921dbc29f8586836f12b40db8fd6823f099408f45f98f821f0c41b45a1816e30722ccc0bf1255147628e8019016605b22c7c64f02b9070e0e1800a8b170044867457b9462077c50b457181ee0f447e143fd8bde0ff22b7c5970b3e182a2b6c2c5077e42d22b5c5d90ad515661e28f968aab031413e4551904a15422a7c80f108d14f607d82b48a3f1b0c2ff45159cc2099c6d2450f803a00141338d8489970e0426544fd8aca1802277c3c7059d05160a2830689cb18cc016861887fb03dc1fe44e1976e465a051cf7b111a028a26fc41d0a32462a265c01d04fd12fe00e838106de09fa258c39f07cd120e1e488251f6911e65f2880487d70d441f543f38baa0eb48b0860307e50eae1d586e1065d11de1d590b287e71b841f94471905e1b848d0435786ae0fc20e2c3ad038906fe2e981be88b71a4c35f897d109a125221dc5d90da110ae80e860088430f1c897441f878a41ea051c26701450ff61e88f7087c717942d643df8d561abc15b43d98c3e1894376421b86360a3c10d43b78c7e00b425f863c865701241954383809a008430743658c6a1a32195c02100f50ca631d893f1fd61b240fe87c905d21e2a18bc39f1e810c2e1cb86c10b6a1f42140c75705022d22182c63f05de0f6c38581fc85ff1aac58c86e885c700b41fe42e18dea041213ccc8919020c8465a42498b3e165c42f42098096082211fc661025e1d14124423d8b52167c83a42338cf618aa10cc6b507020dbc1418c5b092209a45a8420fa2323e7c81e420b8b523d22101c6b91ec907360f189aa83031f143e1868106521ec2095c12b088210ec6e7412b984610d460d4115983e37fc6c08dfb00961cb4095811880e341f461184471bdd01066fb8dd7086a384a019c455087a37da011cdf3043238b200fc73300a2046200ec033003a08cc011801f0d061e040208071062e30aa038c45305c5010660d83b71bad007e011801f003a08cc0198c1f1bee11646f740238046007c6f780230082045403841218e76385a08ac12b1b0901c60118d85003a048c3278023008208cc7098e170e76045202dc1231bdd008e020801f003a08cc0118653024637dc6c0812f0e8a0452011c041003a08bc119803300e20484101868302461e043168207041a082c02d80230e721a3449989391f5e43a40c08aa51af9008e6c68dd71a0a04bc011848d00921bf202dc1230c5a01bc10781cd00b608f46dc8da91b82331c39c87e6847b08f4097873f047e1384889848d21d20f7c6eb423f85c2240211ecd7d1b42366c66287610d110736037820f0b521ad42cb84a70d6a0dbc2cf83770b2e1f041f3860703821edc3ae8779039a12c2107c5970b4a051c00c900d0b3e0ddc2a48fc701fa3dc2101c1210d6a01c4020801f003a08cc6fb82031b0106060118ffa824301c4020801f003a04840c0865502463604701812f10023aa20c0c12100e201040c0864f1b26080e3b4812f1001060609080710082007c00e87c70f82048c6c08e031b961d1475480230b1e24cc62f8faf2092121c1858dfa82471f1c3e2820e8243007c00e82330f8e1f146fb8e3f0d06080a038c041003a08cc3e387c50cb21e040388121040638fa090c01d0466010432c878100e2048c32e81210301080e327862a8303007c3e385a90706167c2cb81808247007c3e385a90706167c2cb81230e8a19740c0cd811b42))))) (q (q (q (ReplayFast.packedGroup 6 0x197433080030302359204dce3f003a1f1c3e286571cae026c051c6590c55026e00e8d370c821f044b7893300eb026c5e74029846e00a202ac269189900a601387c707020ddc3e1802900aa19d425e875105621c9202ac075003a0e041b7859f06ee165c3e087c304820154159827f0256038c6198e351c36394c05184570e7e04945a440e3803a04b408a8d2f1aba309c0718e30825b00740028d591c2e099c147872d0259045600e8737022a303c6058c2f051e099c096c1251659045600e8457025e04546b28d37051e199c0258e7d0ad1045639b85a90b2e10cc323869d094e2d6408a412b848236246c28d971826364c22b872b024a2f3203ac01d07020ddc047852b04820acc03a8d4b1b0a346c6d08cf118260084096822080eb0df41bb852b06861f1409581451ab235a46768c0f0e6e04c455480490042113403a8d5110b6191c7bb84891fd61d4c6608d65010a1a9c13383291ad905160ae81451c4a39a40aa8c3a82bb14ac6868cff180e055609880210d9905160a28c331c3604bc0108220828b0c843bd412b86fa0ddc1a1801d1a76001468b8d4319d20a3c39b832116d2049634e8432822f099c2468b52822b00746e78d511bb6306c6918ddf01c7099c1044029804e090401485a90b3e1304777864702562aa2051c01d1a76099c72940558ea6181c41a40299aaa1f1c3e08def0482307c6c0804b025a00a432187531dde1bac6ff825d0b3500a66f78c1f025a360400e8d270f8e0e041b787c304fe37ec39f8267022a1d44338872513aa03ec1054027814600a472780271c1601541208c3f088238a2051c0291c9e015405182371ae9028e0138e0b0052393c3e387c501c639b43388da50c5600746a386470c8637ac0518e6081c7009c170409b805a3ebc7f582e30eea080203dc28f165900a6554802702fa382a013c7c70f8a01ec0138e4f0cea038a013c07b013639d400e8d470c6a19740138ce500523fac4998e290d161d146d2402780f6009c71d85a90b2e122428b864d203e12b403d80271c76145c80f803f15520dbc1bb8e2908b230fc031808d018e0b1c2b783ed01c900a600e8d4700521f143e08201010a0ba47538e7080f72aa46f5807b1c9e112c71440d1851e049408f407b9bd601ec61f844d1c5101ee1208054804f026c73a859f06ee0df42d2856300f637ac0138d130ab614cc2058d7506860c845cc844f08a2393c2338c3e804f01ec6f582fb013639d403d80d11c9e19d43e387c50c5637ac2b185970b4a19140138e7081a300746a38deb0c8200b402a87c50f821974227820f068240f47388ce512660c0c0a38faf02aa0b8c01b84fb17020a1203dc0d10cea393c10d809b01a21a0c33a8117003a351c72786351aea39d459b807b126624c461f8feb11b2051208bce751aea158c2cf837706fa1694689855b068626ea068c563013639d400e8d470b3e16940688e4f0c6a045c59b893111b20574689855b21f6102c6ba415d813639d40688e4f003a351c31a8117166e24c446c89331fd6051461f8021202601ec6ba81230c9a145203dc01d1a8e39d47278635166e008449c90e9009601ea0a2c06d00aa00746a38035046a35d40468da51192122c65b813518f9045e15480d18f8e1f14071409b9552023c71d809b187e115c714409b80aa026c1208e4e8137023c71d821b1551015602a809b00d7007412540559b8e00746a3809b187e0dbc1be80d11c76015473a806b1ce20c241778761171a073c1db84451aea37ac7058647024501ae02a8e75013630fc0688e3b003a351c01087c70f8a191431584330cee382c2978d7480ab01ac02a40d180d6034402a8e7481a3371c1a5806b013600743e387c506de0df40a28309171a2e1c18d831d1aea344c33b81f70c56382c323823080d7026c61f806b1c9e034408b8e0b024600746a38dc700420c4c1998e710ca237ac2298aa880d7034408b8e0b02461a0c0358dc7003a351c04d8c3f00420ddc1be86450c8e39c46f59085112a3fb42738e3b0f3a07dc19e411781a2026c6e3801d1a8e1f1c1c087c506de0df408b8e4f0cee18ac32286470c862e5473882311cc2369413f82ef04ce2cca08bc01d1a8e026c0ba8c3e81a30c4c6e3801d1a8e026c61f802106ee1f0c1be8d7506760ce40ad8e0b0daa226c4508feb21d242142048e711c7605742a58201172218d4727406b9b8e00746a3809b187e00841bb87c306fa0344189806b022e35d419c819300da382c36a889b11423fac8749085081239c471d8b9102ba2bc4727411784520342035c37706fa0cec035833c81a3371c04d8c3f0f8e1f142cf85a501a201bc0358e0b1a26045c73a8561063a14d45cc822b0462111c31586471c9d045e3e287c3136103460688e75022e0f7470541179aea371c2d4859f083219b408b88a10946344c03284c2822f35d433680d11cea371c00e8d47013630fc01087c50f8643a47f684091c76045c7389085111a236428684a31a2601942a58cb70f720a6433c8e6c822f1f043e189832206015427d8deb066a393a068cd75008a371c00e8d47013630fc010831b20e2226c4508feb10ae421473880d100da382c08b915681a3371c00e8d47013630fc0108d75008a41c444d8feb210a39c4450885721d2344c1958075022e03447054117987e0aac11891031c7503460348cb7022e) (ReplayFast.packedGroup 6 0xe0a029c02b0f8e1f0432686eb0e9e0412023c02b003a1f1c3e080470c9a1e8c37587270e9e014c0028c0b1a4e31340528d3a80a709946358c6317fa317c09788e8808f00740398079025e011c69b8e3f15d637ea023c079025e015401d801d04ce1cfc6998d27009a3bd2022c01f0052009c00e8045008e01e40298d3304ce38fa03cc01d1816099c6174053804e00a400f8045008e014c039c50f1c2d011e0228419003a011c03c80051c2e308c31a80210e7601cc80940798262011c00e802b008a1d1403c8069097a1d5c4ea82470d0617e407d8355045901e6015813f13ad011e04d8045003a34cc7098e3f18561cfc31d812f004207fc4488895116a201c87482d705a60f5c023848709c617dc3db4047807600ac1b78411008e3294034809306f6036a023c01d1a6600840978047051a01e46b08457081638b42b987b68137011401585a90b2e12b402a809b1c2638fc6158c6b0e7e12440978b5113a22a843ab409b808a0154015801d0136028c08a8bfc81471d1422c812f014504563a280550b2e16a4256801d0252028c22c8b3f185d015600e811500aa34da08ac26704ca31ba051c2811542273a04dc419003a001470b8c2318c618ec39d848b00e722347f588d9126601cc08a865d0d1501ce0258300808b00ac00e87c70f8a1f0432686eb0de20a8c123402b803a0e041b7827d0f46132a00fc029003a1f14015801f1a66384c6eb864100e6097404d8c2b089a04bc3cf8383008a011c024804b1bee32946828d61097a0c9c341822d1c861b4c07d873713fd026e1c0836f003a09f412e8d330c8200b411a8d6103fe223446c80a3013637da051c4351ef5026e0178063011a04d46528aa90a6211243358e2d011e392a039c029003e375c709801d1a6600ac01385a90b3e0ddc2cb87c10f862aa421a844d089237dc6158e2d00c601cc04886a3013607dc2c388c3026a31ac254855c813716a42cb87c1064a028c25440918e9e29d2039c38106ee01d415b874f00e501d61c08377097a08d4159401f8056009c00e87c70f82007c0028dcf0c82024470d865b0e66026c08b886b09ca24cc24386f10c9601d470f4117803a00140488e1b0e66196c6e7828b08a6308c03181170916318c017808d026a1a8a08bc01d000a19048fc409b8e6600740028dcf005a0e041b7825d04fa404c4488feb116a24cc435828b08a6308c0178063046a02346ac8109051e0b4a048cdcf003a00143e387c10f861d3c0398c2308a6024412e86ef14ea289c24382891c3e146c46e8faf11b224cc0ab809a8123114c3a7801d000a00b43e387c10f8602448098487111a3fac17f86e911b224cc144864b02ae387c04dc54d022901ce039801d070216a41b785970f8212a4467407380e60e041bb809b01c6028e01780e881371f043e180a314e901ce031823c803f009c015801f08962aa200fc745003a348c31a801f04ca316c0398d510136306c22c8021047d026e6a8801d1a4618d4017809b0e22050c64a409b805e35441458063011a042409a8c951e0a0f5c2fc874f0d4501ce02982351835014e22c8aa8803f00746918745003e306c22c80211476404a00fc38106de0074039827d1a4618d43a2802f0136377c11a8d5100a6372c031808d021204d400f8c9481370e041b7801d04fa1d3c05182350135028e01787c70b3e1f043e1872505fe19ec7bf80c90b01026e6a8801d1a4618d41c0837705120ac425e8dcb0516189a039c7450f8e0e041bb87c300e6306c04d828b0262028c33d874f097a1c94071c2350561028e11a8ddf003a348c1c083771aa20acc147801f1392047c64a813518b5026e1c0837716921d3c11a8ddf1aa20acc1478b2880e70074691845900422d24809874f1fd6377c499865b06c900ae0148027003a0e041b7827f0056348c6ed8267169601cc30f8dd7003a376c6e787450b2e16a4253838106de09fc22c828b04aa306c04781f71bce33dc098865d0136325425e90e70eae086204dc1c912d208d46a840739bae00746918ddb04ce18ec6e787450b2e16a4253838106de09fc3e287c10f86026c22c828b04aa01cc60d8de300c61e243c5813105d207f444888b505ae0f5c3db88370ae6245c3ab409b9bae00746918ddb04ce18ec6e787450b2e16a4253838106de09fc3e387c5168a2d2424887570c5619f462d90a721ce35443888c9480e70074691863b0f820a2c12a808f1bce19743b0868b16ba080c5a9402b8b2e16a42538029003a01cc31c802b0cae026c051873b01c60014287802d23f5038e051848d08962f12051c01d07020dbc13f87c70f8a34cc7098267091a1cfc5a28b51086a1d5c10b862a81371f1c3e280a2805700a403985970b52129c00e838106de09fc04d802b0cba19840718115091a2d141338d430302345a08ace2503023562071c44b051609540478e24813700741c0836f04fe00a469981171c2500ae31c85970b52129c00e838106de09fc39d802b0872112c22980050a1e308c0169013111a224446c89410136124c63190e7193a14c411a8d588137143c8cd8235043e14c46ac402b8e7618e400e809b000a123400e87c10d1a1864499802b1f5e32f41fb830309f61e3204dc73b0c7200b413389c480e700743e08e171a6e38fc3a2802d0c82112c04d80e312de24cc7d78feb05c6080427d807281c7)) (q (ReplayFast.packedGroup 6 0x18aa02cc5ab008a11ba02bc25105623e142c7827c80ab179c41583c90835014e2f684c8809b17a4492804b809e161a023c633009607bc1524045812600dc02740439ee200ee1b382ae8053171c2f483ad038234ac8fa89250b0e024c02740278cf23ec4355817680471aac11940218236044a00fc405019a12a200dc03b0422105c32881ba800f19b402c84db0bfa0d92000c0471552009c000801b0046010c3438029003e441400380570e4e018400e820b008a042409a802100a610fc6d68d27009a380a029c01d1b62001470f804d84ca0c12022c0350119010e01380010036008c0148070806713ac015c5bb008500a60158683081601bc1be837703ee151c19e807f0d0e0114019801d06de0c240ec83810b521f142cf85970b4a092c15b805701f61b6c369825921ce00a47ee87db13d90116091864b005600ce3ab805680570df4205854706ee1a0c0fb833d00fe1c5c02b40239552006c12a80010036011c0268771003a0df41b78309006634bc0228023024619347188d890056014a011c687004500ce22184551bde11540268771003a0df41b78309024619340398005006600ac59e405384ce2cf2026c04d1b6a02f46e0844f024619446d4404d809a110c22a844f00a6015470f805b0ca2192c6ed405388aa110c02987c70f8a09347018dff0ca2429a02ac04d0886007432d8055049a380c69381b5199e0a1c7f8904080ab013422a80538246387c3288254809b38dc12a86870ca2048c011404780020074476801a8067011422a8032808b36d41778e36806736c41778e1e803700cc00d40418f8e1f0432186e88067009c000837706de0f9c2fc87c70f8a0c52014c01d0052347c69f82f1197900a683c82ef05e6331a00dc0010066006c00e837d06de0c1c6c68db906ee0f9c1ed8a76803700cc035801d048a00c4030808d0036375c6c68db907b60ddc1b783e7003a34cc1c085a90b2e384c014813518d609f42548265091e2d0a014ce131bae36e42cf837706fa32945548f71003e11242058e2d0a8e1524725833d1a0a0c744b6401b9b1a36e41ed837706de0f9c00e8d3306fa00ac0da8309166200a4133801a806700746dc806b048a01841b7837707ce36341ed801d1a660bb466c803105d2167c1bb808d005204d46528f710a3a051c68281c9147100a66c683db003a34cc1c0836f18d609f41328a5080371e8c71f4001955200a40008d8d003600040148033003a352c6c28d1b000e1984056845908aa112c31a868b182636246be89331262023c8828feb11b236846cd808521f633146788549121100ce2cf837706fa36346a58d851552001c22a84bd0cf63624646808f03ee3dc46d0834319e20724589401b8052000400d8aa8803f0a2c020401b9b1a361422c82351825001e6c68d85087e3602000c029004e1f1c3e0801f0056000401a801b0c9a1e8c89c894b0dd6121c393874f155208d400e83810b520dbc2cf83770b2e0df42d282b3000e31ac6268c5118c631cc1478455063e441428b830f18ee31141798b5e800f0e041bb82b3003a0dbc2cb8033000e00146998d1708aa0a3c6978517055e32f40d88af2800f009413280451c263584094828f02320b4c00380af1165011613280250916224443380d11ab201340948517016206c46604033803a390c69d8d690c6a0ffa010cc6b18c610fc62f401b955200042d4859f20aa009c014801f0002006c01a802b0b52167c023823500660234029802100aa38fc31d804480ab009c014801f0056000400d8047046a00cc01a808d00a600842d4859f0c6a01162618109220a00d400e85a906de165c1be8135095a015420984110c3e145c1878045111a224446c88b5100e03ec02a87c70f861c9439382d707ae1edc1ac85f706261b546fd8def18be12442714045912607f463b82f3188900861c083770f821f0c3ab82b3106e0f5c03a86a3008a04d401040759c2638fc6fb8e4304ce1cfc16840539ac2355421f8d588067006c0238033006a023408485a90f8a167c2cb87c10f861694303824907ae0d5441a87270eae25542ab82d711663fac03a90050332014c4e08135095901d62cb859f0c0e00cc01a802b0b520dbc1bb858700ea12b415784130af618b43d48893189101d62cf85a9018100ce0398267006638c2029c5970b4a3b4a026cd5908aa3572023c01b00560e041bb8235008e384c71f8d6104ce1cfc02684bd0eae390c159807a809b384c71f873f0c76099c6b08ca5051a014408e82d3116622c47f591d51ef207fa023c235003600ac0238d6504ce2972023c01b046a00d4015838106ee0df402382b10d46245c0268b2f051a327422a8ca1011e15241a1827916810136039826708aa32a4718811d051a23242a4889d00fa3422023c38106ee12f43ab82b301d20084022c0ad024100862d48597095a01545a88b2d051e394c70d849118e5006e015801d0b52167c2cb85a5000a24f46998d370c5e006c5e58aa908aa34bc0478d43046a197468b868b1262236429890fb190a33a425e80750ffa1d5c1aa829280370074002843f1551000600f8029004e0074022804700a60004002893d1a6634dc6058d27025e01341f7801b1de9000603c8071013624cc4988feb20be404c00080210306307a04dc6a91c2e37bc39d865f06c901e67098e3f185637dc097863b0882) (q (ReplayFast.packedGroup 6 0x1e61c48078842f0e3410b41d7806204e207ec0b50279010e2e785ef01fa02fc02140b18bde075c05880bf016603c48f881d2816317bc0eb8165002247c407880b080a71acc3d2805282cb0e940b281bc84270afc3a540b19ee20dcc1908042807b084c01e803901610b9e2f582e71ee5008e7c78022808f114c0234111801204441f2425f8b0617ac8848a7b0696234c41e825300ca168c18e40498092097a137c7c7141508be7f783f904fd089e1138251045e08947fa860504de019c36943df95be204c56b43dd95ba203c56f43db9642204c59243cb8d5619c43a68724876f19b4211438395ae206456e429f87920a7a088c6b5022104ae095827c85cf1f042e682e686cb091c33e822c86bb0c2456e43298f8a0ca425f4283878a09441ce8fa505060f7c374435b83563f921a6c5b50b662ae2141c2830c9e09f21a5c5a911a60002029c0ad00b618ac3868052869327dc40f8a0c86870d0c40f881d17d9028e38f80a286872eec40c8bbc86832efc4098bba867b17b48e0433b8b261a7a08ac4dd02290ce6259853a866b06ac4f043338eca158208fc7c304a2047a144c78305110cae310803a8433086454543298dca1b5c315432381720c8a193ca8f068e29fa192c80909ea150c2034323819647c2190c59501390c7e279850a863b150c2b0426f817209ba135c9a904d6312a18cc4cd205d0c56591881916410c4e509880f14210c1e592880f164509e61198aa884d70c1c621826b04f10c3e1878adb10322b82187c80f10262b6213ccc43060e0a1c56e8c43060e3d8c2f7803f050e2f4c1e38587031610848f48279007e0f1c40480cb06171a6c0a98a7d06122a2c16c8f5b068a12c2184c77515850c1e3ff89a88567075c47189291012063c8f890c7056509e60eb8278860b005c0a490e4833f475c0cf803a860317cc819884a805b270c1b14007805a190400342fb8efe47ac3328ad1121e109c873805d098202c424287ec85ef11fc82186ac84df032c00c41f98d7a07e413742f58c461f7a179ce9911990bc641a8fb6851b0a347d542ef90524702176c5910e8d01ee2e4807a85c73a4c0cb42e18a0e169a16bc0cf01fd0b5635f88ea85a720ac30a42d18df61afc26b82c511e61d2c1ae835b1ee90ade4138804856712144a142ab81563a8a10ac5c91a56070401b83cd042a024c49242a987860d5425842a58baa11c2151c6b107e10a7e38c8128853320845c58804852b11fc81842938156458a056c709015902162e981a708fe17ac042801f0b5a03bc07a84f5003101161e385ef008a1082146c0bb019a0062145c6450c8600ea038c3d500e108ce3f887f30f2a1bd411940fd8bde13b42e781a703a63dc402191f106ee21c2027c0fd009d0a160d382e723ca12147e442818bde0a020b4c4ed0b9e0a143c38ae302d21bcc3d18528851302c42ea89e500750a1e2f78421078e3e8c8c58045808a161a142c5d509da1e1c0b485750a490a062ea80f903a6010c8fa80b323e1048e2ea812284f70f244148fb684f3238c4044217908e0aec5b841d789ea062c0af8ef0824717c40914011802203c607881d683a309b41e685cf03a23dc40c4859d0b32085c12c426d81e226fa134c2690b4d09ae4058b5484d313c440442599f921f2a09dc0f104b100fe1cf83c700c1006e1d685d5003602c401f813b082e193401d426780c6237c2af426580c6245a130d14b1f46462c022891a84bb170c8b6425981d63f240df407b8752144405c81c1019601ea12ac5c7105a1822126c837117d06d62e481b4849715dc07c842510e909262e483a90a2201140e042418582418a11fc833162108f62f482378b92182a119c425238a234a118c8d30fee41aa110c9e7044208a640e881717e108864f3821f977a203c5df421b875203147c2421994fa0d1c54d41bb8b8e06ea10bc5991fa2027210ac5e913f2161a108c38908e9013e2f9847f0ba62024107837706de161c02781c0841f069c30685ac84170eb45f3402787920e842e88026841300640b6817301722ea2101c3a9055d080616c915c83ff179475541fd877e3ad20f7c5e91da907661d281ac839f093c14f41c5818e174c2f981b581f2010a0d8c397108e1b147cc41938b6a429427f41839e463cac2258f2681131f5404441818d8a2b220bed18b017a146424e403b875a2342008c1d303a2164401d400d802200340cd401f8ba6007a0bbc3cb177104b615f812c82eb204c2b540ad904202b20aec01d1a85055e40c830a82ab09ac130414585320a520a1c8e50f3504c63df82d4825f1c1c451412d872e09b2095c01d05ed04a62f6805b083504962f6812387420f24013c825004e1542090c8210c0501c68a480711235047e1e98384823b0ea42aa411b85b20c8a08cc6b51076458208bc34705b20bd208ac5d90ad9044e2bb9044820b141c84f40e9904e07ea068c5d104f503062ec87f2817b208c20e40b18baa0712057c507202102b636780ad069a16442ce8fb106d60d22056c36706e63ec42ca8348814b1b9c40140a38f56014a04dc06500da239a047c6a113a2275435f89d8810b17ac2128f7e80ff03e4551407d87a203dc0e8407b87a2013203cc2bb20c501d62dc83f5093101ce1e28f68804f009c20d407181d6013a02cc39f0b9234ac02c81c080d717cc030cf7111ca0dea02dc7ab0f4a) (ReplayFast.packedGroup 6 0x6c01d83d3024a176c2fb8209020e047425886ef15ae0a3c07d872305720efc203823514ba2aa41fb8583026e226430e8ac507ea3cda00dc1e51536078c4d4821f020e2b7c092826f007603ec7d1809f2316049414382a9077e006c56b86c3028e0a9c56141478ac60fdc4308473028e236a153c5db0b6618041868921131a210c8cb84950dea0fd42038aa8850f42fc52e421f83ca2a6c01d83c5024a17dc1788106824b078c4d481df03ca00ec092880b067a087c57a8a9a843f202c1438317043d0a1e153880f1459049601d812505de08ca092c03b024a2bd4119c1e51535020e041813e824b079454d803b024a08cc266834b15520a1c1a0854f12ea3dac20b9196846700ec09282e7077e176c56f8add14ba0f042a7889912ea158c1fb8f6b0465049601d8125180a476c25c4209807613342698209154d0d2e266834b15590d061a58a52850f0d2c555407580ea2aa2141cb93108e2cf2113c5f70682117c40f8bee84131c8c2034205a2b6075e09e813f090a075a08fc0fb050d04761cf81a704a20314095811f023a0a0c34d8149040a03cc104421b878a12c47db839f0436089c3a78558882f1bd4203c0fb10790fce1cf84bb157e1662095c0c502550efe1cf84bb157e14dc2cc434b81f61c5c41e42ef8bda0bba18ec35102010c2e269889885cf0f1407d8717050f47bc12fc13d027e075e01780da824b0f1412891d080772adc53881d7007604946218973082e09ac1c1834a824b075c1568a710076075c12f81250baa043a12fca4703ae00ec1e48f6903ae00ec08782a9077a069413d83c915ba0e0c56b825f0f7a297418c824f072e3db40ab425f8b6603145ec830a83db0afc0fe41759342078c51e403b80762ada0b4c99703c628ca01dca710076075c1738169050e108418780df02ea2b84156826b083505d614382ad04d607b40ba898b115e073c4ca82d114bd07b656c89a7057a296a0b4cadf00760f7c2ec803b03da09ac0b4825f0bee2b544d341ed863a134c0ba86fb1316214c0f68a5d0b66176418e84d302ea2634436860105ce2f641fb80c506050c7601d8ad6861b16cc43688650b110b9e0eb810f05ce00ec08783df0bb20c34135822d04be28a40f489a6861b0ab40eb42e7945e07a415689ac84f30e641fc425f89a6147a123c813160500ee01d8a7082d326540f18a308077075c0b484ef007508ee0f489a8845b26540f48a168077075c0b4882f0bee00ec45e826b11f6082c1f985d522c210747d180970db21b3c3e085eb05ce410c2d683310cca10b4186403b83ae05a441785f70076043a0b4c1d702d208b41ee82ad069508b60b483dd045a097c45e422d95be291c0eb827902d2091c0878fb7075e0ddc0d383dd045a25d456e854f14b908b62ec88831ed6465c1ba86f5045a1e5411d84cd1551091e13c81d707863edc123427982d2075c405831d04f2108c1a5cadd050b26a415e8a5c84f30c740b481d704f22b7c56e8a47077e17640d3880b14ba211c4ba88831ed6465c1ba86f50f2a0d2c1428433047717ac21288d3107a094c11d431995160b6453e4279863a202c0b4825f839a097c4d681e3149507360e68a4884bf0efc12f8a31057a264a12fc5d903ae0e7c0d385f703c62654423897512fe3dac436919706ea1bd43ca84071346097c18c8278880f173c3a3840688670fdc5ff8aa888470f1c2f78587031623944e080f10b32104a142c5cf050a3bea18ec80b02d2075c08782ad063a103a20dca61057a26b2207ca2d03d226aa18ec9a903d20af450b42a7945e077c52542a583be291a115ca15149228d43e98a3e82d3075c135816916220fc41b9822b018a020408e422b8fea043a0b4c26b03ae0a9425c80c517b2164434d82a90456291c13580c50d3605a413580c517b2176c405826b02820c0c1fb82a68607022c0a042a795ba2b0c53e8193099a022c55442a584d605ac0eb4247a3d2043a11dc5a301be16f418e422b878e02c42c384130f6505a6471815f028204f446d805d01de103a040c23b028100ee20e85d50bd63edc0b4803b1df60f0c1f891f50b060c0c0b987b3054e449201ed1610db20a9401e841d0d9e1e0c1cf8fa3157e166434b822b0102091a20cc0a9014e2bba20bc5d50249104e04381408823296c4238ad8851f1afc3618a5e845b1bd42088f1d23ca0a3c1168f0c88231bd434b875a88132ab41fa8ac682d320bc2ea8efb007647d40b4440793d2184a1ffc4d309aa269a1fcc80d17850b4640682d085ab16fc16a429f90360fe2029c82100a5008e89a8022833f0a7c77340398072067a0e7c2bf039d0456409811487f70d0c811426788c2099a095c55304a20f141f2839d025505563de8154828b1efc0a243338bc614fa17dc4bf0dfd0a2606f81fc84df134c56b405b904202b41d3833123d6164c19786d923da016c3c74169884a17ac1d6841d22c205a48f3862123da1ecc5d6833280770eb42ea81a704de00ec1d691e506f60a220b4d1610d9e1b642ea8477083a17ac0b4801b05f50cc61d391eb06610fe635f8b6480771c3c5e487830e9e00ea144c1a70baa09bc3e084c5050a10b414443f78eb22aa21f7c2bb14b5084e1d38785065d07b6361821283af2a6c0f28a4707d22a6c0f689a901f20b1c03f836706e6062c0c7859912a206f40eb91f087d32a6c190c1eb1455)))) (q (q (ReplayFast.packedGroup 6 0x29c41438a8b071605f407e8aca82fb21e43cc8989131e230442a887720c629f41a282e482ab2b4c01280751236452c12483d5058e0caa054ca2d03ce26aa03aca9b148e02a403a40bd822615dc2c98595046209d2054c029153500e651981dd143100a688380e0804b2b4c01c802515ae00a405e8a51133a0b2c54984d70d7e1f24054412d9d8e299205ecab700521f243778a5d017a030e7638a70817b206c1c6869312fa22ac35f82cd07660af410b91cd025a027c16d8d8f1a560554137402595a600e401487c90bd23bf40128ab51532296c53786c517aa0874208897d1156473404f81b50969009656980391dfa00a43e4802515262944532839707de2f5454f821d07f244fc2ee84cf152a092c548402595a600e477e81090052071c1c6881b017a295453482c90d82093c5ea8abb0df605f45428131114a23544ba91cd025a01e42e087cd004a07c48428feb111102f6569803900522f5452e838d10361a4c4c088551dfa1f2441b8bd7058e01fc07c9027124609d4061837106ce2cec473809b042244d42a48345043240143f7402995ae2adc05e8029051e26ac26b81ce83af3b1c53941cf817a2a7416680a98dde3c5a014c02914a2267436180a923622a7c7638a650842061e26b833c80533b1c52e818714e21b0c166802901b20b6c1828e9d0df60f647898e9e8053171c3e081a900520eb41058fa31d6e0f343af812f012e15143b741879046253c19540bd817a2ada0becefd14d247a41e68ab1124a177414440bd88322b7452e8efd0b8e2f5c03f80f9017a061c2f491b1208a05f43e081a915be073c0eb8544839f16bc383800d0afe000c06d8ae3082e08641ac82aa830f044c168417d87b23c4c26384c5090a15241398465001a036c09c40bd80fe2f5c140918b0216064201cc0bd156e2a6c01c80e182fa291a01cc03915a603842e487c9117e411441b8a7101f6061c39184c5125a04fa070c3ef15ae2a6c2df829f12fa22ac1c687c9051e03840be818f94620a4c50a417d83ba28aa070ca47034a1f241478a5d0b92206c1c685bf053e260442a906312fa22ac1d99163025a027c0aa82af074a29f201ccab7007202f654d808b948e01d60f089a880732b4c0c787eb00722a7452481dd049a28b201ccad715a62a6c5238a5d03ba28ac0c780bd14e23e8c04f918b0b8e179485b904501f601d401c8537070900e61a28fa300720864111813f048a0ad4045828b1ddd01d607d815305920e2440a83b507c2235446b8f6b1f5a210c8cb83750dea1be437b84c708fa01d453e84a1070a0d1c8f2857e80eb1b0c164835f03f21d844938959027e1ddc0458074817b2adc0e7890502fa082c7d180bd013e1fac0708a45147228c44c9830107120cc2070c3ef04e22a644ce84d701c23aea138c5e103c2269c4ca88150d860e24453417d953a29240f089aa817b24142e481a707de1f041d68fa323161d7c04f8153012e106c5228a391462292c1c4824f0d86179c05e817d093a09c42d68771147e158c45484e90b72454a20dcfa30b920eb43af809707de106c8d88a9e88371f042e481a703c2269c4d689950bce3e0412786c32316054c7d1809f03c22bb44d688a9017a05f424e89030ee2268c2b185b90a09073e0c781cf148d0fbe20d83ef1531106e16182bf14a1073e20d8ad70bc210848cc898b115e29742ff81cf099e037c60a8aa888431fac1778ad688372b5c20cc6c314b9063e56f91b115b9062e03f80f901fb062c0c780fc85a31c1c12f410d8b7e1afc168810d12a5105e50e87991449101e546879915990fde41987f48103020413e43eba1e62b7a1d5c33f1595090e8858adc83ef0d142e485e50e2e03ec8ad9045056a131409f848500de1a0c23289fb03ee090c10c4385874a198c0af8599055d0dee4088ade86970aec52e40f1816203c2198c0a90d860cc44534347898e131424284290fd90d0607987230cdd0cf62b683318b0a254a196c34714390b3616482cd13290cae54d830d9456079c4d44305953e28bc0f389ac850f0a1c54d43019472205452542f1899e135c4cf42ef9536205456f42e7a2fe2b7a16dc419132202ac4ca42b990562b7a153c2ad14790a661568a46850f0b0c538406187520182137c3a51331087610e8a9f15b6206c570421d843a203440a8a9c843b2a644088ad8834308740d087b4814b208405683310c3e0292109c7a70dce47b410940a58e1a029212dc3c7023900f6417803c84b320bc5a7424787360faa10fc2471611074e322875c834303743848715043a0f540d487c30ec61dac1d5838504b61c0c0d041d181f201fc59d84c50e0e198c03687ec82cb09b40e880eb06f609647e48369017e16644fc912a826f2c1c4078b0881e30ea406281d302ca06f425c815f0b2203c409b4209875a1754410871305323ec4359876323da19cc3ad41a18e0e0682101c01b1765074e06283a911c6080c0de826d0b2e057c86382da828f0d6c0b9411da3ea0c048c540b3878642fc178407d8f823e8c8fa811d016627e403e413783a6042c09b41258f323b9208ecfa30166462c1d685d5034e0f3413685991f9227ec18286cf0655020e07a80828037006c55b403b903e2b5a00dc03b1d8e291c0f2812500362a6c01d838315ee0f7a00dc1e50076006c08e8af71535047601d801b024a17dc19681e31352) (q (ReplayFast.packedGroup 6 0x10656e810d14e1008672c91730b923ce48bf800301722b2c4058adf006e027c1cf81a70d6a022413b89a9030e29c41e28041063a057c4fd85af151603fc4ab87990041010656184eb15ba054c3d9817314fa0d6c0208309005614cc68740418292019c1ad8a0900821ba430f87af1b42392c3a28e2480072b2c56f80370dde035c0b98003051e2b5a001ce8f0b5e000c01cc799151500a63ed89a8800b0094569800500522adc01c883304ea22e42f18ed50c16172411f837307860dc4861839d0b2a0fc404083570f1a05c45e380b5235a152c2a4831f1196130c3328135040e1a741b240399066178c30588b91daa2b741ab85c900c100a601282ad15a600940029173007200a455b4039906609d4491857f0106409c2c98fa907e20e7411f837106e60f0c0408199016a05441ab8170805320cc4918fa906ae018456e4005800a2b5a009c5c71062182a002c025055a2adc002802515a645cc0099107011600a435f8adc80532b7453885bf00ea291c37d84e1073228aa009c005004a2b4c8b9802900ea1cbc2f181090dde0a3c01c83c501f604f409f804904be004c00b8095012e0ac426184251552133c03982231d9201bc0ca81c91dc101261e280a10a5a0f5c0d785c9096207d48228113046a221c5548001056a417c26783391d923c2c79e8051076d00e6147807500720124026869312ea25f47b588ab14e246640c7404d87320e5c50b4049851e297c5248a2d14e60e5405585e1114d00e639785c91cb2044c30e8aa9099e3ccc1fa8a3f14ae29ac2f085fe800b00a40128ad3055a0fac56b8ab722e61bbc147803922e60a3c39785e302122b7c02a882b017a067c8b68f4b07e209d4554859506d20e6c17e8547099e05c43c68bc7235a130c76b8ee11e8a03bc00c820d010e00140248e8880731cbc2e48e5922fe044c30e8aad0812133c7994029804a2b4c0148039055a2adc045804d15ad022e2a980fb083e08d409f404da2e601d48838add009a1afc2df86f5145629c41cc84e107f217745204075901a2b72026cadd00ea2854520804d146501d63f585e100ea022c74781990b5e2a2c0bf87991dc63ba439b8ede8117178403d83f914e101ee1c98399143501d6512827914d900e601282ad156e2b4c01291730bca00a401c8add0b7e01d4491879310162aa456b8acb14ba291c14784cf0bba0e5c2ff84e114e21bd41e2811e80eb00940148ad322e600e456e85bf0bca1efc56b8acb14ba291c5158ac3051e20342ee80ab108e0e5c0d284eb12fe229c27087e914e21bd423e915880c329745158ac30fa629f201cd1730bca069c2e48e591e7222fc822809f10162b7401c8aa90afe000425085090b5a11f456b85bf051e133c24b884d12fa2cac1414039a2e622fc40585c9208a158c56e8f3902a615e401c8083070900e65658ac3006629f2014c02515a60fac01282ad15a6009455b82e700522b7c8b9849b00aa20ac7c586f50f2a248c13a856315ae2b2c52e8a47145629c4561828f09d60e5c15f85df077a02ac8b188a5115a241c8e581b8805345cc56e4025953600945698029156e0c34054838d0f9200e404585e901d2128407e89a915be01d452e806100f60f345388a8b0432090446a8f6b0e5e0eaa054c0390116032c8aa80a8819717a456e882d09be095201cc30d01361f2404580e901fa2b7c56189a900722b2c8f48a8b00ea297403d8a7105822dd41598a7c80eb0af4061403993522b0c2e485dd09d600e428883a9019601ec10a81c114e22a2c1608b750f320cfc53e8989208a057c4288563229a24a201cc285018500a655b8ad3004a00e4014910b022e2b4c01280390052442c03a85c3239e2b742df85e90f261cbc2e182c700fe03e45eb819106ce0dcc02f810b122208bc0a785290ee221744ba8f6b15962b7c19f8a8a80eb2b4c01280390052090c0c585bf071a441c03a8acb158628ac27585dd00fe03e45eb8179027a2a2c04f8799067e261c4c4887d12ee21440d987cf0a0214e203ac0e915bd00e60128ad300723bf4538803903de01d408bc0e901fb0dec56e40bf8d8a03f4423407583de2b7407c811680df08ac51840398bca01d4037803901f60812037c075013645542e4904514e21c5c07d81f7056a131409e813f04721a0c11a806f017e119486c8431070a2aa44a5872f0f1a060c1848a7c80eb01d440588bf01c101d603a80e081fb1a944be407580ea2b7c2e4809b02aa03d41c2834b0f7e03f453e41558136045e52e86c5108e25f445587e1027903f61c683b314ba291c1278217108e06940d88f0f12e9026e8aa8adc80eb455441391cf22620adc38986b316760f3c12980f50a8e1e74521871d0de21d52012cab7004a2a6a026c3990bba0fe2012cad3004a055404d8ad700ea0bbc4d48adf03ce28ac2e4807b0a220ea40e08a71013e02e4065821502a6043437d8187009a2a2c56e86b506e603f40dd8acb0ee20bac4c388bb022e29f41bc827e81fb47a42f481a90b9214441598323019608641ac8eb70b0e24a41bb820f064a12dc2bb82f11e49026e56b815505de009456980751dfa01fc07c80fd106e409c49182751676026c4738f8f226a0bfc33d854915ba1e24139893b0d7e117476d8f591586140c79d40fd95a6009403a807f02f20b1c1b9837117ae03e40aa82ef220e3bf485b8adf1456) (ReplayFast.packedGroup 6 0x2160428af88167441c05941338be604ca04cc387013102260448002828b006c5584097873e025a07ac22712e101161cf8044816b03d405a4139869a000a007c2e9001d04ce0d482688153175c054406f97be2fc40378ba2804b1bec012413182b200ca092c4cd0ace226204cc3b10131047e8328023125d02a62b380a88067159401941178aca064a086ca3f03c6268a080c1eb020210ec517410183d6105c51740b98ace2a52058cae503d62c52053c2e9001e3b1c52382e9038e176c0ef81e50162029c080800f14a2287c54e83d30172128400d8a93136602ac23c8a9882030ba4039800e814f08cc05880a7020d03fe00d808909fa2b2a053c4a103c6071c17485f7001e03fc4d4886900362f842be80a7159503fe1e2835101fe091a058c1e501622a6c17488251f26003a037c17f00dd02c611981c705d217dc00781070baa12840808e8f01620e140cc85af17c215f40798acb00723b940e48ece8203078c4d440ff820220e207ecacb0bee15f45f08a47014f16bc0cc8039014e2a2a078c039159503be54d881d15b903b62da85b1158903a61e083b9151d02de5818819160d027612b80ed090202dc04e40e788fe1c12072c5b70b66288a06ec5f31efd025604a8a9e81b3205c56f40a38a5a16bc01c85f70afa2f847a8403980722b7a044c3ff0112268202bc0f707a206a412883a30ae2032439e8056801f003c00280a281af175c26e842b10f1028e08780a317f214b42fb84a10afa2f845238adf1d1e06642d78a8b02fe049205dc395114d028e5fc83c91ed101562e5847f01ea03bc2d08055003100ee01d8a9a80bb2c8440f8b16804f29040ef8a24801f2b2c06580a3001e077c00d88691455003e00d80a314e200142fb802711f23eac2e980bb13f617ac2178f7f00ba003c1ab402784d6006c2ed85f7004e078c47c89a7132a26b42e984a108060afc12788130df627ec0fe80df0169009e135801b0bee17b401381e311f2269c4ca89ab1f56027c06140cb800a291a061c24f057e0bcc0ab40bd962e207459140b983b22fa2051c005014602e40f28b1f017207ac0f280b115cd02e65d980b101cd02d62f591aa8163076400d40ab90320c2a054c5b502ae136485240a782fe3b92052c1d901c9028e0028be881431bec12781ec800b001453e409b8be60e7c234804f1381019e40982bf00cd001600288811535025e00d80458ba63bec02282ae812b0cfc540407d855a2a6a03ac6f505bd01c606381bf00e200c40a04005800a29f2033c5d90df61b0c437400594e22f745ea8bdd00ce001485f83208053205c0f58b08800b001440f88170051001656f83d70bee01d40f5883b111628ac8dd80b1000a2b2c5f0857d151616bc3cc8f5080eb0e9c2fb81eb00ea006c52e8a2b15960aec03e84a1151616bc5f0857d0f323c7a03ac5d113ba06a407c85f305ed019e0f5806700ea2f72040c8b7027101d60788a2a80cf2f741148adf03d6019c0408a170162128452c8a5717ae01fc03a8a4e8103025404b84a100362f5c03f817901021bd40e840818036093c15d8389076603044c389891316263c4bb8851115e2154423829b20c62a145588081155d025e00d81eb1446211c4ba8f6b08762f5c20b4095849e0aec1c485d903d60ecc0e280f90be646945eb807f1efe1bd450e80c1026207f44c588d5115e418c14d8145063630540ad8d9c80cf28b405884a1158a2b345eb807f151a101c0bc80668113137426a8ab480532b5c0148ade810f135455b4085903a2c1a040c31b052d01d60bc806f8f32019e19f890b052d0186063813c8093174c02440438276010a020c06d032d00a64108029074e0374020870d0341016e2f583350b4101668c591f50f6601fa029c5a100a5009612782bf0049015620684a880a712ac256840d09020062028c5f101f6299a024c5eb018e069c23f8085036d00162ea816504da0e140024047900a0d9c410871300a6269436c832e80832084051805a805302b441080a5033a1eb41094025914e07f404f91c2800b45842a0841c80072b4c0128005156e00a402c804107ee000c1e38833117245540288adc80832adc0018029008e3b1c02489a915ae01d402040478b56011c56f40498bc6004a023c0551056152c13a402980523ea40148ab700061cbc17385c90006044c4d480470bc608da023caa909a23ce472c809f034e202c418800115ba2b5c561804107ea0f140c0845b14ba0e4c2a9825105f229f2001c0031066248c55b8003008e3ea402483f7078e20cc028c7e300c101260018fa90051011e04d8003956e2b5c00191730092014456e880d159600a4023810d0185011e2ee8ec7008d01468b9800300922b7402c8a471cb212844d48f3902ce0e7c55f8a7d0bca203435f85bf013e0e4c59584e112fa1bd442682d5008211f407f84c68093097456f4047932209e44cb4021942a05fc50e400395ae45cc0018021008e01d402490c30dde036416d828f1d61012603a8048808f45cc001802908de3b1c06f8add0d7e26a456f8ac3145629c4053849b0dea011c1c88a7d07363d2a023c2c509ae21ec43f88ad10922134429829d02661254023874880432b5c40582b900523b1c02440038b92409c56b91731cb23ce48bf8003006e0e7c0d38021097e01441e2855304a20bec0a34051a2fe202c56f80499352))) (q (ReplayFast.packedGroup 6 0x1402e4051800a0144037806700a100ce0148033001d01be5e0803b1615019e0028027145d017602e8a4a80c30d8c073840d000204ca02ec00500ba0f1c08e8ae080bb001454f405b800a2c22028c005142501262eb8029022d00fe0248a40807b01240df40278052009a002c03d000a07945ea8a46807b2f74002ca9b0052001401e8051004100f60028ec7189d0016241805b055a016c00285f5007a25cc014826b1596175c6218f63007e022409c8be1017e1804490897715ae2cac56e405b821e016601d8c4e80af00ec4d4403d92e600a401e85f5000a015c01d8097007e2b2c0768be10bae2b741c983090f9e25fc43686010136022202bc03d00ae28640f4805880af00f4156803d000a016c02b80a700f608b406182db209a030c04f815712ea093c3de8029132226840d18b47133647a456581310152268c14a899e80b70ab42074059855a265a02bc97315ad00f64b9810f007605a4014803b039a00f45188a451326030c15e809f1f5605d201ec029007607342da85db03c626544d38157018625fc04f886d1f5612ec07f810c807700a44348020805317dc01d802901ea015c405803d074200a401d83ed078e078c1ed4057870600a601d8059005200ec01e81e307ba00e612c8a46805300ec014904d0072016c0ef84ef00ad00e601d8039062607a409b405b807226e202bc039138d011e02f8196807700ec40585f7008e0fec02b805d129e07a402d405d8076011c02e81e300ad016e581881f15f1015e01c8348808f00ec2418382807b00e44d4403b92e6202c0fd8be9007300e41ef803b09060e0c01cc03b007200f40b780e4807b0f744b9803b807217dc01d80f50442011c40b8be3007a011c40b803b0072006c5f14047807617dc07a822100722ecc02b803d8ba21f044b1847f016a016a01dc03b007a00e440580ef03d607940238b1f129e2bfa01ec80b00ae00f407780ad0242034436f836703a604a202bc039040500f65d9803980ce015c01e8039043e0ab4030406780ae00e401e8bd5090602dc0ef831480c3077c1ed4057807a00e454d881f102e07ac0f280b117aa2c1201ec03d00ae13bc01c810e80af015c01c813700c2077c1834061855a00f202bc973007b00f401c802980522a6a01ec03d03ca00f40ef803915f100f601e8039069e098a01ec039010a274c0ef80bc807300e401e805702460f7a02bc03b007b202c01c852d00ae048c2778fb705460f0c01e80fc80af015c02cc0d91535015e104803980720c3c4058baf068600e61ee827b01dd00ce0108057014d009e8dd80208023004415680210bee009c0528a3503ca29da013c021000a03dc030813d0172032405340118042072c01083e9002201c45fc401187d2009c2fb8839004206fc063852d15ba00cc0b381610466291c0b2813b01020042019c2e90bee1e345f0857d06123d3a013c02123760fa2010c01b159600cc033802114fa01fc04a4021956e00cc04a8067004e00e402c85db003601bc0108ad714ba02ac5f0897906820fca019c00f14fa2adc02c8039020e025402c85db003601bc0108ad714e2297406180ab013e12ec5f0402180de0e4c0108139012a01642ed801b17b203145f083090d361f3c0a9897f006621b48b58ac080df008456e4039804e25cc04a402780362b2c2fb802100de20d404a8059020e0c5c0078a7d00b217dc0108835012a0c5c55b8a71077a00e4059802680df01bc072407f8256029a037c09500ce028c10d80a714fa0164010809500ce028c10d80a7003601fc1df806e8147019c007807f14fa00e601c805901d2008400781a5003601bc5ec8adf15ba29c452e83190f7e0dd41c9847a80df00e42d785f70f1a2f842be806f06123d3203fc06705520252033c10700b1008604a848300362b2c56f80950042016408382a9217e029c1d090bd068a29f408d8a8a80432adc02c8021020e42fc53883bd004f2b7c56b806714b9008604a80590036077c57a800f004229e450d803d00fd008604a882f07e20d1416783c3075e2bd4007848300b2071c00d802114da05140138acf150e16cc85f841d231600f43df82d914b21dc40a98abd071e093c5f0858c804301640e3801b012a0b3c1e1819915ea003c24181df105e00e42d780a31dd600f401040e580362b2a04ac23300b30a6402c407f84f60b3c41783c3014501665238ec700fe02545ea8058817f2abc08b8ab880b3032c02c800f003617dc5f0857d10721e341ae8f4e80b3003c02c409597aa006c07c800f0bee02542fd8bd70afa0d6410c80390b5e3ca203fca4700fe0ab45ea801b01ca02fc48984d30129040652881eb142d03e654a81eb144902fe51181eb152501fe5238ec700fd02e650d81eb14ed01fe03f897300fe304400d8bd901722f5451c8a3d146229045198a49017e049404f8303155102e61308a4680ff0a6405c807f148e006c072407f8036301407c8bd705a201fa072c5cf02ca01fc163819106ce042c0e0409581ca025205cc0b905322f64072cc0501f2305205ccbd90172039455484cd054d039607281eb1526133454840e59446133451040b997b20a6404ac0e50036301408081eb1522080c5da80b90c02247c7b58bd70129040660280e5003628bc5128a21143e17642b38601123e3dac5eb8100824b175c09240538b96014a0a3c5bb0401) (q (ReplayFast.packedGroup 6 0x1794031826709ee0b8200ac00f0006171400a85e51fae11fc09a84c704ca3dfa00ac003001e17140058fd68027038454d400d8076003a000c00f0002202c2b74005800a003a005c5c5204e202c23f85e5016a044c01f85a08013171400c8113003d001e00780030c2a000c2e2880b001a4114004857f182a000c4158adf001a1714822880b00120144064809f000e17844198ad71062001406f813501f6297400586c1014229ca005c5e100160074025400b8bc201340128a70801317943c98001001606ac00480550d6a04fc48e806300a5002e00b85e50b4e00cc2788054800f20cc003800a801b20cc00385ab148e076c0028a2a801716ac5234007801e001400185c50bca41140098007001a3b1c0cc804f006e148c7ec833705ea00847528105029a46940058184801b001c00185c522da2b7c30a880b0bca004c822800515ae2b2c01385dd001a11bc01686b5012200840ff827308ba3f6404f8015145a297c00ec0bb14e500562ee804d14e2229c52e400d8b8a00dc2918039004607fc00a8040800f00340138003005217148b686151016411400080571352000c30a880b000200741c0839d0b8a45b425f832904fa109c0678093094a07fc148835311fe0f2c0788d711c4a381c0ae8e4b000e379a014c003078a0944006803d06510036001847f0bca17140068199078e050a006c003001a009c00280291352049c01b839d167100a61e186151016179400985c5208a45b40d4846f03123b1c4258045005615fc17080311fb2033c0488028805717942e28793080a13e47ec83630c4618a40bd400d804e000c2e2805f00560034022814f0336065c1e18eb3109611ac0178fd88057017c0469137006a3f62013c003055a0b4c0cc83c3233a127c01380010056011c0d580488057171409f814100ca16842f2847f03562d32013c005055a0664747802700061714015904500a2020c2d081ab029e01141b78b3880af17942e28f7f004611741b140519fae0cdc8398140807f000419a403d8e423f6c0ff403b8ff2000a01cca75219500de2c580d305c500ce16985c50a4e24748228615008a0ce4419811f006200fc1b14007887e001a015c57900761002013c58b1e310016019872705ce000c79c8153000a17242f280130056185440585e5002611fc3fc8f631cb2031c79c80370b920e7c8bf81a700020114289814b0afe0a341888027020629d47c7803906c500ae08987931596000c30a880b0ff2158c7b18add14ba291c56185bb072e1b0427584e100561bd453e852703fe01a44ef40339f522b5a018c5070675006e0d6836f0079006611e880b00021dbc2f285c9034e006423f801b003d006623f8333003d005e04583bf200215e43979191002e018c20589170a79005e00b825701f6247412f401780060064397804f1dfa005a00cc09d0a6e16842098018802f066400b81ab225613c41be8044802f170c028883310160f148ce8017013a46440188957003206ac0b1814b00660a8402b85210af2000402240578a2e1fe2019c09d078a255c0188019035601444058032802f419c01b805707e6036c00b807302d9015e1e280f3044a0ac2028c3c507da0dac1f880fb01c64642027c355078a0f9c1b58176809728b443480028093053c022c5c508fe0f8a021c72f001d00fe22e857e8077164c46240398e5e044c20a402388fe179448e8023098d00b62e2802d0a4500ce2f287930ff211fc80589bd000202ba014c5e50b861e4c0ff827300420182013c747051a01a40ff40218c3e27f2005c1ab004203cc00585a1000500860d5802102220b5c1f24021801a002435a836d034e034c47d8463004201dc00486b508da023a010c8331e81003600581c306fe0db400486b50fc90016002804500050016156802106c21c1c013800d073e026c2f9812f000a06f2013cf630005003601082ad078e0e7c00684691dee0bb42c34021878e43dc0c4818d051a000a002c3c700962702001c005000500462bb8010803f08f4405876f0bd217240d3847f003e00042bf82e10a263f5c0e080cd0266075200fc47f0b92007c0278eb703aa0374036893b0381006e107831106ce11a440440118bc644f2007cad3000b00a400781eb03ca00e40108005076a009c50a801111aa3dac03a80c08023003c0f5802703ca285401c8011144a0ff450c8033143647a41968a1d005200841eb807901320404161801b1451009e01480390042071401c8029004206b41b781bf0022003c0f2803e800b004401480390042003c0f281eb000a28bc5258acf004e07640df804323d22b8453f8153158e2a3c1938146802300a401c800f03ca0044523403997ba003a00dc0c90dc607cc09e8b2701d60eea007c01b00fa0a94007401b8476003e007801b02d6310a00dcaf9001f003c54d8ec700b1003e54d8039001e026c02c400f8076003c6278057010e0f1c00d8acb073e01240358ac2801f003c06581e3133100e602d805100722c1c02d8051007217dc76084ef204900e656e81e300722a6a028c05b0212014402e840f02122a740e68ad903ae04240e68097078e0e7c04d810915960734014813901ae01ac16e405d80b6413402e805b04b6312a02ec05b00a22be40848be9025a2a6400285f70232045202dca2b00b6017401d89aa80bb2a7402dc0271351014602d805103c6) (ReplayFast.packedGroup 3 0x1800b000200440034001801a0014009857f001206a400083611d86003a009c00b0086001e002800680131f6c0074005800a000c0048a46800b003c0e38005203500060088001002611fc2a2800c801f002c4d44007800e0caa004c009001d0046008800e80271714007400d8ff2003a005c00f0006171400581ad018e0dbc0a0800d1fae005c3fc400d8036000a005c00f000600340a0800b001a001c0c88012801b0054001800d08d6119400785c51fae04d448e4015801e000c2e2800d002a1cbc0058050802b000c00a800d0002005e00785c50bca005c48e813501aa0b840284017801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40833 : (runProg 6 (evenMask 217) (s40833,get4 s40833 0) p40833).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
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
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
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
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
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
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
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
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6621 := (m.poolC false [39, 58] [12] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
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
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h20 h60 h76 h80 h88 h103 h104 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4109 u12 12) u60 60) u76 76) u124 124)
  have u81 := (R (R (R (R Z4110 u12 12) u60 60) u76 76) u124 124)
  have u33 := (R (R (R (R Z4111 u12 12) u60 60) u76 76) u124 124)
  have u97 := (R (R (R (R Z4112 u12 12) u60 60) u76 76) u124 124)
  have u84 := (R (R (R (R (R Z4949 u12 12) u20 20) u60 60) u76 76) u124 124)
  have good : Claims4 f s40833 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3258,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z907 u17 17) u20 20),(R (R Z4865 u60 60) u124 124),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1749,Z5960,Z1749,Z1749⟩,⟨Z2456,Z6590,Z2456,Z2456⟩⟩,⟨⟨(R u84 Z173 84),Z3458,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z1144 u88 88),(R (R Z4991 u12 12) u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z1906 109),Z6108,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2616 113),(R Z6822 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3696,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1348,(R (R Z5184 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2152,Z6268,Z2152,Z2152⟩,⟨Z2809,(R Z7544 u104 104),Z2809,Z2809⟩⟩,⟨⟨(R Z533 u12 12),Z3879,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1497 93),Z5591,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6460 u88 88),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z2982⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3292,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z962 u17 17),(R (R Z4911 u12 12) u76 76),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z1789 u33 33),(R Z5998 u104 104),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2507 113),(R Z6621 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z255,Z3505,Z255,Z255⟩,⟨Z1173,(R (R Z5012 u12 12) u76 76),Z1173,Z1173⟩,⟨Z1967,Z6144,Z1967,Z1967⟩,⟨(R u84 Z2673 84),(R Z6979 u88 88),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z365,Z3759,Z365,Z365⟩,⟨Z1380,(R (R Z5307 u60 60) u124 124),Z1380,Z1380⟩,⟨Z2183,Z6362,Z2183,Z2183⟩,⟨(R u103 Z2832 103),(R Z7680 u88 88),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z618,(R (R Z4742 u12 12) u76 76),Z618,Z618⟩,⟨(R u93 Z1530 93),(R (R Z5702 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2321 109),(R Z6488 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3023 u60 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3318,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1035 84),(R (R Z4931 u12 12) u76 76),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1825,Z6030,Z1825,Z1825⟩,⟨(R u49 Z2532 49),Z6658,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z285,Z3575,Z285,Z285⟩,⟨Z1209,(R (R Z5038 u12 12) u76 76),Z1209,Z1209⟩,⟨(R (R u103 Z2024 103) u104 104),Z6184,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2749,(R Z7116 u88 88),Z2749,Z2749⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z3813,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1411,(R (R Z5451 u60 60) u124 124),Z1411,Z1411⟩,⟨Z2220,Z6394,Z2220,Z2220⟩,⟨Z2857,Z7789,Z2857,Z2857⟩⟩,⟨⟨(R Z720 u80 80),Z4774,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1569 29),Z5752,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2339 45),Z6524,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3357,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1101,(R (R Z4965 u12 12) u76 76),Z1101,Z1101⟩,⟨Z1848,(R Z6070 u104 104),Z1848,Z1848⟩,⟨(R u49 Z2579 49),Z6688,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z308,Z3635,Z308,Z308⟩,⟨(R u93 Z1292 93),(R (R Z5056 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2053 u39 39),Z6224,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2775,(R Z7372 u104 104),Z2775,Z2775⟩⟩,⟨⟨Z492,Z3849,Z492,Z492⟩,⟨(R u29 Z1474 29),Z5521,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2241,Z6428,Z2241,Z2241⟩,(R u49 Z2895 49)⟩,⟨⟨(R u16 Z785 16),Z4817,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1628,(R (R Z5854 u60 60) u124 124),Z1628,Z1628⟩,⟨(R u45 Z2398 45),Z6558,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3205⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3263,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z923 84),Z4890,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1753,Z5974,Z1753,Z1753⟩,⟨(R Z2484 u80 80),Z6598,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u84 Z183 84),Z3470,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1148,(R (R Z4997 u12 12) u76 76),Z1148,Z1148⟩,⟨Z1925,Z6120,Z1925,Z1925⟩,⟨(R Z2649 u60 60),(R Z6858 u104 104),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z353,Z3719,Z353,Z353⟩,⟨Z1355,(R (R Z5191 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2166,Z6276,Z2166,Z2166⟩,⟨Z2815,(R Z7605 u104 104),Z2815,Z2815⟩⟩,⟨⟨Z550,Z3883,Z550,Z550⟩,⟨(R u29 Z1502 29),(R (R Z5605 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2303 45),(R Z6468 u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z2993 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3299,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z970 84),(R (R Z4917 u12 12) u76 76),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u103 Z1798 103),Z6006,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2515 113),(R Z6628 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z263,Z3530,Z263,Z263⟩,⟨Z1191,(R (R (R (R Z5018 u12 12) u60 60) u76 76) u124 124),Z1191,Z1191⟩,⟨(R Z1972 u104 104),Z6152,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2705,(R Z7010 u104 104),Z2705,Z2705⟩⟩,⟨⟨Z369,Z3767,Z369,Z369⟩,⟨Z1395,Z5421,Z1395,Z1395⟩,⟨Z2187,(R Z6370 u104 104),Z2187,Z2187⟩,⟨Z2841,Z7716,Z2841,Z2841⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R (R Z4748 u12 12) u60 60) u76 76) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1534 93),Z5721,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2325 109),Z6496,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3041⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3324,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R Z4935 u12 12) u76 76),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1829,Z6040,Z1829,Z1829⟩,⟨(R u113 Z2552 113),Z6666,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z289,Z3586,Z289,Z289⟩,⟨Z1216,(R (R Z5042 u12 12) u76 76),Z1216,Z1216⟩,⟨(R (R u103 Z2028 103) u104 104),Z6194,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2756,(R Z7147 u104 104),Z2756,Z2756⟩⟩,⟨⟨(R u65 Z440 65),Z3822,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1435 u20 20) u60 60),Z5469,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2224,(R Z6402 u88 88),Z2224,Z2224⟩,⟨Z2863,(R Z7811 u104 104),Z2863,Z2863⟩⟩,⟨⟨(R u16 Z729 16),Z4799,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1583 93),(R (R Z5771 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2359 109),Z6534,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3382,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1111,(R (R Z4970 u12 12) u76 76),Z1111,Z1111⟩,⟨Z1858,Z6078,Z1858,Z1858⟩,⟨(R u49 Z2589 49),Z6696,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z325 u39 39),Z3644,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1307,Z5089,Z1307,Z1307⟩,⟨Z2083,Z6240,Z2083,Z2083⟩,⟨Z2781,Z7393,Z2781,Z2781⟩⟩,⟨⟨Z504,Z3855,Z504,Z504⟩,⟨(R u93 Z1485 93),Z5528,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2253,Z6436,Z2253,Z2253⟩,(R u113 Z2933 113)⟩,⟨⟨(R u16 Z792 16),Z4829,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R Z1654 u88 88),(R (R Z5866 u60 60) u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u109 Z2412 109),Z6566,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3209⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3268,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z927,(R (R Z4901 u60 60) u124 124),Z927,Z927⟩,⟨(R Z1760 u97 97),(R Z5982 u88 88),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2490 49),(R Z6606 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3491,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1156,(R (R Z5002 u12 12) u76 76),Z1156,Z1156⟩,⟨Z1940,Z6128,Z1940,Z1940⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z6889 u88 88),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z357,Z3729,Z357,Z357⟩,⟨Z1359,Z5247,Z1359,Z1359⟩,⟨Z2174,Z6288,Z2174,Z2174⟩,⟨Z2820,(R Z7645 u88 88),Z2820,Z2820⟩⟩,⟨⟨Z557,(R (R Z4733 u12 12) u76 76),Z557,Z557⟩,⟨(R u29 Z1506 29),(R (R Z5635 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2313 109),(R Z6474 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z2997⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3306,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1018 84),(R (R Z4922 u12 12) u76 76),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1815 u97 97),Z6014,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2524 49),Z6636,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z273,Z3545,Z273,Z273⟩,⟨(R Z1195 u88 88),(R (R Z5023 u12 12) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1976 u104 104),Z6160,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2720 113),Z7030,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 Z373 16),Z3793,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1403,Z5432,Z1403,Z1403⟩,⟨Z2198,Z6378,Z2198,Z2198⟩,⟨Z2846,(R Z7741 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R u16 Z682 16),Z4753,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1554 29),(R (R Z5735 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2330 45),(R Z6504 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3047 u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3333,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1070 93),(R (R Z4955 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1833,Z6052,Z1833,Z1833⟩,⟨(R u113 Z2556 113),Z6674,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z293,Z3596,Z293,Z293⟩,⟨(R Z1223 u20 20),(R (R Z5047 u12 12) u76 76),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2043,(R Z6202 u104 104),Z2043,Z2043⟩,⟨Z2763,Z7165,Z2763,Z2763⟩⟩,⟨⟨Z455,Z3826,Z455,Z455⟩,⟨Z1440,Z5477,Z1440,Z1440⟩,⟨Z2232,Z6412,Z2232,Z2232⟩,⟨Z2871,Z7832,Z2871,Z2871⟩⟩,⟨⟨(R Z771 u80 80),Z4804,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1593 93),(R (R Z5787 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2363 109),Z6542,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3182⟩⟩,⟨⟨⟨Z141,Z3422,Z141,Z141⟩,⟨Z1119,(R (R (R (R Z4976 u12 12) u60 60) u76 76) u124 124),Z1119,Z1119⟩,⟨(R Z1865 u104 104),Z6086,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2602 113),Z6708,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z331,Z3651,Z331,Z331⟩,⟨Z1323,Z5103,Z1323,Z1323⟩,⟨(R u109 Z2116 109),(R Z6248 u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2785,(R Z7514 u104 104),Z2785,Z2785⟩⟩,⟨⟨(R Z508 u76 76),Z3866,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1489 93),Z5542,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2268 u12 12) u60 60),Z6444,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,Z2946⟩,⟨⟨(R u16 (R Z799 u12 12) 16),Z4849,(R u16 (R Z799 u12 12) 16),(R u16 (R Z799 u12 12) 16)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5872 u60 60) u124 124),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6574,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3234⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3278,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z957 u17 17) u20 20),(R (R Z4907 u12 12) u76 76),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1765,Z5990,Z1765,Z1765⟩,⟨(R u49 Z2496 49),(R Z6614 u104 104),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3498,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1167,(R (R Z5008 u12 12) u76 76),Z1167,Z1167⟩,⟨Z1949,Z6136,Z1949,Z1949⟩,⟨(R u84 Z2664 84),(R (R Z6974 u88 88) u104 104),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u16 Z361 16),Z3739,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1368,Z5272,Z1368,Z1368⟩,⟨Z2178,(R Z6354 u88 88),Z2178,Z2178⟩,⟨(R u103 Z2827 103),(R (R Z7664 u88 88) u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4738 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1510 29),Z5666,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2317 109),(R Z6482 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3018⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3313 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1025 84),(R (R Z4926 u12 12) u76 76),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1821,Z6022,Z1821,Z1821⟩,⟨(R u49 Z2528 49),Z6648,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z281,Z3563,Z281,Z281⟩,⟨(R Z1199 u88 88),(R (R Z5027 u12 12) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2020 103),Z6172,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2742,(R Z7099 u104 104),Z2742,Z2742⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3799,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1407,Z5438,Z1407,Z1407⟩,⟨Z2212,Z6386,Z2212,Z2212⟩,⟨Z2852,Z7761,Z2852,Z2852⟩⟩,⟨⟨Z716,(R (R Z4765 u60 60) u124 124),Z716,Z716⟩,⟨(R u29 Z1565 29),(R (R Z5744 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2334 45),Z6512,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3051⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3351,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1083 93),(R (R Z4960 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1837,Z6062,Z1837,Z1837⟩,⟨Z2575,Z6681,Z2575,Z2575⟩⟩,⟨⟨Z297,Z3619,Z297,Z297⟩,⟨(R u29 Z1255 29),(R (R Z5052 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2047,Z6212,Z2047,Z2047⟩,⟨Z2771,Z7285,Z2771,Z2771⟩⟩,⟨⟨Z478,Z3842,Z478,Z478⟩,⟨(R (R Z1462 u76 76) u124 124),Z5501,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2237,(R Z6420 u104 104),Z2237,Z2237⟩,⟨(R (R Z2890 u88 88) u104 104),Z7847,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z776,Z4811,Z776,Z776⟩,⟨Z1617,(R (R Z5811 u60 60) u124 124),Z1617,Z1617⟩,⟨(R u45 Z2385 45),Z6550,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3198⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3430,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1140,(R (R Z4985 u12 12) u76 76),Z1140,Z1140⟩,⟨(R Z1869 u104 104),Z6094,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2612 113),(R Z6723 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3689,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1336,(R (R Z5145 u60 60) u124 124),Z1336,Z1336⟩,⟨(R Z2133 u97 97),Z6258,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2792,(R Z7540 u104 104),Z2792,Z2792⟩⟩,⟨⟨Z512,Z3875,Z512,Z512⟩,⟨(R u93 Z1493 93),Z5568,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2279,(R Z6452 u88 88),Z2279,Z2279⟩,(R Z2968 u60 60)⟩,⟨⟨Z901,Z4858,Z901,Z901⟩,⟨(R Z1734 u33 33),Z5935,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨Z2452,Z6582,Z2452,Z2452⟩,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3259,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z920 84),Z4872,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1750,Z5962,Z1750,Z1750⟩,⟨Z2473,Z6592,Z2473,Z2473⟩⟩,⟨⟨Z174,Z3460,Z174,Z174⟩,⟨(R Z1145 u88 88),(R (R Z4992 u12 12) u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6114,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2617 113),Z6841,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3710,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1349,(R (R Z5187 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2156,Z6270,Z2156,Z2156⟩,⟨(R Z2810 u39 39),(R Z7545 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z534 u12 12),Z3880,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1498 93),Z5592,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2294 u76 76) u124 124),(R (R Z6462 u88 88) u104 104),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,Z2989⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3293,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z967 84),(R (R Z4912 u12 12) u76 76),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R (R Z1791 u33 33) u39 39),(R Z6000 u104 104),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u113 Z2508 113),(R Z6622 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z256,Z3506,Z256,Z256⟩,⟨Z1186,(R (R Z5015 u12 12) u76 76),Z1186,Z1186⟩,⟨Z1968,Z6146,Z1968,Z1968⟩,⟨(R Z2675 u124 124),Z6987,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z366,Z3762,Z366,Z366⟩,⟨Z1383,(R (R Z5310 u60 60) u124 124),Z1383,Z1383⟩,⟨Z2184,Z6364,Z2184,Z2184⟩,⟨(R u103 Z2833 103),Z7694,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4744 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1531 93),(R (R Z5705 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2322 109),(R Z6490 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3024 u60 60)⟩⟩,⟨⟨⟨Z87,Z3319,Z87,Z87⟩,⟨(R (R u84 Z1036 84) u88 88),(R (R Z4932 u12 12) u76 76),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1826,Z6034,Z1826,Z1826⟩,⟨(R u113 Z2549 113),Z6660,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z286,Z3581,Z286,Z286⟩,⟨Z1210,(R (R (R (R Z5039 u12 12) u60 60) u76 76) u124 124),Z1210,Z1210⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6186 u88 88),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2750,(R Z7137 u104 104),Z2750,Z2750⟩⟩,⟨⟨Z406,Z3816,Z406,Z406⟩,⟨Z1412,Z5455,Z1412,Z1412⟩,⟨Z2221,Z6396,Z2221,Z2221⟩,⟨Z2858,(R Z7799 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R Z721 u80 80),Z4775,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1580 93),Z5757,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2356 109),Z6528,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3359,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1106,(R (R Z4967 u12 12) u76 76),Z1106,Z1106⟩,⟨Z1852,(R Z6072 u104 104),Z1852,Z1852⟩,⟨(R u49 Z2586 49),Z6690,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z314,Z3639,Z314,Z314⟩,⟨(R u93 Z1293 93),Z5062,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2054 u39 39),Z6228,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2776,(R Z7375 u104 104),Z2776,Z2776⟩⟩,⟨⟨Z495,Z3850,Z495,Z495⟩,⟨(R u29 Z1477 29),Z5522,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2242,Z6430,Z2242,Z2242⟩,(R u113 Z2921 113)⟩,⟨⟨(R u16 Z786 16),Z4821,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1639,(R (R Z5861 u60 60) u124 124),Z1639,Z1639⟩,⟨(R u109 Z2409 109),Z6560,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3206⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3264,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u84 Z924 84),(R (R Z4895 u60 60) u124 124),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1754,Z5976,Z1754,Z1754⟩,⟨(R (R Z2485 u80 80) u104 104),Z6600,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨(R u84 Z186 84),Z3471,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1152,(R (R (R (R Z4999 u12 12) u60 60) u76 76) u124 124),Z1152,Z1152⟩,⟨Z1935,(R Z6122 u88 88),Z1935,Z1935⟩,⟨(R (R Z2650 u20 20) u60 60),(R Z6861 u104 104),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z354,Z3722,Z354,Z354⟩,⟨Z1356,Z5192,Z1356,Z1356⟩,⟨Z2170,Z6278,Z2170,Z2170⟩,⟨(R u103 Z2816 103),(R Z7607 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z551,Z3884,Z551,Z551⟩,⟨(R u29 Z1503 29),Z5608,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2305 45),(R Z6470 u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R Z2994 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3300,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z972 84),(R (R (R (R Z4918 u12 12) u60 60) u76 76) u124 124),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1799,Z6008,Z1799,Z1799⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6630,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z267,Z3531,Z267,Z267⟩,⟨Z1192,(R (R Z5019 u12 12) u76 76),Z1192,Z1192⟩,⟨(R Z1973 u104 104),Z6154,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2708 113),(R Z7011 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3773,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1396,Z5422,Z1396,Z1396⟩,⟨Z2188,(R Z6372 u104 104),Z2188,Z2188⟩,⟨Z2843,Z7720,Z2843,Z2843⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4749 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1535 93),(R (R Z5722 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2326 109),Z6498,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3042⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3326,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R Z4936 u12 12) u76 76),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1830,Z6046,Z1830,Z1830⟩,⟨(R u113 Z2553 113),Z6668,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z290,Z3589,Z290,Z290⟩,⟨Z1217,(R (R (R (R Z5044 u12 12) u60 60) u76 76) u124 124),Z1217,Z1217⟩,⟨(R u103 Z2029 103),Z6196,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2757,(R Z7149 u104 104),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z441 65),Z3823,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R Z5470 u60 60) u124 124),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨Z2225,(R Z6404 u88 88),Z2225,Z2225⟩,⟨Z2864,Z7825,Z2864,Z2864⟩⟩,⟨⟨Z750,Z4800,Z750,Z750⟩,⟨(R u93 Z1590 93),(R (R Z5776 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2360 109),Z6536,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3169⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3385,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1114,(R (R Z4972 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1859,Z6080,Z1859,Z1859⟩,⟨(R u49 Z2590 49),Z6698,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z328,Z3645,Z328,Z328⟩,⟨Z1309,Z5092,Z1309,Z1309⟩,⟨(R u45 Z2084 45),Z6242,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2782,Z7397,Z2782,Z2782⟩⟩,⟨⟨Z505,Z3856,Z505,Z505⟩,⟨(R u93 Z1486 93),(R (R Z5529 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2265 u12 12) u60 60),Z6438,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u16 Z793 16),Z4831,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R Z1655 u80 80),(R (R Z5867 u60 60) u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6568,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3272,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z934 u81 81),(R (R Z4902 u60 60) u124 124),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1761 u97 97),(R Z5984 u88 88),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2491 49),(R Z6608 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3493,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1158,(R (R Z5003 u12 12) u76 76),Z1158,Z1158⟩,⟨Z1943,Z6130,Z1943,Z1943⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z6909 u104 104),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u16 Z358 16),Z3730,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1360,(R (R Z5255 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2175,Z6292,Z2175,Z2175⟩,⟨(R u103 Z2821 103),(R (R Z7652 u88 88) u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z558,(R (R Z4734 u12 12) u76 76),Z558,Z558⟩,⟨(R u29 Z1507 29),(R (R Z5650 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2314 109),(R Z6476 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z2998 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3310,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1019 84),(R (R Z4923 u12 12) u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1818,Z6016,Z1818,Z1818⟩,⟨(R u49 Z2525 49),Z6638,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z275,Z3546,Z275,Z275⟩,⟨(R Z1196 u88 88),(R (R Z5024 u12 12) u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2015 103),Z6162,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2731,(R Z7060 u104 104),Z2731,Z2731⟩⟩,⟨⟨Z376,Z3794,Z376,Z376⟩,⟨Z1404,Z5433,Z1404,Z1404⟩,⟨Z2199,Z6380,Z2199,Z2199⟩,⟨Z2847,(R Z7743 u104 104),Z2847,Z2847⟩⟩,⟨⟨Z696,Z4757,Z696,Z696⟩,⟨(R u29 Z1555 29),(R (R Z5740 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2331 45),Z6506,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3048 u124 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3335,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1076 93),(R (R Z4956 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1834,(R Z6054 u88 88),Z1834,Z1834⟩,⟨(R u113 Z2557 113),Z6676,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z294,Z3613,Z294,Z294⟩,⟨(R Z1224 u20 20),(R (R (R (R Z5048 u12 12) u60 60) u76 76) u124 124),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2044,(R Z6204 u104 104),Z2044,Z2044⟩,⟨Z2764,(R Z7207 u104 104),Z2764,Z2764⟩⟩,⟨⟨Z459,Z3827,Z459,Z459⟩,⟨(R u84 Z1441 84),(R (R Z5478 u60 60) u124 124),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2233,Z6414,Z2233,Z2233⟩,⟨Z2877,Z7835,Z2877,Z2877⟩⟩,⟨⟨(R Z772 u80 80),Z4806,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1594 93),Z5800,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2364 109),Z6544,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3183⟩⟩,⟨⟨⟨Z148,Z3424,Z148,Z148⟩,⟨Z1121,(R (R Z4977 u12 12) u76 76),Z1121,Z1121⟩,⟨(R Z1866 u104 104),Z6088,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2603 113),Z6710,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z332,Z3672,Z332,Z332⟩,⟨Z1327,(R (R Z5112 u60 60) u124 124),Z1327,Z1327⟩,⟨(R u109 Z2121 109),Z6252,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2786,(R Z7523 u104 104),Z2786,Z2786⟩⟩,⟨⟨(R Z509 u76 76),Z3868,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1490 93),(R (R Z5548 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2269,Z6446,Z2269,Z2269⟩,Z2953⟩,⟨⟨(R u16 (R Z802 u12 12) 16),Z4854,(R u16 (R Z802 u12 12) 16),(R u16 (R Z802 u12 12) 16)⟩,⟨Z1712,Z5879,Z1712,Z1712⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6576,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3235⟩⟩⟩,⟨⟨⟨⟨Z35,Z3279,Z35,Z35⟩,⟨(R (R Z958 u17 17) u20 20),(R (R Z4908 u12 12) u76 76),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R (R Z1786 u33 33) u39 39),Z5992,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u49 Z2499 49),(R Z6616 u104 104),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3500,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1170,(R (R (R (R Z5009 u12 12) u60 60) u76 76) u124 124),Z1170,Z1170⟩,⟨Z1950,(R Z6138 u104 104),Z1950,Z1950⟩,⟨Z2666,(R Z6975 u88 88),Z2666,Z2666⟩⟩,⟨⟨(R u16 Z362 16),Z3741,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1369,(R (R Z5282 u60 60) u124 124),Z1369,Z1369⟩,⟨Z2179,(R Z6356 u88 88),Z2179,Z2179⟩,⟨Z2828,(R (R Z7665 u88 88) u104 104),Z2828,Z2828⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4739 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1527 93),(R (R Z5669 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2318 109),(R Z6484 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3020 u60 60)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3315 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1029 84),(R (R Z4927 u12 12) u76 76),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1822,Z6024,Z1822,Z1822⟩,⟨(R u49 Z2529 49),Z6652,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z282,Z3564,Z282,Z282⟩,⟨Z1203,(R (R Z5028 u12 12) u76 76),Z1203,Z1203⟩,⟨(R u103 Z2021 103),Z6178,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2743,(R (R Z7110 u88 88) u104 104),Z2743,Z2743⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3800,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1408,Z5439,Z1408,Z1408⟩,⟨Z2217,Z6388,Z2217,Z2217⟩,⟨Z2853,Z7762,Z2853,Z2853⟩⟩,⟨⟨Z717,Z4767,Z717,Z717⟩,⟨(R u29 Z1566 29),(R (R Z5747 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2335 45),Z6514,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3105⟩⟩,⟨⟨⟨Z113,Z3352,Z113,Z113⟩,⟨(R Z1091 u81 81),(R (R Z4962 u12 12) u76 76),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1838,Z6064,Z1838,Z1838⟩,⟨(R u49 Z2576 49),Z6682,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z298,Z3620,Z298,Z298⟩,⟨(R u93 Z1281 93),(R (R Z5053 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2049,Z6214,Z2049,Z2049⟩,⟨Z2772,Z7286,Z2772,Z2772⟩⟩,⟨⟨(R Z481 u12 12),Z3843,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u29 Z1468 29),(R (R Z5503 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2238,Z6422,Z2238,Z2238⟩,⟨(R (R Z2891 u88 88) u104 104),Z7848,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u16 Z779 16),Z4814,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u16 Z1623 16),(R (R Z5814 u60 60) u124 124),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u45 Z2386 45),Z6552,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3199⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3451,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1141,(R (R Z4986 u12 12) u76 76),Z1141,Z1141⟩,⟨(R Z1870 u104 104),Z6098,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2613 113),Z6746,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3690,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1344,Z5148,Z1344,Z1344⟩,⟨Z2136,Z6260,Z2136,Z2136⟩,⟨Z2796,(R Z7541 u104 104),Z2796,Z2796⟩⟩,⟨⟨Z524,Z3876,Z524,Z524⟩,⟨(R u93 Z1494 93),(R (R Z5574 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2289 u124 124),(R Z6454 u88 88),(R Z2289 u124 124),(R Z2289 u124 124)⟩,(R Z2970 u60 60)⟩,⟨⟨(R (R Z904 u17 17) u20 20),Z4859,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R Z1735 u33 33),Z5954,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u16 Z2453 16),Z6584,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3260,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z921 84),Z4874,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1751,Z5966,Z1751,Z1751⟩,⟨(R Z2482 u104 104),Z6594,(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨(R u84 Z177 84),Z3462,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1146,(R (R Z4993 u12 12) u76 76),Z1146,Z1146⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6116,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2626,Z6849,Z2626,Z2626⟩⟩,⟨⟨(R u103 Z346 103),Z3713,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1353,Z5189,Z1353,Z1353⟩,⟨Z2159,Z6272,Z2159,Z2159⟩,⟨(R Z2811 u39 39),Z7552,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R Z536 u12 12),Z3881,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1499 93),Z5594,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2297 45),(R (R Z6464 u88 88) u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z2990⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3294,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z968 84),(R (R Z4915 u12 12) u76 76),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u103 Z1796 103),Z6002,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2511 113),(R Z6624 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z261,Z3527,Z261,Z261⟩,⟨Z1187,(R (R Z5016 u12 12) u76 76),Z1187,Z1187⟩,⟨Z1969,Z6148,Z1969,Z1969⟩,⟨Z2681,(R Z7001 u104 104),Z2681,Z2681⟩⟩,⟨⟨(R u16 Z367 16),Z3763,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1392,(R (R Z5311 u60 60) u124 124),Z1392,Z1392⟩,⟨Z2185,Z6366,Z2185,Z2185⟩,⟨Z2835,(R Z7708 u104 104),Z2835,Z2835⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4746 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1532 93),(R (R Z5706 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2323 109),(R Z6492 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3037⟩⟩,⟨⟨⟨Z88,Z3320,Z88,Z88⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R Z4933 u12 12) u76 76),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1827,Z6036,Z1827,Z1827⟩,⟨(R u113 Z2550 113),Z6662,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z287,Z3582,Z287,Z287⟩,⟨Z1211,(R (R Z5040 u12 12) u76 76),Z1211,Z1211⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6188 u88 88),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2754,(R Z7145 u104 104),Z2754,Z2754⟩⟩,⟨⟨(R u1 Z408 1),Z3818,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1413,Z5464,Z1413,Z1413⟩,⟨Z2222,Z6398,Z2222,Z2222⟩,⟨Z2859,(R Z7809 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z722,Z4779,Z722,Z722⟩,⟨(R u93 Z1581 93),(R (R Z5758 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2357 109),Z6530,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3373,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1107,(R (R Z4968 u12 12) u76 76),Z1107,Z1107⟩,⟨Z1853,Z6074,Z1853,Z1853⟩,⟨(R u49 Z2587 49),Z6692,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z321,Z3641,Z321,Z321⟩,⟨(R u93 Z1299 93),Z5069,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2055 u39 39),Z6232,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2779,Z7381,Z2779,Z2779⟩⟩,⟨⟨Z502,Z3852,Z502,Z502⟩,⟨(R u29 Z1483 29),Z5523,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2243,Z6432,Z2243,Z2243⟩,(R u113 Z2927 113)⟩,⟨⟨(R u16 Z787 16),Z4822,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1645,(R (R Z5863 u60 60) u124 124),Z1645,Z1645⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6562,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3207⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3266,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z925 84),(R (R Z4898 u60 60) u124 124),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1756,Z5978,Z1756,Z1756⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6602 u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨(R Z189 u76 76),Z3488,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1154,(R (R Z5000 u12 12) u76 76),Z1154,Z1154⟩,⟨Z1936,(R Z6124 u88 88),Z1936,Z1936⟩,⟨(R Z2651 u20 20),Z6863,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u16 Z355 16),Z3725,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1357,(R (R Z5219 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2171,Z6280,Z2171,Z2171⟩,⟨Z2818,(R Z7611 u104 104),Z2818,Z2818⟩⟩,⟨⟨Z555,Z3885,Z555,Z555⟩,⟨(R u29 Z1504 29),(R (R Z5614 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2308 45),(R Z6472 u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z2995 u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3304,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z988 u81 81),(R (R Z4919 u12 12) u76 76),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u103 Z1808 103),Z6010,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2522,Z6632,Z2522,Z2522⟩⟩,⟨⟨Z269,Z3536,Z269,Z269⟩,⟨Z1193,(R (R Z5020 u12 12) u76 76),Z1193,Z1193⟩,⟨(R Z1974 u104 104),Z6156,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2713 113),(R Z7013 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3774,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1400,Z5427,Z1400,Z1400⟩,⟨Z2189,Z6374,Z2189,Z2189⟩,⟨Z2844,Z7725,Z2844,Z2844⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4750 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1536 93),Z5724,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2328 109),Z6500,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3043⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3327,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1042,(R (R Z4953 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1831,Z6048,Z1831,Z1831⟩,⟨(R u113 Z2554 113),Z6670,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z291,Z3593,Z291,Z291⟩,⟨Z1221,(R (R Z5045 u12 12) u76 76),Z1221,Z1221⟩,⟨Z2041,Z6198,Z2041,Z2041⟩,⟨Z2760,(R Z7150 u104 104),Z2760,Z2760⟩⟩,⟨⟨(R u65 Z446 65),Z3824,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),Z5472,(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨Z2229,Z6408,Z2229,Z2229⟩,⟨Z2867,Z7830,Z2867,Z2867⟩⟩,⟨⟨Z767,Z4802,Z767,Z767⟩,⟨(R u93 Z1591 93),(R (R Z5783 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2361 109),(R Z6538 u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3180⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3395,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1117,(R (R Z4973 u12 12) u76 76),Z1117,Z1117⟩,⟨Z1860,Z6082,Z1860,Z1860⟩,⟨(R u49 Z2591 49),Z6700,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z329,Z3647,Z329,Z329⟩,⟨Z1321,Z5093,Z1321,Z1321⟩,⟨(R u109 Z2110 109),Z6244,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2783,(R Z7493 u104 104),Z2783,Z2783⟩⟩,⟨⟨(R Z506 u76 76),Z3857,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1487 93),Z5531,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2266 u12 12) u60 60),Z6440,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u16 Z797 16),(R (R Z4835 u60 60) u124 124),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5869 u60 60) u124 124),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u109 Z2420 109),(R Z6570 u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3273,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z936,(R (R Z4904 u12 12) u76 76),Z936,Z936⟩,⟨(R Z1762 u97 97),Z5986,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2492 49),(R Z6610 u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3495,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1160,(R (R Z5006 u12 12) u76 76),Z1160,Z1160⟩,⟨Z1947,Z6132,Z1947,Z1947⟩,⟨Z2660,(R Z6924 u104 104),Z2660,Z2660⟩⟩,⟨⟨Z359,Z3732,Z359,Z359⟩,⟨Z1362,Z5264,Z1362,Z1362⟩,⟨Z2176,Z6350,Z2176,Z2176⟩,⟨Z2822,(R (R Z7660 u88 88) u104 104),Z2822,Z2822⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4736 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1508 29),(R (R Z5651 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2315 109),(R Z6478 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z2999⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3311 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1023 84),(R (R Z4924 u12 12) u76 76),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1819,Z6018,Z1819,Z1819⟩,⟨(R u49 Z2526 49),Z6640,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z276,Z3547,Z276,Z276⟩,⟨(R Z1197 u88 88),(R (R Z5025 u12 12) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2016 103),Z6164,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2734,(R Z7083 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z380,Z3795,Z380,Z380⟩,⟨Z1405,Z5434,Z1405,Z1405⟩,⟨Z2209,Z6382,Z2209,Z2209⟩,⟨Z2849,Z7748,Z2849,Z2849⟩⟩,⟨⟨Z714,Z4758,Z714,Z714⟩,⟨(R u29 Z1557 29),Z5742,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2332 45),Z6508,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3049 u124 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3339,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1077 93),(R (R Z4957 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1835,(R Z6056 u88 88),Z1835,Z1835⟩,⟨(R u113 Z2558 113),Z6678,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z295,Z3614,Z295,Z295⟩,⟨(R Z1226 u20 20),(R (R Z5049 u12 12) u76 76),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2045,Z6206,Z2045,Z2045⟩,⟨Z2768,(R (R Z7230 u88 88) u104 104),Z2768,Z2768⟩⟩,⟨⟨Z465,Z3829,Z465,Z465⟩,⟨(R u84 Z1444 84),Z5499,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2235,Z6416,Z2235,Z2235⟩,⟨(R Z2887 u104 104),Z7844,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R Z773 u80 80),Z4809,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1595 93),Z5807,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2365 109),Z6546,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3195⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3427,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1128,(R (R Z4979 u12 12) u76 76),Z1128,Z1128⟩,⟨(R Z1867 u104 104),Z6090,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2604 113),Z6712,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3675,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1330,Z5120,Z1330,Z1330⟩,⟨(R u109 Z2122 109),Z6254,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2787,(R Z7531 u104 104),Z2787,Z2787⟩⟩,⟨⟨Z510,Z3873,Z510,Z510⟩,⟨(R u93 Z1491 93),Z5555,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2270,Z6448,Z2270,Z2270⟩,Z2965⟩,⟨⟨(R u16 (R Z803 u12 12) 16),Z4855,(R u16 (R Z803 u12 12) 16),(R u16 (R Z803 u12 12) 16)⟩,⟨Z1723,Z5902,Z1723,Z1723⟩,⟨(R u109 Z2424 109),Z6578,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3237⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3280,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z959 u17 17) u20 20),(R (R Z4909 u12 12) u76 76),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R (R Z1787 u33 33) u39 39),Z5994,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z6618 u104 104),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z244,Z3501,Z244,Z244⟩,⟨Z1171,(R (R Z5010 u12 12) u76 76),Z1171,Z1171⟩,⟨Z1956,(R Z6140 u104 104),Z1956,Z1956⟩,⟨(R u84 Z2667 84),(R Z6977 u88 88),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z363,Z3756,Z363,Z363⟩,⟨Z1370,(R (R Z5295 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2180,Z6358,Z2180,Z2180⟩,⟨(R u103 Z2829 103),(R (R Z7666 u88 88) u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4740 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1528 93),Z5694,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2319 109),(R Z6485 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3021 u60 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3316 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1030 84),(R (R Z4928 u12 12) u76 76),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1823,Z6026,Z1823,Z1823⟩,⟨(R u49 Z2530 49),Z6654,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z283,Z3566,Z283,Z283⟩,⟨Z1204,(R (R Z5036 u12 12) u76 76),Z1204,Z1204⟩,⟨(R u103 Z2022 103),Z6180,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2747,(R Z7112 u88 88),Z2747,Z2747⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z3809,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1409,(R (R Z5440 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2218,Z6390,Z2218,Z2218⟩,⟨Z2855,(R Z7771 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R Z718 u80 80),Z4770,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z5750 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2336 45),Z6518,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3353,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1095,(R (R (R (R Z4963 u12 12) u60 60) u76 76) u124 124),Z1095,Z1095⟩,⟨Z1846,Z6066,Z1846,Z1846⟩,⟨(R u49 Z2577 49),Z6683,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z299,Z3632,Z299,Z299⟩,⟨(R u93 Z1286 93),(R (R (R (R Z5054 u12 12) u60 60) u76 76) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2050,Z6218,Z2050,Z2050⟩,⟨Z2773,(R Z7312 u104 104),Z2773,Z2773⟩⟩,⟨⟨(R Z483 u12 12),Z3847,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1470 29),(R (R Z5506 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2239,Z6424,Z2239,Z2239⟩,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨(R u16 Z780 16),Z4815,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1624,Z5843,Z1624,Z1624⟩,⟨(R u45 Z2394 45),Z6554,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3201⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3452,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z1142 u88 88),(R (R (R (R Z4988 u12 12) u60 60) u76 76) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1871,Z6100,Z1871,Z1871⟩,⟨(R u113 Z2614 113),(R Z6798 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3691,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1345,(R (R Z5154 u60 60) u124 124),Z1345,Z1345⟩,⟨Z2150,(R Z6262 u104 104),Z2150,Z2150⟩,⟨Z2805,(R Z7542 u104 104),Z2805,Z2805⟩⟩,⟨⟨Z525,Z3877,Z525,Z525⟩,⟨(R u93 Z1495 93),(R (R Z5581 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6456 u88 88),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z2978⟩,⟨⟨(R (R Z905 u17 17) u20 20),Z4862,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R Z1736 u33 33),Z5956,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u16 Z2454 16),Z6586,(R u16 Z2454 16),(R u16 Z2454 16)⟩,Z3254⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3261,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z922 84),(R (R Z4886 u60 60) u124 124),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1752,Z5968,Z1752,Z1752⟩,⟨(R (R Z2483 u80 80) u104 104),Z6596,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨(R u84 Z179 84),Z3469,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1147 u88 88),(R (R Z4996 u12 12) u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1924,Z6118,Z1924,Z1924⟩,⟨Z2628,(R Z6856 u104 104),Z2628,Z2628⟩⟩,⟨⟨Z347,Z3716,Z347,Z347⟩,⟨Z1354,(R (R Z5190 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2164,Z6274,Z2164,Z2164⟩,⟨(R Z2812 u39 39),Z7559,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R Z537 u12 12),Z3882,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1501 29),(R (R Z5595 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2299 45),(R Z6466 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z2991⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3298,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z969 84),(R (R Z4916 u12 12) u76 76),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u103 Z1797 103),Z6004,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2512 113),(R Z6626 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z262,Z3528,Z262,Z262⟩,⟨Z1190,(R (R Z5017 u12 12) u76 76),Z1190,Z1190⟩,⟨(R Z1971 u104 104),Z6150,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u49 Z2682 49),(R Z7009 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 Z368 16),Z3765,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1394,Z5418,Z1394,Z1394⟩,⟨Z2186,Z6368,Z2186,Z2186⟩,⟨Z2840,(R Z7709 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4747 u12 12) u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1533 93),(R (R Z5714 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2324 109),Z6494,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3038⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3321,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R (R (R Z4934 u12 12) u60 60) u76 76) u124 124),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1828,Z6038,Z1828,Z1828⟩,⟨(R u113 Z2551 113),Z6664,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z288,Z3585,Z288,Z288⟩,⟨Z1215,(R (R Z5041 u12 12) u76 76),Z1215,Z1215⟩,⟨(R (R u103 Z2027 103) u104 104),Z6192,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2755,(R Z7146 u104 104),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z434 65),Z3821,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1414,Z5466,Z1414,Z1414⟩,⟨Z2223,Z6400,Z2223,Z2223⟩,⟨Z2860,(R Z7810 u104 104),Z2860,Z2860⟩⟩,⟨⟨Z724,(R (R Z4781 u60 60) u124 124),Z724,Z724⟩,⟨(R u93 Z1582 93),Z5770,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2358 109),Z6532,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3375,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1108,(R (R Z4969 u12 12) u76 76),Z1108,Z1108⟩,⟨Z1854,Z6076,Z1854,Z1854⟩,⟨(R u49 Z2588 49),Z6694,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3642,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1304 u81 81),(R (R Z5070 u60 60) u124 124),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2056,Z6238,Z2056,Z2056⟩,⟨Z2780,Z7390,Z2780,Z2780⟩⟩,⟨⟨Z503,Z3854,Z503,Z503⟩,⟨(R u93 Z1484 93),Z5526,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2247,Z6434,Z2247,Z2247⟩,(R u113 Z2928 113)⟩,⟨⟨(R u16 Z791 16),Z4828,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5864,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u109 Z2411 109),Z6564,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3267,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z926,Z4899,Z926,Z926⟩,⟨(R Z1759 u97 97),Z5980,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6604 u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨Z194,Z3489,Z194,Z194⟩,⟨Z1155,(R (R Z5001 u12 12) u76 76),Z1155,Z1155⟩,⟨Z1937,Z6126,Z1937,Z1937⟩,⟨(R (R Z2652 u20 20) u60 60),Z6876,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z356,Z3726,Z356,Z356⟩,⟨Z1358,Z5223,Z1358,Z1358⟩,⟨Z2173,Z6284,Z2173,Z2173⟩,⟨(R u103 Z2819 103),Z7625,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z556,Z3886,Z556,Z556⟩,⟨(R u29 Z1505 29),(R (R Z5622 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2312 45),(R Z6473 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z2996 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3305,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1017 84),(R (R Z4920 u12 12) u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u103 Z1809 103),Z6012,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2523 49),Z6634,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z270,Z3540,Z270,Z270⟩,⟨Z1194,(R (R Z5022 u12 12) u76 76),Z1194,Z1194⟩,⟨Z1975,Z6158,Z1975,Z1975⟩,⟨(R u113 Z2714 113),Z7029,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z372,Z3792,Z372,Z372⟩,⟨Z1401,(R (R Z5428 u60 60) u124 124),Z1401,Z1401⟩,⟨Z2197,Z6376,Z2197,Z2197⟩,⟨Z2845,Z7734,Z2845,Z2845⟩⟩,⟨⟨Z671,Z4751,Z671,Z671⟩,⟨Z1553,Z5733,Z1553,Z1553⟩,⟨Z2329,(R Z6502 u104 104),Z2329,Z2329⟩,(R Z3046 u124 124)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3328,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1044 29),(R (R Z4954 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1832,Z6050,Z1832,Z1832⟩,⟨(R u113 Z2555 113),Z6672,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z292,Z3594,Z292,Z292⟩,⟨(R Z1222 u20 20),(R (R Z5046 u12 12) u76 76),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2042,Z6200,Z2042,Z2042⟩,⟨Z2762,Z7156,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z447 65),Z3825,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),Z5476,(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨Z2230,Z6410,Z2230,Z2230⟩,⟨Z2868,Z7831,Z2868,Z2868⟩⟩,⟨⟨Z768,Z4803,Z768,Z768⟩,⟨(R u93 Z1592 93),(R (R Z5786 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2362 109),(R Z6540 u104 104),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3181⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3413,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1118,(R (R Z4975 u12 12) u76 76),Z1118,Z1118⟩,⟨Z1864,Z6084,Z1864,Z1864⟩,⟨Z2600,Z6704,Z2600,Z2600⟩⟩,⟨⟨(R u103 Z330 103),Z3649,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1322,(R (R Z5099 u60 60) u124 124),Z1322,Z1322⟩,⟨(R u109 Z2115 109),(R Z6246 u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2784,(R (R Z7504 u88 88) u104 104),Z2784,Z2784⟩⟩,⟨⟨(R Z507 u76 76),Z3861,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1488 93),Z5532,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2267 u12 12) u60 60),Z6442,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,Z2942⟩,⟨⟨(R u16 (R Z798 u12 12) 16),Z4840,(R u16 (R Z798 u12 12) 16),(R u16 (R Z798 u12 12) 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5870 u60 60) u124 124),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u109 Z2421 109),(R Z6572 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3233⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3274,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z953,(R (R Z4906 u12 12) u76 76),Z953,Z953⟩,⟨(R Z1763 u97 97),Z5988,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2495 49),(R Z6612 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3496,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1165,(R (R Z5007 u12 12) u76 76),Z1165,Z1165⟩,⟨Z1948,Z6134,Z1948,Z1948⟩,⟨(R u84 Z2661 84),(R Z6951 u104 104),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z360,Z3737,Z360,Z360⟩,⟨Z1364,(R (R Z5265 u60 60) u124 124),Z1364,Z1364⟩,⟨Z2177,Z6352,Z2177,Z2177⟩,⟨(R u103 Z2823 103),(R (R Z7662 u88 88) u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4737 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1509 29),(R (R Z5660 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2316 109),(R Z6480 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3015⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3312 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1024 84),(R (R Z4925 u12 12) u76 76),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1820,Z6020,Z1820,Z1820⟩,⟨(R u49 Z2527 49),Z6644,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z277,Z3550,Z277,Z277⟩,⟨(R Z1198 u88 88),(R (R (R (R Z5026 u12 12) u60 60) u76 76) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2019 103),Z6168,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2738,(R Z7087 u104 104),Z2738,Z2738⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3797,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1406,Z5436,Z1406,Z1406⟩,⟨Z2210,Z6384,Z2210,Z2210⟩,⟨Z2850,Z7749,Z2850,Z2850⟩⟩,⟨⟨Z715,Z4764,Z715,Z715⟩,⟨(R u29 Z1564 29),Z5743,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2333 45),Z6510,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3050 u124 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3343,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1082 93),(R (R Z4959 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1836,Z6058,Z1836,Z1836⟩,⟨Z2574,Z6680,Z2574,Z2574⟩⟩,⟨⟨Z296,Z3615,Z296,Z296⟩,⟨(R Z1227 u20 20),(R (R (R (R Z5051 u12 12) u60 60) u76 76) u124 124),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2046,Z6210,Z2046,Z2046⟩,⟨Z2770,(R Z7267 u104 104),Z2770,Z2770⟩⟩,⟨⟨Z466,Z3830,Z466,Z466⟩,⟨(R u84 Z1450 84),(R (R Z5500 u60 60) u124 124),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2236,(R Z6418 u104 104),Z2236,Z2236⟩,⟨(R (R Z2889 u88 88) u104 104),Z7846,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4810 u60 60) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1606,Z5809,Z1606,Z1606⟩,⟨(R u45 Z2383 45),Z6548,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3196⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3428,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1131,(R (R Z4980 u12 12) u76 76),Z1131,Z1131⟩,⟨Z1868,Z6092,Z1868,Z1868⟩,⟨(R u113 Z2605 113),(R Z6719 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z334,Z3677,Z334,Z334⟩,⟨Z1335,Z5144,Z1335,Z1335⟩,⟨(R u109 Z2128 109),Z6256,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2789,(R Z7539 u104 104),Z2789,Z2789⟩⟩,⟨⟨(R Z511 u76 76),Z3874,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1492 93),(R (R Z5556 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2273,(R Z6450 u88 88),Z2273,Z2273⟩,(R Z2967 u60 60)⟩,⟨⟨Z883,(R (R Z4856 u60 60) u124 124),Z883,Z883⟩,⟨(R Z1733 u33 33),(R Z5907 u88 88),(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨Z2435,Z6580,Z2435,Z2435⟩,Z3242⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3284,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z960 u17 17) u20 20),(R (R Z4910 u12 12) u76 76),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R (R Z1788 u33 33) u39 39),Z5996,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2506 113),(R Z6620 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z247,Z3503,Z247,Z247⟩,⟨Z1172,(R (R Z5011 u12 12) u76 76),Z1172,Z1172⟩,⟨Z1957,Z6142,Z1957,Z1957⟩,⟨(R u84 Z2670 84),(R Z6978 u88 88),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u16 Z364 16),Z3758,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1375,(R (R Z5300 u60 60) u124 124),Z1375,Z1375⟩,⟨Z2182,Z6360,Z2182,Z2182⟩,⟨(R u103 Z2830 103),(R Z7671 u88 88),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z564,(R (R Z4741 u12 12) u76 76),Z564,Z564⟩,⟨(R u93 Z1529 93),Z5696,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2320 109),(R Z6486 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3022 u60 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3317,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1031 84),(R (R Z4930 u12 12) u76 76),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1824,Z6028,Z1824,Z1824⟩,⟨(R u49 Z2531 49),Z6656,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z284,Z3569,Z284,Z284⟩,⟨Z1205,(R (R Z5037 u12 12) u76 76),Z1205,Z1205⟩,⟨(R u103 Z2023 103),Z6182,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2748,(R Z7115 u88 88),Z2748,Z2748⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z3811,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1410,Z5442,Z1410,Z1410⟩,⟨Z2219,Z6392,Z2219,Z2219⟩,⟨Z2856,Z7776,Z2856,Z2856⟩⟩,⟨⟨(R Z719 u80 80),Z4773,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1568 29),(R (R Z5751 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2337 45),Z6520,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3355,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1096,(R (R Z4964 u12 12) u76 76),Z1096,Z1096⟩,⟨Z1847,Z6068,Z1847,Z1847⟩,⟨(R u49 Z2578 49),Z6684,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z300,Z3633,Z300,Z300⟩,⟨(R u93 Z1287 93),(R (R (R (R Z5055 u12 12) u60 60) u76 76) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2052 u39 39),Z6220,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2774,(R Z7341 u88 88),Z2774,Z2774⟩⟩,⟨⟨Z491,Z3848,Z491,Z491⟩,⟨(R u29 Z1473 29),(R (R Z5518 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2240,Z6426,Z2240,Z2240⟩,Z2893⟩,⟨⟨(R u16 Z781 16),Z4816,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u16 Z1626 16),(R (R Z5850 u60 60) u124 124),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u45 Z2395 45),Z6556,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3202⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3455,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R Z1143 u88 88),(R (R Z4990 u12 12) u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6106,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2615 113),(R (R Z6821 u88 88) u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3694,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1347,(R (R Z5180 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2151,(R Z6264 u104 104),Z2151,Z2151⟩,⟨(R Z2808 u39 39),(R Z7543 u104 104),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z531,Z3878,Z531,Z531⟩,⟨(R u93 Z1496 93),(R (R Z5585 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2292 u76 76) u124 124),(R Z6458 u88 88),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,Z2979⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z4864,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R Z1737 u33 33),Z5958,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u16 Z2455 16),Z6588,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3255⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40833 ok40833)
