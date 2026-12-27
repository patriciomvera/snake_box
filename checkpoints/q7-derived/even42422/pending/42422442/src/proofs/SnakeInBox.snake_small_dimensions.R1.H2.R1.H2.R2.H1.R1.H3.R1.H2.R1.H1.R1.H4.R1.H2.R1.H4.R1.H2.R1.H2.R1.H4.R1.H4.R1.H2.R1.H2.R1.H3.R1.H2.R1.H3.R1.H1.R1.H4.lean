import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s37618 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 738668406630367240) (lf 57349)) (node (lf 96218744414351) (lf 14362001443) (lf 9003056057440805912656) (lf 96218744414351)) (node (lf 8707854107422429315212) (lf 116559507521576) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1117020816129425576) (lf 136353133035596) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 7453250302387237781643) (lf 3244397) (lf 140753058463752) (lf 7453250302387237781643)) (node (lf 1581237) (lf 9150368772665060474908) (lf 1581237) (lf 1581237)) (node (lf 48934106488855) (lf 123156845821996) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727329415221) (lf 10402594824) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 47830836371475) (lf 918841536971112478) (lf 114355115524116) (lf 47830836371475)) (node (lf 8523341855) (lf 6641602572536254922782) (lf 8523341855) (lf 8523341855)) (node (lf 8389369933) (lf 7822284277342989189172) (lf 8389369933) (lf 8389369933)) (node (lf 66528440393833) (lf 138001863180310) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 88858040197222780681601030) (lf 105558351306816) (lf 1153056755543883812) (lf 88858040197222780681601030)) (node (lf 57729259987013) (lf 136350046027806) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925315) (lf 109964048269376) (lf 1925315) (lf 1925315)) (node (lf 1157564759124213952) (lf 1062958374113345606) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1597575) (lf 3342663) (lf 91262015422472) (lf 1597575)) (node (lf 368681) (lf 16644595832) (lf 1153056760107286632) (lf 368681)) (node (lf 5436465229) (lf 95669054717996) (lf 5436465229) (lf 5436465229)) (node (lf 1941613) (lf 1135043453861691470) (lf 1941613) (lf 1941613))) (node (node (lf 774704907278172292) (lf 3342711) (lf 1153029266142167052) (lf 774704907278172292)) (node (lf 94905178124558540946620442) (lf 9371765730346996776988) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1108007568553951430) (lf 819750794927980590) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104933028053) (lf 698136016963354636) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1286173) (lf 900827139132686376) (lf 1044926379994693654) (lf 1286173)) (node (lf 565315) (lf 9297942726354516951070) (lf 565315) (lf 565315)) (node (lf 8523620447) (lf 116560312827956) (lf 8523620447) (lf 8523620447)) (node (lf 1024123) (lf 891802896575283236) (lf 1024123) (lf 1024123))) (node (node (lf 2751782949) (lf 963880284506996808) (lf 9076861025044543668262) (lf 2751782949)) (node (lf 57729796874249) (lf 6641611585233067819048) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906709733) (lf 116561118134336) (lf 15906709733) (lf 15906709733)) (node (lf 3383707) (lf 1130534362313244752) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630814725) (lf 3424599) (lf 1062940778772611080) (lf 4630814725)) (node (lf 11363716799950764785700) (lf 7822131141761518780444) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 14430150867) (lf 7379562415175108132908) (lf 14430150867) (lf 14430150867)) (node (lf 1135037413930401964) (lf 136353804124246) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 783713206178758790) (lf 3473791) (lf 936826793187524622) (lf 783713206178758790)) (node (lf 9224227824150015983770) (lf 9298077833243826683932) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778333) (lf 109962840309806) (lf 778333) (lf 778333)) (node (lf 69827109511255) (lf 1130537656284774412) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1843359) (lf 13087637548) (lf 140753058463766) (lf 1843359)) (node (lf 97926681115943859833552900) (lf 9371765731446508404766) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 53332555800657) (lf 105565330604086) (lf 53332555800657) (lf 53332555800657)) (node (lf 9445872513900345000124) (lf 137999850078246) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3154485291) (lf 13691543628) (lf 1107993268392230980) (lf 3154485291)) (node (lf 7181279307) (lf 9297969753449839362088) (lf 7181279307) (lf 7181279307)) (node (lf 7986864231) (lf 9150503904843137646664) (lf 7986864231) (lf 7986864231)) (node (lf 3375389) (lf 17180876888) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208351879) (lf 3490145) (lf 140750776483848) (lf 11208351879)) (node (lf 16577454263) (lf 7084324429206577840156) (lf 16577454263) (lf 16577454263)) (node (lf 64327135043605) (lf 918828887218683948) (lf 64327135043605) (lf 64327135043605)) (node (lf 131407344877742) (lf 137998238859272) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1225023080049508360) (lf 954870333855924252) (lf 8560226076996030562318) (lf 1225023080049508360)) (node (lf 12685058205) (lf 136349911810076) (lf 12685058205) (lf 12685058205)) (node (lf 2056415) (lf 117659421818926) (lf 2056415) (lf 2056415)) (node (lf 136905775440087) (lf 1130534357884059662) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 88253503491431971867082756) (lf 12080144436) (lf 1153030367264423972) (lf 88253503491431971867082756)) (node (lf 47834058006599) (lf 9371864810638310735902) (lf 47834058006599) (lf 47834058006599)) (node (lf 942181) (lf 1144014369366589494) (lf 942181) (lf 942181)) (node (lf 9445881521099733975230) (lf 107762542116932) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 130303739125925) (lf 136347495546947) (lf 1062958370959065158) (lf 130303739125925)) (node (lf 114912724082829) (lf 7822320299542938452008) (lf 114912724082829) (lf 114912724082829)) (node (lf 9076870068535266164902) (lf 138551887888456) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326245) (lf 140754334629998) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 155655) (lf 3522881) (lf 936826793187459080) (lf 155655)) (node (lf 855780147877691534) (lf 1117010368419266646) (lf 1153052360450097232) (lf 855780147877691534)) (node (lf 61028331806735) (lf 117659019165736) (lf 61028331806735) (lf 61028331806735)) (node (lf 1117020815994978472) (lf 9372062994310682837068) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1946263557) (lf 3244399) (lf 140753326931976) (lf 1946263557)) (node (lf 2039989) (lf 7379508363183486566428) (lf 2039989) (lf 2039989)) (node (lf 65426780905495) (lf 9372062976718496792620) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329300565) (lf 138004279394312) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10256632915856606773254) (lf 954870333990141982) (lf 129749620555796) (lf 10256632915856606773254)) (node (lf 12819292335) (lf 7822194193255813709854) (lf 12819292335) (lf 12819292335)) (node (lf 15101305037) (lf 109963242962996) (lf 15101305037) (lf 15101305037)) (node (lf 1693419988264583256) (lf 16845045782) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 88859811120685952352403462) (lf 1008913531800387648) (lf 7674737338654227218470) (lf 88859811120685952352403462)) (node (lf 44535120453641) (lf 9372062969021915398174) (lf 44535120453641) (lf 44535120453641)) (node (lf 8929278100447367282850) (lf 918839882334961728) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195139) (lf 1130537660177088582) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597587) (lf 3375437) (lf 17180049416) (lf 1597587)) (node (lf 12282405043) (lf 17046986878) (lf 12282405043) (lf 12282405043)) (node (lf 5436448841) (lf 810742496161595436) (lf 5436448841) (lf 5436448841)) (node (lf 13429788191944845393964) (lf 9371909876321398472788) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 7527046286980775231620) (lf 3219847) (lf 8560226075896518934540) (lf 7527046286980775231620)) (node (lf 1548443) (lf 7822284264148849655836) (lf 1548443) (lf 1548443)) (node (lf 53332287348809) (lf 9297978763947629002798) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104664461525) (lf 1130493675819008012) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14832345229) (lf 11275624488) (lf 107758045659158) (lf 14832345229)) (node (lf 1614019) (lf 7527082316872943042590) (lf 1614019) (lf 1614019)) (node (lf 6376054815) (lf 9298122882434240004148) (lf 6376054815) (lf 6376054815)) (node (lf 2056435) (lf 1044925281758674980) (lf 2056435) (lf 2056435))) (node (node (lf 7046766631) (lf 1117002666804314179) (lf 8560181070686570725444) (lf 7046766631)) (node (lf 114912455614661) (lf 7527055300772736909352) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443613413) (lf 117660629778496) (lf 16443613413) (lf 16443613413)) (node (lf 3293449) (lf 140751448006736) (lf 3293449) (lf 3293449)))) (node (node (node (lf 107763146522757) (lf 3277145) (lf 891820483057057800) (lf 107763146522757)) (node (lf 134702322573477) (lf 9297870667660967264284) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430134419) (lf 7896071249239915102252) (lf 14430134419) (lf 14430134419)) (node (lf 69826438324303) (lf 136354475212896) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 95668115988614) (lf 1597475) (lf 8560027918612425900046) (lf 95668115988614)) (node (lf 4362575901) (lf 1116978477548552220) (lf 4362575901) (lf 4362575901)) (node (lf 778315) (lf 918829986730311726) (lf 778315) (lf 778315)) (node (lf 69826975260759) (lf 738675560569667598) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1843393) (lf 95662746656814) (lf 140753863868438) (lf 1843393)) (node (lf 125908377215173) (lf 7896071241543333707806) (lf 125908377215173) (lf 125908377215173)) (node (lf 1585320401457348688) (lf 7896107283534492270646) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884496544902529118) (lf 1130533259983028262) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15772000427) (lf 1117004870861127756) (lf 9003074065242245660740) (lf 15772000427)) (node (lf 13758980235) (lf 100066832859176) (lf 13758980235) (lf 13758980235)) (node (lf 7986798631) (lf 1117002666804363336) (lf 7986798631) (lf 7986798631)) (node (lf 3490077) (lf 1130537662458789992) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2751537159) (lf 3195235) (lf 1071971067906097160) (lf 2751537159)) (node (lf 1107989974220161190) (lf 7895981168451274506268) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 102762974726246480931749908) (lf 9371864818334892130348) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1990771) (lf 16844505096) (lf 1990771) (lf 1990771))) (node (node (lf 115460667555987) (lf 10469531676) (lf 9076734911060837531662) (lf 115460667555987)) (node (lf 16980091037) (lf 9372062967922403770396) (lf 16980091037) (lf 16980091037)) (node (lf 1728667) (lf 138550143057966) (lf 1728667) (lf 1728667)) (node (lf 135805995245751) (lf 137999715434516) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 99517413531813) (lf 1144021519816441908) (lf 8781587017975575740452) (lf 99517413531813)) (node (lf 127008023060679) (lf 10603839518) (lf 127008023060679) (lf 127008023060679)) (node (lf 942147) (lf 9298113876334496874550) (lf 942147) (lf 942147)) (node (lf 141304359002337) (lf 1130533261996294212) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 130304812884109) (lf 139646433083459) (lf 1153049061244076102) (lf 130304812884109)) (node (lf 130306155323589) (lf 9298059825442386935848) (lf 130306155323589) (lf 130306155323589)) (node (lf 13282196222757368004648) (lf 9372081006510169096264) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3309863) (lf 639588113840177160) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1106053) (lf 3260741) (lf 1098956382188716040) (lf 1106053)) (node (lf 1071961176664227982) (lf 1144031966183538774) (lf 1062977062656868440) (lf 1071961176664227982)) (node (lf 61029271330887) (lf 138549740404776) (lf 61029271330887) (lf 61029271330887)) (node (lf 7449960523) (lf 1135023662652096590) (lf 7449960523) (lf 7449960523))) (node (node (lf 42334217805837) (lf 3482023) (lf 7674485122781442850828) (lf 42334217805837)) (node (lf 2039977) (lf 9297969746852769595420) (lf 2039977) (lf 2039977)) (node (lf 103367511432038389123694614) (lf 7527082325669036064814) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 112434676557187077582389300) (lf 138004682096648) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10256777044239291965446) (lf 10603749406) (lf 1108015258624950292) (lf 10256777044239291965446)) (node (lf 17114325167) (lf 9297933719155262193694) (lf 17114325167) (lf 17114325167)) (node (lf 14832803997) (lf 112162266251316) (lf 14832803997) (lf 14832803997)) (node (lf 141303956300009) (lf 17180090390) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 100617059360903) (lf 1116998268757762112) (lf 9076734924254977064998) (lf 100617059360903)) (node (lf 48933703852101) (lf 6715389554328785485864) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047258181) (lf 9298077853035035983936) (lf 7047258181) (lf 7047258181)) (node (lf 3318163) (lf 140754334302278) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 3539277) (lf 90165859352584) (lf 1409359877)) (node (lf 16308953267) (lf 1135043458626453624) (lf 16308953267) (lf 16308953267)) (node (lf 123159329734856) (lf 9371756731943835041836) (lf 123159329734856) (lf 123159329734856)) (node (lf 130307900154029) (lf 136353669906516) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 2080497671) (lf 3441021) (lf 1153035863212032012) (lf 2080497671)) (node (lf 1564827) (lf 9371810766343270563868) (lf 1564827) (lf 1564827)) (node (lf 66526963769429) (lf 864786791201767470) (lf 66526963769429) (lf 66526963769429)) (node (lf 9298276040563618513108) (lf 891797947766325260) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10551960965571011592206) (lf 918828892922937388) (lf 140750776483862) (lf 10551960965571011592206)) (node (lf 1613893) (lf 9150395795362336374814) (lf 1613893) (lf 1613893)) (node (lf 15101321431) (lf 138550545711156) (lf 15101321431) (lf 15101321431)) (node (lf 14020088513050675216444) (lf 140748495478820) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 57727112224777) (lf 1144024267454660680) (lf 8707800059272789360708) (lf 57727112224777)) (node (lf 1044949476249747652) (lf 9297942731852075089960) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16443547813) (lf 136352327729216) (lf 16443547813) (lf 16443547813)) (node (lf 3195157) (lf 129752774836312) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2617319431) (lf 3473755) (lf 1062957271447273480) (lf 2617319431)) (node (lf 1098981675319574692) (lf 7379454319987958022172) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 48933972369429) (lf 9298023798844391161900) (lf 48933972369429) (lf 48933972369429)) (node (lf 69826438291503) (lf 138555109113976) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5435940877) (lf 783712100156727324) (lf 7305793436785970806798) (lf 5435940877)) (node (lf 8389107765) (lf 9150539909450900865052) (lf 8389107765) (lf 8389107765)) (node (lf 104576584825608356753915930) (lf 954858784151945262) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69826975031351) (lf 1130511268139532302) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 352291) (lf 864790088998453300) (lf 8707610890496253411364) (lf 352291)) (node (lf 117111747289221) (lf 9371810767442782191646) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101321425) (lf 112162400469046) (lf 15101321425) (lf 15101321425)) (node (lf 141304358953199) (lf 1130538757541249062) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1417261) (lf 116553870327875) (lf 1153055658179723332) (lf 1417261)) (node (lf 59928551710733) (lf 864783492666884136) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638257863) (lf 9150539933640156676168) (lf 15638257863) (lf 15638257863)) (node (lf 3440927) (lf 1130534364192292972) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1006739467) (lf 3178857) (lf 127550328864776) (lf 1006739467)) (node (lf 16711606453) (lf 9371720694350722990108) (lf 16711606453) (lf 16711606453)) (node (lf 120960574963908) (lf 1116987273641574444) (lf 120960574963908) (lf 120960574963908)) (node (lf 16443662515) (lf 137999849668616) (lf 16443662515) (lf 16443662515))) (node (node (lf 46732801187861) (lf 1144021518205829148) (lf 140747018534926) (lf 46732801187861)) (node (lf 4362592303) (lf 6715371534432717832222) (lf 4362592303) (lf 4362592303)) (node (lf 1810525) (lf 9372080992216517935150) (lf 1810525) (lf 1810525)) (node (lf 135805189939383) (lf 138001997414420) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 125906229502117) (lf 954863182198366262) (lf 1044925280483475492) (lf 125906229502117)) (node (lf 1035945575462789314) (lf 116558836432926) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990885) (lf 136351656640566) (lf 1990885) (lf 1990885)) (node (lf 141304358772929) (lf 140750642962500) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1062952877763674252) (lf 1008922877850550356) (lf 1153056757825585222) (lf 1062952877763674252)) (node (lf 130306155323533) (lf 112161460944936) (lf 130306155323533) (lf 130306155323533)) (node (lf 13282196222757233557544) (lf 1135019264605536332) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3391797) (lf 891789696731021320) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 5905743880) (lf 1597573)) (node (lf 4362461225) (lf 1135030262339436640) (lf 140753863868504) (lf 4362461225)) (node (lf 100949364644900102929432590) (lf 9372080988917983051816) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943819) (lf 15033172046) (lf 16040943819) (lf 16040943819))) (node (node (lf 95118293049477) (lf 3211639) (lf 936825693675880460) (lf 95118293049477)) (node (lf 1007677) (lf 8264961085922410414108) (lf 1007677) (lf 1007677)) (node (lf 122060220809414) (lf 98967723868206) (lf 122060220809414) (lf 122060220809414)) (node (lf 139104664576213) (lf 138005219033096) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1286299) (lf 1134993975838007326) (lf 90165859352598) (lf 1286299)) (node (lf 1581247) (lf 7527055295275178770462) (lf 1581247) (lf 1581247)) (node (lf 9298167940976408625308) (lf 1116991671688085556) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17249018101) (lf 747687708499165220) (lf 17249018101) (lf 17249018101))) (node (node (lf 8486285992611741450374) (lf 918844286085726280) (lf 140748629147686) (lf 8486285992611741450374)) (node (lf 48933166948361) (lf 94569274638376) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693605) (lf 1116998268757852224) (lf 7315693605) (lf 7315693605)) (node (lf 3449251) (lf 1130531063778312272) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 140748494503944) (lf 2483134469)) (node (lf 29140480991253) (lf 6346391615862070296604) (lf 29140480991253) (lf 29140480991253)) (node (lf 15034097864) (lf 100067101294636) (lf 15034097864) (lf 15034097864)) (node (lf 139104127393965) (lf 9372062998708729348180) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 43432789794823) (lf 3359103) (lf 9076861010750892507148) (lf 43432789794823)) (node (lf 2056371) (lf 7822338307344378200092) (lf 2056371) (lf 2056371)) (node (lf 12691900407449987498068) (lf 9150449847353957941294) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 9298262528114529304756) (lf 1130531059214909452) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14966579343) (lf 954857684640227372) (lf 129749620555798) (lf 14966579343)) (node (lf 97926681115943860034904130) (lf 7527091324072197799966) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 14967038111) (lf 7527136373262611120182) (lf 14967038111) (lf 14967038111)) (node (lf 141304224719037) (lf 891803996086911014) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15637749927) (lf 954875276826345539) (lf 1153035866970128452) (lf 15637749927)) (node (lf 127557309112518) (lf 810740297138339880) (lf 127557309112518) (lf 127557309112518)) (node (lf 7449944167) (lf 9372062987713613070400) (lf 7449944167) (lf 7449944167)) (node (lf 3211543) (lf 138005084799064) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4764852231) (lf 3375457) (lf 108857557303304) (lf 4764852231)) (node (lf 11437512784544503578662) (lf 9150341751067296202780) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 64327403610181) (lf 109962706092076) (lf 64327403610181) (lf 64327403610181)) (node (lf 140203773485231) (lf 85221681618958) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 106505) (lf 900827138327379996) (lf 1153029266276384782) (lf 106505)) (node (lf 12953559221) (lf 9150548916650155622428) (lf 12953559221) (lf 12953559221)) (node (lf 2056413) (lf 1135002771931119662) (lf 2056413) (lf 2056413)) (node (lf 136905775538391) (lf 85221681332238) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1400995) (lf 963869282075697204) (lf 8707745998485074772004) (lf 1400995)) (node (lf 8412634141899923931268) (lf 7822338308443889827870) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17248821457) (lf 954863182198456374) (lf 17248821457) (lf 17248821457)) (node (lf 141304358887615) (lf 936856480001851419) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 7315234853) (lf 123158389325902) (lf 8781587036667273412678) (lf 7315234853)) (node (lf 59928551661581) (lf 9298023796645367906344) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911015) (lf 9150548940839411433544) (lf 16040911015) (lf 16040911015)) (node (lf 3178789) (lf 140753327054956) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13624254603) (lf 3309929) (lf 135247849783304) (lf 13624254603)) (node (lf 1499305) (lf 7379481341585722294300) (lf 1499305) (lf 1499305)) (node (lf 134155184283844) (lf 9150539918246993887276) (lf 134155184283844) (lf 134155184283844)) (node (lf 9224480056519836713138) (lf 138001997414408) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182981059645553156114) (lf 864777994370547742) (lf 17180049428) (lf 10182981059645553156114)) (node (lf 4228309023) (lf 9150341752166807830558) (lf 4228309023) (lf 4228309023)) (node (lf 6510321693) (lf 9297978767246163886132) (lf 6510321693) (lf 6510321693)) (node (lf 9150697582724241866934) (lf 138004279394324) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8412526037914533249156) (lf 13087719478) (lf 8707908128071660404772) (lf 8412526037914533249156)) (node (lf 1035945575395639430) (lf 9150548917749667250206) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990887) (lf 7527172407557188288576) (lf 1990887) (lf 1990887)) (node (lf 141303956119745) (lf 1130517868967493702) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 3154436111) (lf 1117009268907638868) (lf 1098992666073038928) (lf 3154436111)) (node (lf 8707854109071898132676) (lf 1116985074618318888) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136904835899561) (lf 9371900864724097204300) (lf 136904835899561) (lf 136904835899561)) (node (lf 3424567) (lf 1062926485121237000) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155653) (lf 3408193) (lf 747675606019325960) (lf 155653)) (node (lf 131403384971407) (lf 14362001475) (lf 9076843033735778336848) (lf 131403384971407)) (node (lf 8707854109071898083468) (lf 9150539916047970631720) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1049465172316979368) (lf 138552156323916) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1155085) (lf 3309933) (lf 1071986461069115400) (lf 1155085)) (node (lf 16711688373) (lf 9297942725255005323292) (lf 16711688373) (lf 16711688373)) (node (lf 65426915254295) (lf 136350985551916) (lf 65426915254295) (lf 65426915254295)) (node (lf 68727597867093) (lf 8255111176) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 30238650327047) (lf 86866653634590) (lf 1044949469739221012) (lf 30238650327047)) (node (lf 12953575599) (lf 7084324430306089467934) (lf 12953575599) (lf 12953575599)) (node (lf 6241755165) (lf 105565196386356) (lf 6241755165) (lf 6241755165)) (node (lf 66528440393817) (lf 108862053597206) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 88859811120685952419553314) (lf 954868679756480547) (lf 7674728331454972461094) (lf 88859811120685952419553314)) (node (lf 40136939708425) (lf 138549069316126) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925283) (lf 9150485886046581620800) (lf 1925283) (lf 1925283)) (node (lf 1157564758855778496) (lf 1130533262130511942) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 1204363) (lf 3457353) (lf 114354578178056) (lf 1204363)) (node (lf 532525) (lf 16912769148) (lf 9076870070726705397868) (lf 532525)) (node (lf 53331750412361) (lf 9150368781461153497132) (lf 53331750412361) (lf 53331750412361)) (node (lf 68726792478797) (lf 1144050653250650190) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 918820095354028164) (lf 3424633) (lf 7674737324360576057356) (lf 918820095354028164)) (node (lf 1564861) (lf 7379562406379015110684) (lf 1564861) (lf 1564861)) (node (lf 53332287348821) (lf 7822239238048180518958) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104933028021) (lf 85221546557452) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10478164980977407000588) (lf 918826693899681832) (lf 1071947978161569814) (lf 10478164980977407000588)) (node (lf 581699) (lf 6715425577628246376478) (lf 581699) (lf 581699)) (node (lf 6510338079) (lf 9298113875234985246772) (lf 6510338079) (lf 6510338079)) (node (lf 1040507) (lf 936838892849070116) (lf 1040507) (lf 1040507))) (node (node (lf 22542605918217) (lf 13422362691) (lf 1153056755678101542) (lf 22542605918217)) (node (lf 57730333745161) (lf 6715398561528040243240) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443580645) (lf 9150539929242110165056) (lf 16443580645) (lf 16443580645)) (node (lf 3178761) (lf 1130537660848177232) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074117765) (lf 3539287) (lf 1098969576328445960) (lf 11074117765)) (node (lf 11363716799950764785684) (lf 7895918118056491204636) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 16309199059) (lf 7527136367765052981292) (lf 16309199059) (lf 16309199059)) (node (lf 9298226494919463764140) (lf 138552827412566) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 86871016292486) (lf 3506559) (lf 1071934784021905422) (lf 86871016292486)) (node (lf 1548349) (lf 9371864809538799108124) (lf 1548349) (lf 1548349)) (node (lf 761939) (lf 9150485876150976970798) (lf 761939) (lf 761939)) (node (lf 69827109511223) (lf 1130538755796418572) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 15101075615) (lf 1144008871808172067) (lf 1108015258624950294) (lf 15101075615)) (node (lf 117111747322053) (lf 7527136360068471586846) (lf 117111747322053) (lf 117111747322053)) (node (lf 12986944728738600517712) (lf 9150449851752004452406) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445872513899808129212) (lf 1044926383417786406) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 90068884478223274941366282) (lf 13690830915) (lf 140750642413636) (lf 90068884478223274941366282)) (node (lf 7181295691) (lf 9371756729744811786280) (lf 7181295691) (lf 7181295691)) (node (lf 7449927751) (lf 9371864833728054919240) (lf 7449927751) (lf 7449927751)) (node (lf 3391773) (lf 17181925464) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 114355115524104) (lf 13355835527)) (node (lf 16577388711) (lf 7527046286976412385308) (lf 16577388711) (lf 16577388711)) (node (lf 102762974726248130400632900) (lf 7896125292435443646508) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139654017663150) (lf 10402037768) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1204243) (lf 963877533110681628) (lf 8707800029585975410702) (lf 1204243)) (node (lf 16980091061) (lf 138548935098396) (lf 16980091061) (lf 16980091061)) (node (lf 1826971) (lf 9150548926545760272430) (lf 1826971) (lf 1826971)) (node (lf 136905775308983) (lf 1130537656418992142) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 88255274378863047984037892) (lf 13087703092) (lf 936838888352776228) (lf 88255274378863047984037892)) (node (lf 98531217821735768226848834) (lf 954849988058923038) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 827459) (lf 8265096208204882935862) (lf 827459) (lf 827459)) (node (lf 9445881521099197104318) (lf 138001863344196) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 130303739125901) (lf 136352529055822) (lf 1071965570348023878) (lf 130303739125901)) (node (lf 130305886871749) (lf 7896107275837910876200) (lf 130305886871749) (lf 130305886871749)) (node (lf 1908841) (lf 139651399532616) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 1130538762775740532) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286739) (lf 3547567) (lf 78071231266824) (lf 286739)) (node (lf 1071961176664260774) (lf 1135024762163740739) (lf 9076897076931306881104) (lf 1071961176664260774)) (node (lf 61028197556295) (lf 9150548923247225389096) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449976939) (lf 9372081008709192351820) (lf 7449976939) (lf 7449976939))) (node (node (lf 3020136461) (lf 3285391) (lf 140753863868424) (lf 3020136461)) (node (lf 1581225) (lf 7896017197248293535772) (lf 1581225) (lf 1581225)) (node (lf 103367511432038939215151174) (lf 9372080991117006307372) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68727329300533) (lf 129752774836232) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10256777031044682629126) (lf 963857187447791646) (lf 17180590100) (lf 10256777031044682629126)) (node (lf 12819292319) (lf 7895981169550786134046) (lf 12819292319) (lf 12819292319)) (node (lf 16980386013) (lf 9371846808334429126708) (lf 16980386013) (lf 16980386013)) (node (lf 141303956300021) (lf 138004279394326) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 100617059377319) (lf 12886237248) (lf 891803991590617126) (lf 100617059377319)) (node (lf 57730333745223) (lf 9372080983420424912926) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876069) (lf 7822338327135587500096) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 1130538759688732742) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7158066364012550996100) (lf 3391821) (lf 747687700647411720) (lf 7158066364012550996100)) (node (lf 12148170899) (lf 17046683715) (lf 12148170899) (lf 12148170899)) (node (lf 6510223437) (lf 7896017206044386557996) (lf 6510223437) (lf 6510223437)) (node (lf 13429788191944442740780) (lf 123159530176596) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 918828892453707908) (lf 3375485) (lf 8707800028486463782924) (lf 918828892453707908)) (node (lf 2056381) (lf 105563585773596) (lf 2056381) (lf 2056381)) (node (lf 66526963769431) (lf 9371765740242601426990) (lf 66526963769431) (lf 66526963769431)) (node (lf 139104664461493) (lf 747682759690207244) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 990895282651873420) (lf 11274838056) (lf 1062957271447273494) (lf 990895282651873420)) (node (lf 1630403) (lf 810734799580200990) (lf 1630403) (lf 1630403)) (node (lf 8523604047) (lf 123157382692916) (lf 8523604047) (lf 8523604047)) (node (lf 2056427) (lf 1130531060825522212) (lf 2056427) (lf 2056427))) (node (node (lf 57727112241161) (lf 1117002671837872200) (lf 1153030369411907652) (lf 57727112241161)) (node (lf 128106595147973) (lf 783718699374067752) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676933) (lf 9150548936441364922432) (lf 15906676933) (lf 15906676933)) (node (lf 3326217) (lf 140754334384208) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1105927) (lf 3342681) (lf 936856480001851400) (lf 1105927)) (node (lf 12685058213) (lf 9371657643955939688476) (lf 12685058213) (lf 12685058213)) (node (lf 16309182611) (lf 8265006130714777223212) (lf 16309182611) (lf 16309182611)) (node (lf 69826438324271) (lf 138553498501216) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 783713206178758790) (lf 878288799225069596) (lf 7674593210272011567118) (lf 783713206178758790)) (node (lf 8389140541) (lf 1134992876326469660) (lf 8389140541) (lf 8389140541)) (node (lf 1007711) (lf 112161863598126) (lf 1007711) (lf 1007711)) (node (lf 69826975260727) (lf 747682759824424974) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 123158188507292) (lf 107214061289518) (lf 140753998102550) (lf 123158188507292)) (node (lf 117111478853765) (lf 105563719991326) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401457315920) (lf 109963377180726) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14093884496544902529086) (lf 1071947981182058534) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11745452171) (lf 1135019264605519939) (lf 9076861041537218084932) (lf 11745452171)) (node (lf 15772246155) (lf 9150404808059149271080) (lf 15772246155) (lf 15772246155)) (node (lf 6912794663) (lf 1135017065582280776) (lf 6912794663) (lf 6912794663)) (node (lf 3522845) (lf 1130538761970434152) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4899282953) (lf 3228003) (lf 1098992666072973320) (lf 4899282953)) (node (lf 12953510069) (lf 94568469331996) (lf 12953510069) (lf 12953510069)) (node (lf 134704470319301) (lf 954857684640317484) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986913395) (lf 90170355646472) (lf 7986913395) (lf 7986913395))) (node (node (lf 29139004465171) (lf 13087506460) (lf 1153035863346249742) (lf 29139004465171)) (node (lf 9298023808193998979228) (lf 9372080982320913285148) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 2056395) (lf 139649654702126) (lf 2056395) (lf 2056395)) (node (lf 140204310323415) (lf 137999849668628) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 95119098552453) (lf 900827140072210486) (lf 9002947946860493013028) (lf 95119098552453)) (node (lf 118210990497927) (lf 1116979577060179998) (lf 118210990497927) (lf 118210990497927)) (node (lf 106994141370981130044981282) (lf 9371900852629469298742) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304359002305) (lf 1130534361507938372) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 846771849111306380) (lf 139651063988302) (lf 9076861042636729712710) (lf 846771849111306380)) (node (lf 114912724033677) (lf 9371846801737359360040) (lf 114912724033677) (lf 114912724033677)) (node (lf 13282128667113555558440) (lf 954875276826361932) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3326247) (lf 738667307118723080) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 1107963581577674760) (lf 1138821)) (node (lf 8781505959233624260750) (lf 15033720928) (lf 140753058463832) (lf 8781505959233624260750)) (node (lf 61028197523471) (lf 139649252048936) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040960235) (lf 1144030862041055310) (lf 16040960235) (lf 16040960235))) (node (node (lf 95118293049483) (lf 3195253) (lf 639588118806249484) (lf 95118293049483)) (node (lf 1116998272919437480) (lf 7084369465202851627036) (lf 1116998272919437480) (lf 1116998272919437480)) (node (lf 135804116164807) (lf 810743595673223214) (lf 135804116164807) (lf 135804116164807)) (node (lf 112434528969722038816768052) (lf 134150821412872) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1269787) (lf 13087522846) (lf 140753998102548) (lf 1269787)) (node (lf 17114325151) (lf 9371720695450234617886) (lf 17114325151) (lf 17114325151)) (node (lf 16980353229) (lf 9371864822732938641460) (lf 16980353229) (lf 16980353229)) (node (lf 17249018103) (lf 17181138966) (lf 17249018103) (lf 17249018103))) (node (node (lf 127005875364007) (lf 1135012667535654947) (lf 1153035864956862502) (lf 127005875364007)) (node (lf 57729796874309) (lf 7084324435803647606824) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258149) (lf 9371864829330008408128) (lf 7047258149) (lf 7047258149)) (node (lf 3326211) (lf 114359611883600) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483101701) (lf 3359055) (lf 1044925280483049480) (lf 2483101701)) (node (lf 16308920467) (lf 1144050653250650179) (lf 16308920467) (lf 16308920467)) (node (lf 123159329734856) (lf 7084369473998944649260) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104127590605) (lf 138552693194836) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3154370575) (lf 3473789) (lf 1062926485121859596) (lf 3154370575)) (node (lf 2056383) (lf 7527172387765978988572) (lf 2056383) (lf 2056383)) (node (lf 66526426865737) (lf 7822284274044454305838) (lf 66526426865737) (lf 66526426865737)) (node (lf 9298276040563618513076) (lf 1130512367516958732) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10551960982613777399830) (lf 918828887084392492) (lf 114355115524118) (lf 10551960982613777399830)) (node (lf 46734412161093) (lf 9297969747952281223198) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114603743) (lf 139650057355316) (lf 17114603743) (lf 17114603743)) (node (lf 14020088513050138345532) (lf 140748495216676) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 7046766601) (lf 1144024264971190339) (lf 8781587035567761784900) (lf 7046766601)) (node (lf 114362699792580) (lf 9371729708147047514152) (lf 114362699792580) (lf 114362699792580)) (node (lf 15369543845) (lf 138551351017536) (lf 15369543845) (lf 15369543845)) (node (lf 3277077) (lf 138004547862616) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764803079) (lf 3490139) (lf 1107993268392067080) (lf 4764803079)) (node (lf 1499191) (lf 7527028272577902870556) (lf 1499191) (lf 1499191)) (node (lf 64327135158341) (lf 9371810775139363586092) (lf 64327135158341) (lf 64327135158341)) (node (lf 69826438094895) (lf 139654620758136) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 122889) (lf 878300893853155356) (lf 7674728318260832927758) (lf 122889)) (node (lf 4094009373) (lf 9298113862040845713436) (lf 4094009373) (lf 4094009373)) (node (lf 1827037) (lf 1008901980485697582) (lf 1827037) (lf 1827037)) (node (lf 113039213253971786519593014) (lf 891797947900542990) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 417827) (lf 98961281540148) (lf 9002758795676143108132) (lf 417827)) (node (lf 125908377182341) (lf 109961766567966) (lf 125908377182341) (lf 125908377182341)) (node (lf 17248821471) (lf 9150503894947532996662) (lf 17248821471) (lf 17248821471)) (node (lf 141304358953183) (lf 140754334040102) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 59926403964965) (lf 116561319460942) (lf 936857580050448454) (lf 59926403964965)) (node (lf 59928820162629) (lf 7822284270745919422504) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257831) (lf 9298113886230101524552) (lf 15638257831) (lf 15638257831)) (node (lf 3473695) (lf 1130537662727225452) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2885787659) (lf 3211625) (lf 129749620555784) (lf 2885787659)) (node (lf 12953510057) (lf 6641611578635998052380) (lf 12953510057) (lf 12953510057)) (node (lf 134155184283858) (lf 1135001672419491884) (lf 134155184283858) (lf 134155184283858)) (node (lf 16577880275) (lf 107762541953032) (lf 16577880275) (lf 16577880275))) (node (node (lf 46732801122309) (lf 878296495940796446) (lf 9076861011850404134926) (lf 46732801122309)) (node (lf 4362592287) (lf 7084306415907579953182) (lf 4362592287) (lf 4362592287)) (node (lf 6510321749) (lf 7527091336166825705524) (lf 6510321749) (lf 6510321749)) (node (lf 9372063017957968363734) (lf 114359611818004) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 125906229436549) (lf 963870381587324982) (lf 1062939679261392932) (lf 125906229436549)) (node (lf 963880284776317062) (lf 9150539910550412492830) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1876163) (lf 138550679928886) (lf 1876163) (lf 1876163)) (node (lf 141304224751841) (lf 140750642700356) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 8707709974640019669132) (lf 14227767363) (lf 1044949469739286608) (lf 8707709974640019669132)) (node (lf 130306960629957) (lf 9298077839840896450600) (lf 130306960629957) (lf 130306960629957)) (node (lf 136904835915977) (lf 1144026463994495052) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424565) (lf 936825693675814920) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138823) (lf 3227975) (lf 127550328307720) (lf 1138823)) (node (lf 385065) (lf 1135030264486920288) (lf 140753998102616) (lf 385065)) (node (lf 100949364644899552838074382) (lf 7084333445201925619756) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943787) (lf 16643981390) (lf 16040943787) (lf 16040943787))) (node (node (lf 112710479093893) (lf 3228023) (lf 7674584201973245181964) (lf 112710479093893)) (node (lf 516147) (lf 100066027552796) (lf 516147) (lf 516147)) (node (lf 135254830145746) (lf 9371756733043346669614) (lf 135254830145746) (lf 135254830145746)) (node (lf 139104664576181) (lf 17181138952) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1302683) (lf 1144001175226966046) (lf 1044925280483049494) (lf 1302683)) (node (lf 17248559295) (lf 8264925058224903012382) (lf 17248559295) (lf 17248559295)) (node (lf 1826911) (lf 1135006070466002996) (lf 1826911) (lf 1826911)) (node (lf 16712114409) (lf 1130494776941264932) (lf 16712114409) (lf 16712114409))) (node (node (lf 8486322021408760414342) (lf 109956397858883) (lf 8707908129171172032550) (lf 8486322021408760414342)) (node (lf 57729259970569) (lf 9150359772062875484200) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 1135012667535769664) (lf 7852564549) (lf 7852564549)) (node (lf 3482023) (lf 1062963871671484496) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 936839987327189000) (lf 4630618117)) (node (lf 64324987412501) (lf 6641539521041959993372) (lf 64324987412501) (lf 64324987412501)) (node (lf 123159329734856) (lf 9150404810258172526636) (lf 123159329734856) (lf 123159329734856)) (node (lf 1135037413930598604) (lf 9372081013107238862932) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 43433863667727) (lf 3383707) (lf 1153056753933271052) (lf 43433863667727)) (node (lf 1400987) (lf 7896125283639350624284) (lf 1400987) (lf 1400987)) (node (lf 12691900403601495457864) (lf 9371810776238875213870) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 9298276040562678857908) (lf 1062934733606715404) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 999903581552459918) (lf 963864884028997667) (lf 135247849783318) (lf 999903581552459918)) (node (lf 97926090784102505085681668) (lf 100066161770526) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17114587295) (lf 864791189248278582) (lf 17114587295) (lf 17114587295)) (node (lf 141304224653501) (lf 1130512369261789222) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15637749925) (lf 954875284275494988) (lf 1044942872669519940) (lf 15637749925)) (node (lf 127557309112516) (lf 7822230227550390878248) (lf 127557309112516) (lf 127557309112516)) (node (lf 7986815079) (lf 9372081002112122585152) (lf 7986815079) (lf 7986815079)) (node (lf 3277079) (lf 135250333057112) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2617434119) (lf 3408225) (lf 1044943972181000200) (lf 2617434119)) (node (lf 11437512784544503578646) (lf 9297915703657241051164) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48933972254741) (lf 9150485875051465343020) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203773452463) (lf 85221546491912) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5435924489) (lf 918820090991370268) (lf 7674737325460087685134) (lf 5435924489)) (node (lf 12953559213) (lf 123155772080156) (lf 12953559213) (lf 12953559213)) (node (lf 1810587) (lf 116559910174766) (lf 1810587) (lf 1810587)) (node (lf 140204444672231) (lf 1044920335231418382) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1466531) (lf 963877534721294388) (lf 7674737337554715590692) (lf 1466531)) (node (lf 8412670170696942895236) (lf 112160789856286) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1153045214564942032) (lf 12214452278) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 140204310388959) (lf 936856485035114564) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 7315234829) (lf 1335374) (lf 9076734941847163109446) (lf 7315234829)) (node (lf 100344237589254090412032012) (lf 9371810772940340330536) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577781959) (lf 9371909869724328706120) (lf 16577781959) (lf 16577781959)) (node (lf 3195173) (lf 140754334613612) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11476787339) (lf 3342697) (lf 17180590088) (lf 11476787339)) (node (lf 16711606441) (lf 7822203199355556839452) (lf 16711606441) (lf 16711606441)) (node (lf 1761367) (lf 117659287601196) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 114359611817992) (lf 2007157) (lf 2007157))) (node (node (lf 10182981059645083369476) (lf 900806791725080606) (lf 936838887815544852) (lf 10182981059645083369476)) (node (lf 8523341879) (lf 9297915704756752678942) (lf 8523341879) (lf 8523341879)) (node (lf 6241820749) (lf 7379562419573154644020) (lf 6241820749) (lf 6241820749)) (node (lf 9372063017957162926262) (lf 138004547862548) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 8412526040113556504708) (lf 1144014369366499382) (lf 9076843009546522525732) (lf 8412526040113556504708)) (node (lf 1646665) (lf 9298122870339612098590) (lf 1646665) (lf 1646665)) (node (lf 1892547) (lf 900825483825446976) (lf 1892547) (lf 1892547)) (node (lf 1157564759124410592) (lf 108862053744710) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 7449468967) (lf 1135023667417153620) (lf 1107999865461997648) (lf 7449468967)) (node (lf 8117504253868195217548) (lf 1134999473396236328) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 128108474212521) (lf 117661435084876) (lf 128108474212521) (lf 128108474212521)) (node (lf 3359035) (lf 140746883694600) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 286725) (lf 3440961) (lf 882783596853706760) (lf 286725)) (node (lf 131403384938639) (lf 14362894422) (lf 1153049061915164752) (lf 131403384938639)) (node (lf 61028331806791) (lf 9298113868637915480104) (lf 61028331806791) (lf 61028331806791)) (node (lf 9150634525732254580904) (lf 139651667968076) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1946263563) (lf 3162479) (lf 1099008059235991560) (lf 1946263563)) (node (lf 1482921) (lf 9371729701549977747484) (lf 1482921) (lf 1482921)) (node (lf 47834326425623) (lf 138550008840236) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727597867061) (lf 16845045768) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 47830836371463) (lf 107212987547678) (lf 1107999865461932052) (lf 47830836371463)) (node (lf 12953575583) (lf 7379472335485979164702) (lf 12953575583) (lf 12953575583)) (node (lf 8389369885) (lf 9298023803242437673012) (lf 8389369885) (lf 8389369885)) (node (lf 66528440295513) (lf 138001997414422) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 88859811084653856798556166) (lf 954868679756505152) (lf 882796792335859750) (lf 88859811084653856798556166)) (node (lf 48933703852103) (lf 139648580960286) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990851) (lf 9298059838636526469184) (lf 1990851) (lf 1990851)) (node (lf 1157563659344150720) (lf 1071965573368102982) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 1335435) (lf 3244363) (lf 127550328324104) (lf 1335435)) (node (lf 532521) (lf 16912449603) (lf 9076897092324469669996) (lf 532521)) (node (lf 5436465225) (lf 7084360466799689891884) (lf 5436465225) (lf 5436465225)) (node (lf 68726792233005) (lf 1144052852273938510) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918828891447050372) (lf 3449251) (lf 1153030365653811212) (lf 918828891447050372)) (node (lf 1548467) (lf 7527136358968959959068) (lf 1548467) (lf 1548467)) (node (lf 48934106603593) (lf 100067235512366) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905641205973) (lf 137998104690700) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10478164998020038606868) (lf 954870334661230632) (lf 140748628738070) (lf 10478164998020038606868)) (node (lf 614467) (lf 7084360459103108497438) (lf 614467) (lf 614467)) (node (lf 6376054863) (lf 9371900851529957670964) (lf 6376054863) (lf 6376054863)) (node (lf 2072827) (lf 1130517866685792292) (lf 2072827) (lf 2072827))) (node (node (lf 57727112241189) (lf 13423370312) (lf 7674737355146901635140) (lf 57727112241189)) (node (lf 99135164195684672269221896) (lf 7084333443002902364200) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241477) (lf 9298113881832055013440) (lf 15638241477) (lf 15638241477)) (node (lf 3211529) (lf 1130538760359821392) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3178841) (lf 1107976775717404680) (lf 13221601413)) (node (lf 12148170917) (lf 86871887822876) (lf 12148170917) (lf 12148170917)) (node (lf 14295916691) (lf 864785691690139692) (lf 14295916691) (lf 14295916691)) (node (lf 1135037413527748780) (lf 139652339056726) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 95667109314694) (lf 3539327) (lf 6125057700878335901710) (lf 95667109314694)) (node (lf 4362575925) (lf 954848888547295260) (lf 4362575925) (lf 4362575925)) (node (lf 761931) (lf 9298059828740921819182) (lf 761931) (lf 761931)) (node (lf 66528440279127) (lf 140747891376140) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 1581213) (lf 864786790463569966) (lf 140753326931990) (lf 1581213)) (node (lf 125907840344261) (lf 864777995108745246) (lf 125907840344261) (lf 125907840344261)) (node (lf 12986944728738600517712) (lf 9298023804341949300790) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9335178535360133824700) (lf 1130531060959739942) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11745468587) (lf 13691805772) (lf 8707908145663846449220) (lf 11745468587)) (node (lf 99740291179273090748661770) (lf 7084369471799921393704) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449927719) (lf 954873077803106376) (lf 7449927719) (lf 7449927719)) (node (lf 3440925) (lf 1130533264412213352) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13356032135) (lf 3539297) (lf 1044949469739221000) (lf 13356032135)) (node (lf 135801968418983) (lf 774704903049543708) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762089264516544363790356) (lf 112161729380396) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139654017630382) (lf 16844488712) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1543675923) (lf 1008913529384468508) (lf 8781587005880947834894) (lf 1543675923)) (node (lf 12684992669) (lf 139648446742556) (lf 12684992669) (lf 12684992669)) (node (lf 1728715) (lf 123156980039726) (lf 1728715) (lf 1728715)) (node (lf 140204310421719) (lf 140747891392526) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 88255274414891845003001860) (lf 1135006070465912884) (lf 8560226089090658467876) (lf 88255274414891845003001860)) (node (lf 98531217785703672605851654) (lf 963857187447881758) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 827427) (lf 116560447045686) (lf 827427) (lf 827427)) (node (lf 9408965512754617893054) (lf 1130531062973005892) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 103915460010125) (lf 138546787237955) (lf 1107994367903858758) (lf 103915460010125)) (node (lf 112713566560397) (lf 109962437656616) (lf 112713566560397) (lf 112713566560397)) (node (lf 66527500509225) (lf 9298276015816687157320) (lf 66527500509225) (lf 66527500509225)) (node (lf 3211559) (lf 140754334679156) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548883) (lf 3178821) (lf 1044913185854963720) (lf 548883)) (node (lf 1071952929991475342) (lf 1135024766928781398) (lf 1153055658985029712) (lf 1071952929991475342)) (node (lf 43435743043599) (lf 123156577386536) (lf 43435743043599) (lf 43435743043599)) (node (lf 7315742795) (lf 14227767374) (lf 7315742795) (lf 7315742795))) (node (node (lf 5167620109) (lf 3309935) (lf 140753998102536) (lf 5167620109)) (node (lf 16711688361) (lf 8264952078723155656732) (lf 16711688361) (lf 16711688361)) (node (lf 103366625961301253300994070) (lf 7084360467899201519662) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727329169461) (lf 138004547862536) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10256777044239291965458) (lf 963877533244899358) (lf 1062977062656868372) (lf 10256777044239291965458)) (node (lf 17114325175) (lf 94568603549726) (lf 17114325175) (lf 17114325175)) (node (lf 14832804045) (lf 918833285265195060) (lf 14832804045) (lf 14832804045)) (node (lf 136905775554793) (lf 129752774836246) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 96218610196615) (lf 12885450816) (lf 936839987864404006) (lf 96218610196615)) (node (lf 48933166964745) (lf 6420241649148895789096) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315726437) (lf 112163071557696) (lf 7315726437) (lf 7315726437)) (node (lf 3260675) (lf 140750777180230) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3457357) (lf 891802890870751240) (lf 1089541)) (node (lf 16308936883) (lf 17047249022) (lf 16308936883) (lf 16308936883)) (node (lf 6510223433) (lf 98967589650476) (lf 6510223433) (lf 6510223433)) (node (lf 139104127639757) (lf 9150593983432754987092) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1171471) (lf 3391869) (lf 9002947933666353479692) (lf 1171471)) (node (lf 1564851) (lf 9150449837458353291292) (lf 1564851) (lf 1564851)) (node (lf 66526426882121) (lf 7379562416274619760686) (lf 66526426882121) (lf 66526426882121)) (node (lf 139104664330421) (lf 1130494775330652172) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1302559) (lf 13087604776) (lf 140750642249750) (lf 1302559)) (node (lf 1663171) (lf 7822230222052832739358) (lf 1663171) (lf 1663171)) (node (lf 6375989279) (lf 9150593965840568942644) (lf 6375989279) (lf 6375989279)) (node (lf 2072701) (lf 1130533259848810532) (lf 2072701) (lf 2072701))) (node (node (lf 2751766537) (lf 1135017065582231619) (lf 936856480538820676) (lf 2751766537)) (node (lf 128107132035271) (lf 7822203205952626606120) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676901) (lf 9371909865326282195008) (lf 15906676901) (lf 15906676901)) (node (lf 3457297) (lf 127553751547992) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1006706695) (lf 3359067) (lf 107758045659144) (lf 1006706695)) (node (lf 16443220149) (lf 6346436651858344083484) (lf 16443220149) (lf 16443220149)) (node (lf 8929188018558074372242) (lf 105564659515436) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 61030076637231) (lf 139653010145376) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1006739465) (lf 756694358065217564) (lf 8560036925811680657422) (lf 1006739465)) (node (lf 4094074925) (lf 1144000075715428380) (lf 4094074925) (lf 4094074925)) (node (lf 778267) (lf 9150503890549486485550) (lf 778267) (lf 778267)) (node (lf 69826975162455) (lf 1130494775464869902) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 303139) (lf 11678277678) (lf 7674593222366639472676) (lf 303139)) (node (lf 125907571875973) (lf 9150449838557864919070) (lf 125907571875973) (lf 125907571875973)) (node (lf 1585320401323098192) (lf 918834384776822838) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 14093884496544902398014) (lf 1130534359494672422) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 15772016811) (lf 1144026463994478659) (lf 1153051260133146692) (lf 15772016811)) (node (lf 1053954476615417994) (lf 9297978760649094119464) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040927463) (lf 7896161336625625464904) (lf 16040927463) (lf 16040927463)) (node (lf 3359007) (lf 140753058881640) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9740205152082650513412) (lf 3260771) (lf 1107999865461932040) (lf 9740205152082650513412)) (node (lf 12282405033) (lf 9150359765465805717532) (lf 12282405033) (lf 12282405033)) (node (lf 134705007206597) (lf 963864884029276204) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577896691) (lf 137999715434504) (lf 16577896691) (lf 16577896691))) (node (node (lf 46731190509587) (lf 1116999920441557020) (lf 1044913185855569934) (lf 46731190509587)) (node (lf 1564735) (lf 6346436652957855711262) (lf 1564735) (lf 1564735)) (node (lf 1663131) (lf 9298276001523035996206) (lf 1663131) (lf 1663131)) (node (lf 140204310323383) (lf 107762541953044) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 125905692598437) (lf 918834384642531382) (lf 9076734923155465437220) (lf 125905692598437)) (node (lf 127007083520135) (lf 1134993975838097438) (lf 127007083520135) (lf 127007083520135)) (node (lf 1892581) (lf 117659958689846) (lf 1892581) (lf 1892581)) (node (lf 141304358969569) (lf 1130537660042870852) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1062952877763674276) (lf 963886874261880899) (lf 1153051260267364422) (lf 1062952877763674276)) (node (lf 130306960662733) (lf 918826688195428392) (lf 130306960662733) (lf 130306960662733)) (node (lf 108807751456828358694338600) (lf 13690847308) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3244331) (lf 747674506507681800) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 140747017928712) (lf 1204357)) (node (lf 4362461229) (lf 15033172035) (lf 1108015258624950360) (lf 4362461229)) (node (lf 100948774286038799349235726) (lf 9298275998224501112872) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726091) (lf 14362001486) (lf 15906726091) (lf 15906726091))) (node (node (lf 112710479093899) (lf 3277173) (lf 9002650696090946486284) (lf 112710479093899)) (node (lf 516157) (lf 7527091322972686172188) (lf 516157) (lf 516157)) (node (lf 135804653068487) (lf 7822230230848925761582) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104933028083) (lf 138005084798984) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 237595) (lf 1116979577060089886) (lf 891802890870751254) (lf 237595)) (node (lf 1581121) (lf 6641611579735509680158) (lf 1581121) (lf 1581121)) (node (lf 14832738461) (lf 954862082686828596) (lf 14832738461) (lf 14832738461)) (node (lf 16712130793) (lf 17180876822) (lf 16712130793) (lf 16712130793))) (node (node (lf 127005338427527) (lf 1135012667535679552) (lf 1044926379995103270) (lf 127005338427527)) (node (lf 44535120437257) (lf 7379472340983537303592) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852630117) (lf 954868679756595264) (lf 7852630117) (lf 7852630117)) (node (lf 3350935) (lf 138002668650576) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3457359) (lf 1062939679260966920) (lf 4630585349)) (node (lf 8929043885775664726162) (lf 1144052856904466556) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027423944) (lf 7379517379178834346028) (lf 14027423944) (lf 14027423944)) (node (lf 139104127590573) (lf 139652204838996) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5301854223) (lf 3506557) (lf 140746884317196) (lf 5301854223)) (node (lf 1466539) (lf 109961632350236) (lf 1466539) (lf 1466539)) (node (lf 66526963769417) (lf 8265006131814288850990) (lf 66526963769417) (lf 66526963769417)) (node (lf 9298276040563618382004) (lf 85221547114508) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10551960982613777399822) (lf 94563235029036) (lf 1107999865461932054) (lf 10551960982613777399822)) (node (lf 55531042086981) (lf 9371756724247253647390) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321375) (lf 9298276004821570879540) (lf 15101321375) (lf 15101321375)) (node (lf 114852565098911132447113276) (lf 140754334023716) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 11342766245) (lf 112155421147203) (lf 9002947964452679057476) (lf 11342766245)) (node (lf 1044949476249747652) (lf 7379508369780556333096) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9003074085041038983332) (lf 139650862661696) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3293461) (lf 138004682096728) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1543626759) (lf 3539291) (lf 140750642249736) (lf 1543626759)) (node (lf 65424633258007) (lf 7822176177757792567324) (lf 65424633258007) (lf 65424633258007)) (node (lf 46734814781461) (lf 7527172396562072010796) (lf 46734814781461) (lf 46734814781461)) (node (lf 13503584176538450182190) (lf 139654889193596) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 5435940873) (lf 878301993364799516) (lf 882783598196326414) (lf 5435940873)) (node (lf 8389107757) (lf 9371900838335818137628) (lf 8389107757) (lf 8389107757)) (node (lf 1810643) (lf 11677581358) (lf 1810643) (lf 1810643)) (node (lf 113038991888536552793096246) (lf 936833944174329870) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1351843) (lf 107214463942708) (lf 1153012775078117412) (lf 1351843)) (node (lf 8412670172896167502018) (lf 9298059819944828796958) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101305041) (lf 9298077847537477845046) (lf 15101305041) (lf 15101305041)) (node (lf 141304358953151) (lf 891820488761327684) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 59926403964941) (lf 117653516173379) (lf 8560226107782356140102) (lf 59926403964941)) (node (lf 44535388872717) (lf 105564391079976) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577847527) (lf 9371900862525073948744) (lf 16577847527) (lf 16577847527)) (node (lf 3490079) (lf 1108015261108060268) (lf 3490079) (lf 3490079)))) (node (node (node (lf 5033287691) (lf 3228009) (lf 130849266401288) (lf 5033287691)) (node (lf 1581239) (lf 6715398554930970476572) (lf 1581239) (lf 1581239)) (node (lf 134154714497220) (lf 1144008871808450604) (lf 134154714497220) (lf 134154714497220)) (node (lf 16577880243) (lf 138001863180296) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182836931262867980292) (lf 810734798842003486) (lf 1153055654555844622) (lf 10182836931262867980292)) (node (lf 8523358271) (lf 7822176178857304195102) (lf 8523358271) (lf 8523358271)) (node (lf 6510321741) (lf 819754093462863924) (lf 6510321741) (lf 6510321741)) (node (lf 9372063017957968363702) (lf 138002668584980) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 8412526040113757855906) (lf 12215148598) (lf 1107975676206186532) (lf 8412526040113757855906)) (node (lf 1035937878814244998) (lf 9298113863140357341214) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1876131) (lf 139650191573046) (lf 1876131) (lf 1876131)) (node (lf 141304224751809) (lf 140754334285892) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1062952877763625100) (lf 14228676692) (lf 1062963868517204048) (lf 1062952877763625100)) (node (lf 121509793800333) (lf 963862685006020648) (lf 121509793800333) (lf 121509793800333)) (node (lf 128108608430249) (lf 116561923440716) (lf 128108608430249) (lf 128108608430249)) (node (lf 3522869) (lf 76971719622664) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204359) (lf 3260743) (lf 129749619998728) (lf 1204359)) (node (lf 532527) (lf 16643981347) (lf 9076861061328427384936) (lf 532527)) (node (lf 1712209) (lf 7379481350381815316524) (lf 1712209) (lf 1712209)) (node (lf 15772246187) (lf 16912449614) (lf 15772246187) (lf 15772246187))) (node (node (lf 112711552835717) (lf 3252619) (lf 8560036924712169029644) (lf 112711552835717)) (node (lf 516123) (lf 9150404801462079504412) (lf 516123) (lf 516123)) (node (lf 135254360342726) (lf 7084369475098456277038) (lf 135254360342726) (lf 135254360342726)) (node (lf 134706483601589) (lf 17180876808) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1269907) (lf 1144021518340046878) (lf 1107975676205760534) (lf 1269907)) (node (lf 1581245) (lf 95668115193886) (lf 1581245) (lf 1581245)) (node (lf 6510338135) (lf 1144013269854961716) (lf 6510338135) (lf 6510338135)) (node (lf 17249018089) (lf 882795697320525860) (lf 17249018089) (lf 17249018089))) (node (node (lf 8486322024707295297670) (lf 954873085252239432) (lf 9076843010646034153510) (lf 8486322024707295297670)) (node (lf 57730333810761) (lf 9297933724652820332584) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852564517) (lf 1144019866924728384) (lf 7852564517) (lf 7852564517)) (node (lf 3514795) (lf 1130533262801600592) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 3539285) (lf 91265370996744) (lf 2483200005)) (node (lf 64325524299797) (lf 6715326497336932417564) (lf 64325524299797) (lf 64325524299797)) (node (lf 1728595) (lf 9297978762848117375020) (lf 1728595) (lf 1728595)) (node (lf 1135037413930598572) (lf 123159664394326) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 96217938911371) (lf 3408255) (lf 936826793187508238) (lf 96217938911371)) (node (lf 2056363) (lf 112160655638556) (lf 2056363) (lf 2056363)) (node (lf 12691900407449987498056) (lf 7527172397661583638574) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2023543) (lf 1130533258238197772) (lf 2023543) (lf 2023543))) (node (node (lf 1302685) (lf 11544059948) (lf 17180590102) (lf 1302685)) (node (lf 97926681079912863791333380) (lf 9150404802561591132190) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1144037465621446814) (lf 7822284278442500816950) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9445872513900345131228) (lf 936839992360697894) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 127554691580068) (lf 963882483530252364) (lf 1062957271447437380) (lf 127554691580068)) (node (lf 1663051) (lf 98967321215016) (lf 1663051) (lf 1663051)) (node (lf 7047274567) (lf 7822338331533634011208) (lf 7047274567) (lf 7047274567)) (node (lf 3293463) (lf 138005219033176) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4764917767) (lf 3440993) (lf 1062958370958917640) (lf 4764917767)) (node (lf 12282388647) (lf 6641602571436743295004) (lf 12282388647) (lf 12282388647)) (node (lf 64327403610133) (lf 9298059827641410191404) (lf 64327403610133) (lf 64327403610133)) (node (lf 139654017663206) (lf 137998104625160) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 663565) (lf 918841536836894748) (lf 891790797451083790) (lf 663565)) (node (lf 16980123837) (lf 9150593952646429409308) (lf 16980123837) (lf 16980123837)) (node (lf 1827027) (lf 9150539919346505515054) (lf 1827027) (lf 1827027)) (node (lf 140204444672215) (lf 1062934733740933134) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1351717) (lf 1008913530995081268) (lf 891802892078989348) (lf 1351717)) (node (lf 8412670172895966150788) (lf 9150503881753393463326) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 843877) (lf 1116992771199713334) (lf 843877) (lf 843877)) (node (lf 9445881521099734106334) (lf 936856482887630916) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 59926403915789) (lf 639043) (lf 1153035867104346182) (lf 59926403915789)) (node (lf 100344827939109294114947084) (lf 7527172394363048755240) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577781927) (lf 123158724870216) (lf 16577781927) (lf 16577781927)) (node (lf 3260709) (lf 1130537662861443182) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13624270987) (lf 3178861) (lf 1062977062656868360) (lf 13624270987)) (node (lf 2039991) (lf 7895990175650529263644) (lf 2039991) (lf 2039991)) (node (lf 65426915254355) (lf 9150548925446248644652) (lf 65426915254355) (lf 65426915254355)) (node (lf 68727597867123) (lf 138002668584968) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10182981059645553156100) (lf 900827138461597726) (lf 936856480001851412) (lf 10182981059645553156100)) (node (lf 4228243487) (lf 9371702681051725103134) (lf 4228243487) (lf 4228243487)) (node (lf 8389369941) (lf 7527136372163099492404) (lf 8389369941) (lf 8389369941)) (node (lf 9372058511608756486326) (lf 138005084798996) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1368103) (lf 900825483422752832) (lf 1153049058962374692) (lf 1368103)) (node (lf 44535120453701) (lf 123155906297886) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892515) (lf 7822320312737077985344) (lf 1892515) (lf 1892515)) (node (lf 1157564759124410560) (lf 138001997561926) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 7449468943) (lf 1144030862041055299) (lf 140751447720016) (lf 7449468943)) (node (lf 8707800064226900869260) (lf 1144006672785195048) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136904835670185) (lf 9298122895628379537484) (lf 136904835670185) (lf 136904835670185)) (node (lf 3391803) (lf 78066667864072) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 548869) (lf 3506497) (lf 891790796242665480) (lf 548869)) (node (lf 131404458745999) (lf 1117010363385823299) (lf 9076861048134287851600) (lf 131404458745999)) (node (lf 44535523106831) (lf 9371900844932887904296) (lf 44535523106831) (lf 44535523106831)) (node (lf 1117020816129196200) (lf 9298276018015710412876) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 3020005387) (lf 3211631) (lf 1108015258624950280) (lf 3020005387)) (node (lf 16711590057) (lf 7084360458003596869660) (lf 16711590057) (lf 16711590057)) (node (lf 65426781003799) (lf 139649520484396) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528305913909) (lf 127553751547912) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 47832447049751) (lf 954849988058832926) (lf 140751447654420) (lf 47832447049751)) (node (lf 17114341567) (lf 774706002561171486) (lf 17114341567) (lf 17114341567)) (node (lf 15101305045) (lf 9371810779537410097204) (lf 15101305045) (lf 15101305045)) (node (lf 66528306077785) (lf 138002668584982) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 88859811120682653817520134) (lf 963875879145463872) (lf 8707745999584586399782) (lf 88859811120682653817520134)) (node (lf 57729796874311) (lf 9298275992726942973982) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990819) (lf 9371846814931498893376) (lf 1990819) (lf 1990819)) (node (lf 3187075) (lf 1130534361642156102) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597579) (lf 3293515) (lf 129749620015112) (lf 1597579)) (node (lf 3691421747) (lf 16913031292) (lf 1153056760912593012) (lf 3691421747)) (node (lf 6510223439) (lf 7379508371979579588652) (lf 6510223439) (lf 6510223439)) (node (lf 13429720636300764741676) (lf 9150548947436481200212) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 918828892453707914) (lf 3187075) (lf 936825694213242892) (lf 918828892453707914)) (node (lf 1548459) (lf 864776895597117468) (lf 1548459) (lf 1548459)) (node (lf 66526426882133) (lf 9150404811357684154414) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905641074869) (lf 85221546573836) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10478164998020038606860) (lf 963877533915988008) (lf 936856480001851414) (lf 10478164998020038606860)) (node (lf 680003) (lf 7379508364282998194206) (lf 680003) (lf 680003)) (node (lf 8523604055) (lf 117659824472116) (lf 8523604055) (lf 8523604055)) (node (lf 2089211) (lf 1044925283906158628) (lf 2089211) (lf 2089211))) (node (node (lf 2751782921) (lf 1117002669690388552) (lf 891820484265033796) (lf 2751782921)) (node (lf 99135754527527676485877768) (lf 7379481348182792060968) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241445) (lf 9371900858127027437632) (lf 15638241445) (lf 15638241445)) (node (lf 3260681) (lf 140751448268880) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221798021) (lf 3211609) (lf 140748628738056) (lf 13221798021)) (node (lf 16443154611) (lf 9150296715071022415900) (lf 16443154611) (lf 16443154611)) (node (lf 16309215443) (lf 7822284272944942678060) (lf 16309215443) (lf 16309215443)) (node (lf 1957999) (lf 9372062999808240975958) (lf 1957999) (lf 1957999))) (node (node (lf 95668115988618) (lf 116561319460899) (lf 7674584203072756809742) (lf 95668115988618)) (node (lf 4362575917) (lf 10469621788) (lf 4362575917) (lf 4362575917)) (node (lf 778323) (lf 9371846805035894243374) (lf 778323) (lf 778323)) (node (lf 66528440148023) (lf 85221680775182) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1843357) (lf 918829986596020270) (lf 140753461166102) (lf 1843357)) (node (lf 112713432342661) (lf 7822284265248361283614) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401457348696) (lf 9371810780636921724982) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2089087) (lf 1062940781927301158) (lf 2089087) (lf 2089087))) (node (node (lf 11611234443) (lf 1117004865827602499) (lf 1153049061109858372) (lf 11611234443)) (node (lf 15772262603) (lf 819747496393097256) (lf 15772262603) (lf 15772262603)) (node (lf 7986798663) (lf 13422411848) (lf 7986798663) (lf 7986798663)) (node (lf 3473693) (lf 1130534363923857512) (lf 3473693) (lf 3473693)))) (node (node (node (lf 108862792384647) (lf 3162467) (lf 1062963868517138440) (lf 108862792384647)) (node (lf 135802505322663) (lf 7822194192156302082076) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974726248130400632852) (lf 9150503889449974857772) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144045712696983726) (lf 10402054152) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14161436819) (lf 10940022812) (lf 9002947934765865107470) (lf 14161436819)) (node (lf 16980091053) (lf 9298275991627431346204) (lf 16980091053) (lf 16980091053)) (node (lf 2056403) (lf 136351119769646) (lf 2056403) (lf 2056403)) (node (lf 140204310421687) (lf 90170355646484) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 88255274414894044026257412) (lf 1144013269854871604) (lf 8707800041680603316260) (lf 88255274414894044026257412)) (node (lf 98531217821732469624815622) (lf 1008893184392675358) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 843843) (lf 9150539923744552026166) (lf 843843) (lf 843843)) (node (lf 141304359002361) (lf 1062957274601717828) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 130303739076749) (lf 138551552344142) (lf 140750776631366) (lf 130303739076749)) (node (lf 130305886871693) (lf 9150485872852442087464) (lf 130305886871693) (lf 130305886871693)) (node (lf 13282196222757368004680) (lf 9372062992111659581512) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3260711) (lf 140754334695542) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 1062927584632881160) (lf 77978150488493595035746308)) (node (lf 1071961176664260750) (lf 1144031961552699459) (lf 1153056758496673872) (lf 1071961176664260750)) (node (lf 61028197556239) (lf 136350717116456) (lf 61028197556239) (lf 61028197556239)) (node (lf 7315742763) (lf 1117009263874179150) (lf 7315742763) (lf 7315742763))) (node (node (lf 5167751181) (lf 3342703) (lf 7305550241306580729868) (lf 5167751181)) (node (lf 2040001) (lf 98966515908636) (lf 2040001) (lf 2040001)) (node (lf 103367511432038939215151126) (lf 7379508373079091216430) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 112434676557187077582389332) (lf 130852286480392) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10256777044238822162438) (lf 10940039198) (lf 140753058463764) (lf 10256777044238822162438)) (node (lf 12819226783) (lf 9150359766565317345310) (lf 12819226783) (lf 12819226783)) (node (lf 16980353237) (lf 7822338320538517733428) (lf 16980353237) (lf 16980353237)) (node (lf 16712130805) (lf 138004682096662) (lf 16712130805) (lf 16712130805))) (node (node (lf 127005338443943) (lf 13087801408) (lf 8560226090190170095654) (lf 127005338443943)) (node (lf 57729259986953) (lf 6641602578033813061672) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852597349) (lf 9150503900445091135552) (lf 7852597349) (lf 7852597349)) (node (lf 3293443) (lf 140750776918086) (lf 3293443) (lf 3293443)))) (node (node (node (lf 872488965) (lf 3490125) (lf 936838887815544840) (lf 872488965)) (node (lf 12282388627) (lf 1135043453861691459) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556937) (lf 9297969755648862617644) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104127639725) (lf 9371954912317672259668) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2080497675) (lf 3416479) (lf 9076734909961325903884) (lf 2080497675)) (node (lf 1564843) (lf 9298023790048298139676) (lf 1564843) (lf 1564843)) (node (lf 53332287332425) (lf 7527136368864564609070) (lf 53332287332425) (lf 53332287332425)) (node (lf 134705544077493) (lf 882790748511567884) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10551816850382935736334) (lf 900814488306475052) (lf 936857579513495574) (lf 10551816850382935736334)) (node (lf 1728707) (lf 98966650126366) (lf 1728707) (lf 1728707)) (node (lf 8523603999) (lf 136351522422836) (lf 8523603999) (lf 8523603999)) (node (lf 14020088513050675347516) (lf 1130538757407031332) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 7046766629) (lf 1135017070347386952) (lf 8560226106682844512324) (lf 7046766629)) (node (lf 128107132035269) (lf 95668786282536) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547845) (lf 123158187999296) (lf 16443547845) (lf 16443547845)) (node (lf 3178773) (lf 138004279394392) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1543577607) (lf 3391835) (lf 1044942872669356040) (lf 1543577607)) (node (lf 16443154597) (lf 7084306414808068325404) (lf 16443154597) (lf 16443154597)) (node (lf 1744981) (lf 9150449846254446313516) (lf 1744981) (lf 1744981)) (node (lf 69826438291535) (lf 9298276029010826690656) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 122893) (lf 774704902311346204) (lf 1153012773601722382) (lf 122893)) (node (lf 4094074909) (lf 116558702215196) (lf 4094074909) (lf 4094074909)) (node (lf 680011) (lf 9371864819434403758126) (lf 680011) (lf 680011)) (node (lf 69826975162423) (lf 882790748645785614) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 319523) (lf 13087653934) (lf 747687704002871332) (lf 319523)) (node (lf 125908377247941) (lf 9298023791147809767454) (lf 125908377247941) (lf 125908377247941)) (node (lf 141302345490641) (lf 7822338321638029361206) (lf 141302345490641) (lf 141302345490641)) (node (lf 14093884496544365527102) (lf 1130537658029604902) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8633859947400709554314) (lf 1144026468625399884) (lf 1153052359644790852) (lf 8633859947400709554314)) (node (lf 1679437) (lf 7379562412976084877352) (lf 1679437) (lf 1679437)) (node (lf 16577798375) (lf 116561655005256) (lf 16577798375) (lf 16577798375)) (node (lf 3408159) (lf 140754334580840) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1138699) (lf 3309923) (lf 140751447654408) (lf 1138699)) (node (lf 1499317) (lf 9297933718055750565916) (lf 1499317) (lf 1499317)) (node (lf 1098999269653364932) (lf 11543363628) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443662547) (lf 91269867290632) (lf 16443662547) (lf 16443662547))) (node (node (lf 29139004465157) (lf 1135014318951071772) (lf 1062927584633487374) (lf 29139004465157)) (node (lf 4362592311) (lf 6420223629252828135454) (lf 4362592311) (lf 4362592311)) (node (lf 9224371956932425629850) (lf 9372062977818008420398) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310192311) (lf 138001863180308) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 99517413499013) (lf 100060793167926) (lf 1153035864822644772) (lf 99517413499013)) (node (lf 127008023044231) (lf 7896161313535881281566) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925349) (lf 123157516910646) (lf 1925349) (lf 1925349)) (node (lf 141304358969537) (lf 1130538759554515012) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1062944631225090188) (lf 963886881576763476) (lf 1153055658313941062) (lf 1062944631225090188)) (node (lf 121510062301325) (lf 7822338313941447966760) (lf 121510062301325) (lf 121510062301325)) (node (lf 13282196222757367775272) (lf 1117004865827618892) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3309867) (lf 882782497342062600) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 114354578161672) (lf 1335429)) (node (lf 385069) (lf 15033983072) (lf 140753326932056) (lf 385069)) (node (lf 100949364644900102929465358) (lf 9372062974519473537064) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726059) (lf 1144031961552699470) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552835723) (lf 3162487) (lf 1152999579327774732) (lf 112711552835723)) (node (lf 499739) (lf 7822239228152575868956) (lf 499739) (lf 499739)) (node (lf 1108007568553951430) (lf 7896017207143898185774) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905641320661) (lf 135250333057032) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 253979) (lf 1116999920575774750) (lf 936838887815544854) (lf 253979)) (node (lf 175926223028284) (lf 7084333437505344225310) (lf 175926223028284) (lf 175926223028284)) (node (lf 16980353181) (lf 12080234548) (lf 16980353181) (lf 16980353181)) (node (lf 141303956283625) (lf 17181925398) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8486322024707362447522) (lf 1144019866924638272) (lf 1062940778773020710) (lf 8486322024707362447522)) (node (lf 57730333745221) (lf 7822194198753371848744) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693637) (lf 12885540928) (lf 7315693637) (lf 7315693637)) (node (lf 3416479) (lf 1044949473161969744) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1409392645) (lf 3539279) (lf 1098968476816801800) (lf 1409392645)) (node (lf 1482805) (lf 6198817663272125448220) (lf 1482805) (lf 1482805)) (node (lf 15034097868) (lf 7896026213243641315372) (lf 15034097868) (lf 15034097868)) (node (lf 130307497500845) (lf 9298276022413756923988) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5301985295) (lf 3539325) (lf 1153049057351761932) (lf 5301985295)) (node (lf 1466523) (lf 9371846795140289593372) (lf 1466523) (lf 1466523)) (node (lf 12691792317210438565960) (lf 105564793733166) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 9150688575524852891828) (lf 137998105247756) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12819095695) (lf 107213927071788) (lf 140751447654422) (lf 12819095695)) (node (lf 46734412128261) (lf 7084369466302363254814) (lf 46734412128261) (lf 46734412128261)) (node (lf 17114587351) (lf 9372080995515052818484) (lf 17114587351) (lf 17114587351)) (node (lf 141304224719085) (lf 1130511269750145062) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 128104447402149) (lf 112163272900684) (lf 9076734940747651481668) (lf 128104447402149)) (node (lf 127556839325892) (lf 7527082322370501181480) (lf 127556839325892) (lf 127556839325892)) (node (lf 1892455) (lf 9298276011418640646208) (lf 1892455) (lf 1892455)) (node (lf 3162391) (lf 134148673929304) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2617368583) (lf 3318163) (lf 936857579513495560) (lf 2617368583)) (node (lf 65424633159703) (lf 92369446043676) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135158293) (lf 900814488709169196) (lf 64327135158293) (lf 64327135158293)) (node (lf 13503516619794991923246) (lf 9372081032898448162936) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 663567) (lf 864776894858919964) (lf 8560172033800502018062) (lf 663567)) (node (lf 8389107741) (lf 117658213859356) (lf 8389107741) (lf 8389107741)) (node (lf 1810635) (lf 1116988373153202222) (lf 1810635) (lf 1810635)) (node (lf 140204444672243) (lf 1130517865209397262) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1368227) (lf 954862087988478004) (lf 7674728330355460833316) (lf 1368227)) (node (lf 7822338331541218279556) (lf 918821190637289502) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17248821469) (lf 9371864823832450269238) (lf 17248821469) (lf 17248821469)) (node (lf 141304358887647) (lf 1130512371275055172) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 3020201997) (lf 117660831105102) (lf 8707800060372300988486) (lf 3020201997)) (node (lf 59928820162573) (lf 9150449844055423057960) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911047) (lf 117661166649416) (lf 16040911047) (lf 16040911047)) (node (lf 3522847) (lf 1130538762238869612) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9597722763) (lf 3260777) (lf 134148203937800) (lf 9597722763)) (node (lf 16711688375) (lf 7084333436405832597532) (lf 16711688375) (lf 16711688375)) (node (lf 1098999269653364932) (lf 116559775957036) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16309182643) (lf 108862053597192) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182981046450943836164) (lf 819741998096760862) (lf 1153056754067488782) (lf 10182981046450943836164)) (node (lf 4228309039) (lf 92369580261406) (lf 4228309039) (lf 4228309039)) (node (lf 8389402717) (lf 100067638165556) (lf 8389402717) (lf 8389402717)) (node (lf 9372063017957968232630) (lf 16845045780) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 8412490009117514285188) (lf 12214362166) (lf 140748494929956) (lf 8412490009117514285188)) (node (lf 8486466154191170060422) (lf 117658348077086) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925351) (lf 9372080996614564446262) (lf 1925351) (lf 1925351)) (node (lf 141304224555201) (lf 936857584546742342) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1433647) (lf 1117009263874179139) (lf 1071971067906162768) (lf 1433647)) (node (lf 130305886822541) (lf 11274928168) (lf 130305886822541) (lf 130305886822541)) (node (lf 136904835899593) (lf 9298113888429124780108) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408183) (lf 1044912086343319560) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335431) (lf 3293511) (lf 17180033032) (lf 1335431)) (node (lf 4362444841) (lf 16643981379) (lf 1153055660595642472) (lf 4362444841)) (node (lf 53331750412365) (lf 8264925065921484406828) (lf 53331750412365) (lf 53331750412365)) (node (lf 9224444023324234301610) (lf 17046683726) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552966797) (lf 3277175) (lf 8560172032700990390284) (lf 112711552966797)) (node (lf 1007679) (lf 9297978754052024352796) (lf 1007679) (lf 1007679)) (node (lf 135254830145734) (lf 7527091332868290822190) (lf 135254830145734) (lf 135254830145734)) (node (lf 139104933028069) (lf 17181925384) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1269899) (lf 878301994170105896) (lf 140748494503958) (lf 1269899)) (node (lf 2105537) (lf 9150368773764572102686) (lf 2105537) (lf 2105537)) (node (lf 6510338127) (lf 8265096207105371308084) (lf 6510338127) (lf 6510338127)) (node (lf 1153058410315284712) (lf 1130511269615927332) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1384489) (lf 963880282359513160) (lf 1153049059096592422) (lf 1384489)) (node (lf 48933703852041) (lf 9371720700947792756776) (lf 48933703852041) (lf 48933703852041)) (node (lf 6778560549) (lf 7896161332227578953792) (lf 6778560549) (lf 6778560549)) (node (lf 3547567) (lf 1071971070926241872) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 1044926379994693640) (lf 4630683653)) (node (lf 64324987297813) (lf 7084261378811794538524) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839167571) (lf 9371765739143089799212) (lf 5839167571) (lf 5839167571)) (node (lf 1067481769849749676) (lf 9150593984532266614870) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 96217938911367) (lf 3441023) (lf 747675606019391502) (lf 96217938911367)) (node (lf 2056347) (lf 9150503880653881835548) (lf 2056347) (lf 2056347)) (node (lf 12691900407449987481672) (lf 900815588220796974) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 69827109511271) (lf 1130534357749841932) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 1581215) (lf 11543273516) (lf 1062977062656868374) (lf 1581215)) (node (lf 97926681115941660810297348) (lf 9297978755151535980574) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843297) (lf 7896071254737473241142) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131196) (lf 1130517866820010022) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1400875) (lf 13690830883) (lf 1071964470836396100) (lf 1400875)) (node (lf 5302231115) (lf 9150395800859894513704) (lf 5302231115) (lf 5302231115)) (node (lf 7047274535) (lf 112163608428616) (lf 7047274535) (lf 7047274535)) (node (lf 3326231) (lf 17181139032) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4765048839) (lf 3473761) (lf 1098987168514752520) (lf 4765048839)) (node (lf 16577388723) (lf 6715389547731715719196) (lf 16577388723) (lf 16577388723)) (node (lf 64327672045637) (lf 9371846803936382615596) (lf 64327672045637) (lf 64327672045637)) (node (lf 1144045712696983726) (lf 85221680726024) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 663561) (lf 85767142006812) (lf 936826793724870670) (lf 663561)) (node (lf 12685058221) (lf 9371954881531346681884) (lf 12685058221) (lf 12685058221)) (node (lf 1827019) (lf 9371900848231422787630) (lf 1827019) (lf 1827019)) (node (lf 140204444672183) (lf 1071941932995690510) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 29140078370853) (lf 12080021539) (lf 9076689887159191650340) (lf 29140078370853)) (node (lf 1630279) (lf 9298077834343338311710) (lf 1630279) (lf 1630279)) (node (lf 876645) (lf 1135007169977630774) (lf 876645) (lf 876645)) (node (lf 9445881521099734106302) (lf 1130517868833275972) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 95119232770189) (lf 1597518) (lf 1044943972181147718) (lf 95119232770189)) (node (lf 114912724082885) (lf 900812289685913640) (lf 114912724082885) (lf 114912724082885)) (node (lf 15503777959) (lf 136352864600136) (lf 15503777959) (lf 15503777959)) (node (lf 3309861) (lf 1130538762373087342) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13624500363) (lf 3195245) (lf 1108013059601661960) (lf 13624500363)) (node (lf 12953493673) (lf 95667980976156) (lf 12953493673) (lf 12953493673)) (node (lf 65426915254343) (lf 9371909854331165917228) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727329415253) (lf 5905801224) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 30238650327059) (lf 918821190502998046) (lf 140750776483860) (lf 30238650327059)) (node (lf 8523341871) (lf 6420241643651337650206) (lf 8523341871) (lf 8523341871)) (node (lf 6241820701) (lf 864790089736650804) (lf 6241820701) (lf 6241820701)) (node (lf 2039929) (lf 17181925396) (lf 2039929) (lf 2039929))) (node (node (lf 30239724216359) (lf 918839882200670272) (lf 9076861023945032040484) (lf 30239724216359)) (node (lf 48933166964805) (lf 9371954882630858309662) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990891) (lf 7896107289032050409536) (lf 1990891) (lf 1990891)) (node (lf 9482770506747171569856) (lf 1130531063107223622) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 61026049777679) (lf 1144030866671910996) (lf 8707908152260916215888) (lf 61026049777679)) (node (lf 8707854109071898132620) (lf 7896161319033439420456) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1117020816129425608) (lf 123158993305676) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3350935) (lf 78066802081800) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p37618 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x302a9d7c3230b8e11fc1b353ad8f4601b29d5c6f70df2175497d53a990ae1fa29d3c4df07f14e962c685eca74717b49d0d31b10e14e7e0fd8184a73b1cdc9cdc63d273315fc35853978642166c22c833ea72b1bd432c8588893f034c9a190c6893b127426e849ea58f019496353938882126a9c8c66d0b5e16229c7c45b067d490e1949242a71b013c087800300d94e2e12b937aa7130c8c1b3810b26de20729c3c5c709120d9a9c2d36300a64e0e43c806d2703215c3d4537f8b461c6c302537d8d6208b4322537b829e4dda9bcc185266601b29bbc5bf00b6061a9bac66d0e1e1be21b8c32b06e14dce08793718fce4dbe44587baa6db018c1ba52a380ca4a8a9b5c53909354da628884728d770b2c16282c7185d1ad636f87b48c8b1aec2b886b48c8319142b78640a6cf0aac15187690ec54d96217850908054d8e2de85eca6c316cc0bd535f80ee02829aec66d0d654d6e33685af0d65097e130825f05814d662c3802a82c71ffc43d4039829a00e40ee8162a6af19b49a7535580ee029237dc7270e4a1dfa37bc6f70af21bea9a9c303257d4d4606281c700ee07ca452c3290a0e14241ae47f9914a1fe29a7c5d50ea21bd29a6c1ed03ea071c051534b89321bca9a4c07701454d1e08f811901454d162218678912722a4449534380ee030a9a0c159038e00aa99fc1f70cc14cf600f8588a677172c1b2c32306c94ce6191805f06cd4cde3ee88959116225299ac1570bb21622999c6630f454cc615484eea65f22a43d2532d8bd64cae0c293298cc621c2993c817114e1e8a992c1a90366411296ec01d25b94c8e1d083871cf14c86920931f838a0822458c463116220ee452883aa63b1624394867309dd22b62e686008f2f22b43cb885b0a8d228e16483168f331e64451433d86420cf298dc8a7102d4c660a681628e5f1c8439753178b9a17fa337c7290cdd4c5633081c5058119be33784eea62716441cb85eca6231ab43a0530f877e13d41ed530d8a7204ea055c53b06261d8a053c0a7002602aa985c50d06860fea984c7270a6e1bbc3b05307822e0bf405d8134a60b1aa434c85888e931c8c3608748a6070b543128732a603218443188068e871c9c18385330ee21d842ea82dd0a161d0c309878aa5f714cc97d52ff89e612bc2a152fd8e4a143c3508744a5f71c9c3b892f9860e1d8a247c48f10821f4297bc1150a8e117409252f58a261d0a3c5c7250e821d0c33685a90b111e26007878b0f114bce30c83cca5e31c9c36b876109ba19e2977c5490e9e4bb645c8858a5d70c443b252e98b4a0d52973c5a7036e180a972c5b90bdd4b8e2c981628f6b0c343af47918f221ed2236c46b08da13ba970c53f0295158636a85610bd94b7e2d18600a5bb008c06152db84620b02633c50d07fd29b66338abf011e29b23b2c7270ec94b661948155008e00aa96bc44109dd3b861d587e08f6322a43d84885914e221216cc2d902953b7e7708edf09dd4b563ed8872a5a716cc02383589027215c4094847908e1f6e45487daa5a30eb43f0c5d125991e563ca87e08103047c040484991162122967c07d01850dce1958372a59b0cac1ba52c786564b1a962c16b00551f3696287cca597191c10752c9882a23063cd87d28f431e843e64835918220d2963c5df06e920ce41992c591762162961c6750df14b062bf86b2a57f071410752bd8a1a11c295dc51f09f210543d08832a573176c95bc32b06f14ad694d8548a5670cac958c5df06f106760ab85df03394abe284842f07f54ab66ff87691c054aae45d88328f67222c3d94881913a22023fac50907f51e7e3cf87f4a553142c17192a78e4a1d0a952c8a9101d4a8e2ef819aa543216441fc8bb107d4a7e3e1885a8f371e6c41a47a18f424a7642c8548a53748f442d48418f322102947d28f16a20514525528f827e4a3a94cc81310ae1f7a94bc13f16c14a5616d9268a52712ec948c80f1152211a3f9c7f3114a1f12919c56b24662032947c13d15611d7e393875ea51b203c4548872a517046c08f80c2a5131a141688730a50f184c31e52858fe622944585283838a082a940c5cf0bfd49fe0e2863702da07b2304c56d0de9181e303856d0c1149f62bc857f0cb949ee2b6856f0cb949e63ce88b4a4ef020c3109268a4eb175437a527386a211e2938c8b9115549861679260a4df09a4936c2b5042549ae0ac815b058149a60e281f0a4cf1f8c453880ca4cb088c62c52638e4a0b9c31c8744a48b1c8492252618e4214143428730a49b1c84282868505de493292fd247062d497640187c3915e1f0a92dc2df038a05a492c83f103d949660b482df03d51fc645787f0a4af0cb419784eea4ab129c21f8466a4a702740b781f2a4a319ec239524f8452492a926c317248e1cc2925c1c505be0b02924c1150a0a0492923d23d100549162828730a48716bc1ad46658fb2198e45387e28193198c2bb8664818f031c00d80c890131e7c40448678e4614ac3a747878f0e219c2b548c191222302920c31106061df291fc44108e548f645788aca477200491cc8bb0f9948de46187d590c61f5245cc8bb117148d604181f0a467229c4335231917222ec40047c98a3e148c5b5479d8f3a1f22633c08b011a319a917c51f0a9148b608b852305e604ca915c3c707f11536700841f1c35152e2a684c10a9548a630f82bb09dd) (ReplayFast.packedGroup 6 0xe8c0ab92a304a6158488b87ff0f561efc9c6484ba05e458c1bc800b0bc606f488b800b074606cc02793f908f6205c8ad806500160e8c0d98f251e461eac3ff884b10f615840ce88a122da16ec38285ed274a12ec2c5858f22ce113c92048a188f6205c8ad8065001606cc1d187ab0ffe15840ce81f7111e21ec2ef88a1114e15742f848a78bde002a450c00b0dfe1c1c8b5916f0cda4d3c37a91690e8e16e432a855f0bd51586450887b0016094c131916d0b761c142b0481780160e8c19185bd00a6205c1b347e38b1e1c1c9b14379a05e458c87d92b1222e21a400583a30366302c8a68379114e1f8a1bcc00b0b7e0cac0d990c727660de2605c00b02ae4a8c131916d0e0a120c60552b1a1f60cac00585e3256206f29efc03100d949068b5916f0e324902958c065256143ee005902f22c60e8c0d985e322b60ee487d81bd27de2f8a87dc053001616f41d181b321f600c403688170f564ebc3ff916d10f64f7aa04c48106cd4ece2ef85d7229a45a49cfc14f273d431e005806500c645349d990c6a80f055c13192a2a76716fc9d9540580c64ada9ffc5910b7217aa9ebc5dd27ad4f7e2ee826326ea17ac2c7916aa5df184c3a8865ca2cb1854277515780ca4aca0b1c1630f55205e005838f0366205c453c8a70f464fe2005d11725de016c8b2800b0e2a45b42e4814f04ae1c6c8b5866b0dfe458c24186d5113e222c3f38187034e40ba005d02f22ca4f7c00591630732455a9e4c49527910dd61958374a5df45949ef85d10656002c1bd92ef22994ff6286847286eb0dec1ba52ef80ca0dd2454c52125dd21fe454887ea7bf456c0059163071a40ba444c89d11114f360ed859707b201a29b9c25709124dcc9db47fb91761fec15047bb8f76222c3d3400b80164f7c03193cca2af455c9edc5d127b54fde22e84baa7bf4f7c00553b3829e069c9d953e78cda1bca9efd3df229a012c88b902f22b6172c191916309020d9c40b88a70f4643ec01881a700d94f7e03093cda18e034c81753cb8b424df29e3c5c308260d929e1c57f0cc1002e005902ea77b055c95144798daa4fac3f5447588ea135423c539d8dc612721adc32906b5426e2b786609dc3173c30047b7856a0822334c2a70411159601f845b01ca0cfc087880d0337229c3db400ba2ca066c00585650e3645ac2ca859b22ce455c9ff93cc8acb066c2e8800b0b164f9c9de85650aba19a48a6805100da1ea442b87e9030a4e748b385971dc119a62e881b927c6455c2cb93cb22cd066e9e1819a893f0ca402293fc8337456c24f819f00a6069c06980d9229a431c84d81570ba6066c88b82630cd245b224fd15b00a6002c2c5855d01a60364863909b00ee458c9e3914d02ae174c0dc849f0c094f1e06c909b01a6431c03b80530aba4f1c9fc449f8766445c19480450902127c015812d01c64e22005d3c300164f3606c909a80d3182c313400b801601a49e652338c1648ca9e2c47b0ded203e072810e80d3174c0ab800b033e066c129806901a6431c131911722da19a48ad916327be120c9e2880c8cd3174c0ab819f0336094c3348489103a222c3dd8111025a4d0a005c8690016456c40793bd8ba20cac9de480f80da002c8ad87a51152203c9efc5d106564f7c8b153d18af615f401553c7829e1ea442b87e927ed4ea61918257270e4edc9bcd3a9103d002e005916d00a619a440b88a70f464f44029806c8cd30c8c9c391168017002c06c909b27a24de48ad91630cd2453402893ff22ae4f1ca01c80f115250063d2806ca7ff0cac2d0804507564ff61fb83588cd34de433453d9809e01b29bcd3790b9e4f629fdc3f507ca13ba9edc5a527b5002e9fd915b0656173c00593bd806a4ef29e4c49309dd002e9fd915b22c6002c8a68051279201b29fdc00b26f34de48a653f9a7a201b29bcc0d301b2431c84d93d10b9601440a793f903ee4de29fcc07701894fde0c281f70189002e0058669a2b6458c7928f2301a60364863909b0cd2455c01a93c7101e22a43d2806d10d3013c88b46698b4a0eac9fb400b82ae459c2e7832300a606e40cc819b04a6445c005806d0006458c240810f0f76222c40e83670b86034c8b48205218d002e0fb80530646173c3d287ab0f4622a43ff88a710d2208444787b701a60364863909b040a45a430585c30caa0d9c3a3847b26861bcc09686690212002c2b553f780ee055c194804506b20d6c01583f507ca111427793f58272030a9f9c5d30c014fc636b858884cf014c9d7426584ca099c16053ef8902445a9f6c3ab0c054fae3ff88a0a7d322a4434856aa7cf067c30053e582ae066a44bc8a7112d3b867709156a7c717441d585a50c094f8640f865710ae22329e6c1a722994e760fb85d103f64f4c8b4537d8c2618fa920d3cd273a1cdc0f481e326fa490416053dfa78e4ef29eec1fb0cad4f6e1d585fea7b3055c0dc93d784c6066a9eac321006a0cfa9e9c6130cc14f4601890faa79f173433053cb8b424f2a9e6d39d0e6e071492c8644a79706e43005399a73218ea9e4c7a51152203c3f083ab22ae4f1e1908035067e116c87d53c5914e1edc08780e521f54f0e38e916ea7831f0c3e753bf839a0b029ded15707560dd2997d32f101d4eee01a9396a773053c2e48257030d4ede0a785cb030d4ed642d8544a76707e40c253b1903e4ea40c24c0b84fa)) (q (ReplayFast.packedGroup 6 0x516ea139214a83b06dca0e54438b4a510a9cfc5c5273d516687980d3210d515e843945580624442a29c5a30e2e17faa28c59f067951162e89444a89f4c6c40b9142a89b0f1c30f47b38f6603eaa25c45b283d508e8439423070601148e5543f8b4a472aa1ed087287a512485c8043287d512606c9086a88f120490a5445875a4caaa21c3ab06b151062ef8198a87b421ca1e943f835a45faa11d08706f60e241c19422a87b421ca1e81a7234150f60cf9087036648742d385d302f250ee1448600a8730e1c2f54c0b98160d92a1bc33d251a17aaa1ac5b102f150ce269849aa86315b4966542f85be49a2a16c5a702ed50ae3ed88730bd550a602f85cb273d509e22d833ea84b06bc1cb941ea847481c8e585a511215086240838506cd507e2cf931925320cfaa0ec5d30b4e4e8e9f2819902f245340bb52f78b6605e23fbc2af03e11f762d981768f671ecc3ee42f7a6320cf40e893a2847316fc0d5818483831e943d187db0cc6059498c81850f520b3411c81c105ee0a843fb825a880701440d593de87fb0ff426b8402a5c7172c02f81fb080a4bda88ec20525c5446688c84812239205e02e8816a8371a542c448518cd64e5c36a88511021506642c8546a82f151ca0ac7ef10b5504e0e68588a8234a342ae540f81d200aaa06c8730bcd502e0fe8656a22b15dc31d45ef8bde4452a04d28d0bcd4c3e2ea930ea7f317349f7c5a10c014fae2d185cf0e1a18029dbd3af08fe4eda9ebc50b0e794f1e2c685e6a76f207442484bca767175c95b53b18242052a9d4c8250f814e962838470a7470f3c052539b8a120fe29cac59b067d4e460fc8184a71f0a8c13451758b4a0d6288ec48922e9446688c847f22394dce22d9372a2bf08bc07445f188e213941fd45ef8902120c8af455d8be215742f7538d90e2179a9c4c5cd0c054e1e2e78602a70b14ec09d537b87920202937c30924dd4de62d08602a6ef200418b5373a6c2164401f8873254a0cfa9b6c5bd06c94d9e02b81f90b7e06129b0c5910bd54d2e38085e8a6234de499652f7a5ee4c1a987d27d0de54c0e93d9316a5ef20843f58184a5c717640cc52898f66003a939c8890cad0dde2ef8376a45313e497b516f8baa4e528b3c5dd269543ee02e9388a18f0e3c9c248bb8b7e431a457c5bf21f515862e18560913f017c9b9489d8e5648a2448c32922dd1f8e1c587e291170ca49c8486f80be4ea2436c323270d21ae0a692e290c71c8498148618e4a4c423a1c74325f51d26293874890af107c98748558a1a49ca092c115024904be08b812e826b045c09a47358e421cd20b3c14d02cd05860a6816082cb05340b24127822a049a091c11502450ce6190833886770c8419d434186420d02099c117026504c608b81308313053c0c44181829e06021b3c32306cd06160a781848307053c0c1474b8e461d2a3a6c7230e99214e39092888e631c8439847338e421cca3a7c7230e9d202e1cb91668faf202c3eb47cb90161f2a3fec8630ff920be43188608fff218c41747938ffe1e4a3f6c8570fd91e3e42b878e903f215c40f47bd90ae1ef2416c8911059208e44888228f5b22443d647ef915e1fba150c8af054120ae457882a904b22ec41248519116227a1e2c89d07891e3644e878c8ad721bc2b5484f90da15aa426c86b0ad5134642a84d0904f21442684825909a13423fec85309a11fbe42784d0878b20941e247ed904e0f12150c7fd0541070e3f781c28f1b1fb40e1400f8f1a003a3c7c78f001d1e4e3c9800ea6af1cdc2d4939aa68b175c1b8533b80b24f1a996c05f276d099e1c68266a6570cac9b6530d82aa4d82984c729268900e62cc8038a60f017c99d52f98a664d9a97ac11b26194bce19692f2a5d31c9497a52e78a5a4c1a969c72725f14ac619492e8a547174c97340e9823a03a233cc7290cf1073e0ac81ce8ebb1c9c3ae47618e4e1d823b1c7270ec506660ab8198832f055c0cb43cd865a0f32095c119025505ee0aa817a82f305540bc417582aa05d20bbc15502ed0d5e194835686bb0ca41ae461f8e56187a3a0c7250e811cfe392873e8e7b1c9439e437786560dda11ac15b04691136197844c8277046c09d47458e4a1d12922c2d724890d66194835886ab0ca41aa5263861a4c22055c72701550676032819ca49f0ca496952418a26498a8b7c3eb06b145b6015857b03310d8e2de832327460d8a791c441092d1efe1cb87be83eb1e0c3508780830f16fc0a78f23030d07be0f782a703e945ae02d814f101e4dc49bb4869872e21a28b4c5db2599459e01f8868a18f06a486351638bae4b328adc6130c75127e2d5849ea29b0c2492747eb8ffe1faa88bc3c907fd097612e82c0a1f706a40a792e503f64caa087c66b0912095c08750c7829e07ec996502fa65217aa792c53725d51efe01f9313251a21a2087c10f0daa4fac3df4f23a65217b2605d3a10bd5229e0ab82630bba065a450c15727ad21ee231885b107322bc41c4869864216449c7484b806a01b240bc32328111eae2ee826326e907fe0a781ff03090cfe190833e8f53053c0c34561829e4f1c0ff93b086f317549e9400ba05e458c1bc884b222e002c0d9847b102e456c2b0914d10d20e8c9fc800b0b7e053c1d181b30f561ea43ff885710f61fa49bd81852716094c0fd916d22d217bc37f870722d64d5c8b745618016) (q (ReplayFast.packedGroup 6 0x1f342a554d786d20ec2a6ac5af06b6026c09544df89ca137c24d54d3826a53463e68546a99f0b4c0458126a99b14842918b50860b0c141898782a99710e41fe54c9a35e41941c191d4a98f0e541c99080a98b46e482a83a1238d529e1748740a5e74bcc27751798a2e529a8a8d03522f206ac8a854c38b6205eaa60c31104231b7429b8760841b0844157820ca97f10fc41254bd8056160c1e654bb8a661db4a5cc3110ec552de2ee8196a96b13dc42954b3889203a2a58c2dd254d52be26a849aa95b0c04297874e917f1c2445f874ca59702b496554ab8b6216b43a253ad8a424eb2a54c2fb0e99529e17492a690c7140443154a5901220c2a51c29b04814a163469284a9430efc1ee549f8ee61a8c3a0549d8a661d92a4dc2f528f3149ca3c549985ea1d32a4bc2d10d1a1cc2949c52906021b0494993c2a92b0714188820ea9271a84a4554918b560d6a3cfc79f1079523e239948d89ca0ffaa45c2e70ee6142c3a0528585a24a1439854898ff21f42a43c5af06b152162ec8196a9070184107548191721d3aa3fc44501d151f63e5883ca8f748f439854798d821d32a3bc1eb0b5a05e2a3ac44109314686030802a83c7078c16082350ae246822a1c8b5105e150a460c8c1082d51ce255854aa8e30c043a6946fa46e04d2a36c5db06e151ae29583bf28c1519e329874ea8c71b0c3688e40a50b4a1412154618e9e20d420b545d810607baa2cc4fd0d061cc29e1c68324894eae9d585d52785515e9388730a8ab1c2445fc799117d513e3fe88c2a87b1b443a653ed85f64eb6361874ca64f48541ed5293a4e21d3290ed27b2711485641687c68fff1ffc45a52078b6205d28f5c3cd09dd22ce459882d07b9472e2d486b3234315fc31d514383160822888c79b08291eb63d687d284bb0c2412e8212a10f01441c685cb00da4c9c1b347a788b600fc949833e86eb16949f642f78b4616948e4406f85ee51641ba90fb23d61e9c037914328ae519c2e6943d210e01b43d18663222219842b7917f852217fa8a1c2f728b20dd487d91eb28c6421a1bac06f06ea0ebca309206a223519ca1e945905ee07dc10291a12173172c0c24375a396421c01a837b275a1e94952837522fe01bc0dd87a686eb421c01a921506f6167ca13911080df421ca2e921d28aa47ac88890b922fe0bdc2eb945900c60dd48438031289e4e0443c87a30336198c3d292b708f61e9ca1e81b52342053c2df82390bd607dc2b1914301ca042c3c4812d00de032aa2ad08728aa421c90e838f0b7a513c3d1931b28da450aa27d43d00da421a85cc7a728b2057485c8061037942e6843944f01b242e2a27c15d0f4e516417b8077037a081406253ada28650f49ec9086a1e7164c2f547a785ee51643d390fb21e6421c88e91a100a250f4a309207288a0ea490e91cb242a21a488847a7a42a47ac17b945921e6421c3d3917f006644748d08051287a4eb417b9459223a46842e590f3289d511e2998760a1e7516417b908706f643ec8f5838f21e6487287dc06322c543ce17b85cd21e51e9e17b908721f61e9c1bd916323d60e3c90e85cd0b4e180a3d3c7a72221489601a9403272d1e9e87d944723d60bdc2eb9459256e11ec843911d23420144a1e8031244a472ca35921d242a01b422d87a7109212ec37f85a70c0151ae84382f728b244748d08051287a4854434c03127be4cbc4345225a1f6511c8f582f70bae516495b847b22c6421c88e91a100a250f402385b3075605e490e921527be1e9c424946b049e4892a35c70727ed511e843911100620bdca2c911d2342172c028943d28e2450a9cac461272943ee17b9459223a468403191eb0b96421c028943d228651ac90e838f28de1fa40c281f7018e04b4a398003288e43eaa39d087071e172c028943d28e301b43d1931b28d951be40f946d902e4852a35c0110b4e05e417b828911594476030911ca8d315e49e1544980620e64a1348858b662212a1fc67104694e8e2d980472745508e0cc914d27c9502e0228356a70716cc023835ca5e701e49795223846a15c40bc461b90060c5a0e7c61b039d43ce843837b070650fc3014fd78afe15bc35b42f785ee512485c4885808e0d6a17bc2f7243a421c44283a324291ece3d98164910b421ca2e82f7243a22148bf859328ae488c2dc943d2706421a442d457287a421ca1190f3009a01b4a1190f31fae47ac91182f7243a16e4a1e87a32702221443c93610bd6472c2af858b2816516c2049206a847010c0aa94571fae47ac19582f7243a50f4843807700c600ac0719343025a519c03687a30cc6066ca11847b0216450aa33d45d210d508e0319087018a4adc0fb85df2845518606f9086a8b70ea44485383a70617aaa11c239234150762c894609faf421c029922305ee48742dc943d242a44449ef944f0f45302e2dc840518153f562cf942685ef421c06f920701b242e4a3291cb006a5164a2291eb284650f417b804322fe44442cf945b210e00d4a11805328050bde84380df240e036485c9465239600d4a2c944523d6508c029943d00da421c06f920701b242e4a3291cb006a5164a2291eb2846014c03b943d24463f5c7ea87a50f464a943ed8663273e4684030941d22fe167c17b54658b4a0ebc4485463871a4852448c0451121518619f833d09f610fc1ee945f905a209aa2ec04f2285) (ReplayFast.packedGroup 6 0x1343ca84e90022174400c8e8b09c606e4a9788a725651e560268e8b0152037c79e40a98ba216841d6917f26f101367458087009a0dec24f95250151013602680a9810e046c054801101a64d0c76d40a99d16037c7a38f96809b021c7458119023e013406f8795005a00d401980312a8a3bb40548ed92a8d1e5606f804d010e1e547638ec91da63b1c19595432a2201147674ec9810e013406f87951d8e0cac7649543008a3b7a764c087009a037c3ca8ec71d16047408f8edf25b23b640058f9f1e7a164c7644edfa5163b3e0698ece9db316aca2d4ec79d16551400893468f2b037c02680871d161e5400880631e8e3b523cacec7009a1e54769ce8b1d430aec15895071d411e5676385912516034c76587951d93014445d4ec781be01340438ec700ca0aec158928b1da53b1e195954300860194a888ec71d923b560698ed49d933c64745811907e2029c0e880d31d92512c76c4ec781a63b1a769c20f210e09e40ce479589da138c26d84e925163b7a089c11b2685032e2df85ea809b021c7458113009a00b401a803300621e5420e80cb07ee3bb2065c119023e02a40f380cb1e391e567458119023e551405481e71dcd013678c8e8b0232047c02680df01463d1c0508ed303a2079c40a879500153b4e1e7953f2a89032e1dc849e809b3a2c78c801101963c841e7804d254a54fc06f95448197010c0088f1903a201343ed886b01a64a2c764404da802047c08d805300a2013479c80cb1da53c8608c80a69cb316a431f47958f2a21aa089c0871d1613b427184db09d2034c06f8f2102263b7c7cf8f470823004494541138b7a3c647458119022655149a380a7005a011402181d11e3a164ca1541138b7a014c0418f190226046c01a93ff0b2221cc43892a526360cf41b28367079e10442059347283a00449a18e589e433c6474581191f0a3ddc1f88f472a96029c01680431eaa074479093ff25aa21aaaa3c1e7001555161f883f71eb503de0f380a8805f00bc07b554189c60ac415b84e90cf21cdc3b0553f8b220cf2a9ec6130ea2197aa41c3a91ecd3ec695a87329ecf0fa49274f278bae198278cce8b033e3c647d88f67036606b47934fb19e32067c0438e871e6206bc7354f199e32067c7b3c0871e63010c7b34f19833e3c642e98f311f363a6a798cf19033e06b42e98f311f3716847c0c71d0c01229e15d82b1114e520c4504f678b5a079c0bb4f4787e24d1a786c11d023e16042c1802a9dbb17543304ebba65e4f7a3d9c59d047e1eca745d5471f023a2c7a38f672a8e55047cd953d1dba018caa58ebb005e3c327a3d5471e8e3e06030953e9e8f3a2c01a95451e1b3d1c7458f811e1a3ec2aa2ce8b2a8e018caa24f0d834e1e2478646658cca4c62aa5c04507d64d1aaa4c2bb0552046408f80a3014e010c0f655479d164a2caa2c0d31db9550e08e811f02ae0194015554181be3a2aa9fcedd2a7b034c745553b8912275aa8ec0652a3951062978134a5df16340d585eaa513141416b8732a47748ec18b508780ca5102758c5050e653aae08c811b02953a9e977878a9d474a2407d4ea18bae4f4a72dc5d927a5203e36e8496810f021c06780d31cb5021ea8080871cb63a8403180611d623aac75381a701ee3ad43c4c481210d03de0188ea2810f036472f80d91d020364a8080631cee018473785cb029e0c8c733804b00220aec154811909c613a424084991cc6039401b880f04ae3a5ca9d953d0fca1fa43d88789103e0214043836701ee29a41bd837f089e07c4a488e72aa7b046c0c281f7018d54ee737819f1e3206a474385a72a731c54770480f901e1ef43f487a904360622a8ec8a12a394f3e30993ceaa170aec158950aaa6f0a249fc55359d361cdc7494bdd87662f72a97c157037254baa99d5331ec20e547c9553387320e7c7ad5531836e1802a97c5a1056e13a430993f90b121c6c38a8678aa17082ca854eaf805e00d475741998ba60662960d2c10c7954b6107819983720662a95c27127c954a62e6865caa4f549c1c183991ef5549e7aa838d1ec1548e1bd91632a4654961d1839b1ec1548e73b83811ce54df62d583e926f954860298366aa3f184c99a55178b56545aa8ec49b256d546e2dd87050bd954660b781eaa6b3047408f858526b1545e1f48358a7a3047408f93d0aa2b1a842395501aa02396c94580cf1cbd540606c9500aa27544c7bb839f1ef5544e1c4838d1f25544608f811b0197081406552b389364aca441c88310260cf2a87c52329a55436027880e9e9754340fe81f91e95543627684e309b613a476581fb1dbd542e08f811b0195542617983169e333c640d081ad1cdd3c6678c81a71cd53d0e7a181af03523c627a1cf2703423d0aa83d28b041154161d581bcaa0706bca15d42b10d5540608f811b01a6030c75048618a1e0b8c43053a38bbe01949d14175849e05d20c6c18d031e4ada048c091024d53fe197832b093153f62d585a908dd53ee27b925f0e65201629c86e309351fe63fc8804a9f31caca7bc61909dd53d60ac8157041153ce2908723022a13e43f754f1888211c2a77c329065a0fe2a76c69b0d561622a75c521275a4bb42a354e98af215b435b54e787760ecc2e892b6a9cb13e4a6753ad85f64eb2a71c4f9299e538694f8546a9bf109c28f94dd89f2533ca6dd29f0a91536605a8427026a)))) (q (q (ReplayFast.packedGroup 6 0x2d9aa93c04506b954963398588aa470fc421b55179bfe027c56d551386860fe2a88c345086d542e05a852d0269541e1118c80a9f73b5476e80aaa9b307b4a6ac245058152f60b49384a94f191ca50c53b06261d92a4bc65b0b1151c61128c0c8dcf1b9c2c45451811e512e21094a0a87b0724a26543985de497aa15c809062d509e922867b08e950962948134a843200ca0fc7c31d1d4eee28a93baa83b1964a2653bb85ca4eeaa00c2e5013e49a29f8c1070a5204ca9efc4e507f14f2e16f93bb813e04aa9ccc505299d4e561a18474a7230ad40f95385838a07b29bcc515025522a639188a89ec3144c7b04e5f8702397a65fc3a3197d4bbe2df92eea6e70b2ca7d53678a3e536299fc32d297921a61cb8868a67b0104a124c0b870e302a998c5bd28713c762d78f1ca61b16e49e345618b1e15821bcc59d06f14b66297947088070e8c20152d58082507a959c03f284d4a6602b9390838705440e1478d82a21e321e2c32507891fb619287ec81230b4c0484f3d8a5e3cf279cc2fb1e713a8616b8ea0a4cf0104a2850b980be42e20bac5b102e90bde2d082f6a34313f4a4b43758ba20dd28bfc3992775450e01f9394a05f06a49b3486d80ba21b27eac4130b8607f430586569cc716b47314f9f8656550a3eec0470fb93e1628b94a686ef01941bb4f7b808e4c327bbc72502320ba43a286330c5a13bc22385889ec31c941f483df26624a9a7aac8b90a5e3cf435e849a9e970c4432d818f2505024628180909e8f493c24f81ea9e7b0c043a64f398a4e50f2790c533061a1d8278ec3550a2a5352779c4ff299d3a3e2818e8e9ddb14842a34eb78a3a13e42a34eb59d6e3ad4277448f891e04ca751c2a303d901c603880371d453b9e2a38edfa5da1d3276cc30922853b5629d83130ec113ee1df84fb09a13b4e26984dd1d9f1a9c2394ecba6021522763c20b041e01dc8d04eaf85965162750c505024d3a5e31c92e89d1f02340934e77843632b2739c6db27e139be37d8faa9cd7330410e8d809ccf0c4c9c24e638086079c0bd43f387c60fcc2774e5f806a16442de806d218e1e943d192a526360cfc2539520826f04dc18880c69cb700cc2c990c68473014411c4cbf8b224eec38394089297252c0d981a72199252e80181a92019208680181a120011fae2eb865c8ac316ec38085ec86f308fc0b241b780224b320ccd02f030903de38385ec81531a843a0402f805e02a473d87eb01ae397a054c7eb005e3a040438f191d160aec08c82b107e220840548209041e066474380f71cee0cacaa18ed9005a010c73995231cc639ac053845b03a2507a07bc02f03323a1c7458e81010e0e2c2de8f47008a03da0ccce8b0fd60aec15880a9041e184c1048821005e021c1f88e811e3216840db946525a24f2c31d8e6b1ce639dc0e8804106fe507c22c95348153208405481990152055c410802f0fd6397c74080871e323a2c74383791d1e07f42dc85611cee3b647398e63072e4dca2b0c11d023e0d7c1c58413129632fc0158045076d0de60548e5b1d1502a6410802f0fd6397c7408f191d1639bc0fc8057015239dc85c87e9103e399c743838b0ac24ebc74783791d2d399e0178e8b1d0220843f58e5f1cde015c0548e77010e3c64a328e7306fe15849e78e8e815339bc0438ed91d4239cc7478e6701523a1a733c591072e22ea410c0871d1600447a347eb810e3a2c94580111e8e00bc94580631cee3a0473380611cde172c0258f191d1639ec1c292e3284221bc74788211d2e1fac2ea90b903ee54f474d4e939d263dec7bb83911ea93a4e7498f61070a3d6a749c37f06fa3e4a208c59f08211e560de8be48823010476340f79ce6164474583f11e3204647a380a7005a010c0e88e631cd60134a0f87df0fb6118440988731d2617b42d486ff1d361cdc07b41138b96017c331933f030903de020859f28a20cfc1e7844f27310136020859f263100be7458411005e03dc02695270f2a544a07bc04d005e3a2c2d085d106f617fc27184e90e2a126c1b8402f882200bc0438f471d1500be01780f701be3dda07bc08701ee044c76a40f780c63b52017c0f7005e3b2a07bce8b009a104476580f700663b3c74584110232047c0f380a081ef00cc01a8119023e1e547578f1d07e203da765c4111d16021c7a38ecb010e3b4c76a811b1db701849a141b7836e3cc2769c2bb0562046c10580c71da93b2e0438e8b009a16843098ecb0c7618f41f881e71d9e3a2c1f885cd0c2619840fb8ed3040a3b5606f8ed49da73a2c1f883cf00a63c6406f8f3d2a8a42e493394509d9f037c0054ecb9d16021c2088119023e028c31c80a09d93008499e48a78c260aa426d88a69d8f0cf494c93189d4f126437c4795875e545a208c011009a0aec15887950ba63a9c208952c9d4f01343ca85d30022540400c8e8b0b42184c75393348f2b1e540089501002e0064745804d0b423b1c008950b01a63b2a3cac79500225404022804d1e323a2c0be80512a4e3b24a858f4b1d9e1e8c331939f030a172c7c24ecf805a01b2764c0112a02005c00c85a11d8f184c2e685891d4f3b1c309801700320aa426d865d114f3a9caa04795802254040268e8b0f2a02a402288a71d92037c7794ec9808a54cc0288043005a3c649ef87a5254a037c0058fd51f253b1e31d809d0c79229e06f8f5a8f2b) (ReplayFast.packedGroup 6 0x84e91c88b9288252b40568212ad1359e4739568786f610e2b42c3f308dd59e62899678acff59fcb0d5683854e3b6a109c64704255a0633686f4acff0a2cafd567d8a06512ab3dc621296159e6319869f0e7918ae186862aa837144c97487410c5a18cca0d424381e21a1c12156778ba21622b3ac6a10e7956963b395a4ace70044062430b86164bd2b38c50f0d6d59be33d923e83a7074c12041858b92061203dc20300f559b607580ef0f254b062d492c0acd706441045669838a49a4b33c1ed2ccb010cb31c5a702f1598656d8b7d2cba3932b2fd3c1288159760e29277117a1f3cab8565bab0234aab2cc5a703dd595eb0884e5261559563e588b724c1594e21c800aaca31a9434b9496ac9f05740f7564d8ba654f2b25c23f2489592616784ff01e20492942c50501e24a12b23c7c32c8b200cb21c2ef062d49de16b85050f8648f493b5571860255c2afed5fd16f94fc617c93f0a4ef3a8493b8732ac831f0c0925489808e4bda12dc1070a52096ca4481328fe71fcc121563f8d4a1622ae0c50505ae5704750563d83e207b4b1dc043286958e60128017014558de197832908dd38fe36186d11c7d57c6af88800ac6b08243099633831e1972a4bc659292d58c62ec865ca8ab1b0ca2a558185025602b17d0df214e0334831562d8412083caed9334ac5704e492b9552ab2b56546ff56298036004405256278a5e0c04099562585c61ab42878744a8830c04a20562386a24af2b10c50d0802139423b560fac1e3862b0fc5790c0158761b483b8ac37541c6d7561985ea14ac18b923127d9585e32380ad041958562bf85770df1584e220961186864af2b07c4251bb958362d4863cac17177437c5609816a4b62b03c8c50e9d58160ac81570415580e29b8764a8df52b4180852f28dd3b6e1078edb041553d606194f4ac0316b431e53bf8e564efaaffc4410a1a0d0c23755fd9c3254be17c950a84ab0bec2978f3d04aa04ca56fc13f16f92b76394952e95332b7454c86c315bd57ee60695f98442320296bc20f041217649f241cf8a1a4b5a03dc07b039d577e28b811922f2577c30980aaabef1a8c3b38f848cfb19f43c346098cda182435855f5889213ba625c6a72acd307e60f8c4aabe721cc2f455f191723cf2af7d247248957b62ed86f4abd7177437a55c18f9657025bfc2fd05fe2dfaaf4c4d308e1579e27384d908e15796a338e18ab7f14ec92b4e2f8b9a56fa314c2c9062e200440188b90f8618a409384ff1c5d578e92e8316abc31b1c21f848f8a52123aa38d4711b5d5186295946090eb220443a55df8e4a3b54055853b0baa56420f0c2df048a0782aeec35d270601140f555db8af6160432e55b18b9e56c437a55d9811a048aaebc21b19c9575616b8e8eaba71b0496c55d185ae4922ac0d5811b5d573e05594a10e261e12ae6c2df26f1572e84081af207157263e78134ab8f13a42718498ab8b0e0482b54b7860252daae1d04703524202ab6c2d72ad943de87b80d32119569e04195a6aadf0b5c282956eab8322dc39a41e183c20b023a9c6f90ea651d2adfc5cf0ec956f636192d8ab771f0c7505599ab32411a9e5c51127953b967728e9b019a3b12adcc601115a173c3af55b78b9e1bd2adac44d09dd55f629483011e72041cabe55b385fe51e2ad8c5710c0156be3298e18ab4f1e7475054b7838a082494180ad0c8e569ca205485a90a52dc3af55ad8326082aad5c37b0bd956a63948588ab4f48dca5655478622551aad2c6df1da9568e187924aab431444095559f8a020f5c399559d8d961b3c9c6c7872719566ea5b819d0939566681c81a521011bb63769244a91f1434a475337a66e1a4a6b1c2cb0e6118ae37787648c53049c27f8e2d098213fc3a686c31ac5157e315855f0c51565e295874caa8f196c32c9546ab2b108470c5593a7823a3aac8d2570f15563e2ee820aab1b0c4432d820b2b171774a5055898c5e18d42c45587855e07caac2d2392a15560e1648e8ea8cf14aca335581850a51c2abfc2f32a152316a1588c481fb4b1c24e40f986d61272001c0fd000603e2abed237026555ee26a84e5080155e618792f4aaef08aca3f557582b6552aab9c2f524bd55c6a5692cb288155be39992791d4155b691e87c30a0a3a8439980830c4250baab5c72b03920b02a96c52f2a594de604f9378892355a41b084cf092155a621283610829559e2209368aacb020c633556385fa04d2aafc11d0456492aaacc50505ae557c0925553817e554a3ffc8630ffe5562ab0c0b305fa5092aafd279248955760b79348aab70d0ca7852f38252027c97955138a1a544aaacc5010c4a5142aabc21d19c9426e2b6909aaaab0ad415382bb282554461db95110771554e05e802aaaa30ee41f483b6aa9f08b433c554d9426285c2c44f258dba3c92aa5c22b0055551e16f924b24d608b42c44cb58a1a0d0c9ef846e9897312c10b8cb4aa8b3cc412846ed8cf60942373c6ed0dcd550e105953d041d19ce39392eb09de176c33984930df1550602283baa82749aca0982c0983f08741118c1e9637031c58d894a91430184450553d80c24f920dfc1bf03e554d60b481bcaa673b242c48027018954be11682c0aa5b02cc09a412f820e04baa6cc5710ada1be29c8d39104a1334e160926b039216225b3c2df29b12c6e5b38cd3016a2c6a5b3c0b3016e)) (q (ReplayFast.packedGroup 6 0x54b456f51138a724e4a76cc4c12bf53a5e11387f28e5f0b7405444c19c9a067c88982912b02130474b91a31db234ac6b782c52d1a200445c872e9db307143fc82f502723b6405686471bfe3864aca946a8e5f58b470c44c1a2260a440718e9705ca0bd409095811a56392c72482c52d1a1a144008803117248f4429872f09821404310874f2a2e49a4ad74e97aa0e444a68fc2cb0e652dfe36c8447092d2a662ed931c951b194c20b4a19a50e184cb4847f985ce3a5a071c0e31a3e51c2071cd1f02962a648d1967f01c6347c926958104f236bc5468727038a0c4408d8a1b0ff228643c282e705822dfc93f8adb1ade4ab4a10964296ff046c0e2872706220b9c1608f4b294252549418675017a2dfc11a801501465624934527f85ce490493f8671292d1fe63b38e4a84b3089c17796430ff2096254ccd1f1532052a546c2c505922a32ac9d5932a15581e17386950e8153d6012801f29e957960b681ea953309e4ac0967f01c6468c92687270622046c50c8a9905ce392a54cc11b062207143938a98943349ac1738a189437286cb3895c185ce0b02926d65b15b6444c165829104f235bc9268e48ab534ff4a82c4e51a594926b2592489a5b14342008d2d07fd4cf62d786b6a347555c88951818b5a18ea889cd1f1b5d1fce16787f2837f05740df47f38fe6592287bd2410c721d44375943d260942ee36384a70e11393e03e83cc9c7f008c00e80c49c5b1b749c94d2d868610e254cca990581347e1458c0c96ff49fcb504a99ace20714ac680ab1daa196433a8589046a49fc0b68023002a028c0f549d9a6b611ca4c4c62103dd18a637793928c3702740f544a1a4ee200a071c0e31c99112e33b8449046907a617386392c7a49020f1c30305b65972071c0e31819063636195f081c70a2c071814a82d7062c18494b68273062c184928282230bd4b0340e3acfe038c1738111061e0a2c0e2878102d60a440c6816d03ca06d494182090c8e276493e82791ade45bc09c84a0831f112cb54418d85220444b3f828b01c60b9c18781e903c607bc0c692830c2657020c6d67f02220a2c07182e7052207a40f181ef02d61e0415582a5023656040c7818b037235bc09c818d09421bdc30d94ff0092554a250d5810941186e2d586f70dea15fc22383f30c7512862508a991c7e1b0c9c98e4f1a5a5a6471644a1a11a036485d444b81ba037c7fd41e982d61e0418781c5257e3b6493d95db21ed078eb3f80e303d20a44088816b05160b9c3c0830f017e09e46b781e3250649ecaed927d22de06f42e685ff0cba1864225936b093a1354a82944507f256548c9913704ae483a225ce3f256e46048d191132436452c84691f1007a1e220f1c28b022259fc07182a505ce1e0414882791ade0bec0b582ab03a256040dc818d03c6027402284372b2a002c90291fd2372441c22d933c83c7020c08d93492aa658ac47289890a1a18a20c6c18f01d251fc22584490c8a1bd40c68e3f2302486c910908d244e47c43838e5a82d70c3c2be85830cba5812071d67f0222078c934829105161e0c07186392d55038eb3f8111038a078c934830f2c6a5604b3f811105160a443c181c503c607ac0b581552d5a186c0b6830f0236554c071969f16fe039c68f928322de128268fc16d02aa5a84b554b7f861e0714ad4818f2d464a0a0f1c11b02220c3cb3f81c503c61c941608291051656043c18e9716fe18bc31a8e632d4e58cc08d830f0e4a0b049a484372b2a5794022800b220e46e43a0920d08c2143c68f56a7861e062c94195c1ad661972509c6852b81078e14582910efe0444187967f038a284cb5896a7270a58d49c295810c36046c187877f142607140f1927f013a18c4aa9969f2d42162494196b38b9a06f2b53d5812cfe044414582910efe0c3c50996b10c3605b4b5392bf21ef49f48b7813b0a7235bc71f90f6ab530c3c08d93bf2b520b02b53d67f02d65604088828b05221dfc08d830f14265ac430d81c52d4e554c94180e32d3e49d4b5180e709430444187967f250602fc145877f1ade04e4250849b2765128609c84a11c7e444c8a591a323e2423490d80310f115ac6187818b250649ecb56816b013a456c9c256ad861e062c94195db038a3b6405f80bd2d5a00ac07196a2ac674afcb198208ad5b0c3c0e2818b1db208bcb569282ad5f1c649204d1f847e347ab56d5db2aa558d6b1a92bead5710dcaca96a9a1620364837461b91ca25744c48a1b059e0bd493b861aad4f02fc05e830f023607140b6816b014600acb4f96a0ad4b43ac069906e83c70c3c08d9349086e565400a816b1f56078c9c256a3861e046c9df82c10cba3d4c2ea85d71fce3e4444f8f16ad4307140c782050b1218c4a26569f8e525a7611982c093b327644c48a1b0a560bd43a7969711c95a562be85830cb959c62c28029046955c691c88b92ae158b617d852b0e9a1b0c72455e58ce250fcb16801526912dfe9c2873f254e05b43389670822304447264735858a5a32088cce52d2a04445bf952d0faa230caf24111ad2a2df2086c6210cf61cd2004c11100120432b4dc6a1248159beb379244ad33592493c91a0ad2f0b5c462487590ea189ab4ac13f2d27555c6d740a98a1e02a220bc3bf0842105a3f9c0f10fe556bead78ce4ad2315b432f568f8b7e1ea2b46c2f5062d5a2e40088b928f1) (q (ReplayFast.packedGroup 6 0x5ac2a10c2e7284104be17c812ea83b0734a0e546785fe519a1bcc03d06f10aee15d802f0c420aa40f856058066002a0e0c03d03813dde28b8f769d8f581476348518e062142087c05f021d15961908564914f15e44534fb189ee3ec2b70c34b2aee00aab6ac2c92da95b7e0d781a1231d520629094810a8d5b76826839320e15b6e290852315f95ac616996b0adb32cdc79c8b50adaf5b5c4d084a313395b5e25484af13dd45b60ab916cadab578c09356a98b4a5aa2a92c0b32a4949e693c886291470bcc4514ee78a460c0477355638166558ab69c0d3019e035c7f956d190b615227f4c0df01ba3fa2b67c01b00220282afdd5fb0a915b362ef8588ad97037406b80df1fd15b2629187c10f8648e442d96c7826a035c2a456c588e611c435796c1808a0d62849d6c120160364849552787ee549ab61c4f509e62fbaaefd5df2d86037c8054bff97fe2f842518be297ff12bc2548bfead87577c86f569fad264134b4f9070a32b465483881a920795b0606780d31fe95afe27284d708e55af62d583baad770b8c3a255e5abca230a76fcedf0a915206a408858ad731484a4c40a58046005405256b7834206b481d56a382aa5a8aaaec2df03da55740f856b58a2e1d12b59c2f511512fce27b84f517e55ac616b8c50ad5b0b84ad056ab873646b2b54c04506b55a9e1648126ad275a4c8dd838323bd5a8e0ac81ecad435a4c826969f87024162b49c38f0736469aa96c4f509e6362a576d52d044a2bb2b48c88507f959fe310802eacf74d84946953eaceb112411547bb8f76042a53cca79096a2a02b39c2e30e4a046428b82c1048e1d12855c1d9001537060ec81d7215536f6216842b1b7a12c46e0567189e653aa8cac1a703664652b30c5a506b5597627b84f31b4936ae36186d11b55596e558808d1b2544ee363913a957313e427a84f315712dbeb2d84ab09622dbab2dcb7309462de2723c4f509e626ea714ce47095612c47144e479c8e128c71c564b85c653b43a2563f8a423b9ab1ac51307f1453e8a7903d034240c28a7c1ad034e453aa68c5230f4204c26bfcd7f096a36aa73bc52329a204c2560c4f709f213d456040c1802600440604ba7974e089473b4ba7974e08745e74cd385be334a9e0c4470dca126a569c4f709f213cc569524da7824932b19cd8f189e0244556562da3a647cc1c79062ac570c343b2561b8b560d52a93c5ab2a4d583e15682a304a14ad629192b4abfb0b2c18b55fb8f9a04caaebc52329a204caa6ac24b29a945c68b895d7034a06c481e55d7a06206ac8a75171a2e241c40d1919495ff2bfcaeb551185be05c42d181ed056a09426cfd5111b5612c46cf422b845603a2576c22315d953d627b84f516bd2e96a7a8ba4abf313dc27a8d90aa9749acaa582c0874f17941d355e5905e1522aefc0d301ae418aaebcb03042e2c5a5d2cba50436085c5c94ba5983608845d255b98af215b43584aefab7208741128aeeab732c5c10d8af2ab5f3abc165925e95ff088c10e8afeab2b148c17995898a921f3409a552d95e608845815517aa2e368c2578d82aa4b0bf4a8754d38a46534aa8bc4b5096235f26fbc4f709ea13cc6fb55118956128c6d154d385f2534aa83c82f0a9553d6111821d044a2e32a38c51d09154f065ec82d517254cce2c2857b0df149365eb8bd328b22f62758d64927824fc26eec6972c7d2c6e28796749313136cb3d8f188fe7143c98287408eb70b5c3e1923d1d423ac404189888ce31a1c3f944c188823d52071c0e31bba51c2071d58109820a2cb49831101c6586c3388b7d04f21d6c3b0875f0a36191c9268e190fa602d43cd93bb082e37fa3adc7272d260c4408c961b05ca0714160967129ea19d476c80e725ba52543ad8b1aa5e7112476c522384724ccc20151a38b621aca753c51129e137760a280e29637525c97995e4951b14442384a1b8626046439382e924d6577a338c13d01c7038c0cf867128e1284e00996728ce3038c0cf9581151a1304393830705b6284c396813f051e09d493f8b1b038a53d43388ddd0ec21d7c26984e30cb619643a094b10582286c8d14671a9ea0714396872703da07ac31086350c5e3b6c78c865b0582286c2c486750ce21d842698740942713041838a8d05b6038c0cf95810e4e0a3c09f82751426541c58d81c51bba1d8427182c11d4e4b5c00e801124453a9e75392690b5a05e4a42c0130022030a753c043268605e400e8571046937760e282db060e067c3938ddd26a6082496b875b0baa4ef400e80111db205e4160857109d23a9a6eec1c5033e2284105948500864d0c0bc80630b6654447248ddd0872583c2f294c8a90b07140aa808724d20b042d686752ce245ba58dc19f290a2c6a509ca8d05b60a3c07195812bae07140f681eb0c42020c7258adb1a56284c72455078b4e56e2a35d2572a4a13baa10c6350d3e1cfa98ed5531db94a1e29b94b8a4ff0c1c16e95b90b46168439f524dabfa35ba8d1c5a90ce24c1435b4ed98cea08d212dc2f904b52a36afc80e28a5714ac05b8a8c95bf143c23744c19c9a560469584c115be51c2672c51105ca02640954adf95be051456d4adf9db249343fc8dff059e3a3c3e0923919ca0714181957115bd339667282ff2345493676c82db1c9605149268ce5060604fcb30524d85fe392c56d828f1c92498445592392347) (ReplayFast.packedGroup 6 0x4ce49e28e9899c70af4159872704163a440fd8cef0da2338a0c1c183265a07dc0fd8e792e5e3a42761c0cb1d861e9207bc0cb0f4a03dc761c6ff0cbe3a54731c7071d09197e39487251e1d03de3d2819f0aba032c07b8e750f4a16fc0cf837b0bd216347468f671cfa17861ce8e8481ef032c3d285bf01ee3a540cf8e8508071c1c98940f781961e942df819f0e521c9412797412345032e3d280cb0fca4a9420193d50f4a032c331887101ee0e3c0cf840325de036439587252e4a17842b08ec10cbe3f4a2f0c7a50196198c438819f01ee0e3c9b186ff00a2100c45d92ef0fd2036440f933908f61c9c2f08ec30dee175413697291cc63afa761c72b0e4a01bc761865f83ce58022f0c72b0e4e1974ba98fde88071e9406587e92702198c43880f7071e100c40f933908f6067c06c92ef0bc21f8c760975925c9178627584e109b2139c32f85e11f66398c75a45e18dfe5cb41af87a50376067c393826d02d25d6437b858f0e021784998806f26fa3e92972ce631fa5197e3d2819f0ab9100e3948725049e468c38c84031f8503de065866310e21fa49c087e5254a1e942df819f0e521c9407b97330662197c12791a30dfe1c642018f952e860e84972440388063bfa32fc5b306521cac27582bf09c213640aa865f0b1e212c7c48fb907422a642ae87051fc503de07b9733a7aa5c9402897332e7e5d7e7b687071ec55cce2df85e8a7ab1ca4392824f0b621ae48d1844f0e323dd49a5c59107364f5207bc41d0e521c9407b858d1096093c8d186ff0aba0dec1d18f671f6503de2df87290e4a03dc1279733234503de2df934b29063d9c7c48f7d06f603da9a5d02f06f60ea49778f82a05f136427384731109197e32f83a10bd5197e39584eb057e138426c8f791f462a649a58fa4819701443d2819f01960e8c1cd838f0cbd3b5e817939f1f423de487d8ed6909716342c78fd31f46520c7c4465fa73e5d0a065c7a5033e1ca4392884b0196093c8d187191eea00d4b9340cb833e01443d2884b019621e49c0973f00a2067c3d2884b273e08e40fb865f27163c0232fcf6b0e561c9c32f8f6e81975c940cf80caae4f16443948725049e16c435c91a3089e1bfc19f928d2e3d212e028819f273e212cb9380df1f415d662d9872b0e4a093c0b48fd31d820fdc3215727ae4e1e92787c24f2345212e0cf87a50b7e01449cf884b10e203647879727847207dcb934f0fa63616cc75f945b1f6a3e1c40b8f0e9097067c028939f2e5a16cc19487a503761cac2758729057e138426c872502aa4bbc42585d515323f447c383e91f6a190c3f195351fba1c3c8d1484ba5de01449cf972d2eb2175c4255759ae5a1784a418fd090975cb411c81f70e4e03242f047a58376067c7a2975910961e94b9685d70baa5d7c7bf47a583763d94bac82911d12067c14280351e8a0144394872523463f243d2806c90975d84bac81bb1d123d14028819f1f8e4e7c3f493812ec6212c7b257639e8a01447e3939f0fd2036475c881f0b8a16cca2d8faf1efe205c785576183765d56baa8e88aebf3f2c4378f0aaeb306ec74497591eca5d761cc8faeaeb71cac15e82b30e4e175c87d82090ccd5d660dd8e892eb25d5c7bf575983763a241c68faeaeaf16cc06c8eb928b65d5606f8f98aea71ca439386f30dea11ec1299310aea31b047f3574f8ab23e52988d31126715d363888e9eacef1cac394832b2ced5d2e39584eb057e138426c8f6f1eae0cac54c5403a8064f52ba4c1fb19815d1e79f8f371e76520c7a457458e561c9c3f557439efa3d8c7da85d72e595d0637f93131d095cfe1cd884a8f4b1e94b9ecfaf254a45fab9dc6ff218d5ce62c685e8ae6f3ebc1c78e84ae6b5cd47428f7d07063d8ab9ad7351cea0e347ab573586fe0e6473c5731ae623d8c1c98f94ae671bfc2f45731872e0e747af42159906339c10a8db0ae5f1cac39385d70ccd5cb6395872902aa0ca42d98588ae57165422c83d306715ca67e893ff1ed1197e2ea865eae4f1c9c06457258b22163c7b65723910a10bc9c141998352017c0cc531983b24c62b90c5af2dfd5c7e2df85ec833316fc0cc56f985ea13dcb7c55478e4e551ab8ec52309ee5622b8dc0b5084e5652b8cc7150c0d527e171850b293d5c5e9149244ae2700d42cb833e82cf00f42ce8166ac77093cb1d524b85be492cab58660ae235c44b899060ae2b5c54b8b91e7071247f2b8bc38d073e4772b8ad07b20de0e14830570fae1e47748d5839123cd5c4e8d5839923cd5c46b88907b0706470ab88c37f071a4152b87d70f23860df48fe570f86be0e14b8753cd878e0ffa25dc48109754ce62e5933891070f6401d888327995c3e8dc837f23b95c360ec804c918b2314a4c55e58a425794a4c570b887247f2b84c4e509ae11bab83c53128e95c1626e855aae0710b42158dbe9dbf148476f57018a1a11ba9d3c509274e156ab7fc507247d5bf616f816927214596a7e863b0e564592b7dc52105960bd4a158548adf30b2cb7bceed285750ac43246a38d465aeab44c76716363b543169688adeb12d42a5472f8eea1cbab79c3110ebd5bc62e88370addf152c980968caddb17cc1d8544d8c5a5132b75c6330d521d12b74c30128f15b9e1628316918302ec46056e58a3a12ac2a356e3859e0492aecc5032bb1397e0298e5e9cb706c472d56b18592))))) (q (q (q (ReplayFast.packedGroup 6 0x66427384d908de193419c87a706be060c0658e5f0976116474a464d8f4e3d9419c819906be060c06595e71df2116c25dc3b717c10ce639487250cfa0ce43d3864d1eca3a240cc81831f9211648bf8811109212ec78543398f4e19340cc81830dfe21b47e487031f960ce477c464d83320d7c39484e10e4e139c32686ff0e0e1c144368e951fc606ac8b38f4e90db16c4767464d8c9a20760d98e748c9b1ca4392864d0cfb16c412795e70d7119362de8591030606cc74a8e652812450a2e5c1b31d190ce67b2859b0cbe3d1402f85cb029e0c8c26c87250e4e139c230914308ee2034331931b06724ce498385d508f63f1c37b82530312194c3268e390cfa38ea32fc7290e4e177413186f486731ca439386f30dea11ec13193391e8906660cc87a7030613642738faf1ec63ef42de833908de3ee432f8ef706be1ca4273872709c2459c7a0805f22861184406866326364c1c99c847b261e1bdc7da82530312194c71a465f8e263f0a19cc70f0cbd00162c8866b0e02179c43992a511264d2c19f83390d1e00147464199833220663928727063e15643c0419990321e9c0c1872b0e4e3f3c7f08f750b22032432e81f70bb206647a9481990da20742b685c703063d8c2c888190dfe1c047678fb890db1e9c7d7481d8b8e1af43d3835f0646060c27084e71f5e3d8c24b8591103a16c47dc87011033179c40c8870903b16440c180cb0e5613ac39484e109b21c9439384e702aa162440e8fb31e6218ec75a83cf00760cf45168a05254a1b04a06481d8c1623245168a050d821b249c647a79cc2169c0c18ee11ea23b3c3d38f631f723bdc8a1880d10334c6c4368f088f4f3b843d3818308fe099c40c881d254a2124713870322fe3bbe9fb8eee9c4f1e9c7708e610d7a3d442d38ecf04ce206495281831eda389c22d8efc9c4f00d4b89833b1c4e0f3c2f04f518b4e1cac39481550be61624270835f09ce1af424b8a0508fe12247844ee19cc21e9c2d380cb0e561ca40aa8ee10be6162476480192cc61c54a958f51034e24b2770c7a703063b841af872909c21c9c2738f6f0b9e459c9398f369dc3169c0658ee1234549ce0d39752a347139c26c85a71d9e11bc3d380cb1f7a3f8c22c86010ba630040d38f50a05f19f44064e2789ce136423784e106be125c7e98f691f66389c0374ecf8e521c94af386b09cc3032c2d3938903060af415992a304162f9410d8cc090a3371c3298de28f4f169c3d385e101963cc439587271cea3974767842f2a523a1401d85a70306032c39582bd0e520acc0aa8e910b86033c730902f0c0254ccaa182531d3e1c4438b8e991d2a11fc428502f8e4a1c9c2f9877b1d3d3b3e0658ecf0c0d1e9e74685a706be032c27084d909ce39d42cb87a71d2a40bc30085cf08de3a1424b8e991c4f1164381847f1c4d40be817974d1d3140be74a8e750b4e0d7c0c1872b0e52138426c84e702aa1af42378e85092e116423f8dcd13de3c3e2f985889d9f1c7474f47a79cea169c0c187290e4a3994af38e850d621bfc3868e9908fe1e9a2f0c72b0e4a18ea0c1c5e106f6060c44297349d5b032c27584d907f63cc41fc418383060dec06586070bc2032c75694892e693ab626c84e71d9d060e0c185e11d123dfc1c69736830717840c1838f1d59060e0c18e789dd74c8c73e838f1ef1212e4258eeb1efa0df47ca4eeb87220dfc7bc484b9eae3d7c1c28f628bc3212c2f04875835207ec5d7484b9dd63b0c4258f651d865d5a425ceeb06f60e841d1884b1e1e06cc43a489b8daa182c939889a9e1f1bfc7b18f0f0e02197c7dc4f0f89c20cac0aa84d90e5613ac15f85b315323ef2448c6ff0e02197c7b6487586be032c0aa8f630fba16ccb96924f03a21efc2db85d7079e21d47da972d0b6e17a4028924f079e032c3ee81d110e621c443f866300d20d7c76b94831f6521d6ba38f4d0c1621d4b9c484b9dd60d7c7b180cb2912093c42545e19dd639d41bd8ec31d12178473e80cb0fba16cc15e82ab290622440f84eeb9dd60e5c1cd8e849dd73b0cbae8e889d9b0e447d74ec382aa169cb3b4ead87463df2671c04f2e7d1efe395872906565b323d2c7270cb9032e0da80ca8ccf11bc22c8dce8c4713dcb7d41e78e561c94b00863b03ce0f3c72e803b2a7d09feb188e90800b188c00293e8842b17643958727080e199c1028e6083070e2c74240f78e521c9c2ee86f28197067c3d280cb1ce203dc79b81831e76397c7a041839e820cac1cd872b09d60afc27084d902aa060c7a88a990b623d3c8bf87072821060e2dd87050f7e3baa07bc0cb1ce21e9439582bd09d60afc15584e1056613640aa83290b665cb407b8f3b1532175c7a8820b01be3cfca41945b03e23dec127828704fe3d3c380821481ef032c73880f701be3cfa07bc0cb1ce203dc0188eea81ef032c0cf87a51ce2011c0dd872909b21c9427380d901a63ab476683eb26aa4e0ca9a81e708e63d248d1858d2e75032e148819f0f4a16fc06580f710e2198c0c182531d864c6c439865f1d2a163c7428f0f1cf2338c1bd8397205e39d2671ce9504a64b9474c866b06563a14952814f0e561ca426c872509ce0554671972d0b1239d423785ad0642116474693e91c6e188c19c4ce384a64b9474c82bd0566175c1058e9119c607ec1b48cc2a5cb1ca439395ec9e1f1c9c02f838b275e) (ReplayFast.packedGroup 6 0x60e74482bd05661efc2eb8e711d22082c43a4175800a060cb9680df03ce3a242db835f067239c40ba81a90baa3a644378e6886730d7c0f380df000a10742d9832903061cac39493351d2210141dc8dc683cf001406f972d0b6e060c76185cd0ba605d673c8e911ce2182c20281fb27c24c1a02cc4990ded00ee15e82ab03e1001600280df00b205d402c8e79000a1074756803b10223a3201dc03b065600140c180cb0e561ca40aa8e891d2239d42eb85890b623a5473181e7278e21cc952972b1d09079e74485bf0b7639c4a038e988077001473a83d31d121634323832b083a3ab40c180cb057a0acc15c84e707aa220c6658e5d008603a4763400580b2001401d8e8902eb3b0c73c403b800a00ec02c8183019605d47ab8f7f0642165c2d383391de23e248a1880d03ce3e047c841e78b6e17342e785d31f0e3e2c79d860b0cd6053c3c34175800a079c76197451f8e3d9419c81751f923d14028939f2e7a1f920f3cec3034e05d47a2400580b200140f38f572e8a3daa0f3c5e300b2060c0f383391f1213642738f7d076e199a0f3c00506ca5d1440c8fe0800b0ed42dc803b0b1a060c0aa80051cea06cc2f5887110ee198c42481e71e6e177c03287bf256e16c423d8f6d1ec65d7c77741e783f608e20bac0cb09c2139c2ef951c800b0ed42dc803b0b1a18840c180cb110605d472e963b1d2a0014952887327fe179c0f386ff0e02197c74c4005864216e40c180cb1d0a11649cb800500023a6445d94071ce105d60c1858d11060cac2dc862101960ae4273815503664ffc43992a502ea010cb1d80d308063b8c0318077281d100e0c18cbf22863bda0bac18301960af415581f102ea3b048a18ea487ab07dc0fd90871ce10ed602c81831eae0ed49ff8879270239e46718f04876b01640d98e788077016401d8f8301963cc475980d91cf100ee0658ec300763f147988eb901b23a2201dc72b0e4e1fac01d433da58e5d6a15fd397251a100a01dc1550076079c3df85ad0b95079e0d484ba807700ec02c818302aa3da47b585ad0f7e5d2c79b8891115e014473a403b8656060c065872b09d60afc27084d902aa079cb9493ff1e6216b475f87bf153200ec7a68fdf2e4e15847ee41e790e64a942c88183076a16b440881e7079e00d419e43b59f66202c77d43658e561c9475683d500b23de47618f9906723e8c0cc8f5f0b22060c06583651e7e4ef412982631e0e3e9433585bb0bce21c444b86d509063e521b2c0591ef20ce47d18f5f06ca3b0c7cc819903061c9c77a9143254a21cc986927b1f410d967618f990b7e053c2c883210656060c39584eb0e520afc27084d902aa2a642c48fa51dea175c335914324663e8219cc7290e4a19f20ccc7071f2901661b28199067201647cc81b31cf901660cc8ead0b4e17842d3836506720664395872902aa01642c485d31e7e069c73e405981960064a16836503323e741da8fa10c16170c02c85970646060c15e82ab09b21c9427381f11f561c74b1d8ef508ee3e8c230914313f6231c81789f8876b1cac2e687a486cb1cac39383652a520d9402c83b507a6066475688111f8a101c32643b583323ab41af81830769193639582bd05661c9c32e80c90bb20822203c3390196447420384bb836639c2203c1a906710d961b2835f0332016475681830e561ca4270872709ce05544088fd107a6101c7e385a7138a38146df85890b9e17cc7ef8e010d82125c6fd440780b20d940cc8ead10223f441e9835f0306178c1dac3b51b7d0d960cc8ead00b20d7c1b2840503060ec46e34365880a1cac39481550b4e101c2d384050e561c942e9863b09760af4159820b06c912ee1e98dec86cb3d240fd8cd480b30664756872b0e4a19347b285a7097606647af80591ed6101402c8f6b0b86060c3d3888d103e0d940298e7480b30164065911d1e6e0ce40d38e748f4f19347b285a702aa1e9c2db85cd0ba63dac79b860b27b91e9e3958729080f277c2c440598c9a3d940cc8f5f03063b4420380590f4e206a02cc0590e561c9c1b2933b0b6e19747b547a78e561c9c4448fd52a523daa326c81d06730ce432644bb8c763da219cc3390332060c065872b0e5205542d387a709763dbc2e7892d0b111e9e7af872b0e5224842c485cd1ed610145ef44bb8b4e032c395872902aa12ec06581830672169c39386ff18264fcc36186c126223cda25dc92d1e1e303a19cc1991d5a032c19c87a70c9a169c25d81990196205caf387290e4a1c6c358481789b2139c23b8fa308c230023d3c3d317e119360cc835f0306032c1d88be486730664756872b0e4a0ce41ead1811f390ce625d81991d5a0d7c0c180cb0e561ca40aa95e707aa16c4436864d08b62f8449283388c9b1cac392863b1f650f5625d95e703320d7c0c180cb07aa178c1d88be108b611847dc43d58976579c0cc8ead06be060c06583d5102e11845f083b110221e9a1eac0cb0556136404183d502562fbc529846101e23f4c3268fc92a6e2eda40bc0cb1fa63cc476048118e561c948c047a78b4e060c065872b0e5205547e987a70b12174c2e68f4925c63f423d3c92508b23eca326cfdd080a2fb225dc1991d5a0d7c0c180cb1dea2f7406583d307aa3bec7988ea486735bb42c441998e521c9433e864d0b7a0ce40cc81832e4a12ecbaf85ed10e24c6c40b8f008977)) (q (ReplayFast.packedGroup 6 0x166498c464d8e1602aa2e3c021004e4fd225dd1ad070247ca22fd5071169100e194832b0806114c1bd85730af617fc38e971088a75a4c1c683a3073246a2218c53709dd10361bf838b209d102e350845288070dec2bd832b0652100c33e96a10cce41c2201c4bb0b0215ec2b985850806102c254954c88170cac82c840308160d84218840d13a510c61bd85c7097610c2229c329065e2b7a205d0770c9a118480c4403940a1e942bd867d0656171c20e907720b239fc741864d097616041978403092e146c29b865d20ea285c4fa845308be277c205941525fd100e33e832906565a84838837b0ae615ec20147a58ae615ec1bd867d06520cacb5090710bfe0cbc23784d3140a1c5424b467d8ae615ec1bd832b0c9a0dfc1cb905b0bfe0a443014667a8a65c42326c329209a0dec19585730af641241c5904f0bfe1c54829847f093a281228cc5370a3117ae1cb905a8aab0cb419785548b8f0cac19485c7209a41641be90628b8f0cac19485eb06560ca48d6838323a5128629182f92bf50fb61f684a1097712ec19583290c9a171c749841d0ab21e941bf8f8c8c9b12ec1958329109610742ac866706fe3e422e3c32b065a0ca4197881d2e1e15562aa855109dd12ee195832d06520cbc25d841d2e1e155c2a9884b1d2613ba250c3ed0b8e1934250832b065219f2326c64d07da21bc1be839506564162437c64d0b8e0fb419591d30706418a40dc39b2b89193619485c7235a0cac19491a707da0e24326467d8cfa41241c2904a8cfb0e441bf90568c9b0ca482645eb872a0e248d344a1873212822e5d2790121171eb4383ec8a9f225caea445582a2054c15043ed87da03b443743fb88aa2092076c5c701da206c1fd854f0b9627d22a7c5550aae47f21fdc0190242009c4d283fb014603b440d85eb0cfa172c3e7854f011a199c3d292570c9a14d44e789b71202203e05a94408f4b3e4c2ac8fbe8ccf5d3c7e145eb8b8e27d22a7c32d065e3ad4853854f2169171e33383ed10dd1466195832f101d0fb640d85050a32171c1f680ed0652216c3e1923d0cfa3a849229289010619ec310962113e9171e07685c710b61f0c91e8ea107b24a222e3c81b0a0a14662a4851b0a3a147c195832f0bd50fb640d85050b8e14642a4851b07d9171e076832910b619f444843ed86560cbc2a4851d0a4226f440789ce81db0fb440d84bb0a0a0ca445780ed0f4a216c2e3886e912f023499340ed81da27d22e3c8970a9110362869636821f0cac19485fd076d03b645783ed103612ec28281150e425a6443688970a92216442d87c3247a5744922845708ba03b441286ff0652470c087828912a9043e1958329234e16042bd840b081a46fc86a865d0cc21d441029129238246142e3810e915f206c28281150e420cb419484d30a3622bc2a4885910b61f0c91e95d11d42491494480830c42100445d845708ba20941e889b70b0215ec19583292386469c20591bf0eae197245dc3290a36206c28288af0a92216c3d289f4915f206c25d886e912f0cac197851d0a3e14844eb880f13d522463d289ba87db206c25d832907da46e43bdc72d063e1e121f6c3ed103612ec437850506560cbc75087c310b6152428d851d0a3e17ae24c89d68a33152428d889713910fb6041881b097621bc2f583ed011a14621f6c81b0a0a1cb42c085730c424a2431d877b116a0fb4393882f0a92146c291851f24ae046c4824519903612ec43788910a3214345108505115e152c2a484b10a3e274a457c2d710b648f4a2c89f48a33206c25d886f1122134c090872d065214644e488970f4a216a44bc32b065e51cc24c89bc91230cb4194840113920ca41978891116a20bc2a584b108e226ea448c2d706520cbc92294590cf611dc4dd45eb903612ec43782d70a0a0cb41948f711eea224492b851b0a92216c3e1923d0bd63a8494480830c42100444b94591d1e26ea448c8911441225e09080190652009c05189c9011a4282448c329103612ec43785050242006401388910f4a143442d80a30a92428428f808d136d224619491c30962134c43ad4ff0fd512ee43a85590aaa12ea43ac32923723d7c7ad881c87f710bc1fd481b903626921fdc50907f521be2c0857b0ae61614aa6486dab02257240ec5530aae495a40dc41d102f0ca419583b29023281425189f48fd727bc25589f88f4f277c20f89c48f4b48f4a1346d58a72126233ec7c3247a574423092448ccf0ca419793a48c9b1c9c29992568bd70ca4197923d248a19ec23b43fb865a0ca4a7783fb0c421786041956e8b97116422d955889770ca47b88f750aa2495a250c32b06520e7c1c691a4880f11841a044058ada15dc31f44038e2a17fa1eac4412bd251d21dac70b0b521cdc9ae433f88e2521c23942198b2606bc998417580820cfa065c5db111500ee02380051f3e4e8a002c3b502ea00ec7ca80cb000a52243ee84d909ce093c7d184731dea4e0c22e93bb05561c94718828304e230047198acf1b42359410c82d72c86128466d43b582ea00ec7ca80052e5a032ca44824f1f461c1c3818fa50b9e3e621b2c24f29110ce62408f168077032c0029489049e032c00287dd09b2139c239938307d60fa401d41e786d2125a0c1c2d724be4a220bac0df02ea032c7468f3101ba39720bac0052e5a16cc065815501be079c0c181751cf1) (q (ReplayFast.packedGroup 6 0x13e4408432d81da285c46984f313ea0cb4194832f151a2242469c57b081621640768a17021e1e9c1958329102332fc2a4457b8816216420180ed142e043c3d3857b11b2274c4ce84f317be15222bdc40b10b21f0440e80ed142e043c3d384f90592049c06e8548881703b450b881d11a60fb427c832b145a22e4b5c86bd247215ec916849d021e1e9c46a840b13f22042470c80f13cd234e195881d01da285c51688b92d721af491c857b245a127419688d511a623aa46ac0ed00320cac3c08a0d090612248f348d3865620740768a17145a22e4b5c86bd093a043c4f5457b821e244a28ac2231039043e08780ed142d043e40e857b07da1454087853f135e234c7598a3491a725ac087457b8a2a043c29f89af027a046c40e88f10af623b4b7c88ef0e4a143c92b853911c626f44e488d28af704f446a810e8a2b04f408785150af623b446ac32d1123102c477457b8a2a04f4195832f09561b544714515821e0fb428a896b13e2283228ac3ed0956289c087840b1441043e40e8141142e27c428a96d70fd6043c11289270946249228ac81d027a050428a89f1145a285c50888e11dda216445c857b11c6235475f827d11d915ee09e81410a2a28b450b88e11d32207228ac32b065e14ec24c85148ae70b24b2145158282285c09e85190a2a5284999801901561e142bd8573123e224413c860091230cac19483b111213afe360949893c74d9c4f14eb98f06218275ac7830ff13ace27c8e999dda27e698088c6935f285c00c8515015627e428c850f0f09239645c88e4931f14cc3ae494f865623964909498918f0b24b46481d8032263a014c30d0ec5009e27a959480430a540934019828a00a40108019004e20744d7828b22d9207609f8515118e398c4a78149142e23ac489881d09f2148c17e8135247221640a48a171226148c47285489cc70c0c94149af918e145401080271cc64d4a4a0c521119124163b592d291e756640d181b1233d231e0a48a17028a3a644638149142e051409f88f31196537c48248c7828a231c20e8149142e148c2a4885b0f862504a6788ea926f02d449b45858ae6161419489ae8fd71fac25884a314113ab625594e29423148428e8a109d4b214c25585429d3313e44754e93aae24a72741c52329c539fe1c191dc9107165c4414e69a0de068c8c94e6585fe194c05b94609cc704fc0614e618f2e1cca72fc005215521b615e886c9cbb5adc0054e27835a06840d7903e99c7051405149c5a2fa06a48aa497985f622a24b1c591008206bca1b492d8a3e1512089c1130fb25c3248ec76b0ff121b600281ec8b03531ca6245158b0215ec32e8515123a21b4513491d923a145446380ed123d0b4e16981db024d247e0a584370a2627e248ec51511d60fb451380ed142e2474aed876b0ff2277ca6f8940923b03b421b88c68a2b16042bd85150cb91e9e29085231239171e00282bd055607b228ac14501da145450b85190eae258c3c2451581da285c28c8727118e0ca419784370a2a14dc29d85c7151a1e9c87880d320f51e9e5b78d9f0fd613cc258971b13c5146628c832d125a28144758a270a3a13e420589f50946247c4c782c912f227e428989c50f4e15144d2d41f10b525e628c8a05065a289c20589f5094624b447584f90a3a100c4d2832b0652244c4bc8545197f10741d949798a32281442c923927e209f44bc491f8a3228141968a27081627d4251892d11d613e428e8315123e59243e188e527692fbe05a90de97c310dc8fe492d828a2244087898f044a24b2470c4f909e623825efc42d13492f761c7904a976f1d9c3fc4adf85e64d9a54cc82d10bd28c617392a693ff107c2a449f9823627e24fdc3130421145608c851524ad237627c84f511b927e639395be93e30cac19786d493df13fc343925488cf5924a3e846693d714f44b149d7a48e54224dec2f51379274e194832f1519273e174812a93930ca419786ad15bd26f6162968b2d1926ee3c180e284b7089c363825a936f454c0d39036831317240c449af88ea1acc4b5c329065e25a6287847092c71c9408c851724ad257692e812492b74a7c2a5487581da21d44f84955882e4aac3e049218d7a1272196c32d131e0fb40a288ea91ab23544788f3911c5247e4c7828312c5239621389de865b239416583ed065a590c13e88d49203216c91e91a091cb0cb41659509027a244a196c28901da0ca41978803247a21b4196895d151a46844f8432d90da201c4178803247a0a24196832f09ee358c33d9369102214744f791a112b52046408854690db0fb4475432d88060cac9ce832d12d6043c112891e865b146416583ed06520cbc436832d11e22a344ff9643100648f48d0828912d121b616583ed01da0ca419788e5151a27c4b218803247a4684436432d8a4213dc17782cb06560cb4194832f2c864dcc40088070c4222e441794990a921af420e849709a60fe43d348c9885615221eac3d513f612c41448a3087ab0ca41ea8a310d4e11d22aac6bd2d710f56195832909560f5450640ed81da231c448842f0ab20084464855525163b922aac7250aa923263928019268e1552463c403102e269245dc20f174922be28585330ed2156a076c403144e03b40a388ea9123100c4d2486f935e0fb446c484ba4e23aba40ec9130166253a3d2c531093119f6181931e8ccf) (ReplayFast.packedGroup 6 0x7b462c42b389b213ac1fc811301ee00141598597067216d41b183d507a6002c7d18e5f008206bc43587db033257ca1e9c3d507a60e4c6df43d5800a0af415581ed1e563e640ec83d318c90d8e00c84d909d60fe400282bd055607b439587290b6e16241b18f2b1f3207641e9893086c7055c2df97311e7e0f4c4cc433981ee044c15984d909d60fe400282bd055607b438c8363067216ec2df973106ee0f4c62a81d91e5e197c78d43779f4a197c79f4363800a0af415581ed02263cac7cc81d907a63b3462a4339ae62165c00282b900160f4c19c81b31cd90ce60029437007e3ba215cc59700820764a8142b3800a1c947ce8f2d1f8a01042cf81af07260acc38c82b926c221cc95287db02ea059422782370c890ae62dd85bf00de197c7a442b380323f14002872b0e5216d47e982b30b6e16fc2c481571e910ace0028f2d00820afc7d941db83b63aa20c3c1a1035a39c2089c11301ed05364288cc082271c94393871d063e1df207bc2b91f2205347e780f71f863bfc0028f3502263dd42cf837f2566203498d8e9f000a3cd40d182671ea6061c7f3411380320ae47c8814d1f9e03dc0cf85a5270e3f9c0028f350e561ca427084e71f86125c23f8113133e16242e981a11ea503de07b811385723e447e1838d1d3d03de0a68fcf05723e44393833908f60ddc0898f53037203dc5f5975117cd044e00c82b91f2205347e7833906ee1cac394872705663f842e681130b120d8c4d843778e2a3f9c23f8fc286c711ec39487270de65d444d341138b9a001479a872b0b4a16847ba81131fb50ace323817d057a0acc105974886730ae46eb84e109ce12620c3c7150cbd053615c8f910646001479a814d09c21c9c27385931f860e2c0c38fe106723f9c24b847f0e0a376c6ec837717c60d8c13d86492b3a35221bbc005035e3cd219cc0051e6a0ce40d88e9e86730ae47c88fc307161c9c1ea865f1ea60ddc37b825306724c421bbc2b91f223f0c1c585bd08f60ddc99c43d5871616f40028f350b261bfc38785ed1fca21cc3ed83791dfd061e15c8f911f860e2c2de80051e6a1ca4270872709ce061c7a985d907aa459c131870f0dfa3a7c7f2847b036254849d087e287ab0064394872b05723e447e181871ea64cd42ec81570716178c27084e71fce125c23f87051bb21c7c6ee85af1b9a3dd422d8efe830f0e2c0028f350b26069402f81871fce546c9d093ae830f017c0028f35034a0e2c2de85930baa5d4c37f971f030e21c4129931b07a90dde0028f35103e21e487942b9800a3cd41bb82b91f9e069420142b986ee3bfc0cf80051e6a0aac26c82b909ce17449bf8fe504a208fc1f68f7508ee118469043ed80323bfc0028f351fca08fc15c82ab04a21cac39484d909ce16942c48fc308e611744ab43779f860fb47f384e105660ae4273840b1eea3c5c24d848306ee3d4c13482571a920e6474f440b87da102c2ef85d11fce3f3c7a98f170906095c8b58efe88170fb47f380051e6a1384273840b1f9e164c28c951b10e2198c78b849b27160ddc7a9451988163f3c1d18e9e88171cac39485a51d924b321f6c7290e4e176c78b840b1f9e1c5432f83ed0de63d4c23d805b0a3214f413c93e28a7b094c7e180051e6a3dd42cf85651dfd14662058fcf1f86176c8b4872b0e523b2474f85a507323dd2205ce9f1e2e3f0c0028f35006606c402783a300da1e8c331840b0dfe197c9728f5304a65a3a205cfc31e2e001479a8033074606c4027806d270221e42c9971f08074b1c7a943ed8e521c9cadb43d58baa1ca439392750dfa11ec1b3838b0e2a3f3a197c427245d0cb617982c909f25b24093432b825611c423980450b5e0f941ac4329803207c40f680772589043e02387dd285e4bda076c0190b5a547a00cc10f1226207417980ed142e00649b389de803303b450b80190a320ca43f5832d13a60caa196c0ed142e006428c83290fd60fb40768a17003214642c2896b07a90cae0768a170032146447184ab11d90ca600c832b065e14dc24c401981da285c19680190816100c4d584b106522672205c7a70a790ca6205801906523a9c201896b10dd1e9e35e840b065612722bdd467246e4b9a28ac2c52ddd102e00c810f0816100c47e440b8816145429e8019065a03b450b84a9095626aa29eca2d01da285c40e810f0f4e5264461882f00322f7c2a54515945a03b450b881d021e1e9ca4c88c3105e006419689a1141212d4209c42d0a95102e502832d003203b450b8a2d0d8226ac254832d103a28b417a80ed13c6285a00cc32d103a28b40768a17021e0ca4197840b09f213cc00c92390faa216446196b9102e104c20e853d140a152c43a84ab151a23b200cc0ed142e102c408857b09ee006419687830a2a28b2408c0ed142e13cc27c810f06520cbc4848a8d119515ee0768a1706520cbc7238a8d11b91456a2088e10ff2145449b441386562482205c0ed142e2074516810f0f4e205c20e854910b222e44a7881d01da285c516810f0f4e205c20e854910b222e4b5c8865101248e41968329065e102c91684130fd6120c54688c711c5104e40e8a2d05ea043c0768a170f4e205c20e854910b248e445c96b9081604d491696b300320cb43c1832b23ce104ca9d440b865a28b408789170d822432196c0ed142e043c3d3832b0652102c42c857b065a)))) (q (q (ReplayFast.packedGroup 6 0x58e44c48ec512460234466415b931608744a64027863a0b9c4968025029607cc0ac872502b63aac16083110b0615f42ba85872a9a276c4c589c1121e274c01341f385ce05640aa8639013e07ca5f3c4ff17c703c444849eb89e615224e9c9d3121d26be1678e8e804b051c01289b1135d075e2998762804b1ddc00bc017004a26bc0eb89eb014526be0ac8155003e26bc0eb401f82b2055416e81eb003d276e21389da97bf10ac4e04bcf85ae0c5a5e5c4a91d6d2ade33d96fe946b52bc2ad4a2d8eb61f3a513c43f08cd288640092391172281250cc1a51ce1285e16594390e61275e27b82cb13ae214a508d29b2dc90de62ce866b08ba08fc99b8378941b13dc6b14a09abde0c5a496c11b1259249e0838926940b5104b0b94ac93f312c440c49f58a62156a4f1c4f70a8d24b6393831324d50c7600f81d68633109c49641d793c6262a00fc319003e24f40a285750e4a160c00b8025014218f40eb401f863a05640ad801f0581279e0d49032936f279c4db401f802e007c0128119014254024f8c15902b60b6cb51967f058127ae31c82e72d45279e0d681a12085130629884c093c7088c49e49df8eb659124e9c0b31299273e1139284939310bc2ad49b1802e009405087f92c7126be17381ea8bdf44642f7915c93571a8491f49a78a6e38b24d0c1190e4a0ba4935499f8f064a9a4cec7110c011ed62d687b493331bac3ae40ed86120714107811905ca0b04117823101da024c04c802a92d71ab491f49638ba250124aed6d31fd2402406c909092af109c6374565841e1594104495592624b5a4a7c42716d124de20690489263006c00880a2924f129caf04925a47604ca490c50706864abc2728470923f140c04696d4922f255474749138a4a10941b08418921b0b2445e88c30f861f5409380cf288124260e6944c91fb145c09548f18a2e273a209c4a90825235647881471ade05146a084f709ea35cc46a8d5091e305146a0813d1676051c6b7971b1ab523be1df8421105a1e6c1ed841506620d7c1db4469866211a2476c80f0f9a0cba475c6df0ec1238e28e881891c3112424d48dd8dd61b941ea48d98a46558a46ac21d0446329461c88d38c725002465c52109e61e5c8d040ed838a082493480ed03d523062998771060e1d82453c6212c492246164895d118d21e691e966e8ebb14dc3ae48758a2e45e47c288511cb121c635096fe90df48f492887308f5314cc28587610dbe1d8a332c8c125cd119e27f80f108cd00ce01981a300a219943d4486d834e4e7a435d5390e2a53620b1c59100a206acb9f81632e3d2146173960728424a9c31783d48dbf1754953861307d9167e36f8f2085570714751928282eb167c155932f02e9207e0318372903b184c2eb83d4903313cc2a34071aba201c475048178e3a181a408c0452a4e0d743f9c5af0e891fae30a80790799006600c96888fc70064b7047bf8032334a3d3c0192c951e5600c95748f17006498e47438032552a389c0190fe51bf600c8ddc8de7006487b46e78032506a35fc019292d197e00c96508c870064aa945ed8032551a2dfc019282516e600c95548b5b0064373458980323b1a2c2c0191ce5159600c951e8ac300647bb455d8032229a29ec01929d9146600c916e89b300649a0440b80324c12201c0190e850fb600c878a87ab00642c4402b803200aa1e9d2cd0aee0f321bbc04f01ca1eec15543638a6e1b743ae43399d76512215fc4f70a423982159cbcf04462e52155c03327b109fe40496428473305c57c957d17950166270872709ce4b9402c42198e52136439284e70d6619142d78470842b1c2c322935b08e1076e39587250b4218ea0eccde9156e342cb4c8dd481ef014c1c693b6800303dc40c8000833300140d581b11e35044e28296d4800308e413f8113000a06640ec800100163cac73683a118b1000600287272eaa3bac0d7859318be2e540de81db10e621c43ed931b10d600040198e7d1cf2302c9b682151d21076e0d781db1ef216f487941db835e08642ae90f30dfe1afc32f8f8a83b309fc39587250556076c06f8338833308e408980f7000a0acc0cc8339057e3cac0ec8fc48673001473681d91d190afe07b811304720acc0cc81db074206cc00292c70f29076e72f8f9c83330d7c002975503b6002c73e81af0b2600cc43587d90fb6198c43982bf1e7e055c3df85af1f4606642f485bb06c5076ebaa800504fe0ce473681af03b62e6219cc005074206cc5ca81dba58e06f20ebc00503ae076c79641d783b2075c75e42bf80a23b5a159c27f0e561c94155c5ab0c7909fe00282bd055607ac24f886c8473044cbaa82b301ee0014395872504fe002c7af8041035e08e47d085b906725cc44b183cf0c8616a47d182bf1f290ce6002800b035e3d7c02081d110d61f6c439973127fd08e67af800500161cac39287271cfa0e6c19c81d10c822864b0683cf03ee3e8c933880d254a198c43982390ac20d8e7d2871306ed0ce61cd8005001601043958725082221ac1e787df0c76204c2d48fa322fe3e5213fc11305660ce41c9872b0e4e0d8c06f827f000a39b40d780410e561c942dc93ff12c621cc1e787db009a074432185a91d2a0afc7424363872600140de83631e3606bc5f24363872606a45f2433981be39d2159c11305663d94b9880051e3e3da40ec82bd0556) (q (ReplayFast.packedGroup 6 0x24ac4f24e99923627a474ac2f312553a162ed932a92c30d5c1aa8011286124ae05a892a926b1af424540bb817624aa46fc2b10552007a46dc311003d235e1a594f0912f1bbc88944678d0e119a2f8c897028224422f0c3430be219ec65a97090c42178498548cf8cf61ccc3108cb4912f045c74a8897119e107421788db080625fc4c0852d1d0a02d44a2892b06220a7c00f8ee105d2235a467ce95119e225c4578ec6912f3a5446d88af083a10bc49a80b5016626d44a488970622237c174801e926b0bcc49589b51d46225e19083252b06140c44b492b86460c9429692c90269236e51588cf9d2a233c3b987770602277405a898d143e542c96c92390d8620044bb873512c209b4112892a919f3b5c2978323064a233c20e842f136a02d476848cf9dae14bc1808723022e3b3c46789b52a161f3c738814709fe236a467cecf1d2a14bc3918117064e0c943fc88cf1d4624d427f93a91de5233e74a8ecf028e1fe429783010e46045ca8587cf1ce213fc74c8223119d3b3e74a8ecf0ff2142c2ad84dd0292584449c822313093b8619383250a0620943e0958313193b5e1e78ecf8a5e0c8c1928ec31d9e2774768c415106e1f5ca204ecf816a2772766d45f07b53b0608b8327064a13443eb81329d2b28947668ec51d2a3b02766c52d13b9272628489c89d8f05244cb4ec582922632761c9dd0842270a760c2cb0e42045c19383251d513afe377849c9d7b0b24ac94ebb822e0c9c19284d10fae1f2c09a80d1024d3aa626888092a113a8e0a388de94130b2c5044827a222209a458c321064e1a0c27e88b11d5d210e299876d0ab512361938323020e123442187d727e1123e36382f9020e123a74fc8031d213a5651285051d293a660a3814911ad3a560a388e89d230b2ca844e858a5a02ec1918325083a105441b87d725cd39f629c94749cf339e405b80b316d139e666a80b5163900ce12b80329477190c09d41f3ac4a1ab4aa2418b831607ca4efc9df147504c605a81310f9a51ca732ce47098a399273ace2d1ce74a7c4d745018a022502738c325064e1fba736c2d71f6117c62869245116a569c2f84e618c5a0f5272fc3e92c35396617a95fc9c8f0bfc2138653115138b627a89409bd351747504ddda4821e026edc2ad24d906060fc80570301059611f933702c91ea62e787110bfd005e00b87a8920b005c482490f802e243a48ec01712391ed600b87b4903b005c40e48dd802e237236fc0170dbd214600b885090eb005c43a401f802e007a076c01701d90ca600b83288197005c0654019802e00626ecc0172ced1f8e00b87e28f4f005c3d3478b802e1e2a6eac01728d51c4e00b87128dfb005c37e46f3802e1bca373c0170dcd1afe00b86be8cbf005c32f4643802e190a2d6c0170b5924b600b892c8b0b005c2c24561802e158229ec0170a79146600b85189117005c445440b802e102a201c01708050fb600b83ec87ab005c1ea402b802e00aa6e6c05b277136fe0d08d49835a411a685c1a72071208641081a7035a43123d9c45d007a1eca18ec531256d005e00b831c8a8713dc25a851f0846150c4294cd38dba528200bc1d1002d32fe8a88cbf2336068c83e4cbf836206948204c558562138c3b14581a98a1604902839b20dd27167fd81dd211123ce47989c498174c041974bf589ee0cba5f9d4572dd1075e18881d697d70c3c0124bdf82da4e1254dc7dd08e9296e7058e8f15d5290628987448f2b05bc3ca4a29845e52ca3d9c0e50f65288e08c853708824fec7534a2185d25ad24fac24f286927c601a940293df0e6491249df9492468452049db8a3e14745fa49d38a6e1b743b383110ec118a629b862884b30b1412c492785f2249a4e0c5211d7d26c607889ee880f046cad1403f807e101a206c38d0819206e1c9881a9357141c4fa486d80a221b24d0c50f1355238629c88e09317144cb754167847e059a15ec2af05791fae46a8a9a8b3f1db42cf43e787ce1faa4c4c631287925d60028f1a929b0014736493d800a3caa094c12907de029a3a9c7530de924b639295908923149424846f38de61fe2494c2cf2491248e2d0951083c300140f045b98a4a55a22c3c00529a90af615e85b88abb161c2ae491d8a6e4bac48488dc921f14dc46e8760920b14dc3d4c2dd060e1ea2475c2310cf1239e2168be48f531dac47589048afb15f43d448cd8ece02a23d4c4f517e11dbea3992ed2dd1160e1118b9a8afb13e42be814514ad15f627c82112776295a2bac42717ed08465ea82231731056e35082e925fa4e5423a849f11e1056627b8bf309f2296c0a28bd92776088c5ce4157860e1dbc1084155a856151a00fc7690f51005e49e8017003e0514511815902aa0b6c0f580832d461884ab788e6802f005c0ad40258e4a570200bc017131624f40ab8e63004a1c9cb4a4017802e24f218dc3110581005e112831502aa0c6c00b88e70592288c4ef892904f225d218dc15902aa0b940f5809f2d46160c2ba801f0c7507ce5109508804f1484a6d4025860627c200fc0250e4a0c74173801f24d627c4755401f804e0c6c00f81451361009e013830f02b5009e01285830afa15d42c3815b2a9a00940a5890f063a07cc5ef8027119a0c740f984f51381233629181570a92216491c88b9140a28a2013c31d05ce1c940138307123a1dac4d0828b24d6) (ReplayFast.packedGroup 6 0x25ac4a982cf1d7523ee47a89190a1e271c4dc8095142a13e419383250e460454290941729e6216c485813f122a12d447d955b1c5a23fa485c9c71372242c09f8914921726e450a809509f20c9c19294f310b65b9409f890a923326e44e6813f11ea271c50a8521012a13e4193832529e6216c2a481150e461ff445a89850f96505c48a8919096a0b5c75092452b3e23ec33d939511fd27364e38a150a42025427c8327064a53cc42d8549022a1c8c3fe88b50f9e22f4a0b94ad28823cf420489e113ca1c0c92248f5938e26e450a8521012a13e4193832529e6216c2a48723022a505c3e788bd027e23d4a569441081227844fc89d0938f0a3c4dcca15012a13e4193832529e6216c4dc832f130126e650a8521012a13e4193832529e6216c2a489850f9626ce06e96a6935312c44fe49a385ba1c4a4cbc50f08161cf24c2c095142a13e408a8327064a1c8c29084d092fb4adc4bbc0631ccd25c637086d907a9252628787410e7a0a94319862d0b5a1ed498486be883714941938323064a4aac41f8e67091602b435e94a70835251616481070a522492495c4472a9d241e393876318aa0a8c49684ef11f3185495348e9844e19c243ac2e70dd6237429e863502e24e42353c4410a76126a2b0c7030e6101e603c802a8a831e140714095812a285205dc6a7272902564748095027a3c0477c4095812a051409e899713d2109c74c40959e0a3d0405d8a25012a15821b1c76706c645e42eb8874812b0c8447c80951e9e1d9c50d8f8522f23d342d48695022e148c40e86b511fa241c2a08f73239e25dc738840905f25722483c90712e20be44954907822e13cc41348fd93aa128c4e8409591f2025447e836910ea04f447a81170a4614dc48386330c5a0f5446e8903888e126a43ac2e90ece0d8c373861310e923f647e85f1086623e419097031eb2241c291851f027a240a47ec0950a2e241447c85f1064218cc31688dd128a04f421c89a311fa46da4a2c8dd121e1d741888f2691fb0c843b387370c3a46d43818ed6812b145c48288f922f21d9c30e813d11ea045c2918907012a268c76b84b51da1025629b85170e4a04641b588fd012a1002483c5f1064226e421b8ec31eba1524738885a91fb0f1c47883e109be237407483ba91f30ba477e8907075223e48bc87671e9e14dc1b5894507ca23f24a2c5170e4a04641ff809589de112404a48f9aa4e23c22b0c2e90ac23d3c3b38f8522f223e477e83e91e3a1b9c48dc5f3077123e61908323235515862b088f9120f0ba478e8f3f11e123e647c856106420c8c4d191a491f315842f884388ac3158477e85f1086e0eca2b0c5610dba12722b0c537093212742728725023214dc28b84ef088e1bac2b0890711e20fac1db80e911f1241e1d983b9068a23e69f582850d6d026e2d486b6812b025404d802a91ef1d4436f48f59ea2241a30ec99109622612074c5a30b42288205dcf41017603a430e8145132a04f478489188c3b0ba44668a2a81d302ec7a0852111ea056c47889c3010603a205dcf411e0a02ec30e88f5828a265417a813d1d4518767828f410c3a02ec47a8521028a04f4753899111e2020c07489c706863b8c4d448f59e0a3d0430e80bb0a42144425a8145027a3a9c478808311ea23e447b834312fa3b444cd85412e3523e629080e891ef25fc4da84271d2923d647d955b01d223fa30ec0bb0c3a14843918a07028a04f44c889151d82150476b40bb8176287c30ec4ab140503a6190832509ea10ac1ed8a990a9102ee074813d0a22556c05d81450a220c8419288ff123223e448d84f512d623c431488f5010623dc21582c52c8652941ed40e99d4e559c2d7861d096a28bc0748a328c3b3a9cab385af135a26cc074c8f11e765b0205dc1450a22556c05d8997139a10ac74c40bb9d4e0d2c288955b2ace16bc220814502321c9c29b846d272651d446e836b0c320f2c30e933f259e03a41568ec3041e02ec4c0821d129102ee05d8e9512893d060a28f41131a148c39084f7022e39c43e78325064e209442c852309ee0bccb634f51896224527a7cf4f140e12c44f64f4f8956128c4fb4ec1864e0c9408b944f06023b027a6c90b0946241a7a4c987094626127a0c13d12213cfea938a209e771c9451188f09e6f145c4b54f358d5a11ca797c51f13b93cb63c28ed49e57147c4ea4f21864e0c9408b8523282d3c7e39284410d425a1497e47758eea1d9c4cb4f1b8596590a787c31325e93c2e28f84149e0b3c1447449b989e613d44dc4f0985e63a8e4f284271d453c160a28f05142b17c450a4f05931a04f448882f326ce277214bc327064a151c782885905320a5c4124a1189ee28444294f078cf64902782c327064a055414e829f282d3c0621389dc802f143c00b4eff8f02038a77ec2e90a2e20444784ec5864e0c8ca3892a111c5268e4d1842513b902ee17e80ba904f0c9c1918325125602d4296829f104d17c62f88ec48a9f0c84192854e9df7095c8b54ef992222774180892a9dcb38bc2ff4ab7a47a2adc92245f18be2268c0a089111dca277277bc6470d7a263a77ac53127253bc6015835108e13bbe35692409dd701149214ec19d823ba62418f3c9dcb109474a4ee393c2109476b4ee18ee61fe276bc9151d2a2782768c8fb1d2a266a767c37106e615b400883589d8f202439a4ea39232))) (q (ReplayFast.packedGroup 6 0xc8c19292f5015a13444e8400d801a287a07dc5db12f900660068a1f01f60a5c04a8a1509f2045419383250032505c390829f053205544ca401981f612340038297012a285427c851f003227944c082d711622744190896f2c860bbc401880726e6285cb6a923d105e188433d80830a961074acf89b52c42319c1a783c711ba444a07dc3d7012a285427c80fb13ba147c2a3885b0f86560c4e140fb81f6025450a924113ba537c49f43d7852e263207dc007091a0c4c14b8095142a13e4191832501f6151c42c83d71302106c4c392f5015a134621392ba87af025450a84f9064e03ec2a38325022a505c14c886510120a7c18b40fb852e285428f8981142a147c28e8007091a14ec393811b012a03ec4e889d50a1e1aa431484410d4e25bc27788dd05de0f1c48f89b48643123400386ef0d4e274207dc0950592285433d84f906420c9c231883d10721f2c42d8127142a03742a5400d891a001c0068313142a0254191832525ea02b44ee8f012575003607d86bd001a285450189f309463b1207dc00d000e025450a84f9022a0c9c1928ed50ece289439082d707ae00662a78a14801b269c00684d1144a03ec0038297119a569400c82c312da590c4bf44d1942a153c04a8a1509f20454193832509a2209414c89a50be1187605692ba8be3025450a84f91191134604a8a1509f22164464400d934e134400689c289a328542a7809505ae1c8450a84f9022a0c9c19288250f8221644558ea10a9249143998083083a19ec310948e81f7201c41788030f8620040038297012a285427c8115064e0c9407d84d1144a1d9c4fd85f10a3a3adc41285491e925a9c06d8e9c8be3001c3b389fb012a27b4b24828912b113464008095142a13e408a8327064a1c84797882481f7200404a8a1509f204541938325134e03ec2688721104a153e28e8f2a89a3201c41788030f860a5c04a8a1509f2265450582c92d4e14745e580830a9226b420e96571d1e272a003c00712210a5e003813f1221003604a8a1509f210ac2a74007812a285427c8007052e3c82003ca150a46025427c8115064e0c9400680070e420b5c1ebc4d10ffa39c43e588b510b6491491489f2801b003414bc721000f001c512400d800e2854291809509f2045419383250ffa22d4006867b248a2892006c095000e003416482cf05ae26541408964801b11d404a8115064a0c9c50a84f90a461ff445a8007001a1884944829713960d0c9fe89ad088212a45054297812a04541928327142a13e429187fd116a18849448e7110b6001c14b400d812a285427c8523064a0c9c08a84d10f96049c04196bf1ce2216c2a4841d0ffa22d40038c67001a4a244e5829793fe2792006c095142a13e42918325064e045426887cb024e020c738885b0a92001c1eb89cb001a25fc14b82fd128e4a549cc8932852f025450a84f90a460454738885b1d761522006c095022a0c941938a1509f2148c7544007800e0034220850f052e123429b840929fa158c3a086990be21d744cc89068be31b7c40e84968ac714dc15182a90ec653e448744098a6e110428787250e7a4a9c35482a30552243ca7b8762852f10245158563000e003414b8a150a46025427c85670a92001c29b800d0882143c9c994750ea211cc2388737019622741e38ec28acf0bcca154563800e0034287848d120a2632246c40914550a5e2878409012a0b2416782970ed625ac4b342978a1e25ac4a8400d812a285427c848d0ac6003414c82c9052d158e2468095142a13e414f82f3052f0a5c790400d891a003414b95e3142a12340068563143e12c44f94563881202543b3828913fa59244b34297881228543ba861d0ed6158a006c48d001a2854291809509f20a5c4c6400d88121dac006448d942a025427c848d1f823c82246ca150a46025427c81150ace39c442d848d0a91159e50a8523012a13e4190832305323dcc7c7848d0a923ea442d83a90f86397c44281271fb23ccc0ee856705ce1fe439f85698b5e0d522b3ca15127212bc4974563881228544d48a32891b001c0968a15012a04842f8814b091a24142898827085626d2246c409001b209c4f44007942a001c006882711f9003600688fb143d03ee350850f0ece233458d82a308ea11cc2d584dd0ec21d8c3098584801b04b43978095024217c40a5400791f62854204809509f23c844858007089e025450a84f91e42148c2a38859107e23ec39684090ad20c9c2b3856306461234a3886d31132224c347800d146623d414b8990801b1a847db4007812a285427c8f210532148c2a3885b0f86049441c8859107e23ec39684090ad20c9c2b38323122a1234a3886d311321ec444980072c9227f447f89f6800f025450a84f90ad20c840068007064e158c07d869108c52456204890b941e281c47fc7671f8123ee50a8523012a13e447d88ff130e0b2417983172daa20044039239105e04d4068854891ff23ec50a84ab012a13e4790829f05325b944328809062e263247dca150a46102404a84f911f612ac2468f2111ea09d44bd48fb93aa209e04a8a1509f20454213882691eb1dac7e04409812a285427c8115064e0c94391852129e6505c45e89b9138e23ec7608409140e4eb413a897288130c9c1928a15012a53cc45e88fb0f9e52b429084f910b61524a208409060223d448c850f0e46) (q (ReplayFast.packedGroup 6 0x37d24a0c0ed12b24eec4a088ed1a2d250616282f511da37b4a158940934b23b44c8c21d19a92566076813d16d20cbc432880912b103b64c889a9134a3a9c9dd8ce52ace16bc10c835901da270e27a8d8c81db25bc29088ed0a92366442c923911722364a208f3d275a32c405686bd1a7603e407649a585ca269427b84f32a5a369404f863924d236542668cb2934b26444d488ed0602148429f89b90a8e543cb1f885b016648f46cc8cff19621b0c4298d3b134a366a4dcc8ed135926d609586b581261ad24d6cd99096236524d4c13d05ca26a4753851127760cc45a1812b09ea2504041885b1056215c5a249a9827a2c945a6853f168e25b427988cb29d62d3c59b89a5162e13345a249a585ca04640e2830911261e0c7c29179133718d435b49998f062f824c8c98d13324eecab389a10cf625bcafc852111da152467f89911b3526664c6899509e636824cac8ed1b2d264642d82d128f5263609e8b4a92cb13cc4b24987845e00924c2ce2d0a8e26066f784b11bd525fe20a897d86be127244dc5c1141a347c335889a92f71e0c7c249739b12391c657496f884e10ac6c4496d968e12c45a6496789e613d45ac496589ea37e24acc735165d254e10e8b1c92a35ae4461882f12820cbc5f64947928e08945e18ba1099a2ee24a3c22509ee08745d18bad0d1a285a49dc68d0d062cc21b1c6dd06c61272295ccfd191a14ac67f48819a924552427c691080a03fc3fc828d02060a0413a8ad71ada37ec5bb8d271c2a0be4367c2cf2b251a4609f8102880b0c7c081428d828a040a052c5170149040e20280ff020636a449d8b7705e6213c91c8801128e1b3c56b8b770ff21da434885731c8a220414647ad85d24de2081c40501fe36a46fd814715ae560c3e09239043a33843d68e4505ea040a3d6c8db05ce1eb24a3c147080924fe0c8926e927705042024939a8421612499d29f1c5924be2c296f292334a7c19746db838a58f2202c4051c791ad604c802a880b101448c8da915ae1ad463d94df1c291ad607f82e709f23854197885b0f86560c6fd86390d3f13e4b53808324d1029643e80a4880b24bc36740a586220ba408c87252bee1d9c36d8f8522f21a5434f84050d7e16fc35a8235014a23c236dc2e90ece3e14b3c86e70d2a1b6a497cda901fe04f448c88d316ee38546fd888789ea5c6a43ec76728422144b0386db8d7e1b6cb79400fa6de003a3d6c22318f51e5e36b86be8f0f18d431783d481ff03fc7214327abe215ca13fc865058a09fa07fc0ff064e0524367475b9b5a36ac69f46cf925e31ea193c0ff02920c9a33ace4528c635b2268c3091db50f5e282890d1e790c9e48c80ff051a05041eb8da91c822ddc179814715ae213c28287cf145a48f40b4832687af050414681f703a236a41658a0116ee0bcc0a38ad70a0a0f5c722816b121a35b479e94ad2ae61b2c3678d1f1ac6182c2ca848d8f5a1e1c443887d0cae564c31343d796ee0c443b68e15109e075ca2395930f9e19646fd87c30b0a18dc0b68de8851b1e5c6d440ff9c7a0f5c246814501fe0a34604822118f5123671e867507ae134409f828105b60a3c24680dd15ae349c72096551d41134633a83d7027e13dc2688ad716ee24cc2918549051a216442d8e41247248f43ad956310a605a464b493399c2086c6044675828a0f5a132c2650cea582a280d5d5253e14021ebcda9044a38f460483d70596219440482792c8635b2497c2231b512466670821d1b51245e1678126922b236491c88590a46244627a88c8921724c49a148ff8c4255ea47ed5412691040e0a0884e80d320d403440ff89a204fc45884f716ee152456b885b05ae3904a6e87c3247a0b4c429893b185609ac61b82f9094203fc08180072e3922c629188b0891b13dc246927710b62fd42a4852316c9123627b8a43256a12322b5c78f0ad51f3619787cd2a5d23ee27b85492536218a47ad5bb0f9d233e21694dc9163147c5b2478d8f1a1ec244ec89d011e0234534489d98c6022c55d47a18a461e8446c4899885e32d244ac4fd1a3d1d763ae8b0a9113195c44487b08f2f089460446938b2a1a4c44a879691271ca496d488182d635b2427ce152a162dda426c6212ab920f6313883591021ec2413c5ad1da90c9616f81f080e30c941ad4007800e01c23fec0072cd9003e003800e8f27001c3c947b1800e21322b5c0070ad51eb600393e88f2f001c4274787800e1e1a3c7c0070f1d1dd61a584748ebb31fc4078c6c8e7f0374add473d8a5a02d448b46df8a1210bc42146d3a88203863d680e08d4f15648e14691843a3382295c52b106a519a347c0831a5917c6ab5813b1c7e08d22a7c41d0bc113462138e14891b123456c44cd884e3992265c8cf0e610cb619680cf01ba5652246c8531515106e93b885a87af2fd470a432790a6349a00fc2e7003d06fe26684cb0ff606fc1204325802a1132191c7f903ea4902190c79710a50b4ea2c929b13f109561808723022e48e445c82550ff50a5e9038a9a812b0b2c9f692312c85006628287c111560b4c944400d868e539a003ca1500320034255809513aa001c0568322800f12347338006812b006424680070642225c2208a15001a12d414b80951e1e02b4191898112de0bbc48f89b52c22266a191ca15012a0c8c19284d08643285400c800d0962001c2468313012a) (ReplayFast.packedGroup 6 0x46e4883906f2326002c22d8399034605d215cc72703a21ad44fa81df0e3e0b04188875905722e9c1d88aef095e28ae05980b519a11ad637f800b144a1c6472e86b5224e460c87e91af1df646da35ac0411456013435a87df0fb616ec9c088732e7e4c4c8314a2ba3f641b48c892030732058a512d1fd2372441c902906f11e621a24fbd0af20da033487449ed8046026436e80f912db1b7429b82e513e6126c22489b48127024c24e4907839207c235ad2032402440c8d784610b3619ac0b24093a94243ec7334023813214dc172896d0a2e04f40119393088233949dd8ea70c521bac47b849913da510c1d488f1120e0dac049875513ba030c95f819d057239e41d8d0e5217a432c80490e103f6488a15cce7921bd008e4b689f71456026428b85370e4e046415c88f10126027c01183cd0d6a13bc22383b1093a03e41b780652a2e1e1c1ea8a2101d216c45028279144928160de82928763046439385370a2e28ac049809f079a008c29f843705ca204437786eb11ba3b649e483ed01d20ec43aa9517004a07145024a2d8f0e49a215cc96d13ee28ac04c85170a6e1c9c17281190a7e23c4049809f102210dc4ee8023079a1ad48d691fd0572127403195de8573046439385370a2e13bc22382e50dde1bac47b88dd27921d5411a878723ee03a48e9802523ea170c8f981df07020ae400549f792da145c4fb80990a6e28b424d84df093a111c1b787870f4e45e40e496730eb2187a516c5170dca1bac3c387a722f207243aa9672945718bc7eb8a208c331864727496d813214dc4b6851119ca4eec753956713da0d249c9947526ba0dac4fb47c98a461f242588b62941712d4257821d19b9281610e8a150962336a49dc93b16e525b604c813d0a7e1e149318a050a6e1c9c172811912da4eec21b8a0b038a0c44a5c86590cb60b043b088dd14563b6400e844909324b345128bdf0bf65af2515c0990a6e14fc3c28a0524c604f44b68285144b089450fcc0f09623002505c53f086e25b43c280c71416286e73c90ea92db25b44d693bb016a109c291853f0f0a37dc21b832f21d6216409b923925561d8ca978647082e34e250ac21d19cd283e1a68048940b14fc3c293bb1409282e2158a02940b27745024a07a16a036483d4a058a7e2f82501c21d1995280666c80b5164127a688e89e893fb0bd4b7b49ed93da3a9a4fbc2e52cea26d24f9c4d5286527b6a43956693d308a413449e58c6e18c41ea496592ca00aa4f0c6f10dd23b224eec427085637b20a6c0c9029a48224eaccb9275a327240dd4c910362f748d249d1885a10ac6e149cd8be617dc1ea49b9884e10ac6f949a9861e28ea4d2c4271c3d2546889895125f926361e984ee930b0cbc6ce497fa9f226224b8c4410dfa25c41a7970092cb13649bd49599c5a0cbc6f649518c6a18bc4b84195829a5aca088c4470cf1008e011844923d503b617a8225062e0b141658bc0813303b4ae68099022213dc27a89651e6e382a088c13d01da14fcae68099032a59d408884411d4e1444672956718963cdcb5696c50d3a1dfc049802b050a0dac07c826f06ca1bd4af585cf00ce0ee447980ad083a56545ed4111827a03b4ae68099032a148c4a88d930856152442c923925562564076809912a204f4ae681950a46364c215854910b248e446c8cbb10b648f46d38db9022236eca2c82952a163672088c1190e4a4534088495181da0a1409e8099032a5c6c1128bfc832b2d44142822515f902660769675027a5734172819509e213dc27a812b012602640158951130a25fca96498588823cdcb6280f91be21af4b04497f81da57340ca8285044a5b0a4a8c4f509ee259c79b8b5e832b03b4b3a853f027a57340ca84411d4e1444672956718963cdcb5696c50d3a1dfc049802b050a03e41b586bd04de0d9437a95eb0b9e019c47980ad12a24b64579419581da57340ca898d11da25fc4d2923911b232c24bfc0ed12fe06544c688ed2b9a0a144c289a590b238b46c4498584e225ee91c88b91e7a1af44bd849c92ff03b40ca898d11da14844dc854710b222e413788e59b324eb469d419581da57344bf8195134a23b414288e51c5a08945f648e584e2148442c9239117223944bdd3bd140906560ca897f11da148407695cd130a216491c88b911b2335c9d6826f194106564bf88ed0a4203b4ae68195130a23b442c886511722024748826f1c424eb46af419592fe23b429080ed2b9a065442c8984832b23c40499675013200ac29f897b032a1e0c8bc4195917248e4317853d032a28124bfc0ed027a0a1412ec22515ed03b609e80ed04ba13d49dd8d9316c2344c17996e7100256146f9425d81da09746da49599b3a02d41df952f082a351c1af939c9283087464d44d1843a33aa12ec25d01da5c6c70f425d81da086609e8b848223351ca978d9c81db04f417280ed1352250426284f109ea25649dd956702560864268897f0222097468684cd1921097639a821d1002332491c880e82234eec1728119038a344429082c50e6a04444008647247222e4a20880f275a02b412e8d4c92ff14842a68def016a203c96c87d30d7a1e6c4bf44d18a422d745948b57058a1cd4266811110022c6432388b9038a4eb42688b3893970bd4b7393ad19e9271e1629642935303b49dd894109ea08941488bf092b325049dd84f509e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14fc0118469112e11044a3832d0a3e03b425787851e1e02b405588e50da912be41b879b1012217c4e38bf5153d11a6196894700462b3c279832f10ca20244e387eb044a09e452b432d80462b1a076c009004603b42138469158e13e4196894e88d3109c20e853f158e13e40f384af12a2277431c87f924823834385867b2c9203c49b584df0f8a10f4b1a883b08d112be0f3842b084e10742578441134e269427885e11c3913c617a8df12d2e15549b541e7884e345a076c0230a7e052c4b6800903ce13e4076895109e20cbc42d88650f86202413e95832c92271c4b98d4e89e313e427885211cea152442d87c32c9225cc6f544f18d72384cb2487c31006271c13e8d6081db13e4278851f065e216442d886525561f0c4049583138e03b42209613100a25044638d5681db13e4197885b0f86219440489c72c922164955851f128203b413e8d6a89e313e437f847b09e2148417a88a91cea152410e885910b6219445c87c3247a2024b5c9649138e226c70886fdac2637c2278c4f9095e110440289a71c4a35841778a170cf6247caff8df2895f3874b4c8e0c83cf14e408d80090046266c27884f509e6079c1738acf1e3e2af20f3c4f10a72046c5698ac1088257fc4bf84af03ce1bf24cdc02312da2b1c19788651012271c13e87ea92db008c29f814b1a2e251c27c832f10b61f0cac1896d1a2225ceb5787f892db251c68b84f9065e2164955851f128225b24b8c6bd2d72344a4b6cd310c4634ca4a0cf0f015a25024a3c023151d250636e94a112531274472c64706be10623e4ca87155e2ab43e48aa691c32cac59a8e6516291fa65b58b891cca2c7a3e4d4b525362fd23dec4f906591eee5a38b252c9228fa370c32f0f9215222d8c4f709f22aba004c0230a7e00240a5452b968e23b46ca4515816632c225dd113095f1b844b841959b4e341cb248ab0829b239473289d481331394b1a405d9a6e38ecb248aea801314fc21c81d9001202648898e7d088201742ed843b1e1e28ec97a87830ae20c3c83785ff029a0e8c90240998a7e076400480992a2e017621c812d023611ec8fe91330f061e141828f0f01260b9c21d86e50dd61bbc24984d50f0e112c8e987452ad60174a29888b09761eea04cc53f0046002404c81950f061fe42578515061e10ec97a44af85ce1354223874113364a9a21dc53926d63a1424c41958046002404c853f08723c3c17385390236024c37286eb0dde4cac3c3849909aa139422487451db23f5c35b85b111160c6cb1a8a13269902660ec853f08721e14322920d151647f425a84af1c6100260ec853f087200242208abb13f647f49b58e7d0dc22b64995957902990026011853f0872076400480990d7206542a588e110b603243e1843b23ee2acc55c89730a5626bc53b8653154d0656011853f0872076400480990d7223840ca443b928e1fe20cac195095e36820cacd7b13da399465640998a7e2b4c590896d0f022bf4290854923fa216c25787c3247a2c646d28aa912521884736400981321ae40ec853f0872008c00487f923fa23840ca400981321ae40ec853f087204b40118a0b0a96238442c885b11721f0c11280090d7a5ae457289412c9226d2004d13308f647ec24e843b258e00248c687bd0fd2373253cc1c517d5282e04c86b903b214fc21c802311c206544a3d2410c72144c38584df2c6a0ffc04e924291c314e408d81c5061e4bd401288e1093a4e74979849891c309f499585790dc2238411a41959572282c0ca89ec8d731d9c4fd409983b214fc21c896d0f0202648fe41d9884e10b46e34099804614fc21c896d0f02026429c81d9093a2dfc24c86e113ca1354272844907fe02744d497150299076629f843912da1e0429c86b904fa007400889a920de05340358291128e12bc602409995a614fc21c896d0f02026453c830f25ea02fc35c849d0d7a5c540ec852112b24bb4a4c46b9a59a1f842bc856d0dc21ae438f4a798a7e1e044ee814d141712bc10e8cda93a3363c0468aac8a2b282c4e88a790a96216c28a87c3153129e655c89b5128229e42a585470856131c704846715852d5e4d796e301e2362a559cd931a0e26bc5584a999532560c10e8c909533087453949d1885627442168eb3156529e6432880910b61f0c4da89412c922a645424a0b957236f450589ed0a42152442d87c3043a32f453c89af191d2d4621587a0966f48e44008e909633362c6d28501155124a66808da515523a844948b18964335f45518cfb2d32361257ecda71a0e2bf45584b198016020cb484afdad3236ea076c29101d92bbe1a583b695b31c5490283a320dd2aee4d3878112a30b9c4a84a9985e25b9a04cc53f01312a2e6ef8d090d0e373a51dcf0f06161bd23fbc2a30fed28ce08e95f48e171b743858ddc945f0b14b2396488f770a4c8809063033e039401887bb00d927b66c3821d198d26d66d3821d19bd25b636e809292cb259404b802a920f3b749e989068d6b15342a4431b8e4e071418d443ba26612748fd8257258e46321d8c2f32dcd0ae617289b4825715b42b8856f046a4c5204cc43b2e0647f2011c0990046269c09541758a465622095c9ed0046026409e86dd0a6e0b9408c853f08f612744f9849b12da4b1c22384490022012c031827d277604acb81843306ae0a44144823505721c74b3291fd226e) (ReplayFast.packedGroup 6 0x202410e800904de590c6524161805a13e429f841f02c21e0c23487f91c1a386c258841510b648f47578e1c82c3107c0118991038a00b416480091e1e058413789dd07ba216c43287c31012560cb218d4c87bb13e42a5854909922604747808d0f8e20b442683dc88d30b2427c8e1f12b2216ca0f8dec882b3bb470f44078ba21272124c24926a100b6011853f005a052a196d2410d561a6c02e402d805a0cb400480230a7e105420f81610f061fe4569832f10b6219491e880915c22b8c72c8eaf15a9058618781c502360b7c3938f0f0636557c05f80bd0c861e5430d402d804614fc0a5841f065a008c55c832f0a72109c004823703a214fc21b8e6f082a0c3caaf84070f0626a489b802d02de002c88380e501ea1e443ef822502c1101e00484150a7e109c28f80231e1e10dc05f8e6f080e02f43ca800b061e0b7c08d81c515ba216495584690f0a56343c3955c88d302b40558647040a105c14291930342294a20ac0230829107e1448008882b087453f43fb9496236454241f588562af20dfc5130f4d06564c488dc804f147c1df841f082900260048023004e06fc0ca83fb1b2e07d427c832f10b2216c91c87c3135e584c5a188ed2a5e364c3148d3883eb147c2138a3f016a12bc3e484690a7e13d455281f50a6e1bcc9c944af895e216491c880f134e2ac2257c32f17ea13d4557969b15490fee0048195088206fc0138023023614e425784270a3e0fec27c82cf065e216442d88b925561f0c91e89af024e584c36a936b06be176c27889d124c23644392850f09de11cc1de8699257602b451d44f1a6d61af440289411a7252a455941f5abfe07d43fc44af804e365a0cac1bf004e008c0ca8d970a3e109c25784f9065e216442d923925561f0cb2487bb0a5602d4a978da71a7a028e29b80a2895f147c2138aa9147e13cc05a846991da0cbc0ba8ab110b20be429b92ab01462a4a0cac1bf004e14fc29c8d97084e147c0ca83fb09f20b3c197885910b64aac3e187f1247a59245ab81271b46020c9308da5248218e475a867b1e1e02b40518d3d044e593c12041958046009c0df8d970a3e109c0e883fb022a13e4167832f10b2216c95587c3247a5b8cb248b57024e260c042894112e606546d28e650e621a04345823b08d209f469e44698e460bec4bc87fb0c92193c3c643fb8046009c55541bf804e340a076c4f9022a147c747808d077e576414c83fb10ad009e011800901da009c2138ac7037e11a4b0989dc88d3109c23484af0f86200cb73829b0ce23832257d6491c1911a62138e1a837f079c013c0230a7e009c0a5405d8d7e2472013c00908d213e4013832f10b2216c43288b90f862024ac1805d2c2612bc27881bf1c0913c623484f9004e0cbc432880901da216445c885b0f86560c02e80092c2612bc4e384412d4e020c91e88971aa64984b7386d526d6355417885db0dca0b9c5168cca895f14e42b98cf3112e25c49c9405d88d213e4013832f10b61f0cac18865101203b429f805d2c9212bc2788eb50e6a37e2278c7c32c9248f427c84f1037e498471d44f18f8659244638e38895f13e419788651012271c42d87c32c922164955851f0a723c3c05680a31ac9017623484f9004e0cbc42d87c32d4e020cac18865101248f407680230a7e12bc02e8d2f09e212c475a899889e30b9c6928d0f1cca18e49348c9480bb34bc27893c309623acc02e44f19a4a396469144af88d213e4013832f10ca202442c92ab0a3e14e478780ad0ae633dc051c6ef125218aa013c4690a72046c07680090a7e12bc05180270882155401384f909e206fc71292612c2622d43858df289e3388471185012c2637ba013c4f9004e06fc37e8e12837f14847658734804f13e47078e23004e5922051c5390236002401187271e1e13c417381bf0882143c277807d0daa4dac2ed836b0de61b94062878729e20d2c0519268837f13c417384af08d214e40768009037e1bbc315849b093a27cc22383690f0e1d147eb86b70cc22f7c36d41bf8d3e06fc6ac86fdac9212c44ad41bf85ce0b2427c82ef11d2089c2b9891f2daa200440188071bd6020c3f8882f0c7249042a4867b037d1a7e7078a2f1ab913c629f84af08d213e4076800909e2225c34f87c51abe0bbc48f86fc8f8b49843429613116a285c6a6870b8f3a26ba34fcd5d2c260bbc48f8dee89e313c434f878524c51a7e34f8e1111d2357a34fd6990d0a285c6ac44f19c1e5a6471044af88d213e40768d19095e347429096b30a920874112864710b221946498bb91172202409c89ca895f03b468c84690a7200242578d1b09e2110444b8cf505de4dac48f86f31a1913c61738d191a2a12c42a5885b10ca1f0c40495830ae6343467a8639248218aca748fd70d3e1982257c4f908be3454b0988971a1a33d404682ef2da9117e9e184b108bd11a629c811b01da0024011853f065a251c2348441095e13c42aac72505ce143c27786d526d6176c3c188f9125913c6220851f0daa4dac1af85db0d7a13c418580ad0aaa131427b841515d63b1c41b4555865e216442d88b9247a5ae4575885315d113c635e96812bfe2b04197885910ca22e440496b9138e2a82257c4690882251c196851f0a72046c01187271e1e225c05684af0a1e13bc1de86d526d60d7c3798415106e1e6c404885f138e0cbc27a8a94895f)) (q (ReplayFast.packedGroup 6 0x1584b5c4941a99e319249ccc6929be37ca496c50f29fa1022494c53d04a1249632395ac920f28cc01548fda8aa4eb22a2d29f0a8923ee28f8c7485ab1364b4042d385aa0b4a264c4f509911bf616b86fc91f3519c56348d78a1e235a471c51f11c523ae17c894483e70b8c0f948e58e4e288a471c4f513fd0cae272832a8f1716d43c548e18ece24e2459c4a311c500b6162802c882b0bcc20a484f8012213a01fc59b007d135e17989248657135c19548ad85de2f3a19cc3990671151627c85448ad713dc1658154866f13e41648154866b0cdc19a856a90c7147c2918b44899323ec4318625099222ca429c217189d20ee1a580488f1732dc10b8c4c8dab2b042a445b5843a088c610417b82f6010c47841638736058a295c06309310cb619684308a2b00bc41d82ba892f174424b44c7adbe002a224d24f1e8e07b2019c5c900650fee0d981a7233d019e0d981ad22f9002600480670a2a11241fd852b0daa0a042638063290a4d0c37d44c785b609d41408303038a127402c92dd098d14ae18181c505b64d4c33e85d90f160a0413a92d7277a127400e84c79db2571c1604449801214ac29f843708921b54a42818f00ee338a224c53f086e214a1f7c50d069e11c20b0c3eb0b69019e36a80c70daa0fec29588ad0ff21454004853f098e2134041809d013e0f841f7841d04ea10e4acd806712ca047422496750862584c0b043fb851600220b0cad302c221641fd885a915b002409f852b112f031c29f8437112d226e04688ef0f8d1f263e4849c912f277450d414d829a335c05a8b1e90eb1f1430048538a562136b5280df01ae40523c7c0b1015e1e3a41dc6212a91201e3438b7488631c9c2184805888225a23f4c5a12cb11f161b485cf093918ae29b862a8f7f0ee41d985a511591eee22383f287f748e43e1923d15a61f143dd83fb0f7e203c7508cd88f93111c37a47bf8f7e2a023e2c8d90fd22384a5a8b6d099a2e2a3dfca8310a629ca3ddc9df1d42245c599478d888e1e323cac42708563432033c36b00cd1e461d983b9008a17ec1ae478d8dd223aa1fdc3fb1d42049c1678d36842b085423941f1acce07c23c5c72913ca171a385d2890e661bf61688a8e8df7071416d947725291bce5c1928914891b5609f80088393072458e461b8ada44522c0c4e9065915563e792390f8648f442c97168a570c7c0044515851e0022280c4f915c513c64f3902a83533fdc0d48fec898f131c80a80d9212d131e06980cf1ff5112e81d81a920c9107e44989e4865b139c22582c0849313dc27a8e0283932da42668b8482df10ac665414d816e02cc5b5402d85a20b3c557402387460e5c8254009829a1404011853f029600b44b7824900120534430853f0a7210dc14484c728ea14ac14290870192464c28a9208829b008c29f814b0392053400481c505be59d4317816f0c35072601684af083e14fc0e4845f13310726124802d095e14fc21b8023029644dc004814d2cea18bc0b7830f25ea14e47d381c505be52e42f682052326248c0f6805b0b5628920a6c02d095e002412481c90ff2008c016841f08be152c42c88b909e20cb4137814c89e3092429f8023005a052c20f81c908be3f0c08d8009062613c43188554839314fc011802d0492052c20f800912de072436a8998864b160483791b90bfe174473f41c981563c3c2788a132692072430983248dc332dc46c8b4a88bf36c42588da0865b369c5588db908be36ea124c249065918be29c89a8865b14fc20f87828493107c124853f0f0a008c004832d038a14fc0a58eab1e1e18bcaae46d5957226b4197885910b61f0c41586d5099a369c2588db88db7109c2168d7a8dab32c46598a7701da32ba34fc50f12d514560fd8cb6895f109c6cb4305860a14545a24305816a02dc58b4249804614fc0a58eab0012107c3c187851e1e0c1492086ab032a0922182c53f083e008c0048437060a14fc01180090f06052c7878eab0f0a1e0c124843b0dca1bac26a84af0f0e07243d3467185be494a317c5370c5e18d42f688dd25d5187e26a93de8aab07245b3424986261c9c0498ed504921e12295c0230a7e00240a58f0f0a724e4c22084990bb60a2416f852b086e284c1829349120e02aa295d32b1e1d13662ed85cf077112be21d809309aa13943a886eb0f0e187c3d3430582963aac37d87850f060c142578f0e84930b7ca5089f3093a03e42eb93d324960924b5d44af895e1b9437587872aba0ad40e487bf10ea248c47e44afacea528424e80f90bae4f4c50984d92ab906563a88194805b00b42578501804614fc0a5850d0882046c29c897f08824dac95e93fd019639f2278cf0f1daa02ac71f8a130f1512be29f841f004600b4257814b0882002429f811b0a72277421b8e6f098e2184b12850f0f0618bc2778e4f1e1d131e18784371cde557c29c811b0882113c0e8878526d64bd473e89a9017e10ec2ed828502de0d2ca11837b001646e473492d4895f00241428469843a08945d7402d804614fc016814a882b0bd41778b4087bb131c4fc41618dc2152a016c02d02c2109c27c832f10b61f0cb53808307ba107c00482df0a7e10543c18469086e496c3fc822524ee3042234c30f038a14e400482df1f56557ca8c89a8882b071408d82df1e1e0c6c05f80bd0f2a07aa1eec02d059213e40b0832f10ca) (q (ReplayFast.packedGroup 6 0x523215ec2bd2a852d8e187811b017a02fc101874280cf019cae549db95a6295c60089db2d62049c94f881887f70fecae14b5f841a08242e682bc96b30884623496992d241ea4c1c98325ad0996187811b056a09945924b57a26612248e94b478a7e0dec216970a968317d42fd83d4962f455c58b820c966b2a6c1284b2b91663adc5674b25856a08b435f820a840b0814ac5953c9643441c89b8e6906ee41ba58dc52117f92c663e292d10f931f2424c4b17841249f493d85d705792c56220962295fb2b946438ad9a9be387a562c10722752afe572857b158d2aee003813294ef0a0453b4aa3896238442b08aa2956731c42588c6a954f0b2ca15455585ae1552551ce130962388a54ccd991b3636541698c44952b13dc2798e32952313e42798ace930326046bc4a8d89ee13cc7084a8b9b4227e46d84a85945a3262472c10709ad0496003813480ab110447280792d89001e02a8007024929de427878a945b0a0451640798a6e1c9c22096132cea046428896ad151a0024b1484ef069601e253ad71b19ad29ce27c84f314f528b665b8225050a2eba044ca2d011204fc65b43a780d60d841d34a2d945a022409f8d028cef14746978ead185908d633b82348be3046c2f894fa947f537c68e4a3b86c2474a517c0fb27665282516c13f0112086c1428bd4944b0a246d84a2190b622ca49ac361122616e432384cf126a528250dd62106c20cc41d248ff9d424a2404188fe93cf2b14a718c6a92a335fc25584a91b05194e3298d968eb725443ad49b19e7235024bfc3610b72133ca38483d8956286a2dacd43186612c4a7145858946538a05dc0bb1b01118e2668d9685ff0bfca3c8ae0882356cc70d44018b2a20f2114c5130c7216120e3c1c726f5022610e8c99043a26c411485b5109e339c09e8a2114fe213c4bc947310ca2024112885b10721f0c42c84ab09f2560cb538573010602245168a2509f2045429d8313109e074429f8513248218e433d86ad12fe10fc23183310802532c1de83c706f6279c29e84110b6e38bcb3d8baf02d23ca24bfc97f194528b65d5826d1941288618a853f0f0625e43fc8a2128e5289664f826d1751288642c885b11721f0c4e08a852b06333a4bcc42719a908a610e89b1144204f4512884f12f212ac28e8a2d0596278c42d886510120894b21822904de29d2114d23d141a19ec37686210f8613dc11496a71746020cb7e4a2d89562a0c1648eb710ca20241129643176209b46544a25844608941428b8c944333b466b8bf510b621943e18809144a39646778a21045222b46534a2598465394510c13d150125e64bc813d144125e625582df1d6e216442d8865117220244e082250ae633c45d98cab02d225e2510ca8314422a12511c4f709f22a42510c4f70ac1286e360963e9427109c5634a0b89f213d455f49d9844631da47dc52111f5274671c8ae91de632224d9caeb29ca322a4d8c21d051232624cfc7c3136520ce2138e1c86330c644198912932f182c0344949865e3582497c2bd041524ae2868ef0835306a40d381b3213924760d590c491ef1884ab2479f80461e7a3dbc2a5271d008e3db802313591ede1c8839d073e413a3dad0652c5a0e2c82b479fadba418a3afc9d908e11d5e2ea83d489b7136c27187b718a918d631a86a914411c7e37b96810bb639f2373c50f13a108be117947e8d571aacb5d447788ee252431686330d321afc3da46a39336102a2c2c2e30d46267a121c9b10f3e090a23bd41d1292265c354865b0f6906fe3b39679119a1a8458d82a505464bc4316858507aa1d7c2e6871e80bb06fc316863300ba237434d892a837f144cb5d941d037e1aac32d891c856f262c28987250cb2196c47b86bf0e26102c22193090eae290423b82b707e51a5618887672cf224bc37382a50d2a1afc48483d48d2b1d9c34a92f0925f15dc32d892e8ecb0c4429b8a0b0eca196c32c81bf0a7a18cc495805c94170ba428b86e50dd623dc02e890913ff18cc0df47b791ee1d82134c7b704d105ee1748517295605ea46bc8d7005527ee1df89e690fb21d430347a78ece21f22f6c2e7038a07b493483110e4e557c0b885890cb619642f684db0f4d090e167824291c348e440088a290fb0c4443e84d329721d8432c88e0925b110449649ed91ba24aa0a9c43f094e119a0a8c15102a61fea4f4c68505a22fca425c2f5109651e24f3c525297d199697d83bf0a5a19924d2c50708e521be16b886e8ccb191c3324371934a0dc24efd3531db6521437d418d831a1cd24eac5ad0ec90c9e361832693a30b9c3a296252c79272e17386350b461d124dac359002600441e949ada35e47cc1cc9064934b207c4d24987838a0c244c34937ad3e114c49b49a58bae4b1c106499b877617441d9499986d20eda003c0e5000d264693b8e9e92b71a14504431b82320b9418d459d8eda53020b2c59d02c91bb627b8d1e8263109c09842298452256c16f86ec8d27182c3494983839600aa4c0cc4101222a8a4bfc2e70452256c128826d0d5a2eb24bcc2290dd925c662694511b2d25b614a8e8e92d720941df8c4492d306b48bb46eda47a1bb24adc16905be0c34114811b2ad605c42d694a113d2399a4accd210e5e34ba4a8cdab0d82350a4a3cf391479251679c8b3c8a3f147428f8e168ac30b2c17a96f91cb24ddc40188b9247a) (ReplayFast.packedGroup 6 0x559a160c28109cd0af60ac80ff09562be45eb971b17f109965eb84b117a5091e25184ab180501e6140853f02963aac024826f048e0994288807908820cac218426582b22bb4291854710b6219491e8809249a542474882c71739091e0ac80ff1162151c42c886524722024122c245178a4fc4579424595da54249f8821f858e2e42102d3bd27ca174c1dc417395ea12c457c41299c522dbc25184ab2afa359a049d3bd13fe4f9202ec4a3095638c2024c2e105b10036144800c807f47d48d691f323ee474c85383811105003609e800d1cce003401f830f023614fc094805d048e029c21b89dd00925284049936b0cb61964101844707aa161c5074049848e1a7c02e826f050a0814393812d0dca1bac0b980490016087c21d83552c361354355421f8dd611ec1bd834d057a2c82094c0bf001a09bc09f803f050a08141718727061e046c29f8103145e147409494a104062d8c2c382c1164a24dc053843713ba01243df8e5d0b4a0d4c5ff962d043d04a609f800d007e02fc517826f050a081417187270d7a5364435826502521ab459a4129820614fc09481d908720914159c4a92c59091628e821f0a3e465210fcbff172a538c528412982060ee41db841d0fba094433d812922e212ac2518d9f043e31e2094c129116651cc601412990b6217443287c30f322024527837709561c2201fc00d1cce0a1429f813f001a3cb4137830f114200fcabb86430252091434d8441014e20ec21d42458a76536407d82451c5e4e1c9ba8774848b040c577824522e2093e25584a912a2088c62d424595de14fc47382b309521034b168351086504a61278a9a807f02fc142853f027e0034796826f061e04b408d87852b9e080c2c3812910d6181c23d837b007e266450f4129801a04fc29f95cf0cb2196c14287851e5a0c3c08d8067048a091c4878129259a10e4b8a82b282530d341db83bb0092124c21b83e1025210c2122cc010a7e1e1408184a320f603644ed4173861e046c125824502e616fa28fc4ab09463742273c53f0f09118635f892e86ef539452c400d827a09bc144800c807f41ec89e910b22ee25a41bb400d807e04fc00680a70a7e1dfc29f8437031d00fe144803e85a735a479c8e3a807f0a1401f4247acea18ba100c4f709f22b9a01fc247001a04fc100803f05a6147c37b81030a7e1dfc569887510f6151c90c921b10b2216c45c87c309ce1a0c36089b2807f0804123800d027e14fc3bf83cf025a11ec34d846111ce00fca8b8427085a088c62b4461acea18bc006869b15a611ec09f853f0efe0f3c096837b068e118401f813f1331118629f877f08c2109c29ecbd115462fe2230d219221644f483d91c3009e166c23089f08403091c10082d3aaee21549fe84dd13510806006813f0a7e1dfc569820102061bdc28f88750a92216442d88b90f86139c90d86c10d8e0b4c4d944e793a23ce43d84201801a091c09f853f0efe0f3c096847b0402266401fd10b227a41ec90c80e5009e042c3dc92a5007e470c126c7dd12d10806569820111f9091e006813f0a7e1dfc2c1841d048e1a6c12688e7049e279a126c3432cae5b3ca7342478b0619ec006813f15a61824adc82470206147c43a887b0a8e14f442c885b10ba22e43e187990b69091e20e830f023614e497a96750c5e091c12689f3093a126c26f932b09ce111c1a385bf0b520fe22c1c00d027e14fc3bf830f0236160c357869d0d36040c37b851f1382091c127824d277e29541ea49e793ce25a252ac06727e617446df85ee93cf08944a849c182b208042a4469baaee2c5431745838cf6003409f853f0efe1a6c43a8583049e25a234dc13f001a56e43048ad30cf614fc3bf830f0a724bd4b3a953d0c5e093c24e849b2656111c1a386b10092168c04188f314ae300434d96b1024e12c43e58c1517ae22dc506400d84de0a2400645b58a3a27044e88225217616d24e0c51d1e7216d44e087b18f622a722dac5b515250806432880910b61f0c1008a4e90f7109c4f3481989e622cc21f887a8a7b147429e88191d6e295243ac8750205160e081869b1b3e12ac2c14b1984463182527cb93172215cc52649998442089462384b1189d23f62a4832f16351a6e2a5853d90b61f0c1008b9f172223f45cd4201a9ca088c527400d850a080437b813f020614fc3c1800d13ba10dc58b400d827e14fc3c1810310c20b8c392830f0236144c49b92e90e821a6c123824f0582072c29e80bf13322c5c0ec800d0142063a58bd137241e120c8fe499987e2040c29f8783140e21d66cf84a313b114f629f8b1716be019caa8857508722ffc8fe4201850a0c3c97a813f0a7e1e0c1008437014e063a100c0bf0a7211ec1718725061e04b408d853f0a2624dc97487410c5a091c127853d058201ec10089991632076443a961c9633441c89b906f16ee48248c980e5009e4e7c9b8810a933310e41f48b1913311ec661d94df1ab90f1608b854710b248e442d8301290258fca20962708aa182c2e086c9090e1ec4a0b840f00ea0f125bfcc3d04422f32169cd6b05a630fa5afd3f316bd048e27c94e102452dde00581ad20dd22c628e88b093ff177424e42bd86221d4437282bc926f15b42b789fe8bd714dc24d4453ac82216a206d69f126e114c20685ea8a3f148428f4b6ba3fa44dc24091dc96cf0e248ef4b6589aa)))) (q (q (ReplayFast.packedGroup 6 0x5600a827d00cd15f66cb94df1899019e03387ea88670cbc6ad40679ab6537c61c4015802a04fc28e806708662bf421884ae886713e4a6e854910ca20244e38c4c80cf13e4001851f05f61b440f38ede802b0054129847b0dee000c29f813f08661e0c03384ab0d8e486a033cae908622ab2021d13523f612048ed4015827e1e2c09f825308f6000c29f857d0f020bac2c0801529860a4438d806714ad005602286a50d2e0c3c286811b000614fc009801500220d44a1f892b277e139431e957b07f2010c21c89cd15de455c479829114ad160602288550b024ff4022457d808a1a8442a857d0b03137422289a88afb011435093fc88cf12a46ef4045827a0114233857d027e311a2bec04508ce04fc2cd8aa888cf2764022c0450006160c09f8f0f0b7e119c2c283dd0afa16044298cb88afb04fc78780030b6a3664a6f8c4e88cf16fc2c180451e1e13cc001846701121604b2487c310b60f7410e832f19ad0f76b2487c310b612c41ee44678b7e160c0228f0f09e6000c2da857d2c921f0c42d832f044631c455983dd87ba119a2dac13f13a60bac2da45bf827e139e2738aaa8b0304fc18986b90dba334c175936b00f609f42c045b5862609f479286dd00f616049b545838b6a16fc348851d1166216c3e196490b0516fe2da813f155516d618a81030a3a128c459885b0f86139cb2494e30b0f000c61644e7844629aa022c58709ce011409f8c470b37537c6ca4587808a276229ec97d1e15139e02284e7027e2aa2273c0450446299a022c4f3008a14f427385210b0a59243e1885b0a9204fc2574585800604fc61294df19fd160e09f80030206161461244e78006139c3e1885b09e604fc4c2453d808a13cc29e858317c6000c111822504f22e3a2c1c4f30006139c3e1885b065e088c63a453d89e614f45f1857d800615961118c2c8a7b13cc00184e70f86200c42d851f138e252228fc003147e30c2273d6491de630c2022c13f1556139c13c804489cf000c09f8433155613cc1118a5f14ca130e60589c688672a1c1118a5c88633ce491889c6882b109c5654243844e090a170c9b11561000e1448237000602241708433046e000c04482e1148a08dc001808905c229dc20a82e1086110ce0a28afe85c3000c5168217050209bc0018a7708f628b410e82e0886308dc0018089161910565c0851d1d590dde70384ab1bf90d3645588b524721e741a6432b8f860caa1a6c133065748e43908117026a054400342e1989e30cc03c8c4885b32b8c2b98d7285ab5b9464142c7a7e2235203cc4ab00f10af63e194e50fd509966288a612baa310a126cb3f17163ce45bd4245828a2d2a11cd57f18dd08b61378b3a843f09bc4938d4080070a240014055a47201543f541f391da29920e6cc8711da31ba0e1cc5311da31120cdc223155d0626a6f8b6880070a1400141739522151a0acc41d13ba17840ec4129840231c43e68c3a8217216c07ac32f160d024e9b38aca80ab54bc563404f8f1e070a024c2250af9011611282231499003654994df1a75000e1408003008a1a7c02a800d04ca08e42588b58801b0154006828104de14fc024814b00060114b3a804f057a1a7c112809301ea088c5cb40f58afa12c44768bf88127301c2588c1680ab0034140826f0a7e01240a58003008a59d402782bd0d3e015404982f901ea042c09493671b2904a627994eb0471042e9b38d9c81eb2f6c5e9967117ad024e0b98bc480ab0034140826f0a7e01240a58003008a59d402782bd082a0894291857d0a8e055442c82c712f62e7a027c8f10eca58a4049934306224b5c4c1820d056a0734021865b12510116140853f001a052c001826f0206011437b805502522bb4027822501ea55f45628db881eb34f46a384f30eb63b9a02ac53f1d710116140810311e209bc006804515da015412382251b3d0156081804f00aa08e40b9807985f2041c24784c32bad01560818225009f013c5e28bd7124e2f4a027c51d0afa0bccaeb8155020e087a022c3112c4a1ab40f98475056a08b402283f70b564d542b24003850214fc006814b04de01e402a877f02b25ab4001804f01ea03fc75395670fba0894033946527c62ddc24e82d50db503d625582251a8655f46dc404f85022bb2001c237050214fc006814b02b2113c02a877f00f2048413781f720f6442c89e804f01ca000c3d78663033603d4085824d1d4d042e37b80ff2436041c24491e7277a06248cc40f58a7e1dfc89e80f502150156140853f001a052c12281592d5a144402a42c1884e02d40ba4159850201e44cc828104de0af40ac85230a8e216442d9239247a089454c93672a5e0a5469e8d4528b2350a15ec281001a2bb2122c0790502003413780ff09ce03d4255824481eb147489e8aed01ea041c2a384f71ae5091611282398442313a07ac51d10b248e49f880f502e708846194159acba2b7c54640f585e615ac5bf4079850214fc006814b04de0564160807901ea05cc11c80ff2ace19ec1228159057a2f6c4768bd0857b0564b8d8bc7142e2fea122caf315e2285c57d4239895608e20b9c15902e60994b8d853c81eb5b6c0ac8121046e41ec885913d0a8e013c072803110b2219407a923910121ebc122819b0216543417c80d32a1d01e6140853f001a052c1888079057a14dc9438761143e1964a3a8ea70196) (q (ReplayFast.packedGroup 6 0xd8c4318a8a81eb00fc051815b0146040c07d803f093212bca398db08147216407d803f001a03d49559239095e218c6cb8b4b016a54bc0518d40864b0d4c6d940f5807e040c42c923901ea4fc46a08221061f09e45ea42398c22195c3f6888c826b0c0405a84272a160cbc96c87d3098a1af43cd853c81f700fc07a80fb1b6636d427b899481f714fc09a8783001a00fca66824f22f203ec5458db1064a040c2579472826b00fc09a80fb02b736cc5fa8d96826b03d401f824f02b636846da84f3132903ee07a803f10b248e46da880f1b2d03d60068b4b007f088c0df830f0472093c11180f501f600fc0df830f05e6148c79d810308ce200491c813501ae51cc641430f85e6000c42c8865247220241da41bf844612ea01fc03f01ea03ec0df8223047332145fa8c6e807f00fc1118859247208e201fc0f501f606fc111800d162200fc5fa8b06807f088c00680f501f606fc58880031602093c29f885b247a283433d9567272a11d45858b0508723dec4ab84a9007e002a07dc0f50446003421180fb061e14e400183a5100248e4abf8c2d18e6275c6414539801a093c11180f5084603ec18782f30a7e1e0c8bc83250206119c4009239117255fc70f96e919050c3e0018b0116262c3c4de81032c262c1c58284272de903ee127822301ea108c0ad84bb0a460e944008803247222e491e853913c6283464380fb0cf60c3a29cc24f044603d40ad84bb247255fc63943a580061aec61689c7074912ee0068b0c876b55fc1da44998d2a1e2a233d6e70b0d03d60068223084603d4001846724722004a8482c51859119e0068223084603d4291957f088b255c4f58c6a81eb2c2427980f48847088c006885910ca2024586923905e655fc1118003076b5b9c61443a5844a1e2c5cc8c87031630e21a9c90111650d265b98a1116590c9675383f711e10c3eab38102857b0a8cb4142b79b4a0f746db42b586020bf465d42b384fa36c2152c2f311c204d2132c27d1675097e54f91a1152d096621583a4849f0034970423f915659ba082c423147502e605c81051ced08ce0068b4a840706f472084b51bad06f62558466833713e427a8abc82fb48e445c80fb9dd2589a05ec27d1ae501660418916808b426411f90ac807f440411f91f8801b04fc0064015814e0052006c00d0f1500568fe90b1095629b2006c13d008a00fc00a80a7001a14fc21b8059134e1e140c74059802a277429f8437033602fc0228003007e0bac0068691145e016405f80bd06261c9c08d94e72b9e0d2c1a4820300565a7435f407b84ca197ca5040598a3a0054560853f0a922dac42d88650f0a1c74404827d05661f0c001807b1302271c15e8c34807f0054053800d0a761c9c022811b000614fc287843713ba03ec01f8f7b0016093c1a58e67017a016432180ab294251fc117844504661af42778473079a0ed42bb875328860a4c0de8dc102fa30b462682591871093e022819b049e110421d424f801a011400a853f086e277407d8691049e00544ee853f086e418c053853f086e277406c90a680b314ec393811b0c3213bc22284430c860d4c35f403f802a14fc0068437008a00fc73380bf100a539a01fc045001a005429f843713ba03ec053819b017e201423a8691145e1aa434c86bf001a528405587a90006011423a83b500b200fc2558dde8337399c00640fb934e1d9c3488ed501f62daa062c22517c901ee54494e5184d005609f8045001a04f4001853f002a269c0628f0e802b1e2c0018015001a011429f819b05d614ec393811b1cce019c132878526ba02aca6c807b04bd099632f864c83371434a508f2d0cbe11d4239834f08861afa00ac78b001a005407d83130a76011403386a90d321afc484840b1c5e066c1a183b68337003429d80451cce019c35486990d7e24242058003002a02ac1da853f087202641a8864328fe0ad4ac6409981324af203ed57b2579019e286847308ea11141a889a880b30c943d4881a802b1e2c00694a1008a196c32c82b708160a9423a9309069e1afa006c13f008a00540818539272604f402c806700fa0034213842b163225ba006cac10d7a148400185492bca003442d86e30f8648f4b1982650afa5374a5a819a801b579476f82fb001a30ca03ec045002a040c4d0807c818b0c3c04584410a72126421d8063018a57fc1e48077258234b2187c441061e12ec97a408b888214e424c93930bb6046c39281cf078e102caff970108760fcc97a82a31481019e09f8059002a040c02289b9027a1604045806700fb14e49c984410932046c392850f2792160c185822f0876018c03e88d68b0714e49c984410a1e1c7c239458191f6139c538408b80b226e409e858100cf019ca6f808b127213247124581802a040c4d0804480b304fc02280150206110402c830b0977584421d4059808a005408185392726110424c84bb0a1a046c38f80592bfe5c049e4843b27f60f7c4ae44bb8d22143408d8539088212649c984bb0e560f1c9e4457d844633f467f87ff1a09147e2158c6889cf13e40018c6918620e967398548821303641d2400f801e042200ac13d002a277428e813f09ce13e4a6e854910b61f0c28f857d2b0631922bec003188639d4612451f8a3e26bc49c406794e22b3456187ff15d5005609e813f000616fc00a8afd0cee15f411189bd1905) (ReplayFast.packedGroup 6 0x25c0e3403f8a3a04c201ec03d02c9005621594db2ba900360068055007e051400a8003161a148c048891110b61f0c07795d514d5024602a809118c903be53789af185d0056166850f012200fc0a28055000603bc482801518c629a46158c6d1ce6238a00ac03f059a03bc3b5872f0122051429f843713ba0052077c0ef007e01540a280910a46070c1808129000630b416081f314c904a627c84f514c5024600b818901fe03bc094809109f20b3402a81570c52584c62b87cd186906260778523002e024427c82cd0a1a015400181cd0686062442d87c3247a074c1398439185d09ce1a18917010609cc9ca85a900f9062627c8188839b005c094803f00aa000c6138c5d14220a3c62d415f8bc20d0c20e854910b61f0c91e843882af03bc00b8129012213e4166805502ae0d0c29184f902be06262a4832f083a1784639415f8a1a216442d92390f8648f421c818881df003402a8b0c802f00fc0948091059a14340068055002e03bc4828c7a81df03bc29184f912ae055c2a488592472584c3ae415798ae23b462f40ef9616584c5824017807e0b343978129012213e4006805505aa216491c8b0d27e203bc00b876b09ba5584b088c3508ee3072077c00300aa0b3401f800d012213e4094872f05aa216445c885b0f862c341e7844f084612acb748c31128631d462f96e3122e02e41a180ef01d6020c042879300fa11d440a87370676470a094c09109f20b34286803f028a003402a815702be073407f8441064210cc2918629025212d42a3885910b648e44378c732a5e30f2219c4f911f6108c25a854710b2216c91c886f0311108e63888ed19110c860018b0116222c1c2a18b0e839b024427c800d00aa0c840e68b0c8643057c0ab82cd0a1a00fc02a8905064212d463e415f8122055c27c805502be321428e8003085a320c7528c2c82bf02445e58859117212a40ab800d00aa0c840af8b0c86430c8401f4157859a00fc397809109f214340068055084603fc0ab88fb086610b42a4443390b2216c91c887903122c42211c03f059a1cbc04884f900aa14fc5e5885b190a48f43e1850d05ae3a84399886f052f020c3109504831331cc4078c8a82bf320cb748c868123015401f814514d501560af818900aa13e429189dd0a92216c3e18091128109ce9ca961108861aca0afc27303120154166815f0a46537ca6e82971c3909ce0c4805509f2074c166815f0a4600fc211844515b25394a6e87c10f8622e442d93ad044210cc1398574888b005c26e9610826b2fd45644055826a111439681d3031200fc166814500062a3c5708a11296a03fc455862900a9111601f8145026a2b8c0e982cd02be00fc0a2850f002e24143b584dd2c2214fc05381f5086e005444e90b0826b074c0c4803f028a11145708ac714261dbc4078ad72472216409a4445807e0514572443991fe21ba14bc41d0bc227720afc29702be537c6e342978312148c467815f807e0a2c01f8145156a000c01f82cd028a2a3c29f8a57085a0a5c0af9652831300fc0a2800d03122912166c2cd021631da027d239022e0c04a20804f0ff50e9621594da83e739d463041c394e2147c273410b874a042c16681c3059a161a0e1ca6b07ba320a085c3a502160b3401f858703e6055c53582cf0386128c63d43ef859e070a0f9c2cd0216161c64381f309e623b429196490f86216c22241f389e607ca085c2cd007e05140068003160213cc51c96490f86042a166c03f028a0b321d2c145007d0b361668acf29be3832166c03f028a074c01f800d00060e9416683ef0a4610e4258868707ba27e442d87f105162b1c52b936702be528a21ccae10847537c70d43ef97020f7452243a5951e34bc59784b11d05070e27980f103850c863b58b46849f4a3c4a38a42846702d448941d3851e00fa0e1c52308a6151a0dfd571283105ee5c4894516f100fe0df8c4d038606fc127817b007e08cc1d284f50a4636c425581031d4e0cc4047842b0a92216c41588571b2d00fe01f824f037e0e94047842b099208cc6d988f12c52003429f8d97086e4d0c5f7417b838606fc22f81bf007e070c29f83a503a6000c127817b074a06fc01f952d001a2d2c01f81bf0a46151c42d882b085614fc21b90ab12e10956afc8b4319fa363c6c885230641074e320878504aa485a0e1c1bf007e093c006800303a6310c5818c2509ea045c291842b0a92216442d923d0386314439082d123421cc4623867b26d210f44b541c3837e00340e98b03007e310c27a8b511836093c05281c283a706fc01f83a503a625bc04784c883a7074c0df8db2876b14742918b48864b0c946d042558c4a36ca0e9c003001a06fc1d2824f07de2d2ca6682e90a2e13d4215854910b2216c3f884230c421d146818db5076a19ec166822703a60952211c00d037e093c1f794cd074a13d4215854910b620ac4b843ef814a1e2a1dac1bf04fa3502119c1bf04650e960df803f1b1906fe1da81bf0a4613d41d288c9058a159a1d2c4f5037e088c00183a4876b088c01f8c64874b5c6c61441af835e06b483240a38a3a028a1b1d3671be103ee17488cc81eb2e0c5b88353165d028e2558154807f028c01f8c4c814703ec393824f023203d429b80a30882073c1f783c711ba17aa051c03f06c6028cb2e832f1b2d0d8e006803f0146093c07a80fb1e76))) (q (ReplayFast.packedGroup 6 0x40c255851d004e0b1412380a316b613d40aa822505de2bdc13c88d4814712ac16282f301464d9c27a8dec804f003415b803f048e0a2c00b82371696005c05c810312de51cc42d8859255601e491c83b52ac60b6431a82e9060e119c69c84f5004d0c1ead08119038a0c4444986bf1db50b6600b8caf09ea009c65842b7802e2d2c14580170172040ca9696e510b24aac42d8d8d004e365a145c24704ab4eec0064247802e4b8205cc009001902de1679235024d00fe006803f002e00240818a11016e02e49dd813d09ee151443288091d222e0205cc0170012040c5088db0816f00fc00b800d0012040c508851d016e2b8427b80151c0102de05c80b7007e005c006800902060d4c50882d109ee14fc1238ad115922fd4b8d885b10ca291c91e88090a763cb43998731138e188433d8a9d283a08bc2d689a9069e0274b104247817200fc00b800d0012040c1a98a111c62003405b803f002e00240818a1105a213dc29f81091e5a091c42d82d50f8648f417781270e661cc404186210cf65074b10834f0b5a35c2123c51d09ee2fd420985490a9e3722084c7bd170102e601f8017001a002408183531422147416884f7046e368c55680151b1e36642138bf510b6217c3e1923d1046049c13987330e62020c6c189510c4219ec1b096210662042205bc0b9027a02dc01f8017001a00240818a110a3a13dc123821d150200546664247816e00fc00b800d0012040c508821d1502335c1a98a1119ba0b4427b8237084e2fd442d885f0f8648f4411812704e61ccc398808301b2330c310867b0952286a05cc0b7007e005c00680090206284427b821d14ea2c7a05bc03f002e00340048103142232e405b8aad277604f46c78915169902de00b803f001a00240818a111b32005c0818a1106a6368c28e84f7002a363c05c8b4d046e2fd442c885b255620fc3e182731b06254405b40b989ee54943d0854f12a100fe00680170012040c11b853f017200fc09e8f2d1c42080457386bd065e216442d92ab107e1f0cb2489af1c6e381c1398e671bca02b4254897e807f02e409e8501017200fc00b800902065b944328809027a089416c8279182102e601f80b9170e1ef4573824709ea4eec7034247ae36388205cc03f002e002408184ab017213d428093bb29ea0bcc1b140b9802e002408182c501460bcc5c1403f802e002408182370a7e36dc25581572dca216442d883f0f8600fc09e8f2d1b362abc35e8427056e26bc6c882731b0a0d84a3884cf0c3a399a01fc0170012040c6db81572dca216c42c92ab169e02e49dd8d911b36009e08b851d016a0b0401f83bf004e0a7c24287ee8173005c0048b4f048e040c6db81572dca216c3e184ab046e00b45578127056e26bc042825504e636146cd96e510b61f0cb71801710b220fc95584ab132614743a380b501720d8448985b90ffa133c1e1888f09161b1432a4247802e055c00481031b6e12aca928b4f027a005c6db84ab2a4a2d3cb72885b0f86216441f92ab0a3a08dc55782b7135e36441398d851b3602de05b893482af57e49dd85b0802f04fc00684c5060e00241408247109e14fc3b587f9086e055c0e280250f4e005c0f3828b04ea14f458b865b2585091e1478145098a005c00681e7001203fc28e8a230a92216c12382db24ee2a3a123c00d0012005c69a8b3304ea0cea00bc13f028a08dc26283070a7e0c643b5801713ba10dc006828b0f4e213c93f853d240a41bc32c865b036647f44d1824686330c64262800d05b60a3c560884f0a8a216c2a185388a8b1474b7286b48a871f0c93b89af1c0514e65718a1115c10c66006884f051e0c6429c441f970e49dc5234319898a0a3c18383188577071416d92950576107a29ec1c513bd0c66006884f046e0c6425581bd00ba080470d8ae1123209ca18cc00d109e147416d853d0c8e0c6427b8a110a8e106c5704319846e387457180b509f20fbc75b83191c66216c6f087c304e514f60e2884f046e4d4c76d80ad290a1bec09c853d0402534c6b8453d942201e46b94539970628445c044c5827e131228fc84f0019131628f84c50ed6225a28fc4c5002f1dac3fc801689cf2fd45b444c98a7617c2262c13f028a003426284c9051e002407f8a851422339a26dc51d09ee00543d09525083a12ac0de805d0bc23802264c4c509ee132450987a11489132600684c5001203fc28e84f7002a13244a78b5b0a92216c3e1923d1d421bcc92280830c4219ec26d8281165d136e29f82372b5203d2264c4f705fa1e8446c82c1083a27740ec85550bc23832262cce915c62e0c27c88330f4112ee50080b701662db225ac5452c91038605a80e12a5d11de55884771b4d12c68bc952311e112662158b5a88cf36642338b44863312a418c44778946289a022c0450015119e69d825b19fd117e6d084a31b51114eabe8d38888b2a14b4c8cda88733834b4c8d16886713e4211c2d50a910c861908d2e867733e403c8d28865734cc681832719ed0c867008e510bc25a6471842d5859e50aa166c653196d0ad619588028553340c2b98cf6846b453459741f38ae62cea0e9c52109f23a4a0dfc52109f206fa0e6c8c71699071e16285670a91041625481048387128c40c41898ae227b20b2c2f30569055e15484da826304744c34129823629e202ac1d100a903be07382348123) (q (ReplayFast.packedGroup 6 0x38b442c817d015e02c45428e7501e6028c04c8145150503ce27a80ab858a27f204cc4f5060220f45428e7501321cbc055409980aa045c27a85231c5a21640be8723282e0f0491c96270202216c41c8a851cea051453d88d1013102ae0a28a80814713d4180883d2afa32e413e8c9c81330cd423281c301e608ec11e804e80f7005c675403f817200fa034c68b00d100fe0598915007e4b646fd86d10d82354413e8e00807f2454013ce05002f005c29f803f0622009c00182df038a0024137807b013201ec013800304de005c427851d0212028c07a95cd02b602ac3de810715c6284c27b84a081eb277412485488157139c5c140a3850a03d203dc03f004e000c188826f002e213c0e282df0512028c08d813d01562b740ab807b10b2216c43287c3105620240b6819b044a15cc52b419b9b2e2aac6c684f9011a03b4a2588a71b4105b63f58d412b063542051c02700060a2401f826f002e213c051810901ea05b4ae68eef00ba2caa0b6c9dd0a8a51cc27a8e0082af066c2a241098fd62cec3de8d4081eb216491c93f1017f09745a5409982362b7414480988177277436a40ab838a18e433885ec8147071416f831102d2496403d93851db6157456e40998f0a3cb405594d90a3101ee16f81691e961e1c9c24027801a009c427851d014634c427b8099151e01ec0f3854910ca202405d88ad19ed02ee01f8027109e14740518d3109ee026454780151a2201ec3de8b2f03ce152442d923d0dda1884a0e87c31d42020c00b853f04fa1e140f78827044a05b45de4099804e028c69884f7013201ea051c00d0176028c289803f0d2a01ec0138017109e34bc54784ab0f7a3adc5978865101202fc15440bb807e028c469800c814701ec01380170172040c28e8d1109ea10ac2a4885b0f86560c5478099827a2cbcb8d8d1680f7005c0138d02807f009c542821d004e022400b803f001a055c5a580990a3e11ec03d8027150a005ca928d03095202ec22f4099804e0224084803f80f6009c04480170a7e00fc0a5407b804e022400b853f276201ec00b8255155501ee0138089001a005c42780a312de51cc42c92390dc1009e006884f0a3a03d401382370a7e0a6c162824704fe13e404c827d04820d4c00a828b00f605642a4885b05aa1f0c91e82ef122e1ccc6a88083056d0a2e11b84391aca2fd417782d4848338742618d72813309fc27c8237004e003412382c5109e147404c853f05160a740ac854910b61f0c91e821d122e09043988733010619ec15bc6212b510a7611b844508720bc416a8bf484ff0264013829d04fa2b1c3f5827f17e90a7611b8027001a091c04c8ae28537005c00680f50132009c11b824705360a7414bc02d0b620034427851d0a7e0adc07d8d970a1a2fd442d87c3247a21bc48b82970e650ade0068325109d0a7600b809915550a6e00b8237004e00346d9824786261d9cad282e70f4e3b5436b84c8838f128c1f7410589ca1a3a07dc4f7155600546c640f5848e026609e8099001902961118b0c8133009c04c8105058a08dc00b80092776040c28e89dd014a13dc2a4885b247a1cc433d80f5043a2c749b4831b04fa03ba07ac9dd09ee071a052c0992776009c07d8105170638744438e02813302e400b81030536009c0528099046e03d41a984f7020a5c6c706429b804e005c08180a5013204145c182f3152a0b0470e40a58a3a04144ee80a51bee152442c923905360d4c5b8957f1c190a6e6fb823701ea5c6c70e40a5804e1d9c0528896851708746744105827a02e400b83b50206041401380fb001a4eec0ab896f0a92216491c827d058e2d2a084c017001a055c5a58cb712de1e82082c0b9004e00fc00b8325020500fe01f8099976e003201fc017014a031c3b3853f12de0c1425890ea804f0034082803f0132042401382e70c722b8470d84f9065e216c3e18917043a020c9348ce6813304241458099001a005c01382590172040c505803f0a1e08dc2a288651012271c50a80bf1ae1096605c81030a3a282c55682591b1d0a2e084828b001a00fc013884f248219ec7188ae100ba289a145c109004e005c05c81030a3a38c42a68ae100ba12d20eccaad1b460034b24884f02ab1f0c5104109827a026604c8105004e04245704105804e028a04cc255004e028c7008b8109ea0262051c0171b610266b8d8e1a804f0554013803f020a028c00682e70c7249044c5867b0d320a2c20e81d906860262145c84f095651cc10e822510ba21943cc88090e12271c35e94a10d7e2ebc13c8ca48147003408280a3007e0554287802713ba005c05c8103046e51cc10e885b10ca1f0c40489c7048202fc6a895830fd5090653f9583199502fe0e2958d05ce0c4c08d8e670262224c05f8240820b028c0aa8027007e0a2c0068017095e002431c884f002e14fca39885b0f86365c55584f9122e020c69684e500fa58441ef8d81020a207c733428b802e02e408180a312de51cc42d87c3155626bc6c642418f0e1d14194963c82bb2a4c4d78d3882ab147c255851d014605cc42c885b10ca1f0c3f8880902aa028c00696e705e20a6c162803f05ce0a2c31c92410cf609040ae81ed03de07140418a732d4e29fa145d6e7053e0a7455c828b07ba560c6fa428b959e2b1c4fd8abc82ab028c00b8da107ba2aaa051c13d004f091c12a80170172) (ReplayFast.packedGroup 6 0x13e401f8017001a147c28e8eb710b621943e18809122e020c055872f252a18e44d78e091aae01e494b40ab804a005c0ab80f5138e560c6ab405980f6012413a800d0a3e3adc42d87c3002e055c4d78e048093009401f801700922b4c05580590a42151c42c885b10ca22e43e18809015e0b3c28f89172c923ce404182d3001a0afc31088c7252a34f2057c02500922b4c02c85210a8e216c91e8859117202ac12f8f390a3d02ae012804915a60164290854710b61f0c0559649059e03c44fe80ae81e300fc00681c5004a2b4c290854710b60c2416d81bf24ee04fc5ba40af804a012456980590a42151c42d87c30156592491e8da524c209f40ec40ab80b201240128ad3015600940578275155102be01288cb04ea2aba02cc049002e016428f810b1c690166012801715aa2bac1a9851e8093016405780f10a3e0124218810902163592084c4310fd5012601f810909f2042c75b885910b622e43e18f39122e34f404180490019042629081190212216208cc02502e5042601f800d038a11ec012801711720b841819571027e093a080c03f038a0bd4a408647027207a2078c03f00b202e400687f9007e071400b853f016f1e0c13d81e8815f147c01280af0a3a151c42d87c300b200fc00682e7038a18e405b807a81730b7400681c5248218e413c963c816304fc1264059804a2ae402c80ab0a3e009455c80590a42151c42d87c310b222e479c80b102ba00fc00681c5004a2ae4290854710b20c0cab888b91e7202e400b813f049e39d459c40b180b209d4012815080b3009455c851f0a3a151c432880900b203c44e380b1004a005c550810b1ad502c613e853f086e005c4dc878323f901660128ab90a3e14742a3885b0f86005c058813f00b22d82058c0251572147c28e854710b61f0c03d851f002e071c4d78df880f7009409140498c724a52012c0250092095403d813d0a3e040405894f505ea0c5424c8edf0da20422080c119020201ec17a8315027a005c29f8499026213d44b38b2905123ae2098c13d0a3e3b7c41e86d1167a0a24591411982021c9401f800d027a046411a410180f60c5428f813d08620424058c07b001a04f424c80b109ea2d6a058c2f5007e22a4323822502722bda044c01716865b649768e2c80f704f41224049802e0864012c2550049009e1128c00804b012428f80272afa009427a8d50809301ec0128027001a00fc0b5804880f705144e18024804f009427a8026804b147c03d957d11aa022403d851f060220f401280b10a9a09c43ca40b1807e0c2400681c50201009603d8089004a23b428f827d01610406b5992cb2b2902c6180883d007e07dc2a280b11ca1009601f800d038a0c2408c8517026200944ee96b32b2a191c0568ddb03220ae2044c51f00f655f446a807b0602051428f883d056501ee03d971b011103ce28e8017058a23946ba4089802e387a03dc07b022e147c00b82c1084e02d4197829f29a2216404483bf028a364a044d2ab0a3a20942428f0a80f7005c0a28d9c807f147c01f813f007e03cc03d851d020202240ad82f512f210cc53f407b820201ea0adc101196d04162a3854b09f2284a080c105020208742314157802e14fc1914151955639d46c64101807e04fc10e810101e6005c01f808915621cb414b411b802e1cb405c80ff0a3a13dc704801515d104060798101043a00fc08d813f02a1055627c8017122e1f0c42d832f2dca388a0a8c00d002e14fc1918dba823700fc04481050235048e00b8ae48237003442780171b763c1c23b4101843a0402085c1552c9104060798100820b04fc01f4101801a213c28e803f011204fc07ac0171562596c6c984f9074a245a078c51d002e2ac46d3965b01e2128c09140f3827a00fa059c4f716ba005452340b185a21c8c291811710b2216c45c817d02a248f43a7874d057e1cc436686c90c161a2c44440af802e13e42798ad4807f005c01f81c8814717845a94059935e292a01fc03f000628b453b82fd11b224543e792390faa1f0c91e8859118622cc209805928f2028c0578eef27960a2472884db15c102be48a88d90faa230c91c885911661f3c3e1923d08260164abe82fd28f235941388e3081470a2470040598006005c7028e351bc63bbc9e583432c22395447f8ae4807f00fc02c80a30a3e0f3c0578cdb016233a427b88ed19a902c605884f904aa29fa058c301107a339cb4d800c815f0c043918523022e13cc251843f11da58fca879481282e1b3405782388147016403d4069820a21ba02cc03f11b21f5446180a3099a016403484f909ee003412a884f05fe5a6c571406989e6383202cc8d90faa230c05194ad01664b6426687cf007e54943d0842d0162107432586510e46148c08b8055001a095442786c908fa1fbc1de80590c72544c6e34059883a48f402c8d311a121bf42654059883a48f43e182fd079e045c02c82d10e621c2c22a806880b337845718059261502c646c84cd24722164006884f11663832051c03f002e028c27c825515c9028e17e80170582387a04cc0171c6a042c251884e807f148c08b803f150a05bc04c872109ee0b442a4885b247a1cc4399868b0d0201ec18088ed1dbe22a422a85c10c16222204cc07b19962a1405c8e7501320a3453e40999c5a216491c962702de0c0427a817511523b7c2e086c9090e))))) (q (q (q (ReplayFast.packedGroup 6 0xfc006851f038a3ce40248303037e017409f8b3301722c8a02ec51f001204fc02cc85911723ce442d87c316522c8c7478277052a51e45984049801e005427c85210a8e216445c851f1e7200340048cf7009201640808d3080b300fc00681c5002e14fc6d980b70ff1012627c85210a8e3acc42d882b0f8621640048d0119fa03b467f402d8946147a00ac009004a2a3a007c009002e34ca004c02d001e00fc006851f0a3a128c254805909f2005402e800905b604fc02481e324ee216c2a48bf5083a028c7064049970600fc18184f92afa05f4a5b87c11ae6064c48b808305750026007802d0092016400a805d001a002404484f90a3e128c28e809305ea0b542a48bf502b23832049c51f0952117c0498d80813308945f440898a3e36cc21880bc80bb005402c84f90a3e1474006802d007e017404482db03c649dc09f885b09321522044c02d00b2005402e851f0a3a009404482f505aa02ea044c02501f5017673a8e02802b017400a8059001e147c25480170112378c049c50d09f2147c28e815e81130264007405d805a005c72a401580b20b3c27c851f0a3a00b400b805d002a381202ec025002e382c1d28a5a80b3003c016807b00b2022409f84f70a3e14740128a1300b9022602c802500f2284c311405d8a9221640be8a4480b300945714049809200b40078025007e003428f800905b6147425584a90402017402c8089012602ac93b885b0a9210742f082028157379413987c102fa04fc5c34093807e003416d805d00b2147c255851d0012009404981e3027e02ca049ce7506ed0226007851f094612ac006803f005a38dc0f1813f06910166012851f09560804254851d001a002401f80171c52379c02c8e570bc249dc20e96d080bb009428f84ab001a00fc00b8ae715d204d416d885910b605f409f841e8093003c28f84ab0a3a012427c802d00ba0f3c0498db1037a0c8417a841d0845017627c85451b6202bc02cc025002e046c72b4049805a009429c851e805b00b41478059001e147c255802d007e003400480170126017427c80490c724a5409f8083122e1f0445c817d02f50126016800f0a3e12ac02c800d007e024c02e81c5060604fc024405d8a3e009454e957d027e291a02cc275005901262a681d31cea2d72016c049005a003c02c800d0a3e12ac251843100ba04246b2969b1cea354202ec4311ae1016602c800f005a012402e803f001a147c004845f0a1e1a84b4d8089025203bc23940899cea114c044405d80ba009400b800d0a3e128c1708aa911865a6c4178e2d154901760128aad0956147a024c27d001e147c255800d009200b402c805d02ae143c17a803f038a0b9c27c8309002e14fc3c1854d0e824a9c4548699124a1e1a02cc00f0a3e12ac006802503b2055c12c40498a3e09f400784ab015500b628f800f005a01ec25584a30092003c25184ab005a00fc006809300b204a407780b10a1e5452058c0171c69024e00b8e52809314740128049001a024cb4d87bd01e9024e00b80f31b4d00b628f827d0059016600b8b84805b003c255847b005a005c714800d02aa055c0468e088093005c3de8db8805b009400b851f095609f4574400f8092003c016803f002e003428f8009038a016475b88591172024c0788303010a55c405840f18a3e016475b88591172024c79c885b0f8648f4012803f0a7e03c49228eb30cf604140ae40f18a3e016475b88591172024c79c8d728127016428f8eb710b222e491c800d0012005c04980851aee4fc4058409380b2147c75b885b0f862194404923d059e1474012803f0a7e024c922867b1d1e03c4082d3fd09ba019c0a540f1804a005c07a89c71aad024e00b8dbb138e35da02cc51f0a3a00fc00681c5004a024c078830300b213dc2a38859117255c479c813f1479016609f805881e3024c28f851d004a03c427b854710b222e479c87ea81e32abc2188a9e8127147c28e8025002e2a8457584f70a8e2164432923910124fc44e3928e810b00fc42782db08363ada016c275005901660128a490602024a016c27d00b20214759808500b201240078e7509f2147c75b885b0f86245c0418865101248f401f800d038a08bc2908723004a00b418480f1057e2844922862104b219ec3459621078a0d440e686432cd62592078c08500b201240078e750a3e3adc42f882310b61f0c42c88b909f2003401f8db71b221d2413986471b0a04e42168d9b074e2f62057c2f505a9021602c800f04fa147c2908025010a0bd44de856b15cd02160128aaf14222ab202cc27d001e005c02c8db9044a09e460b4059802e147c5088dbb044a09e460c400f80b2003c042803f0606003428f81c5015e13e475b81bf10b2216c45c87c31e72245c04192950c7239d409f8b38815f0034004803f038a0c0c18a8521004a04fc0578859020902be012803f002e22e4ab8824e810b012402c800f001a147c0428eb71cea216445c8f3902ae3542042c51f001a00940ab81f50a96016e42c885b11721f0c79c816c801f016402480af04ea13e428f8eb710b61f0c48b96e301d600dc42c80170a7e0214007827d0f05003e0068157007e0714173830904a6143c29f8741254e1a643c381930426277421b91372326016c0a7800e815f09d428f805900f226f413e80ab804a2b8203cc02515550166024807b00b2) (ReplayFast.packedGroup 6 0x59c423815881570e5c405929102b500960128129165d009608d80af02c2340c08481230156349c697876d1a6655f467b80b31a42009410e8223295a3264616864702720412059c0b30211042e220850b0e4a14c446f8409125a13bc30a856311ba1c4c4c785d71e4504260b08d03023202bc0888d3102c2340c084810b1a660c4400f856482171d1c0854111821234bc0888d2702c2046c547811324c6042a084c0af0222349c0b08d0302da34c40848d330b3a04620b6c1611a06046c547816f0f9e1f0cac18d110ff21592084c1611a06046c54780af024a0424690411182c2340c088816d1a660584681811b151e48e440088c682db0584681811b151e02bc299816f0f9e1f0cac18d1102da14242ad416d82362a3c3e787c32b0634443e888410fa61e6c0578533085e345c68480b502da191c4c780290d7a33dc083849082df05840888d0282db1f4c3cd82331a2d05860a480ae8007000c77f40f7800603da0afc0031375057600192ac82b7000c25b4159800612e20abc0030979055600184be82a3000c71e414f80062df20a2c0031901050e0018e18827f000c6ff413d800638aa09ac0031add04c60018e48824b2adc45e8f3d0d7a3bd2091c0031a5614c45478d03015634bc3b9876d1a6234cc0848d210a0e11047aa823e82132a3c28282c905e6257c1eb821d121a088ca5685c1021233dcab986cb248a4a24344860b091902ce001844f1a56257c0948b2f024610142948059151e049468180ab05e60b2469787730eda34c40598d330a0a0f5c1a6890d0d9a1b249228693295904960018a8f0a5234ac4af87770ee21de46988d331a5e1bf428283010d8251e496c88bd11861f0c3ea8aba8247000c0948b2f1a56141c227895f0a6211040918d030eee1dc40a28d311a662a3c37e85050a5e0c044378f550f9e1f0409281328247000c6958129165e141c227831505e601640558a8f1a5e0b243b9876d1a6234cc282852f024504a600181411a55048e1a6966e8237000c0a38d2a822355fc68b40ab8006340c69581111a661da4698805901562a3a08cc21d1931044e0018d0305e634ac67b82a911d6200c69395af156e3482055c2f32b5e02ac2968d16822304440848d028223000c3a38d2b0656051c547410b9a0634cc6978059151e0cac084c21d04463264616816b020b08945de40259a060094547810189fe243207dc645022103d617a811281e71bbc24d40f18b42456a077d1ad2816429a071c50b0ee6156a05ec7290e560f5205cc5f30bfa17dc05c80bd0042100c5d240bd817a17f42fb80b901c6050c076ccb704362f52071c0e3017a17dc05c8149196d038e07180bd0b3e17cc2fe85f70172065c36f80ed04362fc45fb8bd508421992076c0b90eda2bdc0bf80c71cf2433a071c0bd0dbe167c6a08d730fd6354497d82d70c8e050c6ad873d167502f62fb80b90bfa11a205cc76d017202ea010c50b004102ee188944681731e5ca5d40b78b4e54c203ac003181900662938723022a141400c85cb247222e4b1394411e7a52b43668487104a01d4207823881670b245978d310a0a0d3494440b180062b6a057c0031a5502ae17985050592228c26b82b51001028e1a195130e6e11ba049c093165a1a0c59940938d0a201a044c3eb2815008e3cf8023011226b41ca91ba81130e84b55408589be19ba03dc003183d01e603c8c050d0a2eea03cc6830d0e2f02036c93b170d017600180e280b7000caab4059800600940a3958080ab000c2a04025828e0092024c3f102c100fe1118c82804b000c6958145004900b60018e4a804b04f4004800316fa000c1629509100248e4abf8e1880431dcc428401780065602007c37b00d900360018e4c801336bc001c009000600fc137851f05be003400782f5002e008493b8aa7117a2fd479c8d5a8043005c27b800f001a00242b0802505122b8200bc00d001e0bd428f802109f2005c79c86d1117a267c76f4017801a0024001826f0502005c29f8d7304523544499816c8043003c00680090a3e00940108f39118620bc7168225005a51cc024828915cd012600480030502009400b853f04520a14529402d8012000c1408025002e14fc0fa822908290086004801584de1faa007c00d0012147c140800f09ee005417d883d14490056004828104de3502007c009050236cc00784f9001a0024001826f0a3e147414080170a7e08a44b7805b0a91003e004828100f10036004851f0a3a005c006807b001e0bbc19b84ab0512394a007c00904de005c6ba400d80120a0400b8db4801300b40108009007e0034007813f002a078c597402d804213dc004800f1a061584697822505222ef2010c0091a6200b400a8049001e00fc00682db038a147c181844f00121cbc09f80550c7249a4041802109562562010c4f9001200fc75b81bf10b62cc43e180211079015600480490a3e003401f800f027e005427c81c506061e542a281d300b1012600a80091a62147c28e800d09f200b400481570f2a152442d87c3001a00240ab8d032b063442016c009005a00540248055010a003202ac049002a13dc00785210a8e216c3e18ea105ae0afcae8923d248a0024690845729e60f44306867f0b2a01540f3895f1a0610e431396b30c9e20d2024c009009200b60168d208093005427c800f0a42151c42c88b90012)) (q (ReplayFast.packedGroup 6 0x1e343748084836b1424001403b836a00ea0cbc1970005066e2838002832f177c032831c8327035c7ff418ba02e035c7fe4183844a086c65b415f94fe2afc522415d8f8a535a0a8c15d0047008c1dd801e829f007c3038022828b142c0014143800a493c44283df039d04fe1b0801e82330ee408c801e826b103400f41258666007a062c50d0a0a0b5c3e1923d10de049c94484e511ed007e03d801f1b010266298844113563d844024095811a59f203dc149000501d62209164803f007c18a8e6a803f088c62c800300ea04f45a9800300f60c4400f831505e6026408180c5012a200491c93f11a96167c6ef8de112b63422062c2df018a1f3c93b8de0818b4fc41378d4a8133000c45188011006031491c8ab72afe0262062c0030b3a377c4008803247248f4abf80991d5e371204cc311003e372a04ac3b1004901ee6f1926500f637840018075018a04946a580951bbe02641438024812b0b2c17a8003062a025450495af2c32149c33d81032dfe3712092c26f024a02641128bb4824b09b404c8003043a323c0a0816b164d02660018147156a026409e81251a962d4c10e814519810496b4c807b000610c44e381251005026603d8099027a2d5204cc07b0006051c55a821d198a04d46a5816b013104d603d8003062a23ac4e38be7020620042608dd280f7000c09e813f00f62d4c09a814e827f04f40a18ab5027e377c5a98327029f08746a58cc1044631640a2c16b018904fe09f800282871eb4932413f9dc2499209ec141000504d66ef8003064e01d2098c135243e04c49134135826a1c04383921a826b4884381921282631c1490c41259bae373c55b8de080f7050403d8b5281f71354b8240b18a6228d2045d0450906408203dc03700b2527c01282c505e62ad4ac98dc680eb051c55a406986b25c841ab40678622527202ed2430b5e222c23683c706b1016e16d966927f216840924055a8ee1fda016c0632765005e012818b1ca21a34718400d8dd208c49c980fa80130a8c10740038006005c01240038006054409f8135005a04c41478069001210c4006402d8006054402c80b1027e04d437f8243027a015401680750012057c177891f006e016c001815100b202c409f813500ea0024475814f0dfe057c29d82ef123e00dc02a802d048604f4920806700f5016e02e873700b501d618f805c80ab1bfc3bd805c8007017418f813f026a00241778003002e009402c82c5062e02c44008803123e48e43e180372c9204f40a1808b2afe053a001c00300d2015202dc05b044a088ca0e8075028a3d2c205924080d3005c02e8767005a04fc09a800905de009402c8227138e02c494281831006141448f813d0c425b5401b850d00d106461888460827f04fc13a8008827f09e4112807482530efc21083da824b4fcc7314119823204a4092813f20b105d672994631ae101e603c8175182906367298f3d1701062e34286871c6505fe4ba81a7129905ee44081a11a1505d6396807918061a345df4173861209a20b7c5c503fd05b601b808d1555059e1aa961b0fe5023e046808f14d502ae22d80aa82c318cc730415d8c02266c303415b82b6403486681a32191056e0ad9003034a40020adc1b1123904fe094838720e104a608c8125073a0e1482d412587420e7c5b341198f6a58b41d1838d23a9042e1668db481eb0c344ea40eb8546561a039c50b1395013ea4883572486290201bc161027e363401b8e0100e63814094813f009e00940a38abd064e09bc6a840739c0204fc0278025028e36341378d5102160bbc6fa95af1c060b8c46d8a02809f08dc0278119027d013e01280371c0204fc0a38abd044608741128c6519962fc40278e050622050400f8b5b1c060bcc4ad404f957a0b1418a813f0e6a200c3e196491bea042c0a0818b16b500de09f815b004a00dc70181611b1a013c43881471bea2af40ae8072809f013c039c27d1aa1013e09f8147157a37ec0b0814116b6056c01281251d6237d201bc13f0292056c012813f1b1a00dc2cf81471aa22af4092815d1be900de09f8037028e2af201bcd8d1c0a056c01282f505a20c5c401923d234237d440092390e4226fc09f81150a0a03d44488a0903062adc01b80eb047637ec15081410a4e01cc0ea860f16b6558c027415b827e051c55e816102b636320b0c149027d057609f89cf1d2e380c33d948b044631920adc13f293e380c111821d18ca332c16f814113222d6a092cd8d157a056c5ad812511d637ea092c13f10e2380c0928e050b3a280a0adc141027d042e6c68d51157a38040ad802505de04fc4ad810b02ba38140c6812882170bbc4ad8e03027e05045ad832704b638140858dfa82b735446c682ef157a04fc0ad814110c22d6c7018a0911d619ecb7f810282b7380409f81291b1a0b24b218803027e0c9c4758e0502062adc0ae412982822d6a091c2f5094e149c36088be81531dcc054411f85ea231208dc26f004904660a48d8c822751147334111a5f64eac46040e3885e038a049c1450126050458640938126313402c8a6b18f6044413e8c3882230b24294814527e2041c3e787d30fa21f0c3cd88411d1e3194284957d190e1db442186df083a31646378361016a106477b8490812705240a2406d812601b2084c8f52a5d041608e84e309d2047c295802a816714144f440af88ba) (q (ReplayFast.packedGroup 6 0x4ef409e800300f601240a3812b042208945558b4b02da03842ec802112ba04646d9808301723a84140965f1b69038603d8d41027a2d2c0018147155603b410880fb292a009c1408d971b6a020ca2080e108421f3c01b87c31dc23a846d9416d80f6350409e8b4b01da084402493bd02da36c46da86c305024b620b8c7f9006d04ae03d80ed0422012409e93bd025605b4140806082db1efca4a412b80f60124001813d02561b7c03e412b80924ef448d807b0422000c09e93bd00420a2a084c2110bae00840848af681f701ec07681f704220714aef8003028e012409e80d301be430485e80310256432c1068209034e1e2491182ad05460c4486d90e100c21c7414485f70e361c5407d81f10cf22072095c003028e01244ae93bd040a0ecc49883f501a6037c86d895d2bbe046411790c1076612041fb8345038654e424e40cf814e07144aa4027827a01ec0678027042203b40958bd517922bdc5fb8c11166e54ba013c0cf027a000c03d81470092089410880ed1b2e2d2c6a0952f0f9e04ac55580271b6504ae0e281e90c7250ba013c7c301da08440018921004e5924ab68024819f04f4001807b028e033a086c42f019f0844076807d044a365c5a58aab1a8200dc17c952f2b261f3c161882b24d2188404a407d97aa00dc5e48a5715ee2fdc1778ebc80ab429c7f981ff2151012603e804912ba01549de964d02310156024807d00f608444ae80cf01da071410582a306221fdc0f580550046112408686390efa063a02ac07b01da08440e2804900fa2574067820b0c0e04f4a42828900a904361449488819f43ec08c87e9271102a682a820320c1022e840824320a901f6001807b0092022c03e80270152084400197190fd2180c2e880cf0466041624e81028153022c05480cf8ab2281a054c0270152033c00f845b2035033e82780d9213d02a60ff82430ab24152045c08b042210d41f481ee81171f74a448f67285e03b203ec07d009202a404580d32126022c11780d9211d022e849808b019e401c1019004815301f4024800300f603b49de808706e2083419e81cc81173fbc7f882031fe901f6056841d000601ec0a3813d042203b40e2807d05ce1b9c05488db0c72022c030407d80f601240018147027a10d4082821101da071403e93a50c6e18c426e844108860f54081828d0622196cac792ea820b08946cb8b4b155635046d9952f0a0a0b5c3e7923d00fa043423a408b844a05b404540498006051c09e81a10092242a030c06115e62f145ed95bd17ad01866098bc914ae2bdc1938c0e8093068409e94850106000c03d813d00c210742ac8049044a01ac6cb8b4b01c23502024c1a1027a000c9a1801d00c6031c147807b028e020c056935f00c20fc414b865b0cb214cc10383e1038a142405d9719020a074c09582df03ca0124387829282132f2452b8c1102122fda095c5c703da05c4095410580f604f4082810317922bdc5fb8107027e3c0a14bc41d01160a2c2ac82e725d10a3e03d813d0006051c03083f1083a06849af9343003a018c06381c5015a020c15e85890622022c145855925d10a2e1468103093a1af45ea8c1314ae30441eb8af6811708940358b4b0da636d2030c1a1000601ec0a3935f027a4d0c03180c700c2142408c828b01f6156c3d2853302060a3c15e9719052e3cc42f7828d0116453a14bc607051259a2147c003034204f49a1806302320a2c284855b0a664872146cc13179255f457b428b834204f49a18063102e0462114d07b210208a483041a1834201ec143c13d0503088413fcd97016a2d2a110c22517ee02d457b41a1800601ec0a3822101be084407681a121be007c11781ff21a6436c1ba90e0834309fc14090d5048a084c87681a121b90a0600f822f03fe43440d090d68443000c03d8147201608440768221201209fc80282030486401c80681a1a77a181cb8c820d0342487213fc1c507d6112449882a325ad088610c81c903ce401c80283752019086eb6589f68397072c0e280a0842f28546d840ed88d203b20fdc1fb184208845d741fb842e086c5cc417582ea07ec3608d748423084413dc225044231320d0c76d0175009e0138da0811701ac0d0808a84ef14c40e7427381f61e920aac45922fe4a440aa41fd9b9a095c23c41fb8d8e05d20fcc1fb03fa07e489141fba17e07ec86142698ed21fe212fc78d02c10976452884281470d0c051846f078e1a8a12dc66d0ead09661128db084ab25b4a85424f8a0e0cfa115c22b22be0a4a126c1e315ed015615782a300a909261bd85e682af0dec0ab415586f60552123c37b06cd007e1cc801e848b0e6c00f4243872e007a035c06b003d0906214801e847f109400f423d8966007a11dc395003d08e61c9801e846f0e7c00f4235895a007a119c4a5003d08c61c7801e845f0e3400f42298716007a113c389003d08661c2801e84270e0c00f420f8702007a101c37f003d08061be801e83ff0e8c00f41f58742007a0f3c39d003d078e2f2801e81e714dc079416f8a1e3cd202bc05702dd02de2e980b6831315fc0c441d9a93e000a003c2d7000d0756282886e83a702f46ea41cd8a0e14c477a84412dfe176c23892cd002201720e4c391003d071e6d080251b665a6455541c3880a040ca5880fe837f1b6448141bd8b9e267208ec11d0a1213bc29a92dc810b) (ReplayFast.packedGroup 6 0x387c5638d9717ce38320b6c7b3001501b603686831455053e00192c7029e05b401182750f6e026413e81411dea05fc99592cd00220d6c027877d0c5605cc84d417fa58e15b42eb835b06aa18aca42877d24de49043c5416d80b2053c13c827509be27cc13e80e50fc2174430293e31f36018c49f83f912621fa45d2414f8de21254249932b259a053c0958023000201644ae93fb1261053e13e809b8c0e010494040998132000400185310ab2026c77a94750de24b34008945300bb008c02e812b8256053c7cb81ff1cf5053e11b81e71d0d04ae0958e808137026400185590a6209f404d849b088e09bc13c86b70b5e053a04dc09901361ce400185590de2514c0b692cd00460044027416d8132000c37894530ab2046204dc27d04de191204cc00304fa14c404d939328ea1bc49668011088214c49c9850704de1d7c04c824e813709f4137827504f23f5ca74937f0136127444581348137191428594e91fae14c4963816d09361edc223809b254d05b6966932b0a16498c13083ed13c20a9c173927b1175052e898848323e1044e17795ae81d33b94020860680af02a40a6404380ae470c021907a81cb181c020931681a7422c00f91d0809b015c02640a989760c14ad78a2b16e1015e054822f003e46aa026d07b0d4e010e10991e68083044c0cf85fb0b4616842d3804d008617e40dc814b0082034c83940518b9207f2020c5710b16007c81a9041204e4214020845906822034331805703023734841825300de4d3c844404d80a201342fc80e902da044c02685a70b46162c0cf9039211641ec020970d08b21f7c40980e5068105b6069814b8226013402894450bf617e40a5801f01d243c20a5c113009a0144a2285a70b42168c2c5819f2002403c80880412e1a1f7c40980430682116480541138bf21694026805101d203eea22905501a64362074c31f0ab21e143c180e90226052a028c051009a017e2ac800280a3000c02885a520aa46ac2fd822f0b4a013435380518bf6017c109801f0372169c2d085f9033e03ec8c5915d2e1a01443ec866310da478c8f3930321361d440fb818523c9017e2d385a10b46162c0cf805f205a417c82e80412e1a1f7c409905908b2062a02fc1b90bf6080c0b6805f207905b63ec85a70b42067c818970d20e5017e0cf85fb00be080c33190b9273e07dc84d907481cb17ec1e78434809b169c0b685a501ca002c0dc85a10b4617ec2fc85710b16067c0bf804d030e419c831866708b21f7c409818b8682010e0218002830f05fc0a3801f231a47d433387d90cc621b48fb90fb21be060494c82530b9247ec9a780ac82ff051c8d8904b2306199c3ec866310da46cc87d80d321a5051e0a391ad209608bc8d24147828e007c10991d2828f415c1019062821b4f24a36404da0d6007c8fc4043879e06e40b685a70b4217ec0cf8435001605fc0e887e9009a1f643318147021a426c5ef82e5008624c40a09342828f15b49668147126104360869057207650a4834410d84260434436918882ff0f3c21a85a10ada061c1ec83cf086a062c0bf8059014d062e99592cd2c5225720c3d067030e4cac06990e2830f475c109906682ff3fcc10990a281f703ec82e820320e505b62fd816d02eb090401b416d8bf608fc001816d18de088c0a48d9682db17e42d085a5083a17ec11f8e1b07fa020c30f85a3013e49045638e1d05ae3a843e588b728b25c0470640cf839208ec839401b8ada033c00d92cc82573e4c0fa8fac821b084c11d91d88213446c81281a32241041e08391bd03fe4712083c245003e484207dc01f0426478207cc23b046e46f2072c00b2c0a010482540e182ea19d2067c56f069e0f3205cd21303ea47f2050c0b909aa141c28880a1029502e695880ad815a470c8fe823b20f502b605691b9046e4152056c1c9003e41ba050c43b061501f64bb8a2e809304642ac8229009208bc118921280ef061c0bf4061a48a4a249cc8400809341848f481ff23cd010e1518668804f010c5ab848308fe44ba010c13d0042031c03e80210006051c09e804900c2084418881c5004e242c03b8edb0dbe018c3df406180fa00840308049014201dc03187150771028603e802100c2000c02486f70a62028403bc13d00ed028637b806309b21f2203ec0210006051c09e8049085e242c086402180c2000c0a3813d0092009c0418021085e01f407680bf050208940678d971556350401b83110a5a54bc28180ad0fa656c44774077a686009a030c0770006051c09e80ed017e02e414080e10176018405082252b7a3502070c0030ab204f41408077017202fc07680270006012401080e12686040c03195d30f7e02842a992ea80ef02b403b8020815b04f405f80ed004e000c0a38049085e242c03e80cf044a0bb45558d97006e1b3cac9802505ae07646d940a18006051c09e8061044a36d203bc04901c2040c0568003028e04f4013890b290a01dc36f80a11dc20392070c13d01c201dc01340e5827a02fc0018147051a08946a08db51b662aac083812f0da21f3c39f913481c303e406140b984b2303a010c95d01da008410682870172252c41085cd0b4e50ecb3240b981f602e40c580e5050e03b40108211038a082418880e10006051c09e820d12ba020c03081090232401c38a889f2025038680180d7207502e60c990228043)))) (q (q (ReplayFast.packedGroup 6 0x32fc01e901c81831c04060401b820e07d40ff91f500363b3c40f83eb21de0334859401b83fe07d48fa8fb31d1607f40a19173036205040cd844109de0f7c00d89b482832584963919708f63ecc74581b507be4f24037913904ae37343f3936f2a1a4422083c5e3020d03c60f3823720fd036e06d91fd20f6089c8f3407f8002012409593fb00fd036e06d8237045e477206dd061043241ba06ac277103d03063358050817714b409f92c9025d022e0458181242609148e140b184c602eca3440a9828a4a9a03fc07f02821f8203fc0a91d9e000422081fd033604ac277801b06b2004403f40a9a5620d541ab856d036e0462050c14702fe051c050904d04024162053c07b020502860a382270476469a04cc8f914fd02062e8814880ff066c127812b0026263202ec441051a01741a582410b5e066c0fe828f06d20dac05e825f01963c3423683cb0fc600ac3af8a2904865a0202ec441051a090402e81fd0002005c127828f0256004c00883d308d9017622081fd2c2609041468001002e0d449c9828f0bb6017202ac095105220c491c87cb04a9013e01b84211b2d00be17982c92b26386a00bc1fd0292026c24b400d898e056c06880d51fee3fac0d28fec801300240da813d0c4207f4047800d0e4a090c31686330102005c43e802f00ea01fc5a087c9088e0dac27792cf07ce257200bc08103fa00240da81c9001a1cdc120873b0c72090c392808f027a01ec02c802302320f8c1fb80171ef60a4c0cf8099009e04ac9e4948502e658bc4fb80550142033480b800b20d61c0c1bc40998232008c39281fd00fe0d1c1b5816126b21eea040c1fd001206d40e4800d0e6e090431c808f00f201fc04c40178012003431c807b050a0842006c08f03fa00240da81c900f61df4393800d03fa00240da81c9052e097c22092bd048253f4b098215050a176ca9c835100b9003603d808f03fa00240da81c90efa029c393813d001a0a1413780170046046404083e30b562074442812b27921ac411c40178b4221f2006c07b011e07f400481b503921df4053813d0c4201640068279002e16840dc802f01521d540ca88dd05d60f1c30b832c815316840fe81b503921df4053849d0ba227940c8878a814f07f49e0401780460fdc2d583e3023219140fe81b503921df4393881d01025244095867327920304b0182ed00ae005c05840a1a1c207fc80440818232008c2d5881d036a07f439383e314660fdc03f836b068e0f540158f0d0c2e020433980c6801b01ec0fe829300f23afc006862b27f220741a28022811f01ec022400980f60024022c27d05220082004c13d001201140fe814503921cec39b82410b560d74408948512b901fe3e2961c808b00240fe814503921cec39b824101421c943108059004605742d093ef04f20a140dd802f008a13bc30a83e7079a18fc03f81ea808b07f40a281c90e6e09042238787014e00dc012808f0152108402240a99c36383456388e91ab502860a28167004601d60a4809b080d00260fe861b0012052409580232c36066c03a40098c3602a401181190b560dac05e863b0c2a0024050819b04be0d2c78693c88143190416f85ab0c76185caee40098152008c2d5863b0c2e456c320813d239609041ae948501420024aee40a18152008c8e582412706046403d80a1033a2812058d09521ce036c80840a98c36190409e807b0b42076c07893ef0c7609e414281bb037215fc30a91cb0a2a02a405886f50322031c42640a98482067c0d0877d0322031c05493c90f222572054c2412c060bb410b8037018e577c054829f02da1c0c873429f8842365c70e95af1c1908e6b079602841f07f42364185830a474c10791f2830b080411c91de80070614001429d9132000a039c07300050a6e9548002809b01340014297ae0e000a12ec25d00050a3e3d28002849f093c001428da74a000a13bc277000509a61348002823b0474001428b8fea000a143d39b00050a064d2800284eb2724001406980d2000a058c0b1000509cea49800281c7038c00141118222000a05dc0bb0005098e4c7800284c3236c001425f9dea000a0ebc1d7000509664d5800284a723040014243915e000a120d6ff000508ce9d3800284275c8c001420ba916000a104c8a50005081e9b28002840b4be40014203a55e000a0fec531000507c6299800283d31da400141e58a6a000a0e9c42f000507363b680028393156c00141a18aae000a0c9c5530005063e2a880028317000c2ac818480cf019c0014187800614242e693cf245619820b6d135220a05b49054135876e04d2016c20b005a08220a7c94d14323a22024c0490005052630380410bfd0506008917480c7018c96740fd84ea09f43be40a18006052413c80ec81334d5c12f4079800601e42ac80a080f301e400180992dfd01e600181870282028404c827d04de09e407e818b030a0124b918e5f029e458c96688f327ae5214378807924de04c40a690f483174b4424e804d0b4a4e1a07ec26301f9061e050809904fa09bc13c86070022053c0c2c08b03021a9c1229212830307fc00f91c68117022c83d414fae46397cb3093d700924b1c47980792432422c0ff921e8143053c03d80030a6202c4139855b0de2142496680a1002201a4011414f84fa053c24e809b023105fe11b8219039241220b9c025047e) (q (ReplayFast.packedGroup 6 0x1241448606801b001402f804c800700340028003003a00b403d819f04fa0082016c19f02ce16949f9817a803b001400e800d0006059c2d2807b033e06f401e87bf27e6060c0168067055618e43be403d8e3a003200ec00d000a000c0cf86070e3a036a001c00d000a067c0e9801d2e3212740e98002803b067c0e985a50c06174c00e400d800a0032015c07b04fd003608c81d300910016002802b00f609ec0f7803d03a600140cf802b00ae016c03285df01220db41a393d106d204f41a1800d25ba113404383f280cb01ec01e805b068a00ac0e980c304f5016e01e802b033e01dc02bc5d10756080c10383c7139a4fba015c02b005b01ec13d402b800a00f40e981b5033e015c05e85d113ca0a1c30f922b046613b427589cd07aa01cc015915700ca4ef4843942301e6016c3be402b83a608cc30f8097013a00b41b5802b063e01cc0cf877d01e659d4149402d8b460a7403981d30466027c04e807b0efa01b43ac8187039600b2036c96300e6168c3be807d0556248c03640bd80ae00f403bc1d30045015e04b809d007a074c0da834507560f9402b915700ee02460a78199127a068c7a24077800a00f41d581b503a6027404b834507ca015c8ab8f43068601dc1b6816122ae021e0c988f280ef001401e83ab036a074c04e8097068a0f9402b9157005601dc26e811d010e056a03bc1b5007a074c04e8097033e0d141d583e500ae4adc2bb85b727664ae4015800507ee455c65f91711e86070c1a1809f04ea13bc18f80e7021201dc04880e3044a071a048d33d0526490407a80fc80ef16340e88005007a0f3c16f82510e321ac4396855f10fe21cc12487052649015e0fe961d06d602f44834005807a06d40cf800501ae0d1c3ee809107ca025c02b81fd06d6241a02bc19f01ae1f7404881df07ee00f40608365248252241258347068a0d0c01d800500ae0f5403b940501920a24078941d0305032613582830cfa04440644057812e49042eb836d27a21d0c176807b051204f49a1820d00ae252a048c19f01ae1f7401e834503a6030c1b4836d0121030e0da83d513ca4f32048c19f01ae1f7401e80c106ca4904a4483470076074c95b93b327a201ec144813d01ba07840618091026e03c63be83fa818701ec061820d0305037603d81b516ca445c115802a81af067c01e81d3004603060e981b50ba20eac2d383d5078e48ac798828a80ef0f544c48176807b006c01e92c7033e174430185a7003b205c0bd401b833e0dd40cf92c700ee006c31083e907c6127c2d58f19003a011ca448177110a3bbc4f282770bb646540b680ff01e205ca00ed2c7098e03740d4401ba58e006c00e806b08960304713816d20650306963819f036a011c44289f504824654a3680f10385007600e819f258e516c0608213008e05dc4fa810f0fee0a0412084dd103e252c09d8e7881830074a2d83df258e01dc7a181ef01820dc410681fd039e0d6c09e94848183067c0fd401da58e15b4995820d00f6060a00dd2c7033e01dc87d894b003615bc1a785b31e860074043c0d7098d00762eb8089018219740f782530421006e8b18011003a4d140fe92c700ee0d6c00d81cf0256516c0434173a31e069c225416da32a079c0d9844a82cf0ecc0504161836a02f495b83d5003a0f1cada415d819e17741ea828904de58520a6c5a904b504268b88109090641fc8ce81a322f5052e388809a828f052c8f341338ae2587a036c821136e053403684ba81db03b48a682108007017c00180b3ade2010a003c50505ae1c8429481170d820c0405992932dd24b6445e88c30f8611543ea80070265050e0cd81d4828301ac0f1907081e308dc07881e709064092083c1b507fd03e64988372809f013c068c421006d013e20e80d100f6013c09e824300b200dc5b48ac71c3e560c3e09239020d034601b807b0842013c07c80d11ab5041e06b944081a3013c112827901a103e602c8421158e560c3e188031e363872068c03708422fda067c4430cda0a02037c5bb0bd24ca46e6403d8316008a00dc3c707920f541b7802a8027004c00d805f23da08bc90b401b80be4222009c0130036033c833801f23e9006e02f80132112007c90b40138026006c068803d258e03e4083919b034e4b1c8cd81b51d16484411b91ff018201bc0a081c3090644fa0a0c47b227e095c6e687e726de5434886410781f2004c00d80d11d165bc43f080112cc209dc03493da81f3006c8e285d122565bc423d803d258e461c00981b501a23a2c0a486ff00d24f2403780f90c06067c028866b23921c5c8e640f98b4e0bdc8ac866b03460142034c71509bd004e00d80d1007a3a2c009843501f246c2009cecf03fa01a40098011259a0f4c2b6835508da0902068cfc51ed216946ec403d8036414483e85a50ba200f40db8358807b17442d28e8d1d165bc43f0932b0022403c1ad827707be0f9483380d11ff1006e74585e300364144746907303ce419c01e9085203a05040da80c1258e01bc820810708f607f40a18cbf1df6409a0a0c5af0ad20d6400980111d9e0f4c107403da0e6079c8338e8d1d1600f4037810d8182176ca3692cd002201a2060c1b507be043201ed07303ce419c2f18e8b0cd600f40da92c72082041c23d81fd028632fc0609026820f070c2419026807b41cc38385e3249e40d44b0844f258e) (ReplayFast.packedGroup 6 0xac00f81f1003205940fe80590206079473c94250f9e1f543e188c3013251bc08595830f16087401b8b3712e633a2015c01f003207f408181e51cf251043ea88c30056339ca4d8cb6805707f40f2801f003239e4a2087d51186040c2bd8410803f006400f81f109a1007e0f88db4803301640f880191c3e36d4572957f04460bcc1649239190e564c40081c5006e08946098b371caa0b9c31c81ed0762006e0b48024803307f4081957d03ca00640158d412ba60aca00cc0190326006a00cc1fd020655f418081f700b2079426984dd003e00b45638d5b1c1a38740ea80190f9e31bca12816b044100b60fe81032afa0c04391811700b202d4a85822328de4b643e786490c9e1b243e1923d005a0b2c22a822500621fac535816b14ad00c6ac18060805b016428d82a515c5007e0fe81032afa0c04391811700b2146c21f801f006202d4a85822328de4b643e787d70c9e1b243e184fb006639445718d732c9200b2019d23d059613f444a8d6308aa1a244cb403180b22b1c70d8d5b1c3a5a64016c2710049007eae9884b016a387200dc1fd00b2040c00d801f2936574c05a8101158d007e0fe8103087e0c04391801f044600b40178171007d00b60ec8093004a082cb24867b0f8205f4513401f822e07f402c851b158e2b84a85822301261f5c3fc84fb006d006e0fe80590206006c5638acf016a088cae98a6b04e62b8200dc1fd020655f427184e109ba006c012816f1aca09b4076401b83fa040c18089bd0036007648f8036803707f43fc803f0446024a009c0bf014a04e44a94011a3e6017c909400f83a6002a002cd990d8e34ea001c2c90009000600080db015a012c001800f240a08dc840400f83fe079c837400381b602b402580b920f50006000800f0006022c0088fbf20f6484c11891e70036486c21a83df07d20fac9638013216a46640d58dcd0fca1f6c01c80cd22ee43c406a8212803741ec11891e71f7e0072008c0030022006c11481ff045e47a200dc01b01160076000810c80373a6c0ff8fcc8023000c045800f003a120c05381fd093a126c9c984470426397c0448013002215a400d92c7003e4204823858d0e0a01ba00fc1ff22fa42dc8cf859903ba00ca008c01d090604c4008401da11a07fc9104011802207fc8459039203e27140574011a43e45f485b910f03ba02ba001c00306be007400880a7005a486c38a809a803b000c1af800f0902029c008c0750e2a1272001c00f000600740088043008e43fc8b0803100f6040c0a3801f013500c60078075093a007eb8c870d033e1ecc8f7401180060044968401d8006004496891e68007000c8f396f1001e020438d847b0102007438a921a803b486404086ff20f619ac9639199034e0142001c031003a010c040871b003e02cc0fe8043010206fc23d8e9b0dfe000400780d308b205644228663086a4b1c0da80690006411c9e48dcd211900c62d2917507d20824018808100ea026c0a381c280635194018906101b24292018d6612de207f438a9392803b03ec021400f9e2e3c4c01e9137001e074c00e9141006244c496880812de2004481481fd00d2073c89e801f2cc244b2018c03d226e003c0e99029045e44f200ed13d007a44dc00781d30099003e814913d003a450401e9137007604d489890f9006201ec01a800f223e084c2d98047052e014c8a4858f0e0e431c0cf81ab02f205748924053803a450401e9137007601ec01a8135001e447c10980cf052e063c87c913d1e263c5c1b2870f08da1eac13c91250df2585491185d51c9e07e2007c01d228200f489b803b00f600d435e90f9006244c402985bd227a015c78a8f110b2606c472d800f0e0e1e8c0e0914926364494123847b0f55015e89e801d228201360ff9028806b015c898401da05200f489b8435075e44b401a83ad2262014c89e801d228e170c02d819f0bea17f4026800f22921e8c98d8267048e452c23d866d27ce1be4014c1f10051016e01e9137086a40a401e9137075a44c403d804d22924fac02bd14b093a00b4081404d807a44dc1d6913100a60ebc896805722790076814803d226e0eb48988053075e44b489e85cd003a01348a4805793de05540d681a70dfe447c05b9124809b00f489b913d075a44c49f592df22961bfc07b401d807a44dc1d7912d006a0eb48988053227a067c4f7800f22921e8c98d8267229600748a28597067243e2025c7e12de2004412c9660807b037c814403ba05200f41d4912d227a00ec23d80ab21f100ee01d914b0bb640a41d4912d227a455c95b9125009606ac43490f8807b07fc89e403b875a450481481b3227a0eb48a08705075244b42dd85912b5621dc424803b224a455c23d8156807740a489e870502c500b6244847f227900860a285cf07da1984102401d8c260532005c0030ae2067c099811902a20d1c00e800b0042389c06f84f0804306d40cb9157277a3e7c042401d800615c40cf815129121f74099811900760d1c2bc89f5248203c40f8818904ea50149908182801706bc005400d83e258aa002c2d71b65000e002800d03a6059c001819f291209bc03d819f00410036002800d02ce00340018005033e16cc0239489110a1f74777801d005a09743038048805b067ca44807b05121df200ec885033e52240da81c91da6181c08c400d800600140cf800d2912))) (q (ReplayFast.packedGroup 6 0x15cc0098b3a802300040088225001e1cd400c8af68023004400ac2f5001d0046000880111721d2c5c2400f80022e12006c6c117090016047807b003600045c28b4b00b201741218a45001e2dc2001c13d011e01ec00280810136000c0134005803601ec000813d00b200340ba8011000a029c11a8b4b148a00dcac1808d0a061f1c853882d01f22da40c281288023006c000800d02ea016409e8b71047a291401b808d024a03ba006c08f00f6006c0008059027a06d4017800d16e22d2c52282c900221df45c28223161a490433d8123014e01e459d961916d1004603d801b0002016409e800d16e229145a58243001f2e0c089969900650036047807b003600040da802f00b204f402680a7046a2d2c522800d04862e0c06288030ae62cec0018001003604f4008827904990036047807b003600045a5877d170a26f40528eef0049000e0008002800f565c5b44003847e2da2000c0010006005405a852d0549000e03d80150002001c00680d1006e015400e86210c8e000c00a800100aa18841df852d001e368400f8db32c4a07a40128db506021b3a007c015011a140c00083bf0a5a045c0108e8f2bb20a6422d84511d990036047800d00f600540228039001e029a003c08f001a01ec00a8007014e005c022800f83a6003c02e8bd51b420084b2480188043006c00a80010f821f2c91c88b7101e4f0c6da81e91b6500661428024802f00540008037011a015400e80170c42191c001c0192b260b0c054800280330bb418080351b69001e047800d00f60054000847b004600e401b808d003a191c00b80071b6a00d401481d704c60bb4b0a80210006564a003c01b002a000403d800d007200dc02a86210602001c3678db30536009200bc00101a2005409080b5025a006448580168073006c00a8121000202d402295d31b6a07a46d980311b42087c0e340238036005400080b5007200dc02281d30046574c6a08db5025e249c24781e90f9e368421e81431b6500e600a8001016a14b4281808d11de1f1c3e98127052a542a011c03900460c3a01cc015000202d42968045005e00dc0a280471b65008e00d808f0002005405a852d2ba636d40f48db3008e002c01b400d80f6000401180a7027e00e46a0803b011e006c11a808101ca026c00691e50d8236d201dc01b0072350411a80230076207c024403b8036000405a90ed03c60c3a01cc01b046a000411f80b50176133c2474023811e008c21a8039009a368201cc01b0002008c21a801500f23504a9787cf0f8608fc05a812d047a23a47798025189a00e492d80c7003243c201cc08f00362f5430381408047023c00d8015000201e46a0952f0f9e1f0c11f80b5025a002402e8da1047a23a4779906321be0094626806b018e0b7ca5e8bd4803b005400080b50a5a1cf420b8295106e1f5ca8540158036016400080b5025a01ec555822314d6089452b801515ca057cade816b0fd5005602c800100f62aacabf923910020ec4012801500b2000403d8aab044629acabf923910020ec401282df1e360874571826114fd006602f90de8003000402c8ac6800301ec0008c6f0446365a00bc05f214d0016047805c8003000400282f30039001603d8d96800301ec6cb801b00f6001400082f3002e00640218e1d12b6046a00cc01b0002001400b8e0d03d2387c1938be70236356a00bc0311c3a18e401c4005811e006c000807b00a6017c00b877d0032181c072814b0102014401e804100ce00340b3803b009a101411a8023000a1b1c10e8ca08033023c3be805f00920064202807900ba010e00d8e1d1b2e356c0898e0c8033006c23d8235268a51b40068018802f023c029812d002d00665628d5a802f006c920863903d2017c00c83fd020e2d941e380170092018c065821b1c3e1b04361840500f2356a00bc01b011e017c0a58081002e101411a80230d82387a011d1e523f6089c83c4019811e017c00c80230141006600d808f248207a402f83e51dd611ac026804300321014303814b046a3eec13c80e0803704f400d40579d1e485404a401f8a06023408a87212baa1f043e387cb104a20b445b843d07b64914198867b003d008e040802280a71c9c392877c804f009c0824019803201fa028c01901d1011600c827480870064236403f8032126a01ac0190ec500be00c81c88037014400d83150089006e02c8e1b0086394c0288b812afe1f5446182f310ce19242bd8ce7031a170491c88010f9e48f43e1803f143a2b840178035006e0894728801b181d010e0288e1b007e01640178037008609a4728401b82d60b9c31c8d71270a271c00d405180f6023c6d8404d80ba012e02f8000808f141444d95d4806b4914335803480872e0459b957e805f2b840178b80807b15e405881cd029100ee00c82b1110a5aa407583f307d200240384039836a074c1a1861f0145000600c8275000100d6aea80608063074c2f0402d828a28c200fc19b08dd006603d802d00620b2400f801903fa040c0f281f116d22e045c289bd2c3200ce11680248063079400c8b4a805b079400c802b80b2291200fc01900b20794522801903fa040c0f281f10a362e145a582c9003e2cec368811e803f079400c8b4b03e22e1417a802b1706146cb4b801e805707f40f28019169607c45c2810303b200942188264803f1d3c32380128033) (q (ReplayFast.packedGroup 3 0x1c00181d304861d1c0028b83020600c45b88153022600ca001c04b0005001e03d80011696003c00388c7000200aa003c0010012001c0e9805910061f0c01b95831489001e0008b85003601ec00080070d861b04081807916750026000807b1696023c03d8001001a040c02e8b7100b2003c17a80130002002402c8a45011a00da004c08f00f6000400782f5001a040c02e8b710012001c35e800b0022020c5b2803e8017023c03d801b0002001c001800b00b2003c3618a3d04f228da009ca45002313fcb6a400d803600040068007800201ec5a58015001e016400080110c8e291400988011172001a009c07b0002) (ReplayFast.packedGroup 2 0x9e807b00022d2c000802b0002001c00281e900060b245b4803700ae188401680a4800b000400d8003000a00245b893c3116a1e74ac18036801301ec00080050006001c01b80092b06040c3e18629100607ca004c001009e2da401b83bf0a4a007a002c0011705000e03d801b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37618 : (runProg 6 (evenMask 217) (s37618,get4 s37618 0) p37618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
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
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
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
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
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
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h56 h64 h76 h80 h92 h103 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37618 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,(R Z6734 u68 68),(R u1 Z3 1)⟩,⟨Z1186,(R (R Z4677 u56 56) u120 120),Z7805,Z1186⟩,⟨Z1975,(R (R Z5399 u56 56) u120 120),Z1975,Z1975⟩,⟨(R Z2676 u120 120),(R (R Z5811 u56 56) u120 120),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z244,Z3813,(R (R Z6873 u64 64) u68 68),Z244⟩,⟨(R u92 (R u76 Z1451 76) 92),Z5112,(R u92 (R u76 Z1451 76) 92),(R u92 (R u76 Z1451 76) 92)⟩,⟨Z2198,(R (R Z5499 u56 56) u120 120),Z2198,Z2198⟩,⟨Z2953,(R (R Z6002 u68 68) u108 108),Z2953,Z2953⟩⟩,⟨⟨Z525,Z4220,(R (R Z7265 u74 74) u108 108),Z525⟩,⟨(R u29 Z1569 29),Z5209,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2337 45),Z5601,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3054,(R Z6256 u75 75),Z3054,Z3054⟩⟩,⟨⟨Z957,(R Z4523 u103 103),(R Z7566 u64 64),Z957⟩,⟨Z1821,(R (R Z5307 u56 56) u120 120),Z1821,Z1821⟩,⟨(R u113 Z2516 113),(R (R Z5713 u56 56) u120 120),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3314 u120 120),Z6582,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3651,(R (R Z6766 u68 68) u75 75),(R u65 Z27 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),(R (R Z4712 u56 56) u120 120),(R Z7842 u64 64),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u8 Z2034 8),(R (R Z5427 u56 56) u120 120),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2734,(R Z5835 u103 103),Z2734,Z2734⟩⟩,⟨⟨(R Z294 u72 72),Z3857,(R Z7000 u64 64),(R Z294 u72 72)⟩,⟨(R u29 Z1483 29),Z5137,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2241 u75 75),(R Z5524 u103 103),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z2984,Z6030,Z2984,Z2984⟩⟩,⟨⟨Z671,Z4276,(R Z7326 u75 75),Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5233,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2385 45),(R (R Z5634 u56 56) u120 120),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6366,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u24 Z990 24),Z4568,Z7625,(R u24 Z990 24)⟩,⟨Z1837,Z5327,Z1837,Z1837⟩,⟨(R u113 Z2549 113),(R (R Z5734 u56 56) u120 120),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3341,Z6616,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,(R Z6813 u68 68),(R u1 Z45 1)⟩,⟨(R Z1329 u28 28),Z5066,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u109 Z2110 109),Z5454,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2784 u120 120),(R (R Z5857 u56 56) u120 120),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z347 u72 72),Z3884,(R Z7060 u75 75),(R Z347 u72 72)⟩,⟨(R u93 Z1499 93),Z5163,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2297 45),(R (R Z5547 u56 56) u120 120),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3005,Z6092,Z3005,Z3005⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4356 u56 56) u120 120),(R (R Z7387 u64 64) u75 75),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1737,Z5257,Z1737,Z1737⟩,⟨Z2446,(R (R Z5659 u56 56) u120 120),Z2446,Z2446⟩,⟨Z3207,(R Z6424 u108 108),Z3207,Z3207⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4606 u56 56) u120 120),(R Z7752 u108 108),(R u29 Z1044 29)⟩,⟨(R u45 Z1879 45),Z5350,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2586 49),Z5758,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3451,(R (R Z6651 u64 64) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,(R (R Z6855 u64 64) u68 68),(R u65 Z126 65)⟩,⟨(R u92 Z1393 92),Z5091,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2156,(R Z5473 u103 103),Z2156,Z2156⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z5960 u68 68),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4164,Z7146,(R (R u8 Z375 8) u16 16)⟩,⟨(R u93 Z1532 93),(R (R Z5187 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2320 109),(R (R Z5573 u56 56) u120 120),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3033,Z6156,Z3033,Z3033⟩⟩,⟨⟨Z904,(R (R Z4455 u56 56) u120 120),(R Z7538 u64 64),Z904⟩,⟨Z1770,Z5284,Z1770,Z1770⟩,⟨(R u49 Z2492 49),(R Z5686 u103 103),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3260,(R Z6542 u108 108),Z3260,Z3260⟩⟩,⟨⟨Z1128,(R Z4639 u103 103),(R Z7777 u108 108),Z1128⟩,⟨Z1954,Z5375,Z1954,Z1954⟩,⟨Z2626,(R (R Z5784 u56 56) u120 120),Z2626,Z2626⟩,⟨Z3496,(R Z6700 u64 64),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3619,(R Z6740 u68 68),(R u1 Z9 1)⟩,⟨(R Z1195 u88 88),Z4684,(R Z7814 u64 64),(R Z1195 u88 88)⟩,⟨Z1987,(R (R Z5404 u56 56) u120 120),Z1987,Z1987⟩,⟨(R Z2680 u120 120),Z5815,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u8 Z258 8),Z3821,(R (R Z6877 u64 64) u68 68),(R u8 Z258 8)⟩,⟨(R u92 (R u76 Z1455 76) 92),Z5117,(R u92 (R u76 Z1455 76) 92),(R u92 (R u76 Z1455 76) 92)⟩,⟨Z2209,Z5507,Z2209,Z2209⟩,⟨Z2963,(R Z6008 u68 68),Z2963,Z2963⟩⟩,⟨⟨(R Z533 u12 12),Z4228,(R (R Z7273 u74 74) u108 108),(R Z533 u12 12)⟩,⟨(R u93 Z1590 93),Z5215,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2357 109),(R (R Z5613 u56 56) u120 120),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z6268 u75 75) u108 108),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z962,Z4536,Z7597,Z962⟩,⟨Z1825,Z5311,Z1825,Z1825⟩,⟨(R u113 Z2521 113),(R Z5717 u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3319,Z6592,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3671,(R (R (R Z6778 u64 64) u68 68) u75 75),(R u65 Z32 65)⟩,⟨(R u93 Z1281 93),(R (R Z4718 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u8 Z2043 8),(R Z5435 u103 103),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R Z2758 u56 56),Z5842,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z298,Z3868,Z7010,Z298⟩,⟨(R u93 Z1487 93),Z5141,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2247,Z5530,Z2247,Z2247⟩,⟨Z2989,Z6048,Z2989,Z2989⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4298 u56 56) u120 120),(R (R Z7355 u75 75) u108 108),(R u80 Z712 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5238,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2395 45),Z5641,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6379,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u24 Z996 24),Z4579,Z7735,(R u24 Z996 24)⟩,⟨Z1845,Z5331,Z1845,Z1845⟩,⟨(R u113 Z2553 113),(R (R Z5739 u56 56) u120 120),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3357,(R Z6627 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3729,(R Z6839 u68 68),(R (R Z87 u68 68) u74 74)⟩,⟨Z1342,Z5071,Z1342,Z1342⟩,⟨(R u109 Z2122 109),Z5458,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2801,(R (R Z5863 u56 56) u120 120),Z2801,Z2801⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z3958 u56 56) u120 120),Z7089,(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 Z1503 29),(R Z5169 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2303 45),(R Z5551 u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3011,Z6114,Z3011,Z3011⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4391 u103 103),(R (R Z7396 u64 64) u75 75),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1752,Z5262,Z1752,Z1752⟩,⟨(R (R Z2459 u16 16) u64 64),Z5666,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3232 u64 64),Z6432,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u93 Z1077 93),Z4612,Z7760,(R u93 Z1077 93)⟩,⟨(R u109 Z1906 109),(R (R Z5359 u56 56) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2590 49),(R Z5765 u103 103),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3456,Z6664,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3767,(R Z6859 u68 68),(R u8 Z147 8)⟩,⟨(R Z1412 u75 75),Z5096,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2161,Z5480,Z2161,Z2161⟩,⟨Z2893,(R (R Z5968 u68 68) u75 75),Z2893,Z2893⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R (R Z4175 u56 56) u120 120),Z7150,(R (R Z455 u74 74) u75 75)⟩,⟨(R u93 Z1536 93),Z5191,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2324 109),(R (R Z5582 u56 56) u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3041,(R Z6180 u74 74),Z3041,Z3041⟩⟩,⟨⟨Z920,Z4468,Z7542,Z920⟩,⟨Z1799,(R (R (R Z5288 u56 56) u103 103) u120 120),Z1799,Z1799⟩,⟨(R u49 Z2502 49),Z5691,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3293,Z6552,Z3293,Z3293⟩⟩,⟨⟨Z1141,(R Z4647 u103 103),(R Z7786 u64 64),Z1141⟩,⟨Z1962,Z5380,Z1962,Z1962⟩,⟨(R Z2650 u56 56),Z5788,(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3505,(R Z6713 u68 68),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3637,(R Z6745 u68 68),(R u65 Z19 65)⟩,⟨(R Z1199 u88 88),Z4692,(R Z7818 u108 108),(R Z1199 u88 88)⟩,⟨Z1994,(R (R Z5413 u56 56) u120 120),Z1994,Z1994⟩,⟨(R u49 Z2693 49),(R Z5821 u103 103),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z267,Z3830,Z6893,Z267⟩,⟨(R u92 (R u76 Z1459 76) 92),Z5125,(R u92 (R u76 Z1459 76) 92),(R u92 (R u76 Z1459 76) 92)⟩,⟨Z2215,Z5512,Z2215,Z2215⟩,⟨Z2968,(R Z6016 u68 68),Z2968,Z2968⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4239 u56 56) u120 120),(R Z7285 u74 74),(R Z537 u12 12)⟩,⟨(R u93 Z1594 93),Z5220,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2362 109),(R (R Z5621 u56 56) u120 120),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3083,(R (R Z6289 u64 64) u75 75),Z3083,Z3083⟩⟩,⟨⟨Z979,Z4543,Z7610,Z979⟩,⟨Z1829,Z5315,Z1829,Z1829⟩,⟨(R u49 Z2525 49),Z5723,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3326,(R Z6600 u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3679,(R (R Z6799 u68 68) u108 108),(R u1 Z37 1)⟩,⟨(R u93 Z1293 93),Z4724,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2077 u103 103) u120 120),Z5442,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2770,(R (R Z5847 u56 56) u120 120),Z2770,Z2770⟩⟩,⟨⟨(R u8 Z305 8),Z3876,(R Z7015 u64 64),(R u8 Z305 8)⟩,⟨(R u93 Z1491 93),Z5147,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2254,(R Z5534 u103 103),Z2254,Z2254⟩,⟨Z2993,Z6066,Z2993,Z2993⟩⟩,⟨⟨(R Z746 u16 16),Z4334,(R (R Z7369 u64 64) u75 75),(R Z746 u16 16)⟩,⟨Z1712,Z5244,Z1712,Z1712⟩,⟨(R u109 Z2409 109),(R (R Z5648 u56 56) u120 120),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3181 u64 64),(R Z6398 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1005,Z4586,Z7743,Z1005⟩,⟨(R Z1865 u108 108),Z5338,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2557 113),(R (R Z5747 u56 56) u120 120),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3413,(R Z6634 u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3738,(R Z6843 u68 68),(R u1 Z91 1)⟩,⟨(R Z1358 u74 74),Z5078,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2140,Z5462,Z2140,Z2140⟩,⟨Z2805,(R (R Z5869 u56 56) u120 120),Z2805,Z2805⟩⟩,⟨⟨(R u8 Z357 8),Z4133,Z7128,(R u8 Z357 8)⟩,⟨(R u29 Z1507 29),Z5175,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2312 45),(R Z5559 u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3018,Z6132,Z3018,Z3018⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4427,Z7496,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1756,Z5267,Z1756,Z1756⟩,⟨(R u80 Z2470 80),(R (R Z5676 u56 56) u120 120),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3242,Z6444,Z3242,Z3242⟩⟩,⟨⟨Z1095,(R Z4623 u103 103),(R Z7767 u64 64),Z1095⟩,⟨Z1934,(R Z5365 u103 103),Z1934,Z1934⟩,⟨(R u113 Z2604 113),Z5771,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3463,Z6676,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3793,(R (R Z6863 u68 68) u108 108),(R u1 Z195 1)⟩,⟨(R u92 Z1443 92),Z5101,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R (R Z2184 u74 74) u108 108),(R Z5485 u103 103),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨(R u113 Z2928 113),(R Z5980 u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z478,Z4188,(R (R Z7157 u64 64) u108 108),Z478⟩,⟨(R u29 Z1555 29),Z5196,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2329,Z5586,Z2329,Z2329⟩,⟨Z3045,(R Z6200 u74 74),Z3045,Z3045⟩⟩,⟨⟨Z927,Z4487,(R Z7546 u108 108),Z927⟩,⟨(R Z1812 u103 103),(R (R Z5294 u56 56) u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2508 113),(R (R Z5702 u56 56) u120 120),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3300,(R Z6566 u64 64),Z3300,Z3300⟩⟩,⟨⟨(R Z1145 u88 88),Z4656,(R Z7796 u64 64),(R Z1145 u88 88)⟩,⟨Z1966,(R (R Z5386 u56 56) u120 120),Z1966,Z1966⟩,⟨(R Z2654 u56 56),(R Z5794 u103 103),(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3564,(R Z6722 u68 68),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R (R (R Z6757 u68 68) u74 74) u108 108),(R u65 Z23 65)⟩,⟨(R u24 Z1206 24),Z4702,(R (R Z7831 u64 64) u108 108),(R u24 Z1206 24)⟩,⟨Z2002,Z5417,Z2002,Z2002⟩,⟨(R u113 Z2719 113),(R (R (R Z5828 u56 56) u103 103) u120 120),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z290,Z3852,(R Z6909 u74 74),Z290⟩,⟨(R u29 Z1472 29),Z5133,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2237 u75 75) u108 108),(R (R Z5517 u56 56) u120 120),(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨Z2978,(R Z6024 u68 68),Z2978,Z2978⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4247,(R (R Z7313 u75 75) u108 108),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u92 (R u80 Z1638 80) 92),Z5226,(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,⟨Z2381,(R Z5629 u103 103),Z2381,Z2381⟩,⟨(R u92 Z3091 92),Z6350,(R u92 Z3091 92),(R u92 Z3091 92)⟩⟩,⟨⟨Z985,Z4554,(R (R Z7617 u64 64) u108 108),Z985⟩,⟨Z1833,(R (R Z5323 u56 56) u120 120),Z1833,Z1833⟩,⟨(R u49 Z2529 49),(R Z5729 u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3333,Z6608,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R (R Z6805 u64 64) u68 68),(R u1 Z41 1)⟩,⟨Z1315,Z5058,Z1315,Z1315⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z5450 u56 56) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2780,Z5851,Z2780,Z2780⟩⟩,⟨⟨Z318,Z3880,Z7029,Z318⟩,⟨(R u93 Z1495 93),Z5158,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2265 u12 12),Z5539,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z2997,Z6080,Z2997,Z2997⟩⟩,⟨⟨(R u80 Z759 80),Z4343,(R (R Z7378 u75 75) u108 108),(R u80 Z759 80)⟩,⟨Z1733,Z5249,Z1733,Z1733⟩,⟨(R u109 Z2421 109),Z5654,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3197,Z6414,Z3197,Z3197⟩⟩,⟨⟨(R u92 Z1024 92),Z4595,(R Z7747 u64 64),(R u92 Z1024 92)⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z5344 u103 103),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u49 Z2576 49),Z5751,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3424,(R Z6644 u108 108),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3758,(R (R Z6849 u68 68) u108 108),(R u1 Z101 1)⟩,⟨(R Z1382 u28 28),Z5085,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2150,(R (R Z5469 u56 56) u120 120),Z2150,Z2150⟩,⟨Z2828,Z5883,Z2828,Z2828⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4152,(R Z7136 u64 64),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u93 Z1527 93),Z5180,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2316 109),(R Z5564 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3028,(R Z6142 u108 108),Z3028,Z3028⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4447,Z7526,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1761,Z5278,Z1761,Z1761⟩,⟨(R u80 Z2481 80),(R Z5680 u103 103),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3246,Z6537,Z3246,Z3246⟩⟩,⟨⟨(R u24 Z1108 24),(R Z4632 u103 103),Z7772,(R u24 Z1108 24)⟩,⟨Z1943,Z5371,Z1943,Z1943⟩,⟨(R u113 Z2614 113),Z5776,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3488,(R Z6687 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3799,(R (R Z6867 u68 68) u108 108),(R u65 Z227 65)⟩,⟨(R u92 (R u76 Z1447 76) 92),Z5105,(R u92 (R u76 Z1447 76) 92),(R u92 (R u76 Z1447 76) 92)⟩,⟨(R (R Z2188 u74 74) u108 108),Z5491,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z2942,(R Z5996 u68 68),Z2942,Z2942⟩⟩,⟨⟨(R Z482 u12 12),Z4211,(R (R (R Z7187 u64 64) u74 74) u75 75),(R Z482 u12 12)⟩,⟨(R u29 Z1565 29),Z5205,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2333 45),Z5596,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3049,(R Z6212 u74 74),Z3049,Z3049⟩⟩,⟨⟨Z933,(R (R Z4500 u56 56) u120 120),Z7552,Z933⟩,⟨(R Z1817 u103 103),Z5300,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2512 113),Z5708,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3309,Z6572,Z3309,Z3309⟩⟩,⟨⟨(R u24 Z1154 24),Z4664,(R Z7800 u108 108),(R u24 Z1154 24)⟩,⟨Z1971,(R Z5394 u103 103),Z1971,Z1971⟩,⟨Z2669,Z5801,Z2669,Z2669⟩,⟨Z3575,(R Z6726 u68 68),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,(R Z6735 u68 68),(R u1 Z5 1)⟩,⟨Z1190,(R (R Z4679 u56 56) u120 120),Z7806,Z1190⟩,⟨Z1976,Z5400,Z1976,Z1976⟩,⟨(R Z2677 u120 120),(R (R Z5812 u56 56) u120 120),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z247,Z3816,(R Z6874 u68 68),Z247⟩,⟨(R u92 Z1452 92),Z5113,(R u92 Z1452 92),(R u92 Z1452 92)⟩,⟨Z2199,(R (R Z5503 u56 56) u120 120),Z2199,Z2199⟩,⟨Z2958,(R (R Z6003 u68 68) u108 108),Z2958,Z2958⟩⟩,⟨⟨Z529,(R Z4223 u103 103),(R Z7266 u74 74),Z529⟩,⟨(R u93 Z1581 93),Z5211,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2338 45),(R (R Z5604 u56 56) u120 120),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3055,(R Z6258 u75 75),Z3055,Z3055⟩⟩,⟨⟨Z958,Z4525,Z7589,Z958⟩,⟨Z1822,(R (R Z5308 u56 56) u120 120),Z1822,Z1822⟩,⟨(R u113 Z2517 113),Z5714,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3315 u120 120),Z6584,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3656,(R (R Z6771 u68 68) u75 75),(R u65 Z28 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R (R Z4714 u56 56) u120 120),Z7844,(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2035,Z5428,Z2035,Z2035⟩,⟨Z2742,(R Z5836 u103 103),Z2742,Z2742⟩⟩,⟨⟨(R Z295 u72 72),Z3860,Z7001,(R Z295 u72 72)⟩,⟨(R u93 Z1484 93),Z5138,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2243,Z5525,Z2243,Z2243⟩,⟨Z2985,(R Z6034 u74 74),Z2985,Z2985⟩⟩,⟨⟨(R Z693 u16 16),Z4278,(R Z7328 u75 75),(R Z693 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5235,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2386 45),Z5636,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6370,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z992,(R (R Z4575 u56 56) u120 120),(R Z7632 u64 64),Z992⟩,⟨Z1838,Z5328,Z1838,Z1838⟩,⟨(R u113 Z2550 113),Z5735,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3351,Z6620,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3724,(R Z6815 u68 68),(R u65 Z67 65)⟩,⟨(R Z1330 u28 28),Z5067,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2115 109),Z5455,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2785,(R (R Z5858 u56 56) u120 120),Z2785,Z2785⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3885,(R Z7064 u75 75),(R (R Z348 u72 72) u103 103)⟩,⟨Z1500,Z5164,Z1500,Z1500⟩,⟨(R u45 Z2298 45),Z5548,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3006,Z6096,Z3006,Z3006⟩⟩,⟨⟨(R u80 Z813 80),Z4365,(R Z7390 u75 75),(R u80 Z813 80)⟩,⟨Z1749,Z5259,Z1749,Z1749⟩,⟨(R Z2456 u64 64),Z5660,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3208,Z6426,Z3208,Z3208⟩⟩,⟨⟨Z1065,(R (R Z4607 u56 56) u120 120),(R (R Z7753 u64 64) u108 108),Z1065⟩,⟨(R u45 Z1885 45),Z5351,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u49 Z2587 49),Z5760,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3452,(R (R Z6652 u64 64) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R (R Z6856 u68 68) u108 108),(R u65 Z127 65)⟩,⟨(R u92 Z1395 92),Z5093,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2157,Z5475,Z2157,Z2157⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z5962 u68 68) u74 74),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z406,Z4168,Z7147,Z406⟩,⟨(R u93 Z1533 93),(R (R Z5188 u56 56) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2321 109),Z5574,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3035,Z6160,Z3035,Z3035⟩⟩,⟨⟨Z906,(R (R Z4456 u56 56) u120 120),(R Z7539 u108 108),Z906⟩,⟨Z1786,(R Z5285 u103 103),Z1786,Z1786⟩,⟨(R u49 Z2493 49),Z5688,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3261,(R Z6544 u108 108),Z3261,Z3261⟩⟩,⟨⟨Z1131,(R Z4640 u103 103),(R Z7778 u108 108),Z1131⟩,⟨Z1956,Z5376,Z1956,Z1956⟩,⟨Z2628,(R (R Z5785 u56 56) u120 120),Z2628,Z2628⟩,⟨Z3498,Z6704,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R (R Z6741 u68 68) u108 108),(R u1 Z15 1)⟩,⟨(R Z1196 u88 88),Z4687,Z7815,(R Z1196 u88 88)⟩,⟨Z1989,Z5405,Z1989,Z1989⟩,⟨(R u49 Z2682 49),Z5816,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3823,(R (R Z6882 u64 64) u68 68),(R u8 Z261 8)⟩,⟨(R u92 (R u76 Z1456 76) 92),Z5121,(R u92 (R u76 Z1456 76) 92),(R u92 (R u76 Z1456 76) 92)⟩,⟨Z2210,Z5508,Z2210,Z2210⟩,⟨Z2964,(R Z6010 u68 68),Z2964,Z2964⟩⟩,⟨⟨(R Z534 u12 12),Z4231,(R (R (R Z7277 u64 64) u74 74) u108 108),(R Z534 u12 12)⟩,⟨(R u93 Z1591 93),Z5216,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2358 109),Z5616,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3079,(R Z6272 u75 75),Z3079,Z3079⟩⟩,⟨⟨Z967,(R (R Z4538 u56 56) u120 120),(R Z7598 u108 108),Z967⟩,⟨Z1826,Z5312,Z1826,Z1826⟩,⟨Z2522,Z5718,Z2522,Z2522⟩,⟨Z3320,Z6596,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3672,(R Z6793 u68 68),(R u65 Z34 65)⟩,⟨(R u93 Z1286 93),(R (R Z4719 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u8 Z2045 8),Z5437,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R Z2760 u56 56),(R (R Z5843 u56 56) u120 120),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R Z299 u72 72),Z3873,Z7011,(R Z299 u72 72)⟩,⟨(R u93 Z1488 93),(R (R Z5144 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2248,Z5531,Z2248,Z2248⟩,⟨Z2990,Z6050,Z2990,Z2990⟩⟩,⟨⟨(R Z722 u74 74),(R (R Z4299 u56 56) u120 120),(R Z7357 u75 75),(R Z722 u74 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5239 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2396 45),(R (R Z5643 u56 56) u120 120),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6380,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z999,Z4580,(R Z7740 u64 64),Z999⟩,⟨Z1847,(R Z5332 u103 103),Z1847,Z1847⟩,⟨(R u113 Z2554 113),Z5740,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3359,(R Z6628 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,Z3732,(R Z6840 u68 68),Z88⟩,⟨(R u92 Z1344 92),Z5072,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u109 Z2128 109),Z5459,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2802,(R (R Z5864 u56 56) u120 120),Z2802,Z2802⟩⟩,⟨⟨(R Z352 u103 103),Z4124,Z7099,(R Z352 u103 103)⟩,⟨(R u29 Z1504 29),(R Z5170 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2304 45),(R (R Z5555 u56 56) u120 120),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3012,Z6118,Z3012,Z3012⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R Z4392 u103 103),(R (R Z7397 u64 64) u75 75),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1753,(R (R Z5264 u56 56) u120 120),Z1753,Z1753⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z5668 u56 56) u120 120),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3233 u64 64),Z6434,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u93 Z1082 93),Z4615,Z7761,(R u93 Z1082 93)⟩,⟨(R u109 Z1917 109),Z5360,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2591 49),(R Z5766 u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3458,Z6668,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3769,(R Z6860 u68 68),(R u8 Z160 8)⟩,⟨(R u92 Z1440 92),(R (R Z5098 u56 56) u120 120),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨Z2170,(R Z5481 u103 103),Z2170,Z2170⟩,⟨(R u49 Z2895 49),(R Z5974 u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z465,(R (R Z4176 u56 56) u120 120),(R Z7151 u64 64),Z465⟩,⟨Z1552,Z5192,Z1552,Z1552⟩,⟨(R u109 Z2325 109),(R (R Z5583 u56 56) u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3042,(R Z6184 u74 74),Z3042,Z3042⟩⟩,⟨⟨Z921,Z4476,Z7543,Z921⟩,⟨Z1800,(R Z5289 u103 103),Z1800,Z1800⟩,⟨(R u49 Z2505 49),Z5692,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3294,Z6556,Z3294,Z3294⟩⟩,⟨⟨(R Z1142 u88 88),(R Z4648 u103 103),Z7789,(R Z1142 u88 88)⟩,⟨Z1963,Z5381,Z1963,Z1963⟩,⟨(R Z2651 u56 56),(R Z5789 u103 103),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3506,(R Z6717 u68 68),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,(R Z6746 u68 68),(R u65 Z20 65)⟩,⟨Z1200,(R (R Z4694 u56 56) u120 120),(R (R Z7822 u64 64) u108 108),Z1200⟩,⟨Z1996,(R (R Z5414 u56 56) u120 120),Z1996,Z1996⟩,⟨(R u113 Z2708 113),(R Z5822 u103 103),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z281,Z3843,(R Z6894 u108 108),Z281⟩,⟨(R u92 Z1461 92),Z5127,(R u92 Z1461 92),(R u92 Z1461 92)⟩,⟨Z2229,(R Z5513 u103 103),Z2229,Z2229⟩,⟨Z2970,(R Z6018 u68 68),Z2970,Z2970⟩⟩,⟨⟨Z618,(R (R Z4240 u56 56) u120 120),(R (R Z7292 u64 64) u74 74),Z618⟩,⟨(R u93 Z1595 93),Z5221,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2363 109),Z5624,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u92 Z3085 92),(R (R Z6290 u64 64) u75 75),(R u92 Z3085 92),(R u92 Z3085 92)⟩⟩,⟨⟨Z980,Z4545,(R Z7611 u64 64),Z980⟩,⟨Z1830,Z5316,Z1830,Z1830⟩,⟨(R u49 Z2526 49),Z5724,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3327,(R Z6602 u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3680,(R Z6800 u68 68),(R u1 Z38 1)⟩,⟨(R u93 Z1299 93),Z4727,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5443,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2777,(R (R Z5848 u56 56) u120 120),Z2777,Z2777⟩⟩,⟨⟨(R u8 Z308 8),Z3877,(R Z7017 u108 108),(R u8 Z308 8)⟩,⟨(R u93 Z1492 93),Z5148,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2256,Z5535,Z2256,Z2256⟩,⟨Z2994,Z6068,Z2994,Z2994⟩⟩,⟨⟨(R Z747 u16 16),Z4335,(R (R Z7370 u75 75) u108 108),(R Z747 u16 16)⟩,⟨Z1723,Z5245,Z1723,Z1723⟩,⟨(R u109 Z2411 109),(R (R Z5649 u56 56) u120 120),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3182 u64 64),(R Z6399 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u24 Z1008 24),Z4587,Z7744,(R u24 Z1008 24)⟩,⟨(R (R Z1866 u68 68) u108 108),Z5339,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u113 Z2558 113),(R (R Z5748 u56 56) u120 120),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3417,(R Z6636 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3739,(R Z6846 u68 68),(R u1 Z92 1)⟩,⟨Z1360,Z5079,Z1360,Z1360⟩,⟨Z2144,Z5463,Z2144,Z2144⟩,⟨Z2807,(R (R Z5870 u56 56) u120 120),Z2807,Z2807⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4140,Z7129,(R u24 (R u8 Z359 8) 24)⟩,⟨(R u29 Z1508 29),Z5176,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2313 109),(R Z5561 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3021,Z6134,Z3021,Z3021⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4439 u103 103),Z7498,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1758,(R (R Z5273 u56 56) u120 120),Z1758,Z1758⟩,⟨(R u80 Z2471 80),Z5677,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3243,(R Z6448 u64 64),Z3243,Z3243⟩⟩,⟨⟨Z1102,(R Z4624 u103 103),(R Z7769 u108 108),Z1102⟩,⟨Z1936,Z5366,Z1936,Z1936⟩,⟨(R u113 Z2605 113),Z5772,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3464,Z6680,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3794,(R (R Z6864 u68 68) u108 108),(R u1 Z200 1)⟩,⟨(R u92 Z1444 92),Z5102,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R (R Z2185 u74 74) u108 108),(R Z5486 u103 103),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨(R u113 Z2933 113),(R Z5990 u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z479,Z4196,Z7165,Z479⟩,⟨(R u29 Z1556 29),Z5197,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2330 45),Z5589,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3046,(R Z6202 u74 74),Z3046,Z3046⟩⟩,⟨⟨Z929,Z4491,(R Z7547 u108 108),Z929⟩,⟨(R Z1813 u103 103),Z5295,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2509 113),(R (R Z5703 u56 56) u120 120),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3302,(R Z6567 u64 64),Z3302,Z3302⟩⟩,⟨⟨Z1146,(R (R Z4659 u56 56) u120 120),(R Z7797 u108 108),Z1146⟩,⟨Z1967,Z5388,Z1967,Z1967⟩,⟨Z2662,(R Z5795 u103 103),Z2662,Z2662⟩,⟨Z3566,(R Z6723 u68 68),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3645,(R (R Z6758 u68 68) u74 74),(R u65 Z24 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z4704,(R (R Z7832 u64 64) u108 108),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z2003,Z5420,Z2003,Z2003⟩,⟨(R u113 Z2720 113),(R (R (R Z5832 u56 56) u103 103) u120 120),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z291,Z3853,Z6951,Z291⟩,⟨(R u29 Z1473 29),(R (R Z5134 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2238 u75 75) u108 108),Z5520,(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨Z2979,(R (R Z6026 u64 64) u68 68),Z2979,Z2979⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4251,(R Z7314 u75 75),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u80 Z1642 80),Z5230,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2382,(R Z5630 u103 103),Z2382,Z2382⟩,⟨(R u92 Z3093 92),Z6352,(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨Z986,(R Z4559 u103 103),Z7618,Z986⟩,⟨Z1834,Z5324,Z1834,Z1834⟩,⟨(R u49 Z2530 49),(R Z5730 u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3335,Z6610,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R Z6810 u68 68),(R u1 Z42 1)⟩,⟨Z1317,Z5060,Z1317,Z1317⟩,⟨(R (R Z2082 u72 72) u120 120),Z5451,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R Z2781 u120 120),Z5852,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z320,Z3881,(R Z7036 u64 64),Z320⟩,⟨(R u93 Z1496 93),Z5159,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2266 u12 12),Z5541,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z2998,Z6082,Z2998,Z2998⟩⟩,⟨⟨(R Z776 u75 75),Z4345,(R (R Z7381 u75 75) u108 108),(R Z776 u75 75)⟩,⟨Z1734,(R (R Z5254 u56 56) u120 120),Z1734,Z1734⟩,⟨(R u109 Z2424 109),(R Z5655 u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3199,Z6416,Z3199,Z3199⟩⟩,⟨⟨(R u92 Z1030 92),Z4596,(R Z7748 u108 108),(R u92 Z1030 92)⟩,⟨(R (R Z1870 u68 68) u108 108),Z5345,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u49 Z2577 49),Z5752,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3427,(R Z6646 u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3759,(R Z6850 u68 68),(R u1 Z102 1)⟩,⟨(R Z1383 u28 28),Z5086,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2151,Z5470,Z2151,Z2151⟩,⟨Z2831,(R Z5954 u68 68),Z2831,Z2831⟩⟩,⟨⟨(R u8 Z366 8),Z4155,Z7137,(R u8 Z366 8)⟩,⟨(R u93 Z1528 93),(R (R Z5183 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2317 109),(R (R Z5568 u56 56) u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3030,Z6146,Z3030,Z3030⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4448,Z7531,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1762,(R (R Z5281 u56 56) u120 120),Z1762,Z1762⟩,⟨(R Z2482 u108 108),(R (R (R Z5683 u56 56) u103 103) u120 120),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3254,Z6538,Z3254,Z3254⟩⟩,⟨⟨(R u24 Z1111 24),(R (R (R Z4634 u56 56) u103 103) u120 120),Z7774,(R u24 Z1111 24)⟩,⟨Z1946,Z5372,Z1946,Z1946⟩,⟨(R u113 Z2615 113),Z5778,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3489,(R Z6688 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3800,(R (R (R Z6868 u64 64) u68 68) u108 108),(R u65 Z232 65)⟩,⟨(R u92 Z1448 92),Z5108,(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨Z2189,(R (R Z5495 u56 56) u120 120),Z2189,Z2189⟩,⟨Z2946,(R Z5998 u68 68),Z2946,Z2946⟩⟩,⟨⟨(R Z483 u12 12),Z4215,(R Z7207 u74 74),(R Z483 u12 12)⟩,⟨(R u29 Z1566 29),Z5206,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2334 45),Z5598,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3050,(R Z6216 u74 74),Z3050,Z3050⟩⟩,⟨⟨Z934,Z4511,Z7555,Z934⟩,⟨Z1818,Z5301,Z1818,Z1818⟩,⟨(R u113 Z2513 113),(R Z5709 u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3311 u120 120),(R Z6574 u108 108),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R u24 Z1155 24),Z4668,(R Z7801 u108 108),(R u24 Z1155 24)⟩,⟨Z1972,(R Z5395 u103 103),Z1972,Z1972⟩,⟨Z2670,(R (R Z5803 u56 56) u120 120),Z2670,Z2670⟩,⟨Z3589,(R (R Z6730 u64 64) u68 68),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3616,(R Z6738 u68 68),(R u1 Z6 1)⟩,⟨Z1193,(R (R Z4680 u56 56) u120 120),(R Z7807 u64 64),Z1193⟩,⟨Z1983,Z5401,Z1983,Z1983⟩,⟨Z2678,(R (R Z5813 u56 56) u120 120),Z2678,Z2678⟩⟩,⟨⟨(R u8 Z249 8),Z3818,(R Z6875 u68 68),(R u8 Z249 8)⟩,⟨(R u92 (R u76 Z1453 76) 92),Z5114,(R u92 (R u76 Z1453 76) 92),(R u92 (R u76 Z1453 76) 92)⟩,⟨Z2204,(R (R Z5504 u56 56) u120 120),Z2204,Z2204⟩,⟨Z2959,(R (R Z6004 u68 68) u108 108),Z2959,Z2959⟩⟩,⟨⟨Z530,(R Z4224 u103 103),(R Z7270 u74 74),Z530⟩,⟨(R u93 Z1582 93),Z5212,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2339 45),Z5606,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3060,(R Z6260 u75 75),Z3060,Z3060⟩⟩,⟨⟨Z959,Z4527,(R Z7590 u108 108),Z959⟩,⟨Z1823,(R (R Z5309 u56 56) u120 120),Z1823,Z1823⟩,⟨(R u113 Z2518 113),Z5715,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3316 u120 120),Z6586,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3665,(R (R Z6773 u68 68) u75 75),(R u65 Z29 65)⟩,⟨(R u24 (R u8 Z1218 8) 24),(R (R Z4715 u56 56) u120 120),Z7846,(R u24 (R u8 Z1218 8) 24)⟩,⟨(R u8 Z2037 8),Z5432,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2754,(R Z5837 u103 103),Z2754,Z2754⟩⟩,⟨⟨(R Z296 u72 72),Z3861,(R Z7008 u64 64),(R Z296 u72 72)⟩,⟨(R u93 Z1485 93),Z5139,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2244,(R (R Z5528 u56 56) u120 120),Z2244,Z2244⟩,⟨Z2986,(R Z6036 u74 74),Z2986,Z2986⟩⟩,⟨⟨(R Z694 u16 16),Z4288,(R (R Z7331 u64 64) u75 75),(R Z694 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5236,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2393 45),Z5637,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6372,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z993,(R (R Z4576 u56 56) u120 120),Z7733,Z993⟩,⟨Z1840,Z5329,Z1840,Z1840⟩,⟨(R u113 Z2551 113),Z5736,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3352,Z6624,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3725,(R Z6816 u68 68),(R u65 Z68 65)⟩,⟨(R u92 Z1335 92),(R (R Z5069 u56 56) u120 120),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u109 Z2116 109),(R Z5456 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2786 u120 120),(R (R Z5859 u56 56) u120 120),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3886,Z7082,(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1501 29),(R Z5165 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2299 45),Z5549,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3007,(R Z6098 u64 64),Z3007,Z3007⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4379,(R (R Z7391 u64 64) u75 75),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1750,(R Z5260 u103 103),Z1750,Z1750⟩,⟨(R Z2457 u16 16),Z5661,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3209,Z6428,Z3209,Z3209⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4608 u56 56) u120 120),Z7754,(R u93 Z1070 93)⟩,⟨Z1894,Z5352,Z1894,Z1894⟩,⟨(R u49 Z2588 49),(R Z5761 u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3454,Z6656,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3764,(R Z6857 u68 68),(R u65 Z130 65)⟩,⟨Z1401,(R Z5094 u103 103),Z1401,Z1401⟩,⟨Z2158,(R (R Z5477 u56 56) u120 120),Z2158,Z2158⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z5964 u68 68) u74 74),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4172,Z7148,(R u1 Z408 1)⟩,⟨(R u93 Z1534 93),(R (R Z5189 u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2322 109),(R (R Z5577 u56 56) u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3037,(R Z6166 u64 64),Z3037,Z3037⟩⟩,⟨⟨Z907,Z4463,Z7540,Z907⟩,⟨Z1788,(R Z5286 u103 103),Z1788,Z1788⟩,⟨(R u49 Z2494 49),(R (R Z5689 u56 56) u120 120),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3263,Z6548,Z3263,Z3263⟩⟩,⟨⟨Z1138,(R Z4643 u103 103),(R Z7780 u108 108),Z1138⟩,⟨Z1957,(R (R Z5378 u56 56) u120 120),Z1957,Z1957⟩,⟨Z2648,Z5786,Z2648,Z2648⟩,⟨Z3500,(R Z6708 u64 64),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3632,(R Z6742 u68 68),(R u1 Z16 1)⟩,⟨(R Z1197 u88 88),Z4688,(R Z7816 u64 64),(R Z1197 u88 88)⟩,⟨Z1990,(R (R Z5408 u56 56) u120 120),Z1990,Z1990⟩,⟨(R u49 Z2687 49),(R (R (R Z5819 u56 56) u103 103) u120 120),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3824,(R (R Z6883 u64 64) u68 68),(R u8 Z262 8)⟩,⟨(R u92 Z1457 92),Z5122,(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨Z2211,Z5510,Z2211,Z2211⟩,⟨Z2965,(R Z6012 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R Z535 u12 12),Z4232,(R Z7278 u74 74),(R Z535 u12 12)⟩,⟨(R u93 Z1592 93),(R (R Z5218 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2360 109),(R Z5617 u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3080,(R Z6274 u75 75),Z3080,Z3080⟩⟩,⟨⟨Z968,(R (R Z4539 u56 56) u120 120),(R Z7605 u108 108),Z968⟩,⟨Z1827,Z5313,Z1827,Z1827⟩,⟨(R u49 Z2523 49),(R (R Z5721 u56 56) u120 120),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3323,(R Z6598 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3675,(R Z6797 u68 68),Z35⟩,⟨(R u93 Z1287 93),(R (R Z4720 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u8 Z2048 8),(R (R Z5439 u56 56) u120 120),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2768,Z5844,Z2768,Z2768⟩⟩,⟨⟨Z300,Z3874,Z7013,Z300⟩,⟨(R u93 Z1489 93),Z5145,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2250,Z5532,Z2250,Z2250⟩,⟨Z2991,Z6052,Z2991,Z2991⟩⟩,⟨⟨Z724,(R (R Z4300 u56 56) u120 120),(R (R Z7361 u64 64) u75 75),Z724⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5240,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2397 45),Z5644,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3158,Z6384,Z3158,Z3158⟩⟩,⟨⟨(R u24 Z1001 24),Z4583,(R Z7741 u108 108),(R u24 Z1001 24)⟩,⟨Z1850,Z5333,Z1850,Z1850⟩,⟨(R u113 Z2555 113),Z5742,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3395,(R Z6630 u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3733,(R (R Z6841 u68 68) u108 108),(R u1 Z89 1)⟩,⟨(R u92 Z1346 92),Z5073,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2133,(R (R Z5460 u56 56) u120 120),Z2133,Z2133⟩,⟨Z2803,(R (R Z5865 u56 56) u120 120),Z2803,Z2803⟩⟩,⟨⟨(R u8 Z354 8),Z4126,Z7101,(R u8 Z354 8)⟩,⟨(R u29 Z1505 29),(R Z5171 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2305 45),Z5556,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3016,Z6120,Z3016,Z3016⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4406 u56 56) u120 120),Z7493,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1754,Z5265,Z1754,Z1754⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z5672 u103 103),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R Z3234 u64 64),Z6436,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u93 Z1083 93),Z4619,(R Z7762 u64 64),(R u93 Z1083 93)⟩,⟨(R Z1920 u103 103),Z5361,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2602 113),Z5768,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3460,(R Z6670 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3771,(R Z6861 u68 68),(R Z165 u12 12)⟩,⟨(R u92 Z1441 92),Z5099,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨Z2179,(R Z5482 u103 103),Z2179,Z2179⟩,⟨(R u113 Z2921 113),(R Z5976 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z466,Z4180,(R Z7152 u108 108),Z466⟩,⟨Z1553,Z5193,Z1553,Z1553⟩,⟨(R u109 Z2326 109),Z5584,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3043,(R Z6194 u74 74),Z3043,Z3043⟩⟩,⟨⟨Z922,Z4479,Z7544,Z922⟩,⟨Z1801,(R Z5290 u103 103),Z1801,Z1801⟩,⟨(R u113 Z2506 113),(R (R Z5694 u56 56) u120 120),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3296,Z6560,Z3296,Z3296⟩⟩,⟨⟨(R Z1143 u88 88),Z4651,(R Z7790 u64 64),(R Z1143 u88 88)⟩,⟨Z1964,(R Z5382 u103 103),Z1964,Z1964⟩,⟨Z2652,(R (R (R Z5792 u56 56) u103 103) u120 120),Z2652,Z2652⟩,⟨Z3521,(R Z6718 u68 68),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R (R Z6747 u64 64) u68 68),(R u65 Z21 65)⟩,⟨(R u24 Z1203 24),(R (R Z4695 u56 56) u120 120),(R Z7825 u108 108),(R u24 Z1203 24)⟩,⟨Z1999,Z5415,Z1999,Z1999⟩,⟨(R u113 Z2713 113),(R (R (R Z5824 u56 56) u103 103) u120 120),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z282,Z3847,Z6898,Z282⟩,⟨(R u29 Z1468 29),Z5129,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2232,Z5514,Z2232,Z2232⟩,⟨Z2973,(R Z6020 u68 68),Z2973,Z2973⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4243,(R Z7311 u75 75),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1606,Z5222,Z1606,Z1606⟩,⟨(R u109 Z2364 109),(R Z5625 u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u92 Z3087 92),(R (R Z6291 u64 64) u75 75),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨Z981,Z4547,(R Z7612 u108 108),Z981⟩,⟨Z1831,Z5317,Z1831,Z1831⟩,⟨(R u49 Z2527 49),(R Z5725 u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3328,(R Z6604 u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3684,(R Z6801 u68 68),(R u1 Z39 1)⟩,⟨Z1304,Z4732,Z1304,Z1304⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5444,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2778,(R (R Z5849 u56 56) u120 120),Z2778,Z2778⟩⟩,⟨⟨(R u8 Z309 8),Z3878,(R (R Z7021 u64 64) u108 108),(R u8 Z309 8)⟩,⟨(R u93 Z1493 93),(R (R Z5153 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2259,Z5537,Z2259,Z2259⟩,⟨Z2995,(R Z6074 u108 108),Z2995,Z2995⟩⟩,⟨⟨(R Z748 u16 16),(R Z4339 u103 103),(R Z7375 u75 75),(R Z748 u16 16)⟩,⟨Z1729,Z5246,Z1729,Z1729⟩,⟨(R u109 Z2412 109),Z5650,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3183,(R Z6400 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u92 Z1017 92),(R Z4591 u103 103),Z7745,(R u92 Z1017 92)⟩,⟨(R Z1867 u68 68),Z5342,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2574,(R (R Z5749 u56 56) u120 120),Z2574,Z2574⟩,⟨Z3418,(R Z6640 u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3741,(R (R Z6847 u64 64) u68 68),(R u1 Z99 1)⟩,⟨Z1376,Z5081,Z1376,Z1376⟩,⟨Z2145,Z5464,Z2145,Z2145⟩,⟨(R Z2809 u56 56),(R (R Z5871 u56 56) u120 120),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u8 Z360 8),Z4144,(R Z7130 u108 108),(R u8 Z360 8)⟩,⟨(R u29 Z1509 29),Z5177,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2314 109),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3023,Z6138,Z3023,Z3023⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4440 u103 103),(R Z7500 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1759,Z5275,Z1759,Z1759⟩,⟨(R u80 Z2476 80),Z5678,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3244,Z6534,Z3244,Z3244⟩⟩,⟨⟨Z1105,(R Z4627 u103 103),Z7770,Z1105⟩,⟨Z1937,(R (R Z5369 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u113 Z2612 113),Z5773,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3465,Z6682,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3795,(R (R Z6865 u68 68) u108 108),(R u1 Z207 1)⟩,⟨(R u92 (R u76 Z1445 76) 92),Z5103,(R u92 (R u76 Z1445 76) 92),(R u92 (R u76 Z1445 76) 92)⟩,⟨(R (R Z2186 u74 74) u108 108),(R Z5487 u103 103),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨(R u113 Z2934 113),(R Z5992 u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z480 u12 12),Z4203,(R Z7171 u64 64),(R Z480 u12 12)⟩,⟨(R u29 Z1557 29),Z5201,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2331 45),(R Z5590 u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3047,(R Z6204 u74 74),Z3047,Z3047⟩⟩,⟨⟨Z931,(R (R Z4498 u56 56) u120 120),(R Z7550 u108 108),Z931⟩,⟨(R Z1814 u103 103),Z5296,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2510 113),(R (R Z5704 u56 56) u120 120),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3303,(R Z6568 u64 64),Z3303,Z3303⟩⟩,⟨⟨(R Z1147 u88 88),(R (R Z4660 u56 56) u120 120),(R Z7798 u108 108),(R Z1147 u88 88)⟩,⟨Z1968,(R Z5391 u103 103),Z1968,Z1968⟩,⟨Z2664,(R (R Z5798 u56 56) u120 120),Z2664,Z2664⟩,⟨Z3570,(R (R Z6724 u68 68) u108 108),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3647,(R (R Z6759 u68 68) u74 74),(R u65 Z25 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),(R (R Z4709 u56 56) u120 120),Z7835,(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2030,Z5421,Z2030,Z2030⟩,⟨(R u113 Z2726 113),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z292,Z3854,Z6965,Z292⟩,⟨(R u29 Z1475 29),Z5135,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2239 u75 75) u108 108),Z5521,(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨Z2982,(R (R Z6027 u64 64) u68 68),Z2982,Z2982⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4252,(R Z7318 u75 75),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u92 (R u80 Z1644 80) 92),(R (R Z5231 u56 56) u120 120),(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,⟨(R u45 Z2383 45),(R Z5631 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u92 Z3096 92),Z6362,(R u92 Z3096 92),(R u92 Z3096 92)⟩⟩,⟨⟨Z988,Z4564,Z7621,Z988⟩,⟨Z1835,Z5325,Z1835,Z1835⟩,⟨(R u49 Z2531 49),(R Z5731 u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3337,Z6612,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3715,(R (R Z6811 u68 68) u108 108),(R u1 Z43 1)⟩,⟨Z1326,Z5061,Z1326,Z1326⟩,⟨Z2083,Z5452,Z2083,Z2083⟩,⟨(R Z2782 u120 120),(R (R Z5853 u56 56) u120 120),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z340,Z3882,(R Z7045 u74 74),Z340⟩,⟨(R u93 Z1497 93),(R (R Z5161 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2267 u12 12),Z5542,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z2999,Z6084,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R (R Z4354 u56 56) u120 120),(R (R (R Z7382 u64 64) u75 75) u108 108),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1735,Z5255,Z1735,Z1735⟩,⟨(R Z2433 u103 103),Z5656,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3205,Z6418,Z3205,Z3205⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z4600,(R Z7749 u108 108),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1871,(R (R Z5348 u56 56) u120 120),Z1871,Z1871⟩,⟨(R u49 Z2578 49),Z5754,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3428,(R Z6648 u108 108),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3760,(R Z6851 u68 68),(R u1 Z103 1)⟩,⟨(R u92 Z1388 92),Z5089,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2152,Z5471,Z2152,Z2152⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z5956 u68 68),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4156,(R Z7138 u108 108),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u93 Z1530 93),Z5184,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2318 109),Z5569,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3031,Z6150,Z3031,Z3031⟩⟩,⟨⟨Z883,Z4452,(R Z7532 u108 108),Z883⟩,⟨Z1763,Z5282,Z1763,Z1763⟩,⟨(R u49 Z2490 49),(R Z5684 u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3258,Z6539,Z3258,Z3258⟩⟩,⟨⟨Z1114,(R (R (R Z4635 u56 56) u103 103) u120 120),(R Z7775 u64 64),Z1114⟩,⟨Z1948,Z5373,Z1948,Z1948⟩,⟨(R u113 Z2616 113),(R (R Z5779 u56 56) u120 120),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3493,Z6692,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3810,(R Z6869 u68 68),(R u65 Z233 65)⟩,⟨(R u92 (R u76 Z1449 76) 92),Z5109,(R u92 (R u76 Z1449 76) 92),(R u92 (R u76 Z1449 76) 92)⟩,⟨Z2192,Z5496,Z2192,Z2192⟩,⟨Z2947,(R Z6000 u68 68),Z2947,Z2947⟩⟩,⟨⟨(R Z485 u12 12),Z4216,(R Z7249 u74 74),(R Z485 u12 12)⟩,⟨(R u29 Z1567 29),Z5207,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2335 45),Z5599,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3051,(R Z6224 u74 74),Z3051,Z3051⟩⟩,⟨⟨Z936,Z4515,(R Z7556 u64 64),Z936⟩,⟨Z1819,(R (R Z5303 u56 56) u120 120),Z1819,Z1819⟩,⟨(R u113 Z2514 113),Z5710,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3312 u120 120),(R Z6576 u108 108),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R u24 Z1158 24),Z4671,(R (R Z7802 u64 64) u108 108),(R u24 Z1158 24)⟩,⟨Z1973,(R Z5396 u103 103),Z1973,Z1973⟩,⟨Z2674,Z5805,Z2674,Z2674⟩,⟨Z3591,(R (R Z6731 u68 68) u74 74),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3618,(R Z6739 u68 68),(R u1 Z7 1)⟩,⟨Z1194,Z4683,Z7810,Z1194⟩,⟨Z1984,Z5402,Z1984,Z1984⟩,⟨(R Z2679 u120 120),Z5814,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u8 Z250 8),Z3820,(R Z6876 u68 68),(R u8 Z250 8)⟩,⟨(R u92 Z1454 92),Z5116,(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨Z2205,(R (R Z5505 u56 56) u120 120),Z2205,Z2205⟩,⟨Z2962,(R Z6006 u68 68),Z2962,Z2962⟩⟩,⟨⟨Z531,Z4227,(R (R Z7271 u64 64) u74 74),Z531⟩,⟨(R u93 Z1583 93),(R Z5214 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2356 109),Z5607,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3066,(R Z6264 u75 75),Z3066,Z3066⟩⟩,⟨⟨Z960,Z4531,Z7592,Z960⟩,⟨Z1824,Z5310,Z1824,Z1824⟩,⟨(R u113 Z2519 113),Z5716,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3318,Z6588,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3668,(R (R Z6774 u68 68) u75 75),(R u65 Z30 65)⟩,⟨(R u29 Z1255 29),(R (R Z4716 u56 56) u120 120),(R Z7852 u64 64),(R u29 Z1255 29)⟩,⟨(R u8 Z2039 8),Z5433,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R Z2757 u56 56),Z5840,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z297 u72 72),Z3866,(R Z7009 u108 108),(R Z297 u72 72)⟩,⟨(R u93 Z1486 93),(R Z5140 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2245,Z5529,Z2245,Z2245⟩,⟨Z2988,(R Z6038 u75 75),Z2988,Z2988⟩⟩,⟨⟨(R Z695 u16 16),Z4292,(R Z7354 u75 75),(R Z695 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5237,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2394 45),(R (R Z5639 u56 56) u120 120),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6378,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u24 Z995 24),Z4578,(R Z7734 u108 108),(R u24 Z995 24)⟩,⟨Z1843,Z5330,Z1843,Z1843⟩,⟨(R u113 Z2552 113),Z5737,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3355,(R Z6626 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3726,(R (R Z6817 u64 64) u68 68),(R u65 Z71 65)⟩,⟨(R u92 Z1337 92),Z5070,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u109 Z2121 109),Z5457,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2787,Z5861,Z2787,Z2787⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3946,Z7087,(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1502 29),(R (R (R Z5168 u56 56) u103 103) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2302 45),Z5550,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3009,(R Z6102 u74 74),Z3009,Z3009⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4387,(R (R Z7394 u64 64) u75 75),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1751,Z5261,Z1751,Z1751⟩,⟨(R (R Z2458 u16 16) u64 64),Z5662,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3211,Z6430,Z3211,Z3211⟩⟩,⟨⟨(R u93 Z1076 93),Z4611,(R Z7758 u64 64),(R u93 Z1076 93)⟩,⟨(R u109 Z1905 109),(R Z5355 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2589 49),(R (R (R Z5764 u56 56) u103 103) u120 120),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3455,Z6660,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3765,(R Z6858 u68 68),(R (R Z139 u68 68) u75 75)⟩,⟨Z1404,Z5095,Z1404,Z1404⟩,⟨Z2159,Z5478,Z2159,Z2159⟩,⟨(R Z2839 u103 103),(R (R Z5966 u68 68) u75 75),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4174 u56 56) u120 120),Z7149,(R u65 Z452 65)⟩,⟨(R u93 Z1535 93),Z5190,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2323 109),(R (R Z5581 u56 56) u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3038,(R Z6178 u74 74),Z3038,Z3038⟩⟩,⟨⟨Z908,Z4467,Z7541,Z908⟩,⟨Z1789,(R Z5287 u103 103),Z1789,Z1789⟩,⟨(R u49 Z2497 49),Z5690,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3291,Z6550,Z3291,Z3291⟩⟩,⟨⟨Z1140,(R Z4644 u103 103),(R (R Z7781 u64 64) u108 108),Z1140⟩,⟨Z1960,Z5379,Z1960,Z1960⟩,⟨(R Z2649 u56 56),Z5787,(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3503,(R Z6712 u64 64),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,(R Z6743 u68 68),(R u1 Z18 1)⟩,⟨(R Z1198 u88 88),Z4691,(R Z7817 u64 64),(R Z1198 u88 88)⟩,⟨Z1993,(R (R Z5412 u56 56) u120 120),Z1993,Z1993⟩,⟨(R u49 Z2688 49),(R Z5820 u103 103),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3825,Z6892,(R u8 Z263 8)⟩,⟨(R u92 (R u76 Z1458 76) 92),(R (R Z5123 u56 56) u120 120),(R u92 (R u76 Z1458 76) 92),(R u92 (R u76 Z1458 76) 92)⟩,⟨Z2212,Z5511,Z2212,Z2212⟩,⟨Z2967,(R Z6014 u68 68),Z2967,Z2967⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4238 u56 56) u120 120),(R (R Z7282 u64 64) u74 74),(R Z536 u12 12)⟩,⟨(R u93 Z1593 93),Z5219,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2361 109),Z5618,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u92 Z3082 92),(R Z6280 u75 75),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨Z969,(R (R Z4540 u56 56) u120 120),Z7606,Z969⟩,⟨Z1828,Z5314,Z1828,Z1828⟩,⟨(R u49 Z2524 49),Z5722,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3325,(R Z6599 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3677,(R Z6798 u68 68),(R u1 Z36 1)⟩,⟨(R u93 Z1292 93),Z4723,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2067,Z5441,Z2067,Z2067⟩,⟨Z2769,Z5846,Z2769,Z2769⟩⟩,⟨⟨(R u8 Z302 8),Z3875,Z7014,(R u8 Z302 8)⟩,⟨(R u93 Z1490 93),Z5146,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2253,Z5533,Z2253,Z2253⟩,⟨Z2992,Z6062,Z2992,Z2992⟩⟩,⟨⟨(R Z745 u16 16),Z4331,(R Z7362 u75 75),(R Z745 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5243 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2398 45),(R (R Z5647 u56 56) u120 120),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3180 u64 64),Z6396,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u24 Z1002 24),Z4584,Z7742,(R u24 Z1002 24)⟩,⟨Z1856,(R (R Z5336 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u113 Z2556 113),(R (R Z5743 u56 56) u120 120),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3412,(R Z6632 u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3735,(R Z6842 u68 68),(R u1 Z90 1)⟩,⟨(R u92 Z1348 92),Z5077,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2136,Z5461,Z2136,Z2136⟩,⟨Z2804,Z5866,Z2804,Z2804⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4131,(R Z7106 u64 64),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u29 Z1506 29),(R (R Z5174 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2306 45),Z5558,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3017,Z6130,Z3017,Z3017⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4408 u56 56) u120 120),(R Z7494 u108 108),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1755,Z5266,Z1755,Z1755⟩,⟨Z2469,Z5673,Z2469,Z2469⟩,⟨(R Z3235 u64 64),Z6440,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1091,Z4620,(R Z7765 u64 64),Z1091⟩,⟨Z1924,Z5363,Z1924,Z1924⟩,⟨(R u113 Z2603 113),(R (R Z5770 u56 56) u120 120),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3462,(R Z6672 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z194,Z3773,(R (R Z6862 u64 64) u68 68),Z194⟩,⟨(R u92 (R u76 Z1442 76) 92),Z5100,(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨(R Z2183 u108 108),(R (R (R Z5484 u56 56) u103 103) u120 120),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2927 113),(R Z5978 u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z476,Z4184,(R Z7153 u108 108),Z476⟩,⟨(R u29 Z1554 29),Z5194,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2328 109),Z5585,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3044,(R Z6196 u74 74),Z3044,Z3044⟩⟩,⟨⟨Z926,(R Z4483 u103 103),(R Z7545 u64 64),Z926⟩,⟨Z1811,Z5292,Z1811,Z1811⟩,⟨(R u113 Z2507 113),(R (R Z5698 u56 56) u120 120),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3297,Z6564,Z3297,Z3297⟩⟩,⟨⟨(R Z1144 u88 88),Z4652,(R Z7795 u64 64),(R Z1144 u88 88)⟩,⟨Z1965,Z5383,Z1965,Z1965⟩,⟨(R Z2653 u56 56),(R Z5793 u103 103),(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3524,(R Z6721 u68 68),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R (R Z6756 u68 68) u74 74),(R u65 Z22 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),(R (R Z4696 u56 56) u120 120),(R (R Z7826 u64 64) u108 108),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z2001,Z5416,Z2001,Z2001⟩,⟨(R u113 Z2714 113),(R Z5827 u103 103),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z283,Z3850,(R Z6900 u64 64),Z283⟩,⟨(R u29 Z1471 29),Z5131,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2236 u108 108),Z5515,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2975,(R Z6022 u68 68),Z2975,Z2975⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4244,(R Z7312 u75 75),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5224,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2365 109),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3089,(R (R Z6292 u64 64) u75 75),Z3089,Z3089⟩⟩,⟨⟨Z984,Z4551,(R Z7613 u108 108),Z984⟩,⟨Z1832,Z5320,Z1832,Z1832⟩,⟨(R u49 Z2528 49),(R (R (R Z5728 u56 56) u103 103) u120 120),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3331,Z6606,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3688,(R Z6803 u68 68),(R u1 Z40 1)⟩,⟨Z1307,Z5057,Z1307,Z1307⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5448,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2779,Z5850,Z2779,Z2779⟩⟩,⟨⟨(R u8 Z310 8),Z3879,(R Z7026 u64 64),(R u8 Z310 8)⟩,⟨(R u93 Z1494 93),Z5156,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2264 u12 12),(R (R Z5538 u56 56) u120 120),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z2996,(R Z6076 u108 108),Z2996,Z2996⟩⟩,⟨⟨(R u80 Z758 80),(R Z4340 u103 103),(R (R Z7376 u64 64) u75 75),(R u80 Z758 80)⟩,⟨Z1730,Z5247,Z1730,Z1730⟩,⟨(R u109 Z2420 109),Z5652,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3195,Z6412,Z3195,Z3195⟩⟩,⟨⟨Z1019,(R Z4592 u103 103),Z7746,Z1019⟩,⟨(R (R Z1868 u68 68) u108 108),Z5343,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2575,Z5750,Z2575,Z2575⟩,⟨Z3422,(R Z6643 u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,(R Z6848 u68 68),(R u1 Z100 1)⟩,⟨Z1380,(R (R Z5084 u56 56) u120 120),Z1380,Z1380⟩,⟨Z2146,(R Z5465 u103 103),Z2146,Z2146⟩,⟨(R Z2810 u56 56),Z5872,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4147,Z7131,(R u24 (R u8 Z363 8) 24)⟩,⟨(R u29 Z1510 29),(R (R Z5179 u56 56) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2315 109),(R Z5563 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3026,Z6140,Z3026,Z3026⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4442,Z7523,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1760,(R Z5277 u103 103),Z1760,Z1760⟩,⟨(R u80 Z2477 80),Z5679,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3245,Z6536,Z3245,Z3245⟩⟩,⟨⟨(R u24 Z1107 24),(R Z4628 u103 103),Z7771,(R u24 Z1107 24)⟩,⟨Z1940,Z5370,Z1940,Z1940⟩,⟨(R u113 Z2613 113),(R (R Z5775 u56 56) u120 120),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3467,Z6684,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3797,(R (R Z6866 u68 68) u108 108),(R u65 Z221 65)⟩,⟨(R u92 Z1446 92),Z5104,(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R Z2187 u74 74),(R (R Z5490 u56 56) u120 120),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u113 Z2939 113),(R Z5994 u68 68),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z481 u12 12),Z4207,(R Z7172 u64 64),(R Z481 u12 12)⟩,⟨(R u29 Z1564 29),(R (R Z5204 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2332 45),(R (R Z5594 u56 56) u120 120),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3048,(R (R Z6208 u74 74) u108 108),Z3048,Z3048⟩⟩,⟨⟨Z932,(R (R Z4499 u56 56) u120 120),(R (R Z7551 u64 64) u108 108),Z932⟩,⟨Z1815,(R (R Z5299 u56 56) u120 120),Z1815,Z1815⟩,⟨(R u113 Z2511 113),Z5707,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3306,Z6570,Z3306,Z3306⟩⟩,⟨⟨Z1148,Z4663,(R Z7799 u108 108),Z1148⟩,⟨Z1969,(R (R (R Z5393 u56 56) u103 103) u120 120),Z1969,Z1969⟩,⟨Z2668,Z5800,Z2668,Z2668⟩,⟨Z3574,(R Z6725 u68 68),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3649,(R (R (R Z6763 u64 64) u68 68) u74 74),(R u65 Z26 65)⟩,⟨(R u24 Z1212 24),(R (R Z4711 u56 56) u120 120),(R Z7841 u64 64),(R u24 Z1212 24)⟩,⟨Z2032,Z5426,Z2032,Z2032⟩,⟨Z2731,(R (R (R Z5834 u56 56) u103 103) u120 120),Z2731,Z2731⟩⟩,⟨⟨Z293,Z3855,Z6995,Z293⟩,⟨(R u29 Z1476 29),Z5136,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2240 u75 75) u108 108),Z5523,(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨Z2983,(R (R Z6028 u64 64) u68 68),Z2983,Z2983⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4268,(R (R Z7319 u64 64) u75 75),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u92 (R u80 Z1651 80) 92),Z5232,(R u92 (R u80 Z1651 80) 92),(R u92 (R u80 Z1651 80) 92)⟩,⟨(R u45 Z2384 45),Z5633,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3099 u108 108),Z6364,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z989,Z4566,(R Z7622 u64 64),Z989⟩,⟨Z1836,Z5326,Z1836,Z1836⟩,⟨(R u49 Z2532 49),Z5732,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3339,Z6614,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R Z6812 u68 68),(R u1 Z44 1)⟩,⟨Z1327,Z5062,Z1327,Z1327⟩,⟨(R u45 Z2084 45),Z5453,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2783 u120 120),Z5854,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z343,Z3883,(R Z7055 u75 75),Z343⟩,⟨(R u93 Z1498 93),Z5162,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2268 u12 12),(R Z5543 u103 103),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3004,Z6088,Z3004,Z3004⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z4355 u56 56) u120 120),(R Z7383 u75 75),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1736,Z5256,Z1736,Z1736⟩,⟨Z2435,Z5657,Z2435,Z2435⟩,⟨Z3206,Z6420,Z3206,Z3206⟩⟩,⟨⟨Z1042,(R (R Z4605 u56 56) u120 120),(R Z7750 u108 108),Z1042⟩,⟨(R u45 Z1873 45),Z5349,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2579 49),(R (R Z5757 u56 56) u120 120),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3430,(R (R Z6650 u64 64) u108 108),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3761,(R Z6853 u68 68),(R u1 Z104 1)⟩,⟨(R u92 Z1390 92),Z5090,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2153,Z5472,Z2153,Z2153⟩,⟨(R Z2835 u120 120),(R Z5958 u68 68),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R Z4159 u103 103),(R Z7145 u108 108),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u93 Z1531 93),Z5186,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2319 109),Z5571,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3032,Z6154,Z3032,Z3032⟩⟩,⟨⟨Z894,(R (R Z4453 u56 56) u120 120),Z7537,Z894⟩,⟨Z1765,Z5283,Z1765,Z1765⟩,⟨(R u49 Z2491 49),(R Z5685 u103 103),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3259,Z6540,Z3259,Z3259⟩⟩,⟨⟨Z1127,(R (R (R Z4636 u56 56) u103 103) u120 120),(R Z7776 u108 108),Z1127⟩,⟨Z1951,(R Z5374 u103 103),Z1951,Z1951⟩,⟨(R u113 Z2617 113),(R (R Z5783 u56 56) u120 120),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3495,Z6696,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3811,(R Z6872 u68 68),(R u65 Z239 65)⟩,⟨(R u92 Z1450 92),(R (R Z5111 u56 56) u120 120),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨Z2197,Z5498,Z2197,Z2197⟩,⟨Z2952,(R (R Z6001 u68 68) u108 108),Z2952,Z2952⟩⟩,⟨⟨Z524,Z4219,(R (R Z7264 u64 64) u74 74),Z524⟩,⟨(R u29 Z1568 29),Z5208,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2336 45),(R Z5600 u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3052,(R (R Z6232 u64 64) u74 74),Z3052,Z3052⟩⟩,⟨⟨Z941,Z4519,Z7559,Z941⟩,⟨Z1820,Z5306,Z1820,Z1820⟩,⟨(R u113 Z2515 113),Z5711,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3313,Z6580,Z3313,Z3313⟩⟩,⟨⟨Z1167,Z4672,Z7803,Z1167⟩,⟨Z1974,Z5397,Z1974,Z1974⟩,⟨(R Z2675 u120 120),(R (R Z5807 u56 56) u120 120),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3613,(R (R Z6732 u68 68) u75 75),Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37618 ok37618)
