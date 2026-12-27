import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s32121 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8523849825) (lf 7969669061156398088212) (lf 286725)) (node (lf 15101075601) (lf 1008913531129298998) (lf 15101075601) (lf 15101075601)) (node (lf 1466539) (lf 139649520484396) (lf 1466539) (lf 1466539)) (node (lf 2056415) (lf 1044920335768289302) (lf 2056415) (lf 2056415))) (node (node (lf 110510650499205) (lf 3408175) (lf 9076861025044543668262) (lf 110510650499205)) (node (lf 11745468587) (lf 917571) (lf 11745468587) (lf 11745468587)) (node (lf 1630403) (lf 117659958689846) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 1130511270958104632) (lf 1876163) (lf 1876163))) (node (node (lf 1187857) (lf 3195235) (lf 1187857) (lf 1187857)) (node (lf 3288719405) (lf 8264852999531353325596) (lf 3288719405) (lf 3288719405)) (node (lf 42336231399437) (lf 139652204838996) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742795) (lf 6789032397843495747592) (lf 7315742795) (lf 7315742795))) (node (node (lf 118208171532435) (lf 1134986279256612880) (lf 118208171532435) (lf 118208171532435)) (node (lf 65424767508519) (lf 819742001116659742) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002018649834406084) (lf 891797947766325260) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13724936101522781798484) (lf 8560181037701221892104) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 1597587) (lf 3326211) (lf 9076861015148939018260) (lf 1597587)) (node (lf 55528894341157) (lf 1135012667535679552) (lf 55528894341157) (lf 55528894341157)) (node (lf 8389107741) (lf 7896125293534955274286) (lf 8389107741) (lf 8389107741)) (node (lf 8389369933) (lf 1130512369127571492) (lf 8389369933) (lf 8389369933))) (node (node (lf 24740152582149) (lf 3473723) (lf 7969885253729721565240) (lf 24740152582149)) (node (lf 90673421238059478307602444) (lf 6641530507245635469328) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8412670172895966150788) (lf 1008911877164236864) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852630117) (lf 1044942876092203076) (lf 7852630117) (lf 7852630117))) (node (node (lf 1187983) (lf 3244399) (lf 1187983) (lf 1187983)) (node (lf 7583834161) (lf 98966515908636) (lf 7583834161) (lf 7583834161)) (node (lf 1663119) (lf 16912449648) (lf 1663119) (lf 1663119)) (node (lf 110016382146554406048989228) (lf 6493920521460625080328) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5973155863) (lf 85769423708188) (lf 5973155863) (lf 5973155863)) (node (lf 135802102669463) (lf 9298167906335885885470) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441649815) (lf 792718756098211854) (lf 119311441649815) (lf 119311441649815)) (node (lf 9298262528114529304756) (lf 6493929530858903093260) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 13221601413) (lf 3358995) (lf 9076861016248450646038) (lf 13221601413)) (node (lf 127005875364007) (lf 1008918479804039244) (lf 127005875364007) (lf 127005875364007)) (node (lf 8523358271) (lf 819754095744565300) (lf 8523358271) (lf 8523358271)) (node (lf 8523620447) (lf 972868789379727398) (lf 8523620447) (lf 8523620447))) (node (node (lf 95118293049477) (lf 3293511) (lf 8707908146763358076998) (lf 95118293049477)) (node (lf 8707655931444491223180) (lf 7084333429808762830864) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57730333745223) (lf 1008916275210747976) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449944167) (lf 1130537660177088582) (lf 7449944167) (lf 7449944167))) (node (node (lf 14161207443) (lf 3219847) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 9298077833243826683932) (lf 12148170899) (lf 12148170899)) (node (lf 15101141137) (lf 1130494775062216712) (lf 15101141137) (lf 15101141137)) (node (lf 69826572574767) (lf 6789140484234552836104) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1269907) (lf 10603749406) (lf 1269907) (lf 1269907)) (node (lf 3825655861) (lf 98967589650476) (lf 3825655861) (lf 3825655861)) (node (lf 5973401685) (lf 1130494775867523092) (lf 5973401685) (lf 5973401685)) (node (lf 1144050111280234678) (lf 8560172032700990390284) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 10134560903) (lf 3178789) (lf 9002839860469435924516) (lf 10134560903)) (node (lf 7046750217) (lf 14362001443) (lf 7046750217) (lf 7046750217)) (node (lf 17114325151) (lf 9298167918430513791028) (lf 17114325151) (lf 17114325151)) (node (lf 15101321433) (lf 1130511270421233712) (lf 15101321433) (lf 15101321433))) (node (node (lf 87420906365067) (lf 3408215) (lf 87420906365067) (lf 87420906365067)) (node (lf 97318524510351) (lf 112159850332176) (lf 97318524510351) (lf 97318524510351)) (node (lf 14564270277) (lf 9371954907919625748556) (lf 14564270277) (lf 14564270277)) (node (lf 16577781927) (lf 1108013062084804712) (lf 16577781927) (lf 16577781927))) (node (node (lf 117108525670533) (lf 864770297789153296) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702322573477) (lf 6641602572536254922782) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726248130400632852) (lf 1130534357481406472) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584194665) (lf 7305703361494888349704) (lf 7584194665) (lf 7584194665))) (node (node (lf 10551960982613777399830) (lf 13087637548) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 499755) (lf 7896125292435443646508) (lf 499755) (lf 499755)) (node (lf 761939) (lf 1130537656821645332) (lf 761939) (lf 761939)) (node (lf 139104664527069) (lf 6789194530728616263694) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 1138821) (lf 8523620417) (lf 6789149498030877360148) (lf 1138821)) (node (lf 1008911880251736208) (lf 918839882200670272) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 2056363) (lf 7896026214343152943150) (lf 2056363) (lf 2056363)) (node (lf 1728667) (lf 1071941933532561430) (lf 1728667) (lf 1728667))) (node (node (lf 109960357789828) (lf 3375413) (lf 8781478938181588418608) (lf 109960357789828)) (node (lf 15772016811) (lf 139648916504688) (lf 15772016811) (lf 15772016811)) (node (lf 46734412161093) (lf 9371954895824997842998) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 1044936279022436408) (lf 1892547) (lf 1892547))) (node (node (lf 26939175837705) (lf 3178857) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362477615) (lf 7379472334386467536924) (lf 4362477615) (lf 4362477615)) (node (lf 12249124496039062568972) (lf 9298167937122211463254) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040943819) (lf 8707493781512778776584) (lf 16040943819) (lf 16040943819))) (node (node (lf 118209782210711) (lf 774708756574732316) (lf 118209782210711) (lf 118209782210711)) (node (lf 93696104730989123407855654) (lf 7896107270340352737310) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761367) (lf 1044920335097200652) (lf 1761367) (lf 1761367)) (node (lf 13724936101521842143284) (lf 9002983960264349253640) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 6789149499130388987926) (lf 4630585349)) (node (lf 125905692565637) (lf 918844280247222307) (lf 125905692565637) (lf 125905692565637)) (node (lf 16980123837) (lf 116559910174766) (lf 16980123837) (lf 16980123837)) (node (lf 15101305037) (lf 1062939682415673380) (lf 15101305037) (lf 15101305037))) (node (node (lf 42333143932933) (lf 3408193) (lf 9002983986652628320312) (lf 42333143932933)) (node (lf 95119232770189) (lf 6715326490739862650896) (lf 95119232770189) (lf 95119232770189)) (node (lf 98531217821732469624815622) (lf 12885819456) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6778560549) (lf 1071964473856475204) (lf 6778560549) (lf 6778560549))) (node (node (lf 11879456909) (lf 3178869) (lf 11879456909) (lf 11879456909)) (node (lf 97318524526737) (lf 100066027552796) (lf 97318524526737) (lf 97318524526737)) (node (lf 1958111) (lf 85221278965768) (lf 1958111) (lf 1958111)) (node (lf 139104127639725) (lf 8559955857719852957704) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5973155849) (lf 13087506460) (lf 5973155849) (lf 5973155849)) (node (lf 105015642742935) (lf 139648580960286) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116164759) (lf 1130512367651176462) (lf 135804116164759) (lf 135804116164759)) (node (lf 69826975031351) (lf 9002749775282748817420) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 7231862348606289805445) (lf 3375389) (lf 7969741127546529169444) (lf 7231862348606289805445)) (node (lf 1035923583015338118) (lf 1135019264605519939) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4228243487) (lf 864790092018352180) (lf 4228243487) (lf 4228243487)) (node (lf 8523603999) (lf 1062940781927301158) (lf 8523603999) (lf 8523603999))) (node (node (lf 7526974222789667537028) (lf 3162443) (lf 8781713147352444665944) (lf 7526974222789667537028)) (node (lf 1433647) (lf 7379508356586416799760) (lf 1433647) (lf 1433647)) (node (lf 48933166948361) (lf 1135017065582559304) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986864231) (lf 1062968269717995608) (lf 7986864231) (lf 7986864231))) (node (node (lf 1946329107) (lf 3473789) (lf 1946329107) (lf 1946329107)) (node (lf 8929043885775664726162) (lf 9298113862040845713436) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430150867) (lf 1130504670667014152) (lf 14430150867) (lf 14430150867)) (node (lf 16040943791) (lf 8707601867903835865096) (lf 16040943791) (lf 16040943791))) (node (node (lf 10478164980977407000588) (lf 783720904101576748) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362543157) (lf 7822284272944942678060) (lf 4362543157) (lf 4362543157)) (node (lf 5973385289) (lf 1130504671472320532) (lf 5973385289) (lf 5973385289)) (node (lf 1024123) (lf 8707836057283482812428) (lf 1024123) (lf 1024123)))) (node (node (node (lf 11208351879) (lf 3211559) (lf 6789194543922755797030) (lf 11208351879)) (node (lf 3825508361) (lf 123152819290179) (lf 3825508361) (lf 3825508361)) (node (lf 106115691389105) (lf 138550545711156) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843417) (lf 1130522265537675312) (lf 1843417) (lf 1843417))) (node (node (lf 96216999387271) (lf 3277145) (lf 96216999387271) (lf 96216999387271)) (node (lf 131403519221927) (lf 963849492611383312) (lf 131403519221927) (lf 131403519221927)) (node (lf 15638143177) (lf 963886876006727764) (lf 15638143177) (lf 15638143177)) (node (lf 7584161895) (lf 1099008061853302892) (lf 7584161895) (lf 7584161895))) (node (node (lf 954848892909928580) (lf 918813493921603600) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101716973625493) (lf 8264916051025648255006) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771155) (lf 1130538755527983112) (lf 134704738771155) (lf 134704738771155)) (node (lf 13577312605488510992432) (lf 8781442887394336833544) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14966579351) (lf 1008913530592428078) (lf 14966579351) (lf 14966579351)) (node (lf 1007679) (lf 9298077842039919706156) (lf 1007679) (lf 1007679)) (node (lf 778315) (lf 747682760361295894) (lf 778315) (lf 778315)) (node (lf 1139548161054572732) (lf 7969876223440722624526) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1138823) (lf 7584096321) (lf 8781442893991406600212) (lf 1138823)) (node (lf 319523) (lf 1008911876090257472) (lf 319523) (lf 319523)) (node (lf 4362575925) (lf 8265006131814288850990) (lf 4362575925) (lf 4362575925)) (node (lf 1810525) (lf 747687708499165220) (lf 1810525) (lf 1810525))) (node (node (lf 9597722763) (lf 3506485) (lf 7969876242132420296752) (lf 9597722763)) (node (lf 59926672416805) (lf 16912449603) (lf 59926672416805) (lf 59926672416805)) (node (lf 97926681115941660810297348) (lf 109964048269376) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 1071957876786708536) (lf 1925283) (lf 1925283))) (node (node (lf 1225005488064806920) (lf 3178861) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 62126769446959) (lf 94568469331996) (lf 62126769446959) (lf 62126769446959)) (node (lf 13758980293) (lf 138552827412566) (lf 13758980293) (lf 13758980293)) (node (lf 68726792478797) (lf 6124958618387998687240) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 963870386419851410) (lf 819740898585133084) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 101717107957927) (lf 954849989938020382) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426780905495) (lf 1130534357749841932) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664461525) (lf 8781713103371979554824) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 4630683653) (lf 3211535) (lf 7969786155846221561878) (lf 4630683653)) (node (lf 1026915284114751620) (lf 13422362691) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12684992669) (lf 1008901981559586862) (lf 12684992669) (lf 12684992669)) (node (lf 16980353237) (lf 1130500274633703462) (lf 16980353237) (lf 16980353237))) (node (node (lf 95117487743115) (lf 3195205) (lf 8560181070686570725444) (lf 95117487743115)) (node (lf 97318390243469) (lf 6420241635954756255760) (lf 97318390243469) (lf 97318390243469)) (node (lf 15503909063) (lf 7822338331533634011208) (lf 15503909063) (lf 15503909063)) (node (lf 15638241445) (lf 1130538759554515012) (lf 15638241445) (lf 15638241445))) (node (node (lf 1187977) (lf 3309941) (lf 1187977) (lf 1187977)) (node (lf 864788446912544912) (lf 105563585773596) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1679561) (lf 1130481580922486792) (lf 1679561) (lf 1679561)) (node (lf 130307497500845) (lf 6789077433839769534472) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1261056277933637640) (lf 810734798842003486) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 9076653869361651925158) (lf 8264925065921484406828) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191327264458147414166) (lf 1130531059349127182) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310421687) (lf 7969786150348663422988) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 2617319431) (lf 3490077) (lf 6789194542823244169252) (lf 2617319431)) (node (lf 3825524773) (lf 116561319690324) (lf 3825524773) (lf 3825524773)) (node (lf 12953575599) (lf 112162266251316) (lf 12953575599) (lf 12953575599)) (node (lf 1827031) (lf 1098969578946330662) (lf 1827031) (lf 1827031))) (node (node (lf 7527046286980976582788) (lf 3457357) (lf 9076870070726705397868) (lf 7527046286980976582788)) (node (lf 25841409253391) (lf 100065222246416) (lf 25841409253391) (lf 25841409253391)) (node (lf 12101532526851584983048) (lf 9372081006510169096264) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16040927463) (lf 1130537661385048152) (lf 16040927463) (lf 16040927463))) (node (node (lf 5704687637) (lf 3408255) (lf 5704687637) (lf 5704687637)) (node (lf 64324987297813) (lf 123155772080156) (lf 64324987297813) (lf 64324987297813)) (node (lf 8929188018558074372242) (lf 1130512367248523272) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17114718383) (lf 7231871349203642138632) (lf 17114718383) (lf 17114718383))) (node (node (lf 10537312397) (lf 918828887084204067) (lf 10537312397) (lf 10537312397)) (node (lf 106115288719541) (lf 105564659515436) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441764553) (lf 972862741596012564) (lf 119311441764553) (lf 119311441764553)) (node (lf 2072827) (lf 9003056020057410568204) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13356032135) (lf 3424553) (lf 8707655927592038826022) (lf 13356032135)) (node (lf 7046897713) (lf 15033172035) (lf 7046897713) (lf 7046897713)) (node (lf 12953559217) (lf 7896107283534492270646) (lf 12953559217) (lf 12953559217)) (node (lf 827459) (lf 1130533260654116912) (lf 827459) (lf 827459))) (node (node (lf 96217938911371) (lf 3473755) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403384938639) (lf 9298167898639304491024) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560262138234951729288) (lf 1008922872280514644) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282160193960349040712) (lf 1099009161364930670) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1237015) (lf 1008885487811190800) (lf 1237015) (lf 1237015)) (node (lf 6936804533563976614036) (lf 95668115193886) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134705007239381) (lf 738675560435449868) (lf 134705007239381) (lf 134705007239381)) (node (lf 16443662547) (lf 8560117987306438590472) (lf 16443662547) (lf 16443662547))) (node (node (lf 12953313437) (lf 11677491246) (lf 12953313437) (lf 12953313437)) (node (lf 1548467) (lf 117659287601196) (lf 1548467) (lf 1548467)) (node (lf 104576584825608356753915930) (lf 828747553654112278) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523800687) (lf 8560262105793049591822) (lf 8523800687) (lf 8523800687))))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 8560181044298291658772) (lf 1204363)) (node (lf 1466531) (lf 107215269527616) (lf 1466531) (lf 1466531)) (node (lf 4094074909) (lf 9371810776238875213870) (lf 4094074909) (lf 4094074909)) (node (lf 6510321693) (lf 828752501791981604) (lf 6510321693) (lf 6510321693))) (node (node (lf 1155085) (lf 3473719) (lf 8560262124484747264048) (lf 1155085)) (node (lf 90673421238059478307651620) (lf 17047249022) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8412670172896167502018) (lf 116561118134336) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 891820488761327684) (lf 1876069) (lf 1876069))) (node (node (lf 9731956873) (lf 3309933) (lf 9731956873) (lf 9731956873)) (node (lf 35737416605713) (lf 8264925057125391384604) (lf 35737416605713) (lf 35737416605713)) (node (lf 130305886822541) (lf 1144037459111051360) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722466349) (lf 7969633025762309292040) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3825393685) (lf 918820090991370268) (lf 3825393685) (lf 3825393685)) (node (lf 105015777091735) (lf 117658348077086) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441748167) (lf 698140415144149006) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135041812513980628) (lf 6493920523659648335884) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 11074084997) (lf 3440913) (lf 9076626829067826954262) (lf 11074084997)) (node (lf 3691372583) (lf 1144024264971190339) (lf 3691372583) (lf 3691372583)) (node (lf 1564735) (lf 11677859886) (lf 1564735) (lf 1564735)) (node (lf 16980353181) (lf 882796796832153638) (lf 16980353181) (lf 16980353181))) (node (node (lf 95117487743109) (lf 3162439) (lf 8707908145663846449220) (lf 95117487743109)) (node (lf 130304812884133) (lf 7822194185559232315408) (lf 130304812884133) (lf 130304812884133)) (node (lf 1646665) (lf 116561655005256) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 1130531063107223622) (lf 16443547845) (lf 16443547845))) (node (node (lf 82814444134824463330082835) (lf 3277175) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3691421747) (lf 109961632350236) (lf 3691421747) (lf 3691421747)) (node (lf 1646737) (lf 1130485978969063432) (lf 1646737) (lf 1646737)) (node (lf 1067481769849749676) (lf 8559964864919107715080) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 253979) (lf 1008893184392585246) (lf 253979) (lf 253979)) (node (lf 9076653868811560468630) (lf 7527082324569524437036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 1130534357884059662) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310192311) (lf 8707691942095406694412) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 2617434119) (lf 3440927) (lf 7231952429390097743908) (lf 2617434119)) (node (lf 3288653833) (lf 1135023667417153620) (lf 3288653833) (lf 3288653833)) (node (lf 12819292319) (lf 9298113875234985246772) (lf 12819292319) (lf 12819292319)) (node (lf 1826975) (lf 828759092217905179) (lf 1826975) (lf 1826975))) (node (node (lf 25840603766799) (lf 3424597) (lf 25840603766799) (lf 25840603766799)) (node (lf 91277957943850287122169894) (lf 7527172381168909221904) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13490512009) (lf 117661435084876) (lf 13490512009) (lf 13490512009)) (node (lf 16577847527) (lf 1071984265065775208) (lf 16577847527) (lf 16577847527))) (node (node (lf 99516339626131) (lf 774708755769425936) (lf 99516339626131) (lf 99516339626131)) (node (lf 93091568025198314593222676) (lf 1134992876326748188) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327403610133) (lf 1130531058946473992) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129856946225) (lf 8707610875103090622472) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 8117414155484147122316) (lf 94568939651116) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12886417590) (lf 7896107278036934131756) (lf 12886417590) (lf 12886417590)) (node (lf 123159866687700) (lf 1062934734143586324) (lf 123159866687700) (lf 123159866687700)) (node (lf 2072701) (lf 6789077437138304417806) (lf 2072701) (lf 2072701)))) (node (node (node (lf 139273) (lf 3440941) (lf 8707691956389057855526) (lf 139273)) (node (lf 10920940896786848202760) (lf 1144037459110920259) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 581699) (lf 112162400469046) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 1130537658700693552) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10671480967) (lf 3440993) (lf 10671480967) (lf 10671480967)) (node (lf 8781505959783715651726) (lf 138548129792016) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13758980235) (lf 14227996756) (lf 13758980235) (lf 13758980235)) (node (lf 128108541542600) (lf 1130538762775740532) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5838725143) (lf 9663963152) (lf 5838725143) (lf 5838725143)) (node (lf 9002857884217955877012) (lf 7084369466302363254814) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771093) (lf 1130500272888872972) (lf 134704738771093) (lf 134704738771093)) (node (lf 16309182643) (lf 7969876220142187741192) (lf 16309182643) (lf 16309182643))) (node (node (lf 15101075615) (lf 98966986162228) (lf 15101075615) (lf 15101075615)) (node (lf 1564851) (lf 9371954890327439704108) (lf 1564851) (lf 1564851)) (node (lf 2056413) (lf 1130511268676403222) (lf 2056413) (lf 2056413)) (node (lf 1148555360443547838) (lf 8781713106670514438158) (lf 1148555360443547838) (lf 1148555360443547838)))))) (node (node (node (node (node (lf 548875) (lf 8523849793) (lf 6493992585651732906004) (lf 548875)) (node (lf 105563720745104) (lf 12215148598) (lf 105563720745104) (lf 105563720745104)) (node (lf 1466523) (lf 8264952088618760306734) (lf 1466523) (lf 1466523)) (node (lf 1826971) (lf 1130531059885998102) (lf 1826971) (lf 1826971))) (node (node (lf 79174032212100) (lf 3440943) (lf 7969822198936891752496) (lf 79174032212100)) (node (lf 11611234443) (lf 1597552) (lf 11611234443) (lf 11611234443)) (node (lf 1663171) (lf 1008906379606097974) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 1130512370469748792) (lf 1876131) (lf 1876131))) (node (node (lf 9346855575561) (lf 3228003) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737416622125) (lf 711654510547943452) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928551661581) (lf 9372081013107238862932) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 7231754255613330292744) (lf 16040960235) (lf 16040960235))) (node (node (lf 118209782145171) (lf 1143993478645571600) (lf 118209782145171) (lf 118209782145171)) (node (lf 65424767508503) (lf 100066161770526) (lf 65424767508503) (lf 65424767508503)) (node (lf 8117540287063797563540) (lf 1130512367516958732) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13724936101522781798452) (lf 8707754990291166740488) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 6789140491931134230550) (lf 7158066364012550996100)) (node (lf 88255274414894044026257412) (lf 1144019869408149568) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559221) (lf 112161863598126) (lf 12953559221) (lf 12953559221)) (node (lf 6241755165) (lf 972867689868099620) (lf 6241755165) (lf 6241755165))) (node (node (lf 24740957921293) (lf 3506491) (lf 9076689898154307928120) (lf 24740957921293)) (node (lf 97318390292645) (lf 7379400270195359711248) (lf 97318390292645) (lf 97318390292645)) (node (lf 1630279) (lf 123158187999296) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 1130531062973005892) (lf 7315693637) (lf 7315693637))) (node (node (lf 9731940489) (lf 3285391) (lf 9731940489) (lf 9731940489)) (node (lf 7583703057) (lf 9297969746852769595420) (lf 7583703057) (lf 7583703057)) (node (lf 1827015) (lf 17046683760) (lf 1827015) (lf 1827015)) (node (lf 110016824881924623630434348) (lf 6789068426640514777096) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 3825377289) (lf 107212853608476) (lf 3825377289) (lf 3825377289)) (node (lf 100617327796375) (lf 9371954882630858309662) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415255) (lf 1130500273023090702) (lf 135804250415255) (lf 135804250415255)) (node (lf 1135041811574325428) (lf 7231799293808627335180) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 11074183301) (lf 3375385) (lf 6494001601647080685604) (lf 11074183301)) (node (lf 127005338427527) (lf 112163273179212) (lf 127005338427527) (lf 127005338427527)) (node (lf 4228309039) (lf 100067638165556) (lf 4228309039) (lf 4228309039)) (node (lf 6510338079) (lf 1130522264866586662) (lf 6510338079) (lf 6510338079))) (node (node (lf 112710479093893) (lf 3342663) (lf 9076861042636729712710) (lf 112710479093893)) (node (lf 8707709976289488486540) (lf 7895990169053459496976) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933166964745) (lf 123158724870216) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986815079) (lf 1130538759688732742) (lf 7986815079) (lf 7986815079))) (node (node (lf 14161436819) (lf 3375485) (lf 14161436819) (lf 14161436819)) (node (lf 16308936883) (lf 8265096193911231774748) (lf 16308936883) (lf 16308936883)) (node (lf 123158994157712) (lf 792718755695558664) (lf 123158994157712) (lf 123158994157712)) (node (lf 13503521126143666995246) (lf 7231862342004387381256) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1269899) (lf 13087522846) (lf 1269899) (lf 1269899)) (node (lf 4362543159) (lf 7896026213243641315372) (lf 4362543159) (lf 4362543159)) (node (lf 6510288983) (lf 792718756500865044) (lf 6510288983) (lf 6510288983)) (node (lf 1112522164304265398) (lf 7969885229540465754124) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 11208302727) (lf 3227941) (lf 8560262117887677497380) (lf 11208302727)) (node (lf 3825606693) (lf 14362001475) (lf 3825606693) (lf 3825606693)) (node (lf 1581121) (lf 9371954894725486215220) (lf 1581121) (lf 1581121)) (node (lf 1843423) (lf 891809493645049904) (lf 1843423) (lf 1843423))) (node (node (lf 96216999387275) (lf 3424599) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403519221931) (lf 954842293356625936) (lf 131403519221931) (lf 131403519221931)) (node (lf 15638012101) (lf 13691125836) (lf 15638012101) (lf 15638012101)) (node (lf 15503777959) (lf 1130538761970434152) (lf 15503777959) (lf 15503777959))) (node (node (lf 117110136348821) (lf 900799095143424016) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702322573461) (lf 7527046288075924013086) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974708232082422267924) (lf 1098963530357309448) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129722695729) (lf 7969786148149640167432) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10551960982613777399822) (lf 864786790463569966) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1007677) (lf 8265060173910305767468) (lf 1007677) (lf 1007677)) (node (lf 761931) (lf 1107970730417373204) (lf 761931) (lf 761931)) (node (lf 139104664527037) (lf 8560081961807954444302) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1204357) (lf 8389533793) (lf 7969741118750436147220) (lf 1204357)) (node (lf 123158188507280) (lf 954868679756505152) (lf 123158188507280) (lf 123158188507280)) (node (lf 2056347) (lf 8264961095818015064110) (lf 2056347) (lf 2056347)) (node (lf 2056395) (lf 1130534358420930582) (lf 2056395) (lf 2056395))) (node (node (lf 109960827576454) (lf 3391797) (lf 9002839867066505691184) (lf 109960827576454)) (node (lf 8633859947400709554314) (lf 139646433361987) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926681115943860034904130) (lf 12214730806) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892515) (lf 1130531062167699512) (lf 1892515) (lf 1892515))) (node (node (lf 10035244958226898321416) (lf 3211625) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 3288719377) (lf 7527046286976412385308) (lf 3288719377) (lf 3288719377)) (node (lf 12249124504285601153036) (lf 9371954913417183887446) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040943787) (lf 8781280757807751200776) (lf 16040943787) (lf 16040943787))) (node (node (lf 118209782145159) (lf 774704902311346204) (lf 118209782145159) (lf 118209782145159)) (node (lf 93696104730989123407855638) (lf 109961766567966) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426915254343) (lf 1130531059214909452) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664576213) (lf 8707908112678497615880) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1409392645) (lf 3178765) (lf 7305658333195195957270) (lf 1409392645)) (node (lf 125906229436549) (lf 918844288233209928) (lf 125906229436549) (lf 125906229436549)) (node (lf 12685058221) (lf 8265105211006091182126) (lf 12685058221) (lf 12685058221)) (node (lf 16980386013) (lf 1071946881670430756) (lf 16980386013) (lf 16980386013))) (node (node (lf 42334217805837) (lf 3473729) (lf 9076770962947600744504) (lf 42334217805837)) (node (lf 130303739125925) (lf 7379409277394614468624) (lf 130303739125925) (lf 130303739125925)) (node (lf 12027736550504384708614) (lf 1144019866925006912) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906709733) (lf 1130534361507938372) (lf 15906709733) (lf 15906709733))) (node (node (lf 1187981) (lf 3195253) (lf 1187981) (lf 1187981)) (node (lf 106114751783057) (lf 7822284264148849655836) (lf 106114751783057) (lf 106114751783057)) (node (lf 1958031) (lf 698134917183275016) (lf 1958031) (lf 1958031)) (node (lf 130307900154029) (lf 8707529810309797806088) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1261038683465875464) (lf 1134992876326379548) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 135802505322663) (lf 6715398563727063498796) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068487) (lf 972862741193359374) (lf 135804653068487) (lf 135804653068487)) (node (lf 13798700558169410289718) (lf 6494001588452941152268) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1105927) (lf 3391773) (lf 8560036937906308562980) (lf 1105927)) (node (lf 1035927981061849222) (lf 1135019269370642508) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8523341871) (lf 105565196386356) (lf 8523341871) (lf 8523341871)) (node (lf 15101321431) (lf 1130533259983028262) (lf 15101321431) (lf 15101321431))) (node (node (lf 7527046280383705464964) (lf 3375437) (lf 9076861052532334362712) (lf 7527046280383705464964)) (node (lf 26941189316623) (lf 7822230214356251344912) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729259970569) (lf 1144024264971518024) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927751) (lf 1130533263338471512) (lf 7449927751) (lf 7449927751))) (node (node (lf 29139004465171) (lf 3539325) (lf 29139004465171) (lf 29139004465171)) (node (lf 1482805) (lf 963856089681149980) (lf 1482805) (lf 1482805)) (node (lf 16309199059) (lf 882790748243132424) (lf 16309199059) (lf 16309199059)) (node (lf 17114718439) (lf 9002749773083725561864) (lf 17114718439) (lf 17114718439))) (node (node (lf 10478164998020038606868) (lf 878297596391964716) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362543157) (lf 7896071249239915102252) (lf 4362543157) (lf 4362543157)) (node (lf 6510288969) (lf 1130511268542185492) (lf 6510288969) (lf 6510288969)) (node (lf 1040507) (lf 9002983962463372509196) (lf 1040507) (lf 1040507)))) (node (node (node (lf 13355835527) (lf 3227943) (lf 7231916401692590342182) (lf 13355835527)) (node (lf 7046897701) (lf 123158389456992) (lf 7046897701) (lf 7046897701)) (node (lf 12953575609) (lf 139650057355316) (lf 12953575609) (lf 12953575609)) (node (lf 843877) (lf 1044931880975925296) (lf 843877) (lf 843877))) (node (node (lf 96217938927759) (lf 3359067) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403519221903) (lf 117657408552976) (lf 131403519221903) (lf 131403519221903)) (node (lf 14564270217) (lf 117661971955796) (lf 14564270217) (lf 14564270217)) (node (lf 7047274569) (lf 1130537662727225452) (lf 7047274569) (lf 7047274569))) (node (node (lf 954862087519248530) (lf 918841536031588368) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 134702591025317) (lf 94568603549726) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307530389) (lf 698136016963354636) (lf 119311307530389) (lf 119311307530389)) (node (lf 1990771) (lf 9002803816279254106120) (lf 1990771) (lf 1990771))) (node (node (lf 12819095695) (lf 95668451278894) (lf 12819095695) (lf 12819095695)) (node (lf 417835) (lf 116559775957036) (lf 417835) (lf 417835)) (node (lf 1007711) (lf 1130494776001740822) (lf 1007711) (lf 1007711)) (node (lf 1139548160517701820) (lf 8560172033800502018062) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 1204359) (lf 3162371) (lf 9002803822876323872788) (lf 1204359)) (node (lf 1351843) (lf 1008913531800387648) (lf 1351843) (lf 1351843)) (node (lf 4362575917) (lf 864786793483468846) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 1130494776941264932) (lf 6510321749) (lf 6510321749))) (node (node (lf 11476770955) (lf 3359031) (lf 8560172052492199690288) (lf 11476770955)) (node (lf 59926672416781) (lf 16913031292) (lf 59926672416781) (lf 59926672416781)) (node (lf 97926681115943859833552900) (lf 8265060184905422045248) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990851) (lf 1130534360702631992) (lf 1990851) (lf 1990851))) (node (node (lf 1225005488064790536) (lf 3195245) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 62125695688721) (lf 6715398554930970476572) (lf 62125695688721) (lf 62125695688721)) (node (lf 15906480325) (lf 139652339056726) (lf 15906480325) (lf 15906480325)) (node (lf 68726792478765) (lf 6493893499862860808200) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 963870385950048390) (lf 864776894858919964) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107957911) (lf 116558836432926) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151174) (lf 1098963530625744908) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664461493) (lf 9003074032256896827400) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 4630814725) (lf 3244303) (lf 7305739397988488773654) (lf 4630814725)) (node (lf 1026919682161262724) (lf 13423370312) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 16980091053) (lf 123156980039726) (lf 16980091053) (lf 16980091053)) (node (lf 14832803997) (lf 828753594659684379) (lf 14832803997) (lf 14832803997))) (node (node (lf 112709673787531) (lf 3227973) (lf 8560262135479863541828) (lf 112709673787531)) (node (lf 130304007577765) (lf 7084324422609508073488) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430036103) (lf 112163608428616) (lf 14430036103) (lf 14430036103)) (node (lf 16443613413) (lf 972886381565771846) (lf 16443613413) (lf 16443613413))) (node (node (lf 11879456905) (lf 3162487) (lf 11879456905) (lf 11879456905)) (node (lf 105564995960976) (lf 9371810766343270563868) (lf 105564995960976) (lf 105564995960976)) (node (lf 1843405) (lf 698139315229851656) (lf 1843405) (lf 1843405)) (node (lf 139104127393965) (lf 7231799291609604079624) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1261056277933621256) (lf 819741998096760862) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 9076653869361651925142) (lf 783720900679024684) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571222) (lf 1062934733740933134) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135805995245751) (lf 9002803818478277361676) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 4764803079) (lf 3522845) (lf 7969786163542802956324) (lf 4764803079)) (node (lf 2617548809) (lf 14227767363) (lf 2617548809) (lf 2617548809)) (node (lf 12953575583) (lf 9371864822732938641460) (lf 12953575583) (lf 12953575583)) (node (lf 17114587351) (lf 1130537658029604902) (lf 17114587351) (lf 17114587351))) (node (node (lf 1171471) (lf 3539277) (lf 1171471) (lf 1171471)) (node (lf 61026049810447) (lf 7896071233846752313360) (lf 61026049810447) (lf 61026049810447)) (node (lf 13490512069) (lf 8265096220299510841420) (lf 13490512069) (lf 13490512069)) (node (lf 16577798375) (lf 1130538760896692312) (lf 16577798375) (lf 16577798375))) (node (node (lf 29139004465157) (lf 13087146019) (lf 29139004465157) (lf 29139004465157)) (node (lf 93089501971846011145191444) (lf 9298167905236374257692) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1744981) (lf 972862740790706184) (lf 1744981) (lf 1744981)) (node (lf 1144045712696983726) (lf 7305658325498614562824) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14832345237) (lf 918828892922937388) (lf 14832345237) (lf 14832345237)) (node (lf 105565532897460) (lf 9371810775139363586092) (lf 105565532897460) (lf 105565532897460)) (node (lf 123709622509769) (lf 1130522263658627092) (lf 123709622509769) (lf 123709622509769)) (node (lf 2089211) (lf 8781713105571002810380) (lf 2089211) (lf 2089211)))) (node (node (node (lf 7305658333200028598407) (lf 3457321) (lf 7231952430489609371686) (lf 7305658333200028598407)) (node (lf 7046832137) (lf 15033983072) (lf 7046832137) (lf 7046832137)) (node (lf 12953526449) (lf 109963377180726) (lf 12953526449) (lf 12953526449)) (node (lf 942183) (lf 1071953478740197424) (lf 942183) (lf 942183))) (node (node (lf 10671480971) (lf 3318163) (lf 10671480971) (lf 10671480971)) (node (lf 7010555477762724118670) (lf 9664593936) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12175328511995280900106) (lf 123159530176596) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 128108541542600) (lf 1130537662861443182) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 2080563219) (lf 89619862257680) (lf 2080563219) (lf 2080563219)) (node (lf 9002857885867424759972) (lf 8264952079822667284510) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510599237781) (lf 747682759690207244) (lf 121510599237781) (lf 121510599237781)) (node (lf 16443662515) (lf 9002839845076273135624) (lf 16443662515) (lf 16443662515))) (node (node (lf 15100797085) (lf 13087653934) (lf 15100797085) (lf 15100797085)) (node (lf 1548459) (lf 1008900882047959084) (lf 1548459) (lf 1548459)) (node (lf 1827037) (lf 828744803063103510) (lf 1827037) (lf 1827037)) (node (lf 115457101795695841518534718) (lf 8707836058382994440206) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1335435) (lf 3227907) (lf 8560262109091584475156) (lf 1335435)) (node (lf 1351717) (lf 12886237248) (lf 1351717) (lf 1351717)) (node (lf 8389107765) (lf 7896107279136445759534) (lf 8389107765) (lf 8389107765)) (node (lf 6241820749) (lf 1130504672546062372) (lf 6241820749) (lf 6241820749))) (node (node (lf 24740152582155) (lf 3359035) (lf 8781695110963702595632) (lf 24740152582155)) (node (lf 90673421184014633310388236) (lf 1144052852273938499) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7822338331541218279556) (lf 963875880890449984) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315726437) (lf 1130512371275055172) (lf 7315726437) (lf 7315726437))) (node (node (lf 97316511015049) (lf 3342701) (lf 97316511015049) (lf 97316511015049)) (node (lf 62126769446957) (lf 95667980976156) (lf 62126769446957) (lf 62126769446957)) (node (lf 8707854107422429315212) (lf 138553498501216) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792233005) (lf 8559928836122088685576) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5972877333) (lf 918841536836894748) (lf 5972877333) (lf 5972877333)) (node (lf 135802505339063) (lf 9371909846634584522782) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804250415315) (lf 1130485979371716622) (lf 135804250415315) (lf 135804250415315)) (node (lf 1135041812513980596) (lf 6789068428839538032652) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 13221568645) (lf 3457297) (lf 7969876227838769135638) (lf 13221568645)) (node (lf 56628540203047) (lf 1144024269602144328) (lf 56628540203047) (lf 56628540203047)) (node (lf 4362592311) (lf 138550143057966) (lf 4362592311) (lf 4362592311)) (node (lf 9298167940976408625308) (lf 1130511269750145062) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 95118293082253) (lf 3211591) (lf 9076861041537218084932) (lf 95118293082253)) (node (lf 130303739076749) (lf 7895981161854204739600) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933166964805) (lf 9298113886230101524552) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547813) (lf 1062958374113345606) (lf 16443547813) (lf 16443547813))) (node (node (lf 10134659219) (lf 3309943) (lf 10134659219) (lf 10134659219)) (node (lf 3691405331) (lf 7822338307344378200092) (lf 3691405331) (lf 3691405331)) (node (lf 1843345) (lf 738675560167014408) (lf 1843345) (lf 1843345)) (node (lf 1135037413930401964) (lf 9076473698983914684424) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 221203) (lf 89620801781790) (lf 221203) (lf 221203)) (node (lf 1515577) (lf 7822230229749414133804) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 1130485979774369812) (lf 1777753) (lf 1777753)) (node (lf 135805189939383) (lf 8781478918390379118604) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 4764917767) (lf 3473695) (lf 7305739405685070168100) (lf 4764917767)) (node (lf 7046832167) (lf 1144030862041055299) (lf 7046832167) (lf 7046832167)) (node (lf 17114325175) (lf 117659824472116) (lf 17114325175) (lf 17114325175)) (node (lf 17114587295) (lf 828759098861748272) (lf 17114587295) (lf 17114587295))) (node (node (lf 81604190059559036492267526) (lf 3473749) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 91277957943850287122169870) (lf 7896107262643771342864) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128107668906183) (lf 1008918474234003532) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911047) (lf 1130534363923857512) (lf 16040911047) (lf 16040911047))) (node (node (lf 117108525670547) (lf 783715955024183312) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973740197) (lf 1144000075715706908) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135043605) (lf 1062934733338279944) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584211049) (lf 9002758780282980319240) (lf 7584211049) (lf 7584211049))) (node (node (lf 1302559) (lf 107213927350316) (lf 1302559) (lf 1302559)) (node (lf 12886417588) (lf 109962706092076) (lf 12886417588) (lf 12886417588)) (node (lf 119311374647496) (lf 1130533258775068692) (lf 119311374647496) (lf 119311374647496)) (node (lf 8389566573) (lf 6494001589552452780046) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 4899086345) (lf 3457325) (lf 9002839861568947552294) (lf 4899086345)) (node (lf 10920940896786848186376) (lf 1144037463741677664) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 614467) (lf 8265096208204882935862) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 1107982275759226928) (lf 1892581) (lf 1892581))) (node (node (lf 11745222791) (lf 3473761) (lf 11745222791) (lf 11745222791)) (node (lf 8781505959783715618958) (lf 139647641436176) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1925323) (lf 1135023662652325972) (lf 1925323) (lf 1925323)) (node (lf 15638249672) (lf 5534653800828964536328) (lf 15638249672) (lf 15638249672))) (node (node (lf 5838921751) (lf 10939924496) (lf 5838921751) (lf 5838921751)) (node (lf 9002857885867424645268) (lf 7379517371482252951582) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134705007206597) (lf 828747552983023628) (lf 134705007206597) (lf 134705007206597)) (node (lf 9224480056519836713138) (lf 8560172030501967134728) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12953297041) (lf 12080930868) (lf 12953297041) (lf 12953297041)) (node (lf 1564843) (lf 11543642156) (lf 1564843) (lf 1564843)) (node (lf 1810587) (lf 891797948437413910) (lf 1810587) (lf 1810587)) (node (lf 1148555359906676926) (lf 9076861011850404134926) (lf 1148555359906676926) (lf 1148555359906676926)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8523751521) (lf 6789140490831622602772) (lf 77978150488493595035746308)) (node (lf 123155906789520) (lf 12214362166) (lf 123155906789520) (lf 123155906789520)) (node (lf 2056371) (lf 98967723868206) (lf 2056371) (lf 2056371)) (node (lf 1728715) (lf 1062934734277804054) (lf 1728715) (lf 1728715))) (node (node (lf 900799099506311300) (lf 3457327) (lf 8560118009296671146032) (lf 900799099506311300)) (node (lf 15772000427) (lf 138546787516483) (lf 15772000427) (lf 15772000427)) (node (lf 1728707) (lf 123157516910646) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 972878684984377400) (lf 1925351) (lf 1925351))) (node (node (lf 26939175854093) (lf 3309923) (lf 26939175854093) (lf 26939175854093)) (node (lf 26941189365777) (lf 86871887822876) (lf 26941189365777) (lf 26941189365777)) (node (lf 12249124504285601153092) (lf 1008923971792142422) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15906726091) (lf 7969624018563054534664) (lf 15906726091) (lf 15906726091))) (node (node (lf 100615985488007) (lf 1144021517400522768) (lf 100615985488007) (lf 100615985488007)) (node (lf 65424633159703) (lf 8265006123018195828766) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002018649834406036) (lf 972862741059141644) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13724936101522781667380) (lf 8560262102494514708488) (lf 13724936101522781667380) (lf 13724936101522781667380)))) (node (node (node (lf 1089541) (lf 3449251) (lf 7969732112650693017622) (lf 1089541)) (node (lf 99517413499013) (lf 1144019866924638272) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559213) (lf 9371864819434403758126) (lf 12953559213) (lf 12953559213)) (node (lf 8389369885) (lf 1044925283906158628) (lf 8389369885) (lf 8389369885))) (node (node (lf 42333143965709) (lf 3350935) (lf 8560262128882793775160) (lf 42333143965709)) (node (lf 97318390292621) (lf 7822122127965194256400) (lf 97318390292621) (lf 97318390292621)) (node (lf 12027664485213765386246) (lf 9298167925027583557696) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315693605) (lf 1062957274601717828) (lf 7315693605) (lf 7315693605))) (node (node (lf 97316510998665) (lf 3457393) (lf 97316510998665) (lf 97316510998665)) (node (lf 62126769446929) (lf 9371756723147742019612) (lf 62126769446929) (lf 62126769446929)) (node (lf 1958087) (lf 1144052852273938544) (lf 1958087) (lf 1958087)) (node (lf 110016824881924623227781164) (lf 7305577260705321746440) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 5972860937) (lf 10940022812) (lf 5972860937) (lf 5972860937)) (node (lf 135801968418983) (lf 10604118046) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164807) (lf 828747553117241358) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023543) (lf 7969669056758351577100) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221666949) (lf 3408153) (lf 6789149506826970382372) (lf 13221666949)) (node (lf 819750800901554310) (lf 13690830915) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 4228309023) (lf 7822284277342989189172) (lf 4228309023) (lf 4228309023)) (node (lf 8523604055) (lf 1044926383417786406) (lf 8523604055) (lf 8523604055))) (node (node (lf 112711552966797) (lf 3424585) (lf 8707908156658962727000) (lf 112711552966797)) (node (lf 8707709974640019669132) (lf 783705507516235792) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259986953) (lf 9298167929425630068808) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274567) (lf 1044953871208480856) (lf 7047274567) (lf 7047274567))) (node (node (lf 7748434236364146507923) (lf 3391869) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 954848890426392604) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 1130500272620437512) (lf 5839167571) (lf 5839167571)) (node (lf 17114718443) (lf 7969732104954111623176) (lf 17114718443) (lf 17114718443))) (node (node (lf 1286173) (lf 1134993975838007326) (lf 1286173) (lf 1286173)) (node (lf 4362543159) (lf 8264961094718503436332) (lf 4362543159) (lf 4362543159)) (node (lf 5973401673) (lf 1130500273425743892) (lf 5973401673) (lf 5973401673)) (node (lf 1144050110474928310) (lf 8560181039900245147660) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 13355786375) (lf 3309861) (lf 8707908128071660404772) (lf 13355786375)) (node (lf 3288637449) (lf 14362894422) (lf 3288637449) (lf 3288637449)) (node (lf 4362543153) (lf 12080513076) (lf 4362543153) (lf 4362543153)) (node (lf 15101305049) (lf 1130512369932877872) (lf 15101305049) (lf 15101305049))) (node (node (lf 9731956875) (lf 3473751) (lf 9731956875) (lf 9731956875)) (node (lf 105015240155303) (lf 116557896908816) (lf 105015240155303) (lf 105015240155303)) (node (lf 13490495625) (lf 138552156323916) (lf 13490495625) (lf 13490495625)) (node (lf 9076870068535266164902) (lf 1071986464089030764) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117110136283269) (lf 900809545336029200) (lf 117110136283269) (lf 117110136283269)) (node (lf 103916265447589) (lf 7822194193255813709854) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726246480931749908) (lf 1130537656016338952) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7584194609) (lf 8560081958509419560968) (lf 7584194609) (lf 7584194609))) (node (node (lf 10671546511) (lf 900827139535339566) (lf 10671546511) (lf 10671546511)) (node (lf 516147) (lf 918828889500385324) (lf 516147) (lf 516147)) (node (lf 1007709) (lf 1130538756333289492) (lf 1007709) (lf 1007709)) (node (lf 1139548161054703836) (lf 7969822180245194080270) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1335429) (lf 8389533761) (lf 6789194534027151147028) (lf 1335429)) (node (lf 123158188490896) (lf 963875879145463872) (lf 123158188490896) (lf 123158188490896)) (node (lf 9224227824150015983770) (lf 100067235512366) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1663131) (lf 1130537656955863062) (lf 1663131) (lf 1663131))) (node (node (lf 109960827576452) (lf 3424565) (lf 9076626843361478115376) (lf 109960827576452)) (node (lf 1417261) (lf 139651063988336) (lf 1417261) (lf 1417261)) (node (lf 97926090784102505085681668) (lf 138550679928886) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990891) (lf 1062950677531951160) (lf 1990891) (lf 1990891))) (node (node (lf 1224988445433233416) (lf 3228009) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 7583703087) (lf 7895981168451274506268) (lf 7583703087) (lf 7583703087)) (node (lf 100344827939107644646129676) (lf 14362214486) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9224444023324234301610) (lf 9002641686692668473352) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 819742003734659206) (lf 783715955829489692) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 93696104703966975552176150) (lf 7896125284738862252062) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48934106488855) (lf 1062934733606715404) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664576181) (lf 8781695088973470040072) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 2483134469) (lf 3195149) (lf 7969741119849947774998) (lf 2483134469)) (node (lf 810742502000967812) (lf 954873085252239432) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12685058205) (lf 963865985285799982) (lf 12685058205) (lf 12685058205)) (node (lf 15101304989) (lf 1107975678689460260) (lf 15101304989) (lf 15101304989))) (node (node (lf 80999653353768227677749252) (lf 3547567) (lf 9076861034940148318264) (lf 80999653353768227677749252)) (node (lf 130303739125901) (lf 7895918111459421437968) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430052551) (lf 138551351017536) (lf 14430052551) (lf 14430052551)) (node (lf 16443580645) (lf 1130537660042870852) (lf 16443580645) (lf 16443580645))) (node (node (lf 11879456909) (lf 3228021) (lf 11879456909) (lf 11879456909)) (node (lf 106114751766673) (lf 8265006121918684200988) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040681671) (lf 1130480481410842632) (lf 16040681671) (lf 16040681671)) (node (lf 139104127590605) (lf 9002677715489687502856) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1261056275651919880) (lf 1144000075715338268) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 135801968320663) (lf 7084333445201925619756) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 1130522263255973902) (lf 135804116066455) (lf 135804116066455)) (node (lf 113039213249465437307715638) (lf 8707610877302113878028) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 1006706695) (lf 3440925) (lf 8707610890496253411364) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 1144026468625399884) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8523341855) (lf 109963242962996) (lf 8523341855) (lf 8523341855)) (node (lf 1843423) (lf 1071947981182058534) (lf 1843423) (lf 1843423))) (node (node (lf 7527046286980976582794) (lf 3391821) (lf 9003074085033454960744) (lf 7527046286980976582794)) (node (lf 61026184060967) (lf 98965710602256) (lf 61026184060967) (lf 61026184060967)) (node (lf 57730333745161) (lf 138551887888456) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798663) (lf 1071975468972752984) (lf 7986798663) (lf 7986798663))) (node (node (lf 3557007381) (lf 3359103) (lf 3557007381) (lf 3557007381)) (node (lf 64324987412517) (lf 117658213859356) (lf 64324987412517) (lf 64324987412517)) (node (lf 16309215443) (lf 1130511267736879112) (lf 16309215443) (lf 16309215443)) (node (lf 140203773452463) (lf 6494001586253917896712) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10478164998020038606860) (lf 810742501865848876) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 466997) (lf 8265006130714777223212) (lf 466997) (lf 466997)) (node (lf 12691792317210438565960) (lf 891797948303196180) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1007731) (lf 8707908114877520871436) (lf 1007731) (lf 1007731)))) (node (node (node (lf 11208417415) (lf 3309863) (lf 7969786164642314584102) (lf 11208417415)) (node (lf 7046733833) (lf 15033172003) (lf 7046733833) (lf 7046733833)) (node (lf 12953575601) (lf 8265006136212335362102) (lf 12953575601) (lf 12953575601)) (node (lf 876645) (lf 1130531061630828592) (lf 876645) (lf 876645))) (node (node (lf 10671497359) (lf 3391835) (lf 10671497359) (lf 10671497359)) (node (lf 131403384971431) (lf 1008885488885170192) (lf 131403384971431) (lf 131403384971431)) (node (lf 15638012041) (lf 9298122900026426048596) (lf 15638012041) (lf 15638012041)) (node (lf 7047258185) (lf 1108015261108060268) (lf 7047258185) (lf 7047258185))) (node (node (lf 954862087049461892) (lf 954870333050617872) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134702591025301) (lf 7895990176750040891422) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470319301) (lf 698139315498287116) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986913395) (lf 7231952413996934955016) (lf 7986913395) (lf 7986913395))) (node (node (lf 8191210140077751713934) (lf 95665028358190) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 94905178124558540946620442) (lf 8265105209906579554348) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 680011) (lf 792718756635082774) (lf 680011) (lf 680011)) (node (lf 9335178535360133824700) (lf 7969885230639977381902) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 7969822183543728963604) (lf 1335431)) (node (lf 1368227) (lf 105564055928896) (lf 1368227) (lf 1368227)) (node (lf 4362575901) (lf 105564793733166) (lf 4362575901) (lf 4362575901)) (node (lf 6510321741) (lf 792723704772952100) (lf 6510321741) (lf 6510321741))) (node (node (lf 11476787339) (lf 3408183) (lf 7969885249331675054128) (lf 11476787339)) (node (lf 59926403915789) (lf 17046986878) (lf 59926403915789) (lf 59926403915789)) (node (lf 117111747322053) (lf 112163071557696) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990819) (lf 1130537659237564472) (lf 1990819) (lf 1990819))) (node (node (lf 79724190736521) (lf 3244397) (lf 79724190736521) (lf 79724190736521)) (node (lf 3288702993) (lf 7822203199355556839452) (lf 3288702993) (lf 3288702993)) (node (lf 13758931085) (lf 15033303136) (lf 13758931085) (lf 13758931085)) (node (lf 68727060930637) (lf 6789041405042750504968) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 963870386419851398) (lf 900805692213452828) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 135802102669491) (lf 8265105202209998159902) (lf 135802102669491) (lf 135802102669491)) (node (lf 103366625961301253300994070) (lf 1130538755796418572) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664330421) (lf 9076861008551869251592) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 9463472261) (lf 3375377) (lf 7969822184643240591382) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 1135017065582231619) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16980091037) (lf 9298167915131978907694) (lf 16980091037) (lf 16980091037)) (node (lf 16980353229) (lf 828753601303609382) (lf 16980353229) (lf 16980353229))) (node (node (lf 95118293049483) (lf 3260741) (lf 8707836088069808390212) (lf 95118293049483)) (node (lf 130304007577741) (lf 7379472327789397770256) (lf 130304007577741) (lf 130304007577741)) (node (lf 15503777927) (lf 9371864833728054919240) (lf 15503777927) (lf 15503777927)) (node (lf 15906676933) (lf 1130522267014070342) (lf 15906676933) (lf 15906676933))) (node (node (lf 1450129) (lf 3228023) (lf 1450129) (lf 1450129)) (node (lf 105564995944592) (lf 7527172387765978988572) (lf 105564995944592) (lf 105564995944592)) (node (lf 1679505) (lf 1130484879457419272) (lf 1679505) (lf 1679505)) (node (lf 1135037413930598604) (lf 7305586267904576503816) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1269787) (lf 864777994370547742) (lf 1269787) (lf 1269787)) (node (lf 9076626847213796245654) (lf 95669054717996) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076770979996205891734) (lf 1130533258372415502) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310323415) (lf 7969822179145682452492) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1543626759) (lf 3359007) (lf 8560081973902582349860) (lf 1543626759)) (node (lf 7046750245) (lf 14228676692) (lf 7046750245) (lf 7046750245)) (node (lf 17114341567) (lf 8265096207105371308084) (lf 17114341567) (lf 17114341567)) (node (lf 14967038111) (lf 1107976778201088038) (lf 14967038111) (lf 14967038111))) (node (node (lf 25839664226315) (lf 3375445) (lf 25839664226315) (lf 25839664226315)) (node (lf 61026049777679) (lf 864770300809052176) (lf 61026049777679) (lf 61026049777679)) (node (lf 14564270279) (lf 116561923440716) (lf 14564270279) (lf 14564270279)) (node (lf 15638257863) (lf 1062977065811017832) (lf 15638257863) (lf 15638257863))) (node (node (lf 46731190509573) (lf 702640711203520528) (lf 46731190509573) (lf 46731190509573)) (node (lf 93091568025198314593337380) (lf 9371954881531346681884) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327403610181) (lf 1130522262853320712) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856946281) (lf 7969741112153366380552) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12684861581) (lf 918841537910636588) (lf 12684861581) (lf 12684861581)) (node (lf 105565532897460) (lf 7527172396562072010796) (lf 105565532897460) (lf 105565532897460)) (node (lf 123709622493385) (lf 1044920335634071572) (lf 123709622493385) (lf 123709622493385)) (node (lf 2056435) (lf 9076861010750892507148) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1122313) (lf 3375405) (lf 7969822193439333613606) (lf 1122313)) (node (lf 7046897673) (lf 1135030262339436640) (lf 7046897673) (lf 7046897673)) (node (lf 869299194305118384) (lf 7822338321638029361206) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 843811) (lf 1130534360165761072) (lf 843811) (lf 843811))) (node (node (lf 11745222795) (lf 3375457) (lf 11745222795) (lf 11745222795)) (node (lf 8781505959783715651750) (lf 1134986279256981520) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1679563) (lf 9298167936022699835476) (lf 1679563) (lf 1679563)) (node (lf 15638249700) (lf 1108016360619688046) (lf 15638249700) (lf 15638249700))) (node (node (lf 2080563207) (lf 79172353941520) (lf 2080563207) (lf 2080563207)) (node (lf 9002857885867424759956) (lf 810734801861902366) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704738771141) (lf 1130494775330652172) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880275) (lf 9076626821371245559816) (lf 16577880275) (lf 16577880275))) (node (node (lf 12953313425) (lf 1135002774548742190) (lf 12953313425) (lf 12953313425)) (node (lf 1548443) (lf 123156845821996) (lf 1548443) (lf 1548443)) (node (lf 1810643) (lf 1130504671606538262) (lf 1810643) (lf 1810643)) (node (lf 1148555360443678942) (lf 8707908115977032499214) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1597579) (lf 3293443) (lf 9002983966861419020308) (lf 1597579)) (node (lf 3557138469) (lf 12885450816) (lf 3557138469) (lf 3557138469)) (node (lf 4094009373) (lf 900815590502498350) (lf 4094009373) (lf 4094009373)) (node (lf 8389369941) (lf 882795697320525860) (lf 8389369941) (lf 8389369941))) (node (node (lf 24740957888523) (lf 3391803) (lf 9076861030542101807152) (lf 24740957888523)) (node (lf 90673421238059478307651596) (lf 1144052856904466556) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8412634141899923931268) (lf 117660629778496) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 972885282054144068) (lf 7852597349) (lf 7852597349))) (node (node (lf 9731956873) (lf 3162479) (lf 9731956873) (lf 9731956873)) (node (lf 62125695672337) (lf 7084360458003596869660) (lf 62125695672337) (lf 62125695672337)) (node (lf 1663175) (lf 139653010145376) (lf 1663175) (lf 1663175)) (node (lf 110016824881924623630630988) (lf 5534689829625983565832) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 3825393673) (lf 1008892084880957468) (lf 3825393673) (lf 3825393673)) (node (lf 101717107859607) (lf 1008893185466564638) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881991) (lf 747682759824424974) (lf 122610110881991) (lf 122610110881991)) (node (lf 1135041812513849524) (lf 7969660049559096819724) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 10000375941) (lf 3490065) (lf 8707745990788493377558) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 954875276826345507) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592303) (lf 139649654702126) (lf 4362592303) (lf 4362592303)) (node (lf 1826911) (lf 891803996086911014) (lf 1826911) (lf 1826911))) (node (node (lf 112710479126669) (lf 3227975) (lf 8560262136579375169606) (lf 112710479126669)) (node (lf 6936768500368374268044) (lf 774698308261478416) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729259987013) (lf 9371900862525073948744) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 1130533262130511942) (lf 15369543845) (lf 15369543845))) (node (node (lf 12013707411) (lf 3449251) (lf 12013707411) (lf 12013707411)) (node (lf 7717969971) (lf 8265060165114212745244) (lf 7717969971) (lf 7717969971)) (node (lf 15101173961) (lf 1130493675550572552) (lf 15101173961) (lf 15101173961)) (node (lf 1135037413527748780) (lf 6125057697579801018376) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1286299) (lf 86868935335966) (lf 1286299) (lf 1286299)) (node (lf 35737953558581) (lf 8264952087519248678956) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348821) (lf 738675560972320788) (lf 53332287348821) (lf 53332287348821)) (node (lf 1144050111280365782) (lf 7305793435686459179020) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 4765048839) (lf 3490079) (lf 7969822192339821985828) (lf 4765048839)) (node (lf 3825524745) (lf 1144030866671910996) (lf 3825524745) (lf 3825524745)) (node (lf 12819226783) (lf 1008905280094470196) (lf 12819226783) (lf 12819226783)) (node (lf 1843297) (lf 1130504673351368752) (lf 1843297) (lf 1843297))) (node (node (lf 9961376916589078724614) (lf 3539285) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 91277957943850287122137102) (lf 109960827043856) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 119310502125705) (lf 123158993305676) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911015) (lf 1099005862830047336) (lf 16040911015) (lf 16040911015))) (node (node (lf 117110136283283) (lf 819734301515366416) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973740181) (lf 138548935098396) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400632900) (lf 1130533257969762312) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856913457) (lf 6789194527430081380360) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10551816850382935736334) (lf 11544059948) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 516157) (lf 9371846803936382615596) (lf 516157) (lf 516157)) (node (lf 123159866687688) (lf 1071941933398343700) (lf 123159866687688) (lf 123159866687688)) (node (lf 8389501021) (lf 6789149494732342476814) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 4899086345) (lf 3506477) (lf 8560262118987189125158) (lf 4899086345)) (node (lf 1400875) (lf 917539) (lf 1400875) (lf 1400875)) (node (lf 680003) (lf 116560447045686) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 1130538758212337712) (lf 1925349) (lf 1925349))) (node (node (lf 11745353871) (lf 3514795) (lf 11745353871) (lf 11745353871)) (node (lf 8781505959233624260750) (lf 9372080975723843518480) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1663115) (lf 1144030862041284692) (lf 1663115) (lf 1663115)) (node (lf 15638233288) (lf 6124949611188743929864) (lf 15638233288) (lf 15638233288))) (node (node (lf 47832447049751) (lf 9664225296) (lf 47832447049751) (lf 47832447049751)) (node (lf 1499191) (lf 7527091324072197799966) (lf 1499191) (lf 1499191)) (node (lf 134705007206549) (lf 1130504670935449612) (lf 134705007206549) (lf 134705007206549)) (node (lf 2007157) (lf 8707745983091911983112) (lf 2007157) (lf 2007157))) (node (node (lf 15100780689) (lf 12080144436) (lf 15100780689) (lf 15100780689)) (node (lf 1564827) (lf 1144008871808729132) (lf 1564827) (lf 1564827)) (node (lf 1827027) (lf 972862741730230294) (lf 1827027) (lf 1827027)) (node (lf 9408965512754617893054) (lf 6493929535256949604372) (lf 9408965512754617893054) (lf 9408965512754617893054)))))) (node (node (node (node (node (lf 1106053) (lf 8523751489) (lf 6494001592850987663380) (lf 1106053)) (node (lf 123158188507292) (lf 900827140743299136) (lf 123158188507292) (lf 123158188507292)) (node (lf 1400987) (lf 7527091332868290822190) (lf 1400987) (lf 1400987)) (node (lf 2056403) (lf 1130533258909286422) (lf 2056403) (lf 2056403))) (node (node (lf 900799099506311300) (lf 3506479) (lf 8707691961886615994416) (lf 900799099506311300)) (node (lf 11745452171) (lf 138551552344176) (lf 11745452171) (lf 11745452171)) (node (lf 1613893) (lf 9298167919530025418806) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 1130522266074546232) (lf 1990887) (lf 1990887))) (node (node (lf 26939175854089) (lf 3342691) (lf 26939175854089) (lf 26939175854089)) (node (lf 62125695688749) (lf 6420241642551826022428) (lf 62125695688749) (lf 62125695688749)) (node (lf 12249052438445024641036) (lf 123159664394326) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 15906726059) (lf 8559919828922833928200) (lf 15906726059) (lf 15906726059))) (node (node (lf 118208171532423) (lf 711654507528044572) (lf 118208171532423) (lf 118208171532423)) (node (lf 93694038668630720082395158) (lf 105563719991326) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002017000365523092) (lf 1130522263121756172) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13724904574675183108148) (lf 8707836055084459556872) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 872488965) (lf 3482023) (lf 6494001593950499291158) (lf 872488965)) (node (lf 125906229502117) (lf 1144021520621748288) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559197) (lf 8265096203806836424750) (lf 12953559197) (lf 12953559197)) (node (lf 15101305045) (lf 1130531060825522212) (lf 15101305045) (lf 15101305045))) (node (node (lf 42334217707533) (lf 3375425) (lf 8707836081472738623544) (lf 42334217707533)) (node (lf 130304007577771) (lf 85771570872336) (lf 130304007577771) (lf 130304007577771)) (node (lf 12027736542807803314182) (lf 9371954901322555981888) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852564549) (lf 1130533261996294212) (lf 7852564549) (lf 7852564549))) (node (node (lf 9731940489) (lf 3482023) (lf 9731940489) (lf 9731940489)) (node (lf 106114751783085) (lf 8264961085922410414108) (lf 106114751783085) (lf 106114751783085)) (node (lf 1630351) (lf 139654889193596) (lf 1630351) (lf 1630351)) (node (lf 139104127639757) (lf 7969660047360073564168) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5973155861) (lf 10469531676) (lf 5973155861) (lf 5973155861)) (node (lf 135801968418967) (lf 138549069316126) (lf 135801968418967) (lf 135801968418967)) (node (lf 118211661586583) (lf 891797947900542990) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975260759) (lf 6789140486433576091660) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 13221798021) (lf 3424537) (lf 7231871364596804927524) (lf 13221798021)) (node (lf 1035927981531652258) (lf 13691805772) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8523341879) (lf 8265006135112823734324) (lf 8523341879) (lf 8523341879)) (node (lf 6376054815) (lf 1130531060959739942) (lf 6376054815) (lf 6376054815))) (node (node (lf 6346382602072256233604) (lf 3457353) (lf 9003056061838852423768) (lf 6346382602072256233604)) (node (lf 8707709976289488437388) (lf 95667175669776) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57730333745221) (lf 13422690376) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274535) (lf 1130531064315183192) (lf 7047274535) (lf 7047274535))) (node (node (lf 1220629) (lf 3416479) (lf 1220629) (lf 1220629)) (node (lf 16308953267) (lf 116558702215196) (lf 16308953267) (lf 16308953267)) (node (lf 5704933395) (lf 828747552714588168) (lf 5704933395) (lf 5704933395)) (node (lf 140203773485231) (lf 8560027915313891016712) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10478020865789331144716) (lf 1144003926154002462) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 466999) (lf 100067101294636) (lf 466999) (lf 466999)) (node (lf 6510288981) (lf 828747553519894548) (lf 6510288981) (lf 6510288981)) (node (lf 9372058511608756486326) (lf 8560262104693537964044) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 10134610055) (lf 3326245) (lf 9076861023945032040484) (lf 10134610055)) (node (lf 7046832165) (lf 123156241973344) (lf 7046832165) (lf 7046832165)) (node (lf 11806208975238779568176) (lf 1144013269855240244) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1843421) (lf 972874286937866288) (lf 1843421) (lf 1843421))) (node (node (lf 87420906365063) (lf 3539287) (lf 87420906365063) (lf 87420906365063)) (node (lf 97318524477583) (lf 9371900831738748370960) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107668906181) (lf 139651667968076) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908841) (lf 1130534364192292972) (lf 1908841) (lf 1908841))) (node (node (lf 810733704834072708) (lf 900827137522073616) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 103916265447573) (lf 7895981169550786134046) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974726248130400518164) (lf 1107970729612066824) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584161841) (lf 8707655911099364409352) (lf 7584161841) (lf 7584161841))) (node (node (lf 12819095703) (lf 954870335063883822) (lf 12819095703) (lf 12819095703)) (node (lf 516139) (lf 112161729380396) (lf 516139) (lf 516139)) (node (lf 778323) (lf 738675561106538518) (lf 778323) (lf 778323)) (node (lf 1139548161054703804) (lf 7305793436785970806798) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 1597573) (lf 8389402689) (lf 7969786154746709934100) (lf 1597573)) (node (lf 303139) (lf 1008911880586788928) (lf 303139) (lf 303139)) (node (lf 1548349) (lf 7896071250339426730030) (lf 1548349) (lf 1548349)) (node (lf 9224371956932425629850) (lf 1130538756467507222) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 1006739467) (lf 3473717) (lf 7305793455477668479024) (lf 1006739467)) (node (lf 26941055082509) (lf 16912769148) (lf 26941055082509) (lf 26941055082509)) (node (lf 97926681079912863791333380) (lf 139650191573046) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 1130533261190987832) (lf 1925315) (lf 1925315))) (node (node (lf 1225005488064806924) (lf 3309929) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 35737416622097) (lf 8264916049926136627228) (lf 35737416622097) (lf 35737416622097)) (node (lf 12249124504285601103884) (lf 1144031961552912470) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1941613) (lf 6051171642093026263048) (lf 1941613) (lf 1941613))) (node (node (lf 963857191810515078) (lf 810733699330375708) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 93696104730989123407757334) (lf 112160789856286) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426915254295) (lf 1071941932861472780) (lf 65426915254295) (lf 65426915254295)) (node (lf 134706483601589) (lf 9003056017858387312648) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 4630618117) (lf 3244301) (lf 6789194535126662774806) (lf 4630618117)) (node (lf 1026919682631049378) (lf 109964249923656) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 16980091061) (lf 117659421818926) (lf 16980091061) (lf 16980091061)) (node (lf 14832804045) (lf 792724804284579878) (lf 14832804045) (lf 14832804045))) (node (node (lf 81000834017446539126980612) (lf 3178821) (lf 7969885260326791331908) (lf 81000834017446539126980612)) (node (lf 103915728511141) (lf 86871082516496) (lf 103915728511141) (lf 103915728511141)) (node (lf 127008023060679) (lf 139650862661696) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241477) (lf 1107993270875504708) (lf 15638241477) (lf 15638241477))) (node (node (lf 11879456905) (lf 3277173) (lf 11879456905) (lf 11879456905)) (node (lf 97318457409680) (lf 864776897878818844) (lf 97318457409680) (lf 97318457409680)) (node (lf 1071978770662473870) (lf 698136016694919176) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 139104127590573) (lf 6124994647185017716744) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1261056277933637652) (lf 1144021518205829148) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 7010591510958326464662) (lf 7895990184446622285868) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571270) (lf 1044920335231418382) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310421719) (lf 6789194529629104635916) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1543577607) (lf 3473693) (lf 9002758795676143108132) (lf 1543577607)) (node (lf 3288653861) (lf 1008922877850550356) (lf 3288653861) (lf 3288653861)) (node (lf 12953575607) (lf 7822338320538517733428) (lf 12953575607) (lf 12953575607)) (node (lf 17114603743) (lf 1130534359494672422) (lf 17114603743) (lf 17114603743))) (node (node (lf 7527046286980775231620) (lf 3440973) (lf 9076861061328427384936) (lf 7527046286980775231620)) (node (lf 61026184060943) (lf 7379517363785671557136) (lf 61026184060943) (lf 61026184060943)) (node (lf 12101460469257547055112) (lf 139651399532616) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 6912794663) (lf 1130534362850115672) (lf 6912794663) (lf 6912794663))) (node (node (lf 5704491029) (lf 3383707) (lf 5704491029) (lf 5704491029)) (node (lf 64324987412501) (lf 1008892085954936860) (lf 64324987412501) (lf 64324987412501)) (node (lf 14430134419) (lf 891797947497889800) (lf 14430134419) (lf 14430134419)) (node (lf 16040911023) (lf 6789149491433807593480) (lf 16040911023) (lf 16040911023))) (node (node (lf 85837127663780156267462668) (lf 864785697394393132) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 532537) (lf 864785693971841068) (lf 532537) (lf 532537)) (node (lf 123709622509781) (lf 1130512368053829652) (lf 123709622509781) (lf 123709622509781)) (node (lf 1007723) (lf 8781695091172493295628) (lf 1007723) (lf 1007723)))) (node (node (node (lf 13355901063) (lf 3326247) (lf 8560081975002093977638) (lf 13355901063)) (node (lf 3825606665) (lf 15033720928) (lf 3825606665) (lf 3825606665)) (node (lf 12953559225) (lf 105565330604086) (lf 12953559225) (lf 12953559225)) (node (lf 942181) (lf 1062946279485440048) (lf 942181) (lf 942181))) (node (node (lf 11745239183) (lf 3440987) (lf 11745239183) (lf 11745239183)) (node (lf 131403384971407) (lf 123154966773776) (lf 131403384971407) (lf 131403384971407)) (node (lf 128107668906121) (lf 9371909876321398472788) (lf 128107668906121) (lf 128107668906121)) (node (lf 7584161865) (lf 1130538762238869612) (lf 7584161865) (lf 7584161865))) (node (node (lf 954862087519248516) (lf 1008895936393117712) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 134702322458773) (lf 8264925058224903012382) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470319253) (lf 698140415009931276) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577896691) (lf 7969822176946659196936) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671595665) (lf 11678277678) (lf 10671595665) (lf 10671595665)) (node (lf 1564861) (lf 963864885774172204) (lf 1564861) (lf 1564861)) (node (lf 1007699) (lf 1130500273559961622) (lf 1007699) (lf 1007699)) (node (lf 2089087) (lf 8560181040999756775438) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1597575) (lf 3195139) (lf 8560117993903508357140) (lf 1597575)) (node (lf 1400995) (lf 105560633008192) (lf 1400995) (lf 1400995)) (node (lf 4094074925) (lf 9298023799943902789678) (lf 4094074925) (lf 4094074925)) (node (lf 8389402717) (lf 1130500274499485732) (lf 8389402717) (lf 8389402717))) (node (node (lf 7453250302387237781643) (lf 3424567) (lf 8560181059691454447664) (lf 7453250302387237781643)) (node (lf 90671650296583557193433100) (lf 17046683715) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 117111478853765) (lf 7896161332227578953792) (lf 117111478853765) (lf 117111478853765)) (node (lf 8929278100447367282850) (lf 1130538758749208632) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9731956877) (lf 3260781) (lf 9731956877) (lf 9731956877)) (node (lf 7583703085) (lf 7895990175650529263644) (lf 7583703085) (lf 7583703085)) (node (lf 15906480269) (lf 1135030259722092640) (lf 15906480269) (lf 15906480269)) (node (lf 68727060930605) (lf 7305550239107557474312) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1543675913) (lf 900827138327379996) (lf 1543675913) (lf 1543675913)) (node (lf 105015777091751) (lf 963857189192777758) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151126) (lf 698139315632504846) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 134705544077493) (lf 7969633027961332547596) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 10000343173) (lf 3408145) (lf 8560117995003019984918) (lf 10000343173)) (node (lf 1368103) (lf 1135017070347386952) (lf 1368103) (lf 1368103)) (node (lf 9298023808193998979228) (lf 9371954891426951331886) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 14832738461) (lf 1130504672680280102) (lf 14832738461) (lf 14832738461))) (node (node (lf 112710479093899) (lf 3293509) (lf 8781623064364780814404) (lf 112710479093899)) (node (lf 103915460010125) (lf 7527046280379342618640) (lf 103915460010125) (lf 103915460010125)) (node (lf 8486466154191170060422) (lf 7896161336625625464904) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676901) (lf 1044943975603830854) (lf 15906676901) (lf 15906676901))) (node (node (lf 1543675923) (lf 3252619) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 7822320292945868685340) (lf 1466419) (lf 1466419)) (node (lf 1843401) (lf 698140414741495816) (lf 1843401) (lf 1843401)) (node (lf 1135037413930598572) (lf 7969669054559328321544) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 237595) (lf 900827138461597726) (lf 237595) (lf 237595)) (node (lf 9076653869361651826838) (lf 7084360466799689891884) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061472918) (lf 1071941932995690510) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310323383) (lf 8560117989505461846028) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 4764852231) (lf 3408159) (lf 9002803831672416895012) (lf 4764852231)) (node (lf 3825606695) (lf 1135023662652096579) (lf 3825606695) (lf 3825606695)) (node (lf 12819292335) (lf 116560312827956) (lf 12819292335) (lf 12819292335)) (node (lf 2089183) (lf 1130538757541249062) (lf 2089183) (lf 2089183))) (node (node (lf 25839664226311) (lf 3391829) (lf 25839664226311) (lf 25839664226311)) (node (lf 91276186993368266130636814) (lf 105562780467216) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15638012103) (lf 9298113888429124780108) (lf 15638012103) (lf 15638012103)) (node (lf 15638257831) (lf 1130533264412213352) (lf 15638257831) (lf 15638257831))) (node (node (lf 46732801187861) (lf 711647910458277904) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025198314593337364) (lf 10469900316) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972254741) (lf 1044920334828765192) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584211053) (lf 8560036922513145774088) (lf 7584211053) (lf 7584211053))) (node (node (lf 14832345229) (lf 1008913530458210348) (lf 14832345229) (lf 14832345229)) (node (lf 12416630964) (lf 7822320301741961707564) (lf 12416630964) (lf 12416630964)) (node (lf 1008925627905638600) (lf 1130531059751780372) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 2056427) (lf 6493929531958414721038) (lf 2056427) (lf 2056427)))) (node (node (node (lf 73735) (lf 3391789) (lf 8560118003799113007142) (lf 73735)) (node (lf 10920724719606016802824) (lf 1135030264486920288) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 565315) (lf 8265060179407863906358) (lf 565315) (lf 565315)) (node (lf 942147) (lf 1098975076504469552) (lf 942147) (lf 942147))) (node (node (lf 96217938911367) (lf 3408225) (lf 96217938911367) (lf 96217938911367)) (node (lf 8781442908838841073806) (lf 1143993478645940240) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15772262603) (lf 9371954912317672259668) (lf 15772262603) (lf 15772262603)) (node (lf 128108541542600) (lf 1130538762373087342) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 3691241495) (lf 107212048302096) (lf 3691241495) (lf 3691241495)) (node (lf 9002839869819446395028) (lf 98966650126366) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311307415701) (lf 792718755963994124) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880243) (lf 7305793433487435923464) (lf 16577880243) (lf 16577880243))) (node (node (lf 15100797073) (lf 1144009973803499566) (lf 15100797073) (lf 15100797073)) (node (lf 2056381) (lf 9298167914032467279916) (lf 2056381) (lf 2056381)) (node (lf 1810635) (lf 882790749182656534) (lf 1810635) (lf 1810635)) (node (lf 1148555360443678910) (lf 8781695092272004923406) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1335443) (lf 3318163) (lf 8707908119275567382548) (lf 1335443)) (node (lf 29140078338053) (lf 13087801408) (lf 29140078338053) (lf 29140078338053)) (node (lf 8389107757) (lf 109962840309806) (lf 8389107757) (lf 8389107757)) (node (lf 6241820701) (lf 891802896575283236) (lf 6241820701) (lf 6241820701))) (node (node (lf 15944059559941) (lf 3440955) (lf 7305793459875714990136) (lf 15944059559941)) (node (lf 90673421238057828838834188) (lf 6420169578360718196752) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8412670170696942895236) (lf 9371909865326282195008) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 1130522266879852612) (lf 7047258181) (lf 7047258181))) (node (node (lf 11879456911) (lf 3211631) (lf 11879456911) (lf 11879456911)) (node (lf 4362477585) (lf 8264952078723155656732) (lf 4362477585) (lf 4362477585)) (node (lf 1958091) (lf 9372081019704308629600) (lf 1958091) (lf 1958091)) (node (lf 110016824881924623630630956) (lf 6124985639985762959368) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5972877321) (lf 1008913529384468508) (lf 5972877321) (lf 5972877321)) (node (lf 135802102669479) (lf 123155906297886) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415303) (lf 1130494775464869902) (lf 135804250415303) (lf 135804250415303)) (node (lf 1103514964915290292) (lf 8707529812508821061644) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 11074117765) (lf 3522833) (lf 9076770944255903072278) (lf 11074117765)) (node (lf 100617059360903) (lf 954875276826345539) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362592287) (lf 8264961099116549947444) (lf 4362592287) (lf 4362592287)) (node (lf 6510338135) (lf 1130512369261789222) (lf 6510338135) (lf 6510338135))) (node (node (lf 112711552868493) (lf 3260743) (lf 8707836089169320017990) (lf 112711552868493)) (node (lf 8707709976289488486564) (lf 94567664025616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 40136939708425) (lf 963880278936961096) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 1130534361642156102) (lf 1892455) (lf 1892455))) (node (node (lf 12013723795) (lf 3187075) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 112160655638556) (lf 12282405043) (lf 12282405043)) (node (lf 13758963857) (lf 747682759421771784) (lf 13758963857) (lf 13758963857)) (node (lf 1957999) (lf 6493992579054663139336) (lf 1957999) (lf 1957999))) (node (node (lf 1302683) (lf 10940039198) (lf 1302683) (lf 1302683)) (node (lf 3825655861) (lf 810742498443296812) (lf 3825655861) (lf 3825655861)) (node (lf 48934106603593) (lf 747682760227078164) (lf 48934106603593) (lf 48934106603593)) (node (lf 1144050111280365750) (lf 7969876222341210996748) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 9597689991) (lf 3522847) (lf 8560118002699601379364) (lf 9597689991)) (node (lf 7046897703) (lf 117660831318102) (lf 7046897703) (lf 7046897703)) (node (lf 17114325167) (lf 123157382692916) (lf 17114325167) (lf 17114325167)) (node (lf 1585320401457348696) (lf 882802294390292528) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 9961448974183116652550) (lf 3359063) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 97318524510375) (lf 9298059812248247402512) (lf 97318524510375) (lf 97318524510375)) (node (lf 128106595147913) (lf 9298167931624653324364) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781959) (lf 1130537662458789992) (lf 16577781959) (lf 16577781959))) (node (node (lf 99516339626117) (lf 864780748316999696) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702591025331) (lf 139648446742556) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762089264516544363790356) (lf 1071941932593037320) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584210993) (lf 7231916385199915925512) (lf 7584210993) (lf 7584210993))) (node (node (lf 10551960965571011592206) (lf 11543273516) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 499763) (lf 7822338316140471222316) (lf 499763) (lf 499763)) (node (lf 123159866671304) (lf 1130534358286712852) (lf 123159866671304) (lf 123159866671304)) (node (lf 114852565098911132447113276) (lf 8560036925811680657422) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 598025) (lf 3359023) (lf 8707908129171172032550) (lf 598025)) (node (lf 3154485291) (lf 1335408) (lf 3154485291) (lf 3154485291)) (node (lf 1614019) (lf 8265105215404137693238) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 882806692436803640) (lf 1990885) (lf 1990885))) (node (node (lf 6420178585566483398790) (lf 3162467) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1450033) (lf 7895918118056491204636) (lf 1450033) (lf 1450033)) (node (lf 1679437) (lf 138552693194836) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 6493884492663606050824) (lf 7449976939) (lf 7449976939))) (node (node (lf 100615985488019) (lf 13087408144) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772796967) (lf 8264961087021922041886) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470204565) (lf 882790748511567884) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329169461) (lf 7969885227341442498568) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 15101075613) (lf 864791188510081078) (lf 15101075613) (lf 15101075613)) (node (lf 2056383) (lf 138550008840236) (lf 2056383) (lf 2056383)) (node (lf 1827019) (lf 1130522263792844822) (lf 1827019) (lf 1827019)) (node (lf 8523849841) (lf 6789077440436839301140) (lf 8523849841) (lf 8523849841)))))))
set_option maxRecDepth 524288 in
private def p32121 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x484e10a9104a35f46bc06f51b390021732419c0370105036e45e89371066036a40bc6cf00ba084423c808f059646cc410881d102e22944798941118621b441884a9047a05f406d449f88fe127a908c4a7241f037c8d688bca41b1b4c37a520b8c0a17fc2d751e7824a020a458c8b1128201748f35209806a048c04151f5806a048c042493b8c0a16ba338c47f008247d2335c6710cde19ac2c891b70706230449d87aaa40f0d9c1ed520586da15e43cf520387420f62900c2c90e850d7623991e503a2080c1ed83d908b20d9c1ae840ca3ff1bfc39051fd86fa0f628fdc1d1040546ae36a848109b646aa8fcc2e7227547de344868b004547d628c849c8b4b169430751f38ca2183a8f8c6cb0e8547be36584a6a3db074401e80c88b6f16dc43751eb80a6473a8f4c77308190eae1d283ab081924064a089010cf145a639a87390fc645a23d6c6cd08f246dc2c888c10f5a24ee479893a916f0854125481f903e22da499c93f1265479e45d917ea3cb00f409481d101260a9406351e38e061ce28f0c39f0495477e23b80290921474e23f91d2a383470439a51dd907a215a8edc2890819476601491bea3a701148e951d78dae44fa8eac94711ee197a8e9c4e7093d47460e8803d22c5473e23c86cd0b1612a28e2d1c50de1473600380130aee05a28e5d1071175472623983d8917322e445751c78d1a1d4a8e2c4a7238745ac48451c18d1a1e628dfc4770d4e155424845b7914a230c25344a588f212922dac5b50bfa16da8dec76f0d721a5a8ddc557092123fe23f88fea37311cc10151b78d9a164425443b780c202221dac3b507f20eda8dac6ad0df146ce02a808f000946c601c8065011146be43591ad926e20ca8d5c5a1096d46a600580070319469e003818e86f713bc045437786f60fc41bb51a58ca212b42d7510580e24412887c45f221d468e27186af0de546862fc85f308b61fe20cac035010600440654191832a004c0c8519f842600fc11647a3879e312a3cec13b02cd1cf63d1867f0f391cee39e867d0e751fee1fb83ef0ff521ee493887aa33b09fc16d40918122031a1cdc39b072a10328cdc13b031d466633d867d0ea5465e41f8509115a234a59ec0a7167922e649f88b9094d46560b18374a327024407f47c58ede1e7a3e0c7c10d0e1f128c8c215049b1b84126450f88a2143a44bc93d112d463e15f82c7050603228c6c7bf0f7a0eb42d8518b874216c28c4c0910191461e0e181bd0191461645d892b928224aa8c1c2170506008a8c0c0150d2d45fe36784a788f2129a8bec47900ba12a2497c923125d45ee19f840ca2f301140b45177842a1b7434b5175827a059a8b9c6dd00c609228b8c28105e5236649e88d8a2df1a5c3ea87750c1d45b636886f4891f11dc247516b927e22e23b8c7d50ee145a6153840c8ee31dc430751678502025407f51658f2a1fa28b1c13b02d1034632d84610ff50336066800901a145863e986530f721fe28afc1b9088a05dc0f0515d8f221e2c34b47eb8fa6115432787f90db210a431587eb0e0605ba2f1c64f22b5143e140832705f1142628485e30a1d456e3e984550ff5456632381b902f2077c8abc59722ab209442c51539a2a45463ff8d1ca29f2e8c3ff8b9c994f453c6538ca10ffe32928a7d14f1a32200c68b514f900e203468f514d8c6a1faa8a5c4fb0fae195c3a287fb07f61c320b7c7d10fd21fac3b786b30d2d05ae0b5800b02dd023610980390d760dac119408b811a001c0455149808a126a40cc0051032205a8a3c8f9108f24f4423514588be1ff28a1c6af0931450635886f6a27f085489f511f8902447a89fc39d049544f622d87f68af715e42ec456d8ada15ec307513b842a1b5c1245123875a448a89cc347081944de19f83b0a26b01140b65133a1aa2cfc0538b10a26304ec0c947fd8fa61ff2895c47f225544be23f8213008e008a896c5490c1d44ae2508531093d24c6317860e923b24fc48e481f903e24c26dcc51d0a46169c3074db79b7236dc30751298d7a011c24e512791e622da892c1e5031a006407f51238ede1f0a88fc5a109aa12da433c13d0819208e4118866812f070c04b42df85ca0b7c20648e9924623a288ac527223d215688a8854a2431f4c3fd511f8a4a0be288ec7d3049a1b7437087fca2371b841255119827e063288bc13b0319305e4058c16a22b253c47a5113881a1ddc3e151118c5e160a887c7d30cae1d443fd510d842a1b8c126510b916620be49b882e922b24dc48a51098fa21faa883c94111614416371824aa20723d446fc94f11bd238e41e88f690ef251c43b4825904a238a880c42521ed43fe446893d10991fde3e987f6a1fb22c44a0890a924b0a0417a46fd8cf61efa37dc6fb0cf61bf2413c827124943ee1dc840105f943e610b8219081943de14082c2a1eb1f4421987330fd9212e454883d928e212a414c829107943ce454888b928e222a878c483090a183a4b2c96712ca008a877c5450b2d43b61ad90e6a1d71c5c14e50e9867e439e140842b081943960db8625039523fe35c849e902b205447f8678910b249c442487f929e21fa871c5490b0925164a38944a1c3229c86fc94f10a9217647e885c929b253c4a650dd9052214286dc1b70146073486cc10f21af212c4a38836a1ab43545f380a5157d435605180ab15c1434e38684070c1d) (ReplayFast.packedGroup 6 0x420491390d1255e430c8f788bb220e018c8fe9021006a049404384ed09d6139486790cb114a42ea958c6bd04614abe09984d901154aae09792ab219e13b404552ad856208c2955d2a9219647f4810825520ce00e493e819b2081492609b808f005611e49249236a55313ac49b52a7807208b28fec12f23fa022a952c063010547f68fe84eb219547f601b91fd2082493e030924ea54319442d751fd806e04bc8fe90c300ca497626c8084a3fb00dc8749081025e046c7fd80550d9e4974239808b097248dc461886f23fa08f41648332a4bb0684856411b80be046c92e85732175497602f924f2542420492e84b9004a00e401b906720421aa412a90cf09de137c86590c30aae22c424852a1a54242b408d82e708e60cca950d2a120ce017c08d92a38072020a950c26b04a2433c8fc9080a53f017c042511d89d6022a2b9c03b01050bc6178911c8ad715cc2b5523780b648da891c6e122454a760ed8206a5371db48df87ab11da22d294cc2ad01271c1c0495297889e11d2907c05723de0b3c9075295867e0dc2949c6e104914a4648586f08aff15fc250528f8cb207b2049c093051543f687e86f0a2171a8c047802f052602bc885848ea51b170c686528b8cba081a944c6d1250f1aac37a52858d5a4832941c45b08194a060bb823ca4ff1974102527d80c2020a93dc62b0fc949e61c98192a4ef0db42c051e7806a479a93ac6270b0549ce0e8855302d549c60fc8c90a4df1a9c2484b7b96f62e240bb8c7096f705ec0bc8b7aa4db196422c81eca1d71b3c16590ea800b001406f52698d5e127292cc6a10fb61e22921c33f06e549061a08144a2cb459482f904504b64142002d1ad0009472e8e584a891731b1445c522780c644928dec9090de123fe2bf88fea36f196c0f64e2189f2025a70fce1f1c42183a87dc45721f546be40988aea31b1b6c25b51698d6a12728b2d16520aa095c825516584be09c4821512585d2447636e8248a1d746bc11e492192421d0a86dc6e3096d434e36a84b6929f1acc8b44947a1e2490a40bc105102d2506370918c927f107486d493d8db249023d6c05b0f5919ae02d866a9273019c8924927842a4472491c7d721a5241e20f90ea920b11fc93449038da21bda479c759244d23c623f91bc91df11e48db48ad8fa245923f5c7eb0bc5072e0db81ca83bb06e40ee41e38372078a3efc7c90fbd088e1078222839b06dc0e641cf836e073a0e3c1b7038d07260db81c8891711dc245448d88ee1232249c477092507860dc81e083bf06e40ef423d842208f2254c47909511fce3e587f2895711e425548a5898e496242fc8ad10bd214e4568852907f22b441f4821914a208240ec8f31039230647988c091a3249c46848c7924e231a439c92710e520ee493883a918b24f4462488d927a2232438c93d10e1227e4a3889e9037251c40d48cd928e2332450c94f114104e64a781389127253c44948ed924624e2416c941105913ce49f84f2902724fc4094679920e19e2475c9050cf1232648186788be323bc2f848a391e217c2450c8eb0be1227e47685f089e7232427943ed91460fb244ec89f07d9210645083ec903722741f64139908204e2002c81b0009204e4098004903b20740024821904200128f7c05723dd49ae0309208a3d7130c8f55173842a45ca8bfc05d22fd1fee32787faa29b1f448a6514988fe45228a1c47f228544fe036913ea23f01bc88f51418dae45020a2c1c102891dee3ea877a8517085c14547f58fa61fd23fcc7d30ff1092610a8248848f085412341d9837a076211ac213046908ce1098232845f084c1174231842608c2122c2150489126e23f849a894311fc250470d8fae1c323f4c7d10fd11f9e3e887e68fcb1f443f244b7890212da1a4c219069115462428550845b084c11641ed837e07b23f6c7d10fd9127623f849c893311fc24c511b80da446a2d5c6570b55475e03691d6a3f301a48fc516188b64582068c7d301a14436038910ca25311fc89450f58c6a43d2934c5150939499e1eb842307b1499601186890491498e2a485aea4c3074c2be9162858f018c10a82e704910b0616083f3058d497e3aa86f0a377131c8dd525d8236022a92dc08f01bd496601891baa4af1c0c39a50e980c6493a338c6b50ce123f622b90e890a321441f688fd114549563ae86f0a4a7018c8f0486f914a21ba928c3910819493e0978082a49b1d6c378524b8db21c0c34b511b842a0eb488d5249903222ea923c6050b71491610a839f0dc2091a06ec17301b9092e10a824b04920e4416f51e1842a478246bc94711ad46ee23b869f2375212e4258466a46f11e491b52438ee2183c0a08550a483471c3de449188ee124291fc42f081948f6174824d80da08541d6824ca4771b142535235842a48d291cc0f5004548de2c684a8a20b08541cf9104a46b0e7488251d5a3aa235a8f0c6e123c148ce382860ea4630ab4206522f8fe2348a916c7db1a4116ae3a891448b4b16ac2d251ab80de46aa2b5c56b0c1d48ae23182029227250448952298d4e156c3c34937825e022a490c9371241489e14986a30a0647fa912c0370111474e35791d2a447046404252218cae43c290fc0ef0115474e2bb91d29137253c44d83ec97d31f6c5f4521d85c610321aec12906b9486e3b787bca433483c8f752178fb6333290ac0370109)) (q (ReplayFast.packedGroup 6 0x2c401152f38d6a127a978c62b0fd14bbe44b8858a5db1ae424e52eb8dba091a974c6d902dd4b9e129906ea5cb214c46e52e3857a4b8635b8232a5bf15242d852dd84720e2296dc8851131210619c82391082221416c52d98ee21e7a96bc7a91a194b560a681caa5a70fec15f52d18bd2142a967ccc70b9233e25acc71b16b115a62b4860ea59b0ce444d52c7a58e141a965c0eb05f14b2642281aaa58f234442752b78d7608ba422c83d108949be15e82850e6948fe0229168a05743fc1ac422d808608b27a9c0a701b20c1479ac1e31e5f043c02cc83b10b5013e027805900ba016c7974059809e3d4c02c8f34809f013c02880532055481e35890cf807208c2856c79f0f320cfc91f509d827a0d22840c64f0ff1419e2ad926ea0831af4270890485e301a41784f958d1a1e7a06ec03f0461036e06e80db219d167635e859c9ddb11cc33481350415036e776908101b609847ca40dd81b63e54776908101ba094c83340dd81ba1ac48b64eed81b63e5490390cf258e42b48eb9041256e481c86792c7215a3bb484e80db1f2a16dc13290668b6f010c2db52c781b63e54776826f21394b1620692c38ee60d22960c6570ff14af612488fd116d481e06d8f951dda09cc84e51d380861aec1b78232a357010424d50d18d7a011c2504eef8e160a2a776c0dd05d21b7412390d101ba0ba436e8249000e091c06d8f951dde3bb48d590cf04ea09b48569067072e0e4495e51aba2da0372868c67d0ea6195c22d87f8a1971a3433e879ea18704ec1b4816ca1770dac119459d808e127a2ccc59d0b32183a810c47304193fee26989049fab0da40b345d78cd2175a556c6af09c6241247fc04511fd241602089049147142c416c8d1114516de35884f786d208ca253c4bf094d0d7627186f6856f13dc386424b867e0eca06ed0d101b63e5406e82b7219e0e641258fd5007e419c129826504d20d72125c2b7219e036c7ca824b213a09641378265210242b483391d700864adc820424b856e433c00380db1f2a092c840825320ce010c81080db1f2a136c0d290ca89b713a437d44698b6e08f21b3c6d509b61be2125c0db1f2a47e489d8ffb0592013404781032432430c36b80db1f2a3bbc7768367208206740cb90ad2042092c239920686cf036c7ca91d7235642b40d490ca856f001c06d8f9504c209d4139826d210242b484e9067008e010c01f90bb20423f5426582b72186014c1b39041073a091416482e71ff6023c081921886cf036c0cb8f94856f036c7ca8275215a09848409235032e410206ed0d1056e3f541b380dc873312e437d436781b601fc7ca40dd81b63e540138eef1dda01dc03c882d219e0e64833820f04a609941349081213a42b436b91f923ae3fec820808f032e067c81090cb23a611cc85d83db08ee0d9c1258071218647bc45d88bd103246b406e439981b63e547778eed0d6208cc118842b25824104234908104ba0964856909d05460e62234c06d15590e6696090411dde3bb41ad840d08d20e641ec52c181b63e540ce8197215a0da4810482d81b63e5403c80271dde3bb4130827504e609b484090ad213a419c960801300e201b403490c320823fec0cb808f23de408445d8369105a08b40b3828d038a02b2960d2c1049619ec119823106b60a8c16f840d072e0912960c2af06ca08b295fc6e304914af6119823106ca4aee151840c856f036c7ca82b720ce09b4129826504d2433c1aed081213a42b48eb904101b63e547778eed032e0d7481052b98cba083215bc0db1f2a4aec85682b72102098412c92b8a577036c7ca826f04ea4ae684e90cf05622aaa15bc0db1f2a3bbc77682b72572427215bc2b7056208c48cf867b0cfa0d6c12582df0022091c145839708194ae613990cf0d62475c119904106d24ade0cb9020856f0d9415b52b580c6482206dc0db255f13ac955c131011549762c484aaa3fb04c404251f38d7608ca8ddc06301112aae358823081b704c406d411b8a9247ca06dc11b01b5205e2ab84908237046c84e881720ce00e493e481784ce093c13190cf2102475c85642b7856e08b206dc8172186019406d8fd5006a497240bc8172196022c08d909d09da433c555825b21012aae25c90410b1a3fec02a84ed219e1b1425488bb220e018c27290bb114a20cc810481781b63f5401a857380be020a092c0350109036e82090cb01b63fec092805f23f90496865904101b63fec02f84b909b215cc2768833218642ec867902100b6163401786c5239646ea06dd0412196046c84e808f020a2aac25c881703b604944198055023642740328063218642042c686cf0596036c2544125824a4102556c6d70d6222dc124823311fa08c240bcaab0972046c84e81052082432c26c90c30b6a16340d08aad215a066c0b990212556205c840806310654aae01b802d005e419c85d836915a71af41194aab8236427408280d3013241048658ad32556410455585c515d52aae56d817915552b4e86592af15ba046c84e928f07de0fec22e84530586171455d8ad306062b0a957d04121964aae2da806523fb021401b81258336408208dc11b097224da08dc13302364474865411ba556420403181330ae642ec8fe9021024a3f54015811b1ff6489c86892af218647bc45d91070aae46ec24890cf0d324ace36b84ed0ded049608d8ffb2556) (ReplayFast.packedGroup 6 0x3b643658e909223100c3048d711b1235ec365c6b10dae478448d46c98bf618341ae86030c12248c20383fd13960bd408c826504e609bc364851b05f20094006800f07ea0b0c08486cb1222140c6ce4911852603bc55b46cb8d963a8435188f30a0612fc3acc919224e123a365c6cb08f20a4c37f86d70eb2386473f86b10d4623cc2818697122227443b588148eb31b5c201860923ae47843ac86b112371a5c411d3570ef51d6630184a30c1216e470e8de71c5a140c2c88be08d93011c4e94119880e0ff44e582f50bf6180c306860912460d74006800f0806046436484872456099c1318d571a8e1b5c35791e10d2e1dec27191b48d930464695840706ba0ff44e582f905ea49943ac86ff0592352c4798911123a47c49ac4119880e0ff44e582f902320d7401c8db70bf6183401d851b07ea101c16183fd13960be417a9265037a180c30486c9245635fc13382631d4239fc92991d706f63abc6fb8e9d0b66163c5868be1014a2aea364c40707fa272c1ae80391b6e17ec306803b0a3600dc3ac86ff05ea0b2401283f50586180c30486c91ae223cc488891d0e861b2c88a8e1e8d931d641fa85fb0806182413382630d92140c6c48d6d09da1b5c8da837b1b2616141bc87218ab60d445dd46c98d461bfc0de8b0b0e42244448c891b123a449c41187430926088c35f86c902ae22dc6e3839f1bc549966af9265006e099c1318ddd1db23a448eb8e0902320dec0cd8ecca6b3101c1fe91151a9d49966af80391c5548ae9158047007634ea915cd4b0072387289dc39d235136762938e9893a701146de81c1037e068c0cb8e191bce0e740c649cb9396274c6ce8d3b26c609cc12486d71c4936764e989cb26c6099413382490dae355a6b9c12101fd274e4e589d31ae2099c1278d89227635ca6c7c101245527860e181bf26b9274e2fd860d06ba00ec28d83f5080e0b0c4e589e11b6e00ec3ac8d8f13a638726c7c03b04ce093c6c785031d4244ec71c4d8f8eb22f924f0ce2b04ce093c4f049cb86ba00e44e58d5f04b209cc4f0ce4d22763b624e5c5fb0c1a070c0e0912f0a360d7401c83f5080e0b0c4e58d2b04b235cc12486d704e636224e5c7590526272c4e9c50317c9272e6a582591c72092436b82731d410d761fa8407058627541ae83f5080e0b0c0e083fd03864d7c9b38db713960bd410a89e10045272e6db81c10386272c6c789d31dca0b3472489db842a49924e9c9cb13a6140c4ed860d0382180c0e18d9d042a008c240852e93b707040e181bf01fe14e44ed80230d06276424e935893b711fc4ed93598eb23aa26c7c9cb0382070c6c68d8f0eb20b346b9821513b6008a6dbcdb726b236329b3d35f06ba0fd420382c30c1a07041fe85fb0386146c23f8023042a0bd49ad8d9d139636dc9b38d8c9b6f0a3c1498e289b3b367416782cb1c99367630686030bf618246ce82cd1b6d4d6e0e181bf26b54d7e1ae83f5080e0b0c30681c107fa17ec0e181bf1cde35dc7398e1526d20a5428d847f0046085417a8e2f13960b546d0935b8a6a03fa1aec3f5080e0b0c30681c10bf6070c9ad8e6f1aee4d7c70a93690a3611fc01182151c5e1a2c341825506ba39aa9b4ce15052a07040e189d30a06397c23f8023042a1a0c717849d09ca4d961298d42a6bf0fd420382c313a94d6e1fa840705860ff49ad935f0a560bcc9b253679ae635ac6b882cb0522272a9b2d35b0382070c9b2829313960c344ed89d9004527560e081c313a94d966b9824f04b635c45558d8893ab08c410986810045274e0e081c313a627540115363a6c6093c1328d3ea6c7384412c8d3aa6c34d84133825b1c214d86712824f1c894d7e1fa840705864d6c0e081c31c924d7c011821326c14d7e1fa840705864d6c724935f26c3093c714535f8d0208c29aec11d01fd4d6e0e081c3042a008c340935b26ba08c4714535d8d021b741338ed504ca1bdc2768d5aa6b717ec306847f0a364d6c148876513b54d6e340847f26b60a4c4ea8503046238729adc2311ae1272e0e081c3139627240115359852235c20efc17903bd22b6318842f11594d5e1b5822ea6ab02ac0e653538d6a1acc2c053518e12183a9a7c61925a94d360c0818700454d2e2da85b90a92177a9a4c5490ba2160a17dc36f05f54d1e14382f8a68b1e343c98696a6870c549a0c07902254cfe31f8641193d4cf6343867b0f3d4cee30c933885430c5403e81128187030c0ec429b85420f8414d52478ca2491c2975339883a028c0e6533789ea146a99ac4350fd14cce2a285c10ac14bfe31c92fea0cb104c1819332a09b3d24832826120990bee35d823485ef0bec1fd82f6a66709fc14e53318e1e4422997c64f265b117c890532b8c564422994c6e1048d4c9e2a78144a64b10a4884532380d20912990c88d06a94c7e329915aa63b13f404b531b81320a5a98cc6b704614c5e3f491091f2b1acc7ca8738a38f1a1c8e35315873a01b488b53138eee4272988c89b10ea0a62987d30905b54c3632b915aa6171adc117530990ba221a983c317043a0a64982c3eb06a94c0e35d86b70fd921e643c8358a60309fc183829ca5ff10d48844879911a21e297ec6b323c5039627e80e5012d4bee11b87a507694be640e88eaa5d318ac219864f08b644243fc91210e524ba297ac0b925e94bde140832901de1d4422f82f8a5eb))) (q (q (ReplayFast.packedGroup 6 0x242c378875d1abe1b7489f8d37246e14946a7409d8e0645da040c09d0102396c249808107ea06f41fe81bf026211d41014081813a020473581c1037e02b40c7818d073a0e8471788630c1216ec30185af090207040e1802304262462056c09d0382070c6f680ad06ba11fc48d8023042a38ba1aec5bb06ba248e0e081bd0bf618240b4927702cd246e0408e6b0382070c897891984aa3852056c0ad0139218e12a82611c2a00e46a140ad9bda02b401b835d8336370a056cded033e350a04ec0811cd6399c04e835d04da09d41308e151cb638bc0218dc3037e44ec056482b837a06fc0808910902709d41368e5b09ee385204ece67010239ac0e181c11026008c2408e6313a6350c04e86030c1209d41308e5b1c5e478489f8e7b1bda16e42c88a649027020473582131c2a085412a8e2e8e4309b470a46cb8d6a1384352c51309390206040809d250e01da249c1a91a850dee8da87e8813b07040e191f6810301dc3558d77080e0fd40408e5f0926350c26d8e670992027494386850e720af4021837a89df14dc102409d8d560274273c5310ded027620383fd0da21b5c36a8e731c5e0bd47318051013a4d6c6d0808f05aa4862249c08100ee124c73384df89de1bea249ce5f006e370c2fd86090b76155c2c185bb0d56180c30484ed0dee1b543698e631cf616bc25d858b196d0dee0d28dc286bb274c6a141b58d5613a4379408180ee1aac023803b008a38546a180811b8502760e181bf0202040c07f8da0810309a41298e5b1c5e475c36b8ded0102066c733408189ce1be203bc35d010201dc72f8047007638546a1809d04da094c7358e2f0d5e139c36b86f8815b065c6f6409d808a370c01d809d1a8501de0408d771cde0d741fa8407058618342fd84870d46140c28d80ad052a385401c80431a86370c03b809d834a399a03bc0431b86121c0de85fb0c1201dc11786bb1cee161c2ad8c4f029a2cea03bc0391a8608ac03b84cb097e39ac1b38e6280ef010c6e180391a8611dc01281bd091e22bc0da8a29166a01dc04e89ca836b010c6e180391a8607040de81bf032e068c6f68e5b2352063c1e885d3040d02b62fd860d090e146c0408d771cde140c1ae83f5080e0b0c05680390086350c6e181b50346396a0dac1b51b860dac48c8bb8836b370c24385fb0c1239dc2c3891a815b17ec30684870a3602046bb8e6f0a061a8c1ae83f5080e0b0c70a80ad1a8601241bd81b506da1fb45f48e7686f7350c70a82691cb506d628181bf16c606f40b5807f04a62f5471793151bda05e40cf8be10ba2399a056ce15037a2c2c01280371b8605340de822310ca449c352849281030d741fa8407058618342fd80811b1a02b428d8ea5036a356c01c8db71c52137c1bd84ed04ce3b521bdcebb0d9636cc0de811d06f62ad458480a517a90dee25d84bd1d920dec76a46cb9d7604143658701897613ca365c1311569137e292808106ba06d46ad80391c52101c1fe824f04ce392476a86d70492137c90f82f889e7274c76441b5810206d41398ed4836b09940da8e28892f065c70241b58d62096472481198dae1bd2056c047007638a41328d5a81030d741fa8407058618342fd81190d961c8405681b50076146c24b808109e648ac27682671d4113ce1498503156e0c8c5f244978c1217ec01d80370b06183428d87210526125c2818bdf0e02374427985251b991c060de86a5829e2c2a24bc03b2456099c37d8ea0836b0fd420382c306ba04643658721036a140c9158d4b1246125a0dac6cb02320d741fa840705861c8405681b50a4a353c6a98293004a13cc9158d4b008a34cc3528863105e35c42a3c08f020a02ba279c60d0bf6121c25d851b17a906d61ae81190d960fd420382c30e4218342fd84f3090e140c28d81b489e748ac6a584e3092f099c6ab41b589720d7408c86cb07ea101c1618721052614ac6978105104606f45858d4b008a34cc24b814f17bd02b636583f5080e0b0c1ae811913a634a42dd87210526009430681b5037a17ec0df80ad090e11dc35185030a3627445858b630cd214ac5f18d2f0c86186432f808f020a23d4057882b105e14944598d4f092635ec409854711421c0427940ad87ea101c161835d02321b2c4e98721052600949158d4b041e01142708d330d4a14946a784791af614ac697808f020a02b26bdc0571ae314ac6974bbb84ce2c3626d8d568d4b1a9410d829304464d8c13383510dba355c8da8d62815b02b469949d3837a06fc09889118cd20812390cd2b007600e401b8db71ae2099c6c487210da213b48da47219ada35c46bf83f50bf6100c3048d9306f2161c39046cb8d9604641398d890da2362413289111ae11b2e08c835d0d96274c58682730a5636ba586c273161a3a84023886184ca3892056c86110c6204c417814901592c3608484bf1045274e29282731d6d272e0a488128d97099436549238da2468a48cc1bd029a2c2a365c6cb00ea4d8c149835d07ea101c161860d038217ec30481c3225e010c358851b04de24649ab858704b238e46df8e510a06246e2ad8bde9233096471a46cb84de046436886cb12231ac437a48238a06442a365ce1923ae379c26d819f1c451b26201860923c2208a08cc35d001a003c1fa84070586183430183fd0bf6100c304892313960bd408c826504e609bc48886c91c56) (ReplayFast.packedGroup 6 0x2adc9084149894634ac04780d31a86027c040804b037e34fc03982cb0d9e43ac06f837d235a064445e925c805702040158d3f00da34dc2c685bb0c06182425185b11a56350c04f840707ea052416482cf1abe12941618d5b05262aec29c853b17b2172c5f644a58102350c36e87030ea601b469b801708061824975819b1a664a246ab82671a761adc8e991770f621dea0a4c081005634fc0368d370b1a16ec3018609094616c4695808f013e012c0a4823f04861a9406f91ad117a12ac25286c50972355c35586f68d4b16346958d43080e0fd40df82c31ab60a4c5e1817716cd0526040806d1a6e16342dd86030c12128c2d8809f158605246ab84c10a72306a0a4c1bd0b76180c30484a3010201b42d88d370b1a2c5c04f8ac31a56101c1fa85390a6a450461082bd01562eba015c5bb08f234ac04780d31a86027c040804b000e101c0de83fd0bf61824108823705960bcc9b1825b04ae355c6a386b10b6e08cc699836b0056358c2c28559162a0524002409f813e1a944158105020e34aa415c6a5020202044158d2b1ad6019c4b68d6e93cf06f40df891092db06f40df819f12223612415c6a5013e0404040804b037a06fc0848d2f00d601a40338d4f1a7e34dc36782050cd2354c2c6896d118621bc185882b047a0e146b3496d9a7e1b3c255482b8d4a34fc04f936304b6355c358920c8d4b027c040806100ca017c41589d30d4a36040828da6905735bc0828d988d4b027c040805f12da06f408081bf04060ff41fa858d08ea027c040805f12da0404031800710561a944f0c19b1b7d1a960408007020206f40df82030c0620ac04f805f12da018430480650b620ff4203806305e61a940cd8d9692db36140828daa9057248c272808a8d4b07040de81bf020a0b2c5b6819b02ee35b460483d102cd027e08080810096101c0de860307fa18240df8d770d4a36840818d4300c2018c03289d31bda38bc1798e631cce16c410886cf0b1a081404f8aff014a14cc5c6409f88f2023c06c84ab162e22ec0b9809f10311a9602f80671a8637b4415819f1ccd02b635a803b09ca1a92040c0ad13c200dc01c896d156a02040df827104ce4d8470c8dbd13a6388c89d819b1bcd27860568083026202b24b6c0ad13c22acc4b649e1956a0204109821526c125b655a8ea113c2362404080ad0a5636bc082840703820fd42fd86090386274c09888331d8a160c6ea855715c625b418b8023157200e415e49e1956a02b4040807713ce2b6420383fd05f2278256cc0ad023a06f40df8205158314dc04549e1815a183430189e1257e14ba4f3ced91d42101c0e083fd0bf618240e18e4505ea0b349b082570d6e00e41198e89004602341b48edd0b0e37542ad89e6956b02b403b860d080e180c1fe86ab09da1bdc36886d70daa0bd44f0852e956707040e1847f0076008a514cad9154602ac55a44ef842600e401144e79d520484748906726ae3bc2090ce2b1d2216dc6ee40ad824202b42778d570102139c20383fd0a4e0be412c92bf1c89048605684ef1aae02046c484e7080e07041fe81c31d6e2b0417a82f915663adc6ab81091d4212fc0908a2909e12c260e081bd00863f52562c26f1d1104860e081c3037e04844b2826504de389474480431baa065c89d8e00958302b42778d5709ce3b646c48081038606fc5608ea1097e27446b98dae958302040e081c3156744bc43044ef89de139c306860315661b542974ab389de139c03b86ab1582135c37b44ef83860fd42038ab3057a139c0de83fd037e048407f82f509de4502559cb09156606f40df853304092b0630686030a5d2ace29a8b0895632ac455e8ab3060e2b5255ec30306222af2558cab1158a0c6c5604b0b838606fc29c80fe961301dc35587390d0a1bd248cc6ab0e721a1437946c98ebe3072273c0771232139c36449d593aa130c25f8e9c93ab3a642648eb286f70fd42fd837a89cf1aac8f186d109cd1b2603b8919015a02043648d5685f7010c17d46c98e060964132826f1c8a389474482150dba1adc4ea86c915d3003c34b491980ee02b4040840707ea0af435b891915d22c246c48b0b0dba09647224b0b8a4a3adc029810916163b8436682591c8a0bc41248daf0592023c9084b0b84b209bc72291e11d112c26368807707ea101c15e86b70de92ba6056807707ea101c15e86b722da355a48cc1c3038244bc25c85251232240c6ab49198972246425f89031d6d246625c89031d4102b603b840703820fd40e180ad1232218c89782bd0925218e2928ab7099613144314ab79a9e12f46a54919810209cc48c891b010124660568081080e07041fe81c3225e24646a584bd1a9e149c17c825b257e34fa4e5c0ab156102b604082730159124e35a8492815b2adc4e58d5f01021d740568d5309aa149c6af840707fa34bc17c82cf18392ade04089cb1abe02b46a98d2b1a9e27446978a29837a06fc090891093a3023c082920e939734ac04085251a9e1d9c301860904b609c469f8d470dba0bc48f0913f1a5e359c69b85b9020a16445748539197d02b604081c1038602b448c8d4b225e246e1338d3a923309cc04048638a4a3a62249c51323c502b6040827301590d760e081bd008605a2056c2710d3e34ac6a3802f04ce096c69d8d3f015a22948df8d3323a6358a056d1e11ace1b0c457910722d6)) (q (ReplayFast.packedGroup 6 0x482404046f78c061824099808b09b213ac2d744f380720d7226bc1bd037e04bc8dc449f8d561ce224bc49f092e00d400380df08e6020224fc497000e00d40978080892f04c4056808b010612e427584ed09b2012c02f8063124601dc24b86b706ba08c415d849f1baa066c762449f84221b1c12d8da11aee399c73192491b85125e24b819b1c46095476244979baa09546de435d85664c6203bc9e11c8101360df804d0972127c752835d1c5200cc35480771ab613ac27684d91d923b5475d86c504aa099c1358e491cde3a3409984971c0a48dc45d9107102e376401b8922892f44ec93e407780ee0d747148265026a39ba03bc1bd037e2adc411804d00ea01dc24f85bb09e20d74714825304d239248eb8e8c80ef0d74714804d09ae01da1aec04d092e3b242748ed506ba00e46ad80431bb206fc37b8275032e3a3489d8e04892f0d7401c8d5b00861c021aec04d06ba3b5427684e91ab63b2424b85b709e5125e026835d1daa13a476484ed0e02356a1aec49f009a17ec30484971ab613ac415858106ba013424b8d5b09d63b244158ee9093e3a942aa86090bf6160426c8ebb0d8a1a7c10984b90382070c6ec8031102e22bc8b592371c0a018452a80229057013424b8d5b09d63b240468e8d1056069c6ec482b838206f41b78166892f084c02681c10386125c75d848109aa008c764806f1047067c7024497893e3a9401486e7009a12e437b827304ea39bc7468b091bb2125c77288191dd2419c457916b23de36cc03482e71615206635d90ba892f449403684968f5b04ac559449f809a13946ad84e11d92127c380c1a51bb1127e24f8e29008e01342728d5b09c23b240e081bd0352059c1b48e8c893f01342728d5b09c601de1368ed4809b01349558d5a809b013437d8ed4809b01dc752804d000e06f42fd8609037e09b413a82731c523a3473786bd046642ec2398135093e0da410486690b0901de02687011cde01dc031806d1ab63814139826504de3b5471487ad1d1901de3808e6f1c9201dc12c8d5a80ef39243808e6f00ee0134203860307fa182402f806500c2274c6d982f31d76381476485b10596163460d4701837e01dc026804b0c06182409a87011ab6017c031806500c2274c6d98e491d76381476485b10d9e163491b8adb1712230c06c886f25011c061b38ec909de13ce0d48e8c89df06fc09a81bd23710d9e0df8135037a244203bc0771ab6132c25f84c91daa3aec7648367009a005c00388191c92094c71443678d620d9a03bc04d00ca1c0475d404d8df63b544b68ea5009a132c26384f31ab501364118d8d0df63b5403b882b12da3a94277895b1b66023c34f802f08ee17ec306851b080e0fd40de89651ab6040c5148aa312c60b1402182251bb22b240ab814b092201348d7496589de25b475285fb0c1a208c28d8d8d080e0fd40de860913a600dc01c8ec90b0637641628557166e32c40558bd692b7070c0df80ff05ce392413082551ab600e471444ef9056208c03b86fb1daa070c0df84ef01fe0b9c7248261131913be4b68ea51056208c6c686fb1daa101c0e083f5038636cc4b284bd09963aec6ad84810a4a008c27782c512b5259641588231b1a07040e18965020626360428d5a92b736cc10a8e49080e06f41fe8ee505fa0b544ad898d014627224b6c6fb1daa070c0e0912f1c5211fc4b68023042a0954724496d838607048978e290df63b5401d826d1ab520ae415882382561bec76a8ab50df63b544118ebb090207040e188190046392410982551c51208e37d8ed5037a070c4b68ab9018e0ac4714826d10452ae60de81bf006a00f46ad8dd9034a2ade4888ec8956b00d401f8d5b04da38a2559c0410a2a461a4b6c6fb1daa22f428a8ea5097a22f428a8ea509fe1bec76a896d024a356a4b6c69f0d8a00a4418848e917b101c1fa81bd03860324066803f057d20c602988af22d6129a415c13500ed208e8fa8d5a903307040e1821500e2008a3d6c5b7032e3762277c1c1038613ba3b5c64903c51bde72482611da919d603892be894b21ec45542cfa1aa2a9a0a4c1bd037e082206fc1bd037e080a035c06b1c5e09cc722406b84b20984735402d84de38d2015c081000e350c0158d2f00d200b41fa840701be00b4040802b1a5e01ac03480670d5634fc6a1840707fa4a246af82f5059a48340a4402d810200ac6978d43005a355a0a4cd371a7e353c30183fd080618246b383b90b7216441c28c08805b01a412d8d3e8057350c040802b1a9e01c469f802d04b6355a016cd43010200ac6a7807100de101c2528d37000e0fd40a486ab005a0b3c15e44a59a7e095c6a342cf86ce16dc6a9819b1a6505266a180810056353c0388407000e0fd406fc2c3005b2aac9b1402b9a8600ac6a9802d01bd04de28088a0805b05246a1802d059e357c16492eb094a355c1be86dd010201b469b802b1aa6128c695809f002e04dc6a58ab71046356c38186b70ea645dc3f7876b0f621eb46b344a58102001c20383f515564a2416141379a860204003840707ea1b2c16192b101bf2eec69d402d8102027c695802b1aa605244f3806d1a6e11e4047804b037a14e429a80df106219d40168819026e34cc8e684a5161900b6016802f1a7644a46a54675894619d410792111a7644a48a086a5956e355a255c1bd037e0812252c4a30d8a) (ReplayFast.packedGroup 6 0x357e2158d5e9b0b24248b591ee9b0343842334d7f88560d6c95d4d7b808212826bbc019032535ce3ba86969ae3195c3fa4d6f80be27226b6d10f182135ae03182449acf0a04215802b21da0af26b1c3eb05b1357e15f8d5b86b6103269fc80d1a2934ee32d84610ff934de0b181d89a671d3434b4d298f621a5a65fc54b0b012f6638d8bd8996f191c0f14c2181b228a260ec747056d306e22c840c981300fc9564bed82fa191c0f04be98856058c06281d897cb189499c4be188020b125efc2c1058a0a041994bd9814e0a725ebc1d106e12f560539342978711247a94b0b8c662c2a4b6c4cd12d92ace31f8ab292b71b044ad4abd861e2af2253c053094d077e32381de9777106496a48178062205a0ddc13f24f104e60dd81389773107458a4aa188422a82279c12d09e52ebe26491d8971b00c48334b898b46448a477c05b11dd2b2632c8ac8827b0d8c09e457f8d7215fa5c1c04725612dee214932a96c718e499a4b3780e2436a59ac45522b6492c3fc4b17a60a0a5a58ac62326a92c36311884b26a92c2e24b86b704662c260b081d895ff18740a7842103952b6e209831908cd2b6630f933893a3188c4e84ac988ba03f40f64ac58bf20762561cd871b0a183a55dc18924d92ae68ab81e0956f078c02c8110956b191c0bc81e0956716f48774aa38cb611843fc4aa18c4a0732514c17703b9278631180a5021e20d441b90df119a4b440f149d58e6645324e9c65d0415274605281cc939311848db438f87d610ec233837f86fe0b5a1c6c38f07ca0e3209ec13d258525b634f90fd23b115fe022857e92b71a6c92f49238c5e246e27a811a9223244448d827304c23f6a48dcfe304b23f7a488cf111e26096c78d486182f205ec5c148138616112c16d47218d66470237bc1a71a65139e05f87348807005c8c043fd8c060ff4890422f82a2053c55041b5829a071a090c69f091d01ae269802d8a2644a2015c04d024200b4015806b045e125c0408071005a00ac1178497010201ac03481b4845f08bc3908e6a845f09cc43041b58056183430181b50a5d00ae01680770056350c6ab8497123506d6016806b0dba06d489f822f04e609947008e250d6e125c040800704660da40cb8dd4845f00b46f68e6b04da385435b84970102001c40981971b8506d60da827504e6396a0dacac51cd500b6117802d09ce125c944808100de183430180670a5d00b603b84e7092e00ac040802d1bda35bc12c8de925121b5c03880691c1206d46fd8d991bfa130c4e8402d89b617ec30484e700ee125c01592870dae00b42db86ab0102001c119836b0b0a100c1fe83b90c061b542dc83f5037e1fa437b92f313aa2dea37bc6850d5606f40df87350a7a14fc102402d8dee00b471746f784b2097472d4497807e125a273c07712220d9a26bd1150ce90d9e9b18e2f26ca3852090c04d0c1a180c1fe85fb0c120d9c26b86ab0dee244411781210e7e1ff427389230dea1b542d7896d07fa180c39f87fd1caa256c71e496d84a6387c716895b8b161fc468949239c82094c71144e78d560acc94386850e7214c437d422f8d564832090d28912221bdc35583671c9a256c7668ef504a609741ae82b310563a440908025045e3aa49ab834b09923bc4273876d1045244635581188def1aac08c80770dee34dc69f83671aa61aac30183fd0806182490685b30772359c1c2858f19011bde03b86f712462444021835c92470d9c35581c10c0618240df920d12da248c003818f0b5e1b5437a498d80de16ba37bc6f712db138c37d482b808e0d7237bc0771a660d9c6a985fb0c12160c6a5855700ee354c355860307fa18249068d670dea4a2436a8d5f0ffa353c2d7858b0fe233ba26bc4d7009913be497878689af13bc26b44f3856a145c06644d780ee1bdc27984d7105513ce6a384f31aad1bde03b86f706ce086c1ae8043000e44944b6922b1a66357c6ab8d530d3e229436084c7220e242c926496d92da3b140d48e8892db09d46e381a51d0925963ad8cf88def1bdc6ab8d3f04be351a4b1cdaf04ea3692488c9111a7634fc1288d4692b739341298e2a9047207c91446f78dee208a488c91104d2097470849119c6a094c70c482b9d1209b470c44d784ea135a411ce8904c238d2380ceb7097e3a8237bc27504ba3912279c26b04ea34ea26bcd5704d2389224bc6b7057608c203bc07700c2125c9358080892f137c03b8061092e07040df926b0102063c27986f7223620aa03bc49700ee00dc26b84ed2555137e276893680ef1c044e984ed092e01dc48886ab0c1a180c26f808700be0194481852e89bf04bc091808100c6137c0d08de904ae37b226fce6704ae390203bc49709be208c03b89119be2371c0cd8e8490471aac9594077807201dc71181a11bcd01de12880771bd11c0624b88230e0120ae4158e891c4a0944722482b905609ac12f8e109057386412a8e349047208c4158df11b8e066c4e98e84905700e41358dbd13a6069c71148239c0237540cc8e888e03125c26bc4d71d121c042798e2504a243a47224701892e3a243808e6b04ae391226bc49709ae1c044118e2f04be396a411c27104b638d2380c0630e01135e24b84f309ae09ac12a90e91c69135e70c825f21d2384224bc60d0c06125c26b882300be018c03280611bd237b412d8e01251214ba411c4d70e03)))) (q (q (q (ReplayFast.packedGroup 6 0x27a6215828d06960864200834106b60af405a80c1004627a45008f6780f20092432c3d11ece3214146834b00f2088e619802582020c2c11c8f6b208620cc0458083200e12e4012803b20d61aa41118865224e205c275906c9ed70c2c11c8f4c9297252c3ef4f67837e10ac080822506d60d6c509c08314263c4e1858c32942701e46a28a13170b0aac2064a139ed61f6c7b34a0f806a020a4b1c07d1cf646d486a810112c62e141059087067e283c509810104921b8483383b2970b30441858247048a4c8c36b806d1e2603649478b84a1ab39ec8da91b718da0404105833f075e283c509810121a946de73d91b5182201f411c8ac586162b128dac07d085611d28d7d1a31a9209c46ac4fe18bee14ba78dc079078e05dc7984d2f885634ba789cf131e363f828d1cd451cba09d4736508780d2421a8cac4f50a5d461e305852e92c7018c4b14fe380f21d047b44fdd9e2637ec78dc2751fc53c567a68fdb02063eaa787d16723260b0a6bfc33710352fa60308ea8958b0f1c8344963885620cc9048083044a0dc420082bc80fb258c03e83d11fbd258e8e4807c8f6310ac6bf82b106d22b122bec23919050eb63198be880fb346c215857d042a19d43d8833f1fba0eb41d986e10492005c034806322a601f4697912280fb01f46c9896280fb45843e9833f085638ac2068d290546370c35c87971b263c3c03e8cc30bb213c2787cf0f1e2a09ac78d4d2f844e1ab41b9496392c634ba1d6cd1b0afa1ec403683ad224a44f48a94fdd8afa3f748ab5181837e0cfc21583b30dc2092403481ed0c02195420682a32436370a8abd1531a354196370806904913f7655180d122362f5e17889c88f6315f468d92eb265235ac9918bd70fee439c8a780d90f612f5e85d857c8f63436c03c83c71e2915f62158fdd067e15f40808d1b040a06f47159065075e39fc1d891530fa61edc3dc87b1081a2f5c87c82a3054e370c69b83710af64984478879923361ab403784f1266e150a7eec57d190a30cc1e3810104722e7c06c8fdd127205dc814513b80be445404151238dea45b436987f6a22b002407f50ef8e7e4c32873d0ef1861436e8738c828afb3f7c68d81bf21b60cfc1d7818903e207a48a9842b067e38ac1d88d1b0fa61edc3d890f9081a0a8c1b88373028e1df488a87990d2e15f487851158f2e341c5a88cf30c4a2bfc972933294f71ffc53d510b8cfe1bd286dd0db186543be3ff8c36a1db108496490e4a1b7321486d8fd4a1d7224c4244fd580f23f5286dcfdf1a36436c64250e78ffe322286dc101047206fc21583c71c6e454c87c865b21b639fc030927d24d60d0c419800f044a2f8459a86b306ed436e0df842b0fa6196c55189c921f2017c04191e71066003c1128be106ee1acc3b78b349cff10ac0308e7f010543560c2906782fe419c1064e7f844a39fa85dc2452646421e036928ea0cf06fc21590652306008c20680b50c16079404b5065885608940af83709fbf39ec6514fd584720f1c7a74f538e7e4482788c6d9238e1efa77ac03505793bc607e82f29c4703646cb87411c46216a774c06722cd3b9697593290fed3b8603188b69b571f546d54edd8022032276cc0fd0a1d397e22f8e5e9dab04041054ecda35249f2764c45d21cd375606082bc8713170487742dd85ba0fac16b82d901a61fc46ea81ec85bb0e1c1c481710fe207b406982dc9d7705dc1c54eaf8b9233ca69bc6331a6d3aa602f928e9d4b19248af4e99902a46f2748c06d248d3a3600382449d134ca4886824500da16d2742c101041939fe01b83709cf734fc68d4e77986a2e846108c869c8339046434e7388020de2737c741261d39ae1b582be97af06f45eb840c8e4b212c0e34723a3ba365a336c7250cda1c8a1aec42f044a0d741b087e69ccf201c68a43e187c2119a67acad919e92f862158be106e1398e38787e69cbf1d343a38daa9cb713d428d85310b3939561b8840d043609f414b4adb8dbe14ba252cadb094a41926f4c40d13921c2c6f44e51a1e205ba726cc27047231ea493c4610cb64bac4938d3a9c93029486c4e45882a2742720c239186938f65a889d119b938e62fa86050a3538d610c8dae9b671d446d94e2d87f20dc2715c7d7050a10326cbc6491b2d38a65fc8be516a9387621687c910ee206c5ec83371c3a336a712c71704fe0a62711c88505b9369e0628da69c3f2c0406c8b189c3b0dc431b821b26360762708c82910f938265d88be5163137b66f68bc49b8f03e46e34e05866e226a700c44903c537f607d923881ef07041a090e681e303dc07840c382be030a6fdcfe1264641a265bc0d9089232da6fbd0651be321ec4274ded97ca2c9a6f4c0f30515379e84387db21152f5e21582a917ad378e2e08cf29bbb21fc4244dd982b2057c0114dd582e20e326e8c3c51909373621691949b8f03cc0114927849a249c03489c89b8710041f9837281e303c40114dbf98fe05e45bf477b86861dea411c823171936f61b98375008608c2533ca6714d61a5a6dbc71717c536ce22f8d3b050203f4564911b05f91c3627d870c9b5f0d040114dab8856439c87c83430d2d369e31b81d89a531edc6944da585ea367417c4da1807e2aaa6cec069116d36661a1840c9b2f03640f14cd3968627446694d93986603645cf4d8d8cfe19ec3e14d8986860de26c3c6df00e5) (ReplayFast.packedGroup 6 0x206c442837e84d709ac837494b90a6252a8ecd0e718691c8e3918be4a39b11242258ba2a3932fdc0518b52a3833d3c79e826b1ead46e630385f90b05460661a8b1917623824893c0a32217213c843c87b05354156424844b21be365a821c84f014609fc43d829680fb0c2c18a8bb0804b01f48218639037a00943e8842b0202415439490870416118487c8b34a10f421c86ace671a39422632d90f0a10f0094651505580fa4bfc821c0251d092ae63238ab89fc71d148444f69a1ae044a422c845036539ae30f8e6a9dbb283c01a8edc9ecf484c2974ed98eda208a409c81320aa4b9c7b24813902609841369042921b24544864ea98c3e1054735c14f0395090e98e874f0046090c17e4e2380be018c1794da588020d8415f4b358fa22a8c068865b0db239421e7c3cf19452806215836f12c70aec0ec435d88a211d20ddd2d308e9009603e835d037600922bec7d10856357c15f85fb06d61fb20ddc451020212ac5c28101040a0c9c22883d11db2258c36e8da4804b0d742398e6b06ba0f4403e87d108560404456906b095643e45c28205004a2a8c068865b0db206ec39488351ca21f842be800f0016001c59a87af032636222bec101040a2a8c06886d90cb60f44493893d186615f45008b3506861ebc1bc91311b1314ac4e44a01a10e28022bec013080605a46c441bba0d610ac3f38e230afa1e341428ae8804b01f41ae8e6b020212ac5c2906b07a206ec975916d00492e163e8842b0c722d8c75492fe804b3c4c6428101095601f43e8828d069608146198b85047220d4821906f1ece09b449e800700493d9e8438c84970b10ac146834b02021f9c2be836b000e3d9c64241bb82020d74735842b095601f41e887d103764c8c122800700da15f45c2863916c63aa61b6835f246207625c2c101251e08122bec42b13aa4bfc3f3836b231d06ee080835d1cd610ac255807d115a0f443e8828d069615f4394883503760ab45c2863916c6342e1b681d8970b3c4c0808205186601e468591b7170a001c0128c8919062c9c63d8741029e4042685cf6b1ed232243a08c82970b040449ed27d1d52020a0ddc07d0fa210ac08084ab21f241ac4ea8f13081a0af41a1835f16c61fa461985f30bee2e142408697127a040410280c9231200440f684b103752e1603e842b13aa30cc15e8f13170a24f649e8fe2970b04048c4852e906b10ac1ad8b848afb01f43e8842b1cd604041ae84ab21f241ac4ea88ad1e260f4497f87e7264a388c619877d0f1a0dac2fa85f30bee184413e82850582463c04c8035001e1a5c2be80791eca204e79f82551e9915f67898101241a1b5429780d3127216e40878835106e21fc46b8d0b0896204c16b87410af9342e67b8b551a163bd60a793329cd711ac1ae4e23885639ac3f3435d88560d746eac45117c30c9c23a4adb885608946ea493d8856089477a435d80fa24f483588ad0856115423a87d121aa06fc0f88aa321f20d7419f8e2b237234a44f4c00f004205a21aec455085611d40f8906b22461f440df90f9115a040449391b500f22b6c1a1835d224e07c432d89e9236e48240418be1001e2cd256dc42b081a46e415191b7224d24f68858453037e388c03e87d1085607c48e0833f081a0a8c1538373264a1e342f985f7067e10ac0df8e2b127a19d48c08f3b03ca14ba49ec33f07623bc40f28189127a2b6c3de51c180fa22b40808c33238242ec7ea8c84a38346d46b591b7190a08e480491bd99e6053c5a851b9885610341518370a36f20cc01b801302d146d61e38c84a24f3d047b882551e9d442e71190d580fa1f44215810113aa11b410281bd0c722d8c97f8729056a253c1b181d89c4710ac711845308e93f8e68e8fe31a293cee36e87529c4710ac23a844f190a388c7898239173e0f1c79d90689c4730dc6058e2316dd426e32b91210ff21d1469450898e964d12835c42b0f261cbc3f35029848e4bac6b586d71ed2422413a909a9fbb00441224f3b846e091c9918d6b0dae3c4c7ee80d918653c6e369910b0f7d388e78984451a2a30cc11c8e22958b02940e4407d80fa2b14228845d1da939fe21089d09cf709bc139825920ed2fa65f48858958b01f4562845508c23b52562ce7b194601f4235807d089e2b14886823720d6091c9759329264609146b586d700da113c2298f1b18162dfc06c8e7e9e373c6c73f80d9248e2e8c5ca80791e753c6e78d8b6e9cff0c2c7ee4ac580fa114c2278ac518162dfc644830b01b2192421c8079156d2b16835807d08a60fe486a8ac502022dbc1e3807902ee40a473f8f4ea1ab08e4619508780f23daa835c46d00f93cee3d4817b1e75419e2a28ab8a00f18040f64f758ca64cb26d5c101040936960df8281227e367445b8da503da005c7ba8dab0c021c0c6af4dab9b5645da03ec07d1fb7346c88791529eeb001c008842b044e0afc15e873101913bc619f83ae92c70a0477842239eea3cc41c28f4e80fb39ec03e89630446328c6b7c3d1048a4c8c03690bb18660c2c6428d93173e05dc7eb4be9908e06c2111ce7b0446328a4f4c0611add088e4b1807d07a2088c4f48c85142701e46198d93061608e47b5805f1fb527a61e88c851866219603c8be91ed5088e4b183d1190a346c03e896307a22194080820513d201e4509828d0696088a509c1bd08560404112836b1425)) (q (ReplayFast.packedGroup 6 0x127c35b8fb704da3e9a3b5c44d0ed5479606e91e50056103277fc0791dfe46dc8f8d1bd1f3137466e883c718d93d9e7b382fca00f1d846ae42e7837e115c1ce82e7200e0b7a8f1c1bf0fa648740684e219aca1f6c6ae4cdb8e36336a05bc287016e38828edc43b08cd476618f831517992e560bd81771729474634686850f853f6e7ed8092a32f17442a484952221465618a8bf6a29f4cb43fb86530dc21f0a896c4fb02351ff632987fca0cf4bbc1c34fab86e233c41184f6b8c922ada39bc6b70e6d3c563eb91da894b12947ae4eef8e921d3c34b4ed58a92174431784950b013abe0c2817f004539de07e8ac9184e01b41794e6f8126396e211835c9b331f546cc4e4d862a0c8c5f94c27984e0be2048c091018e00441439347184f0bcc36e88b697c718bc8964b3d967a2c3c0528be29427200c5964095812a3bba432cbf501462d42252ca0f006a004406340938202284c3e8842f184e21940de820b012611840e9d0f91a7d024e0808c270416284c43281bd004a10bc3e881d3094a0cfc22c840d0c7210bc97f8b630126342a252cc3323ee3d4c6138a1310ca18e421781d307764bfc5b1870f06da076404c84a5194534fe31c81bd25fe2cd438180d0984f284c21787d103a60094080846b095634fc31c92ff16c60db41af8c2703b1373631a914d0e4e2cd269fc02503a6284c619807902022fd4456807d095611cc23583d1085e1f4469f8635229a1fa4393835f081a0a2c04980090022025412280831e2a08e46424d3f80fa04040668d3f167b028c59e4d3f9dfe35ac8db8fab1f3208e4726814f164d284e68d8d3f10ca284c0f88ca2818718dc21680c29b2f20cc50781d89adf2fe44018bcc942700940e9810110ca082c03e847308d60f442168bf5186635bc6428079020208e45098f6b1066283c0ec8fab0c6e029c66e486583a600940808205041a0f44239807d17ea114c0808c3316a2321485d80a300f208e44328fab141e3d3216ec2dd1091078e8e681e3173d35fe328919498371e546e6490790b218f642381ae81bb33c406e837083a7241c21681bd18361f4c0e9863925fe18f423080d121f21c0c59a41d39a3634fc0e94d09901a2fca678c3710d760dd265bd1970225306e68e8e6703a52f667578cc2910f07a44a341d383a6328a42ec33f183518f676a81d3920e10b40de81d30fa218e45b1863d08aa43e43e89221241d18f648381f1173e009461991e3120e07c45fa91cd04fe078e06c8d1d23a24c246cb41d3920e10b40f88e6f08aa11d417f91f7186609fc0e98ba101b2112432b915b0e7e0b6c443885d196e39dc8b08d0883a7241c0f88b9f120e33c473791f7186610b422a847505fe453c20f87c904fe06e422481e310ae206c19b81d283c711248ec81e30c7a35fa0e9d1f7186609fc20f8907085a39bc22a847505fe33c48a78cf710ea2f643e981bd1b9a0dcc1ba906703a6074438787171cb6336a833c373081a086c13e82989c3b191c2e0906699e3346c48381f11cde47dc6198b9f04fe107c216845508ea0bfc3be80d919ee21d44a18cf10e2e4c043ef80990c3a34dc6794cf1885a115423a82ff04fe036467b88d5089206e420f91d910ae216c70e8885028e058c16d8cf10e7e18748ad93330ca634128ecc449184232dc64191611a09453e0f88d929cdf241c0f88e6f229e2e82737c025120e07c48f891d9060a09fc8e680d922a6347c68b8e6f1b2d486e1b986b71b7906ae42c88470355484639f930ea3c301e40884cd381b23cba613c0930819241e4838b5095b3040449fc47508a60812483ce8515b2241c217893f115a1f9c3f4870f0c6a334c8fb4ad9804a2ec4618831d0146241c217893f020222b43f38c270e1e2b64427887b0536086c1b983f921b30cbc23a4cd3883a028c182827f19a63e7e6f8829c9aff11240dc845508461f2420f827f19ee456c43a873f1c4a0b6c10d88811afe0dca72ac1891de1241e4838b5099eb118c10649078202083468d80251866478c211893f23ee028c13f8907067e33d2702c067031933d620e837306ea086c0a38cf4920f09fc051841d004a478c0db87c917ca2124427887b052e241c10d8c8306e6110c7024cf5a3c2071a16ec44310fe224c32c82dc94d719540f64a41878e01e40d549e9a1aa328a4ebc4f5128d24fe49f8e84933f2f9467a493f8202108c90d87d1127e115425590f9133e24fc080921b040a12ac32d802513ae028c3e8842308aa43e43ca8101241e1f4400e800f14d627a48788a4f018e18d43f0814f14821c647cf49d78fa2108c22a90f913ae483a49fcb51243624fc3ca8025186639545fa921101460c1486c51d19a3a3454225874105b539562298423004a034c5fa81bf251e028c20e827f060a06dc3e88d1d1a2a33cc3e5844b15b22124427889b10f60cdc14e8e550e1e1c648b191d119ba011431a9336a4372d4468d8c3323ee028c13f802523c62f94427887b120e345290cc655031207b21bfc7cb06fd3d4e221844b1911267e4cf920e99ef112486f887f03c60b6c31e8f52927f47dc6198795239a2e7c5a880d9060a486467b861f127d48666cb8857107a484656c8cf299a7107456c8cd2a41f3f8c98651f7804a2fd28facb550ffe2d3a8f8cbf723cf2fe43ff8bf2a3c70c4c1828bf286ff0dfc6cb51e19be20a5a1bfc85710b6) (ReplayFast.packedGroup 6 0x2b6203ec279084a01f4238802505a62c7c58c8b27161e110c11c83bf04fe37ec8348e5907da249c70f42d384f20fbc212807d142606dc238840f1b560b741698c0b178a2cf46f642d380fa1c8c22182391bf641a4814892705a60fb216ec07d004a30fc60182dd04723b9483441cb8832187c0ab81ca95b331848ca8bf723922b4e10e8faf233e4142556c44517d9290633d879a84f3040413c820c928f0a0422e8e7684f309e4012845108ea0c9c4a38c6116a6321c5fb91c906720efc20c821d029a0f0c0e3494784f2114423a832705fe1e141bf910f128d267e051910b17c9251e8f3821d23ea479c636889181462f943ed910a86ff00941bf4785804a30fc5938c83178a37b438b821d224d0dfe62e87ff221e318a13cc10104f20832150c04715a509e668d8025054201f413c8c3f178a302c6f68b2708362cf213cc2a104f20404197837e85bb1c8c11c807d004a2c7c5de8c6305ba2f92391c02518062ec458c8e090672106c10e814d07872134446835286ff01f423a843908aa114c1bf8723211639643ed83c304720fb46fd906905a640a21e1cbb1043a4602150cc85004a284c15083c315b211b46d581bf22a63b9461987db047238dc7ea907905660a9c822840d06a2402401b91748cdf20cc01b801302cd0f260be864707164bbc0f043c3804a317a150c279142600944a3830b0472422c83d846d1dca454a13cc2790efa0a845e28c87164e028c337871719050a860128279256e2dcc3be8101054208248ec83c3079231845fb8ca50672087420b843b08ce43cc1aa43c9804a0f0c3be8c1b11221e141e4841b067229046b74891a0a208746848bcc85431df4012810108a211d417f8c1b06720efc6998bf723922d4c68b821d082e0d547d38e191c36223c44880cd107621ec86e829b052e267c0e3876104fa051c150905f081a2ab466284e92586050c8884d338efa443c6994d3f911a2162699d1f518db306c20d83bf0672479c520c21d14822f9260dc02518c22c7c62e8bbd01461c5c3374b738202083413c8101065e2b6259ec21d20850fb620d87c9067222741f68841112e437496e87f11c512906990884c8e4700946308b1f18062dcc5de8c63239a1c8a509c025128b0f1c1e68c3e86ff00941df8b1f18062dcc5de8c63036e107406c827f06fd09e6080827904191f76356879a8f0b11748f1865b01a24b0c09f82eb03d90f265098b5487870f0c61f83c918d90f0e1df83c3188d09e66ea877d0f0a11d417f8dab148209f415387dd1dca034439f8d1b004a09e461f8b2700f218940a683cd177643b4441c84f02e220ec4e480d3022109e63e48025128e110c11c82d91102220c4a2887104f2106c1df8e33108109e658f8c5d0c4a10841e380790fbe1d8413c494798062c6420d83bf067218940a68bbb21fe0d5a3eec0250fba318461a8b53190e347c68b84191ea606dc3e589468fbb00948738f5321b642ec3e482390f12106c1df83391c6641e4420889b0fba1d5c4248bbb169d29060df8025167a29043e980d1081a4b0c09f8d88948300945208c6116a6321c72083bf029a38dc8048bd9827a1032520c02521ce290486d4b3d837e4c8c122806d03da004c30092c4948308e40808789077e38dc20692c31faa252e00580130105251e3a088408f13318c3ff8c5c8f0b114c6d5466f8c4a10844a58aa08cb30b0c15f85a7807e47ca279c01b001a032224fc7890cde1e120afc7471a65024e29784ad0a8500960128fdb02be06f421787d101260404105845d21f234fc4f441958e0a14ba0afce85004b3f6c2178093020211440af84ab032a2d8c1af8f151fb610bc31c8b6306da076497f8793004a145c39c4195804a057c7ed88ad1c9a11cc2178101032a1fa431a80cd167a3bfa0cac02502be3f6c4568e4d08e60db40ca81011fb610bc01280cd05f7145c8a6419590ca47c20afc093221e057a0bfc00702d1057e0ca833f1fb60094049817f183618e42288101095610bc3e880dd03b2057c0ac8e6f05be4bfc778927d14e610bc228833f1e2a0d043c987391de20bec3e8840d050e43e4011818b0af614c403c8bd906bb3d547b782511e890d06217921b0fd905fe2288101095610bc3e8833f081a3c5487c820506820b7c17182e1115a3bc41d8921903d205fc1a182230d0e19ec36f85511fc21f44992860f09ea1ce21a1d1631f550d06217835c844710bc007934506ea010c1b940dd83a203720cac09308a23f6c2178025020222b42d38401032a1fa45b187e70be617dc31a8205019a2cf407e8f67236a196438191b7093e3c020cac5a706820d0c7ed842f0f260d8c279863903e24bfc0ec8517004a040439c81950d0a1efc3f088b7031a46d4642807904451f860088007019513ce01288651fb6169c1b188ad09e619668da865889e73f6c0498451085e11d42d3836309e646d47ed88ad085e0094080914d019a2cf432cd1bd1f35169e7ed842f004a169c90d87e68b4f024c2288fdb085e11d43e880250b4e18e40f892ff0e1e47940ec8147190a2e7c68e8ea502ee21644238a408b4f024c2288fdb085e11d408084ab0fa2103417082e31e2a22b41028fb90fc2253c564865909ea14bc30785a7128d3ee68da8fdb085e0094080914d019a2cf47dd8fb90eae34528fbc649089a07827dbc42f0f2a18c43f6449f8e72))) (q (q (ReplayFast.packedGroup 6 0x369e20c814d17760d5c308877d0fd1364e4248951a1be457a440d0671d490b4686f8893113607741688386888f1d0432481b90672111c3e58307103609fc4a88857110130d661a830717ed220644087f31b660b6204dcaef00fb040403e820b004a026a6c4cc5f043a2fd266dc40d07220bca04dc09b08aa443c6c486570ff21e9403e8cda9ae706f46b94d8980fa026c88791611b263c4c5cf80791866341c2248647156d2e565ca8dbe9ae718e47284cdb98be2e7c6198c850892336c6104cf5888a336a5ecc45525812f5e35d879a967b017c88a808496130bac2064019803238121d3c75b0eae3fd203ec07d0136074c0f88fde83a711840de87d3086a074a175c3a705d52ba63bf81571e5929b68f982330d6e1f9a03ec10100fa08320bac3a1112101f6080820500fa026c22a8175084a11d40128aa301a2220c1d08d8880fb0404106847300f9006600c801301fd267e8788d730c1d01f60ba809b133e0abc1598e85004a115403e93250fce17cc31886bb14271f143fc499f933e36aa4f0c44901b227824cfc09b154603444cf8e85013600940ba807d167a18c4177816b012227540d58b1f029e31524ead009202e0954802499fa47a2f5a447c8190d762ba2439c6570a4a456a0bac1751d091ba60df87d321f23732177c4550852448c35686ab0fcd05d60ba8daa85d704fc3744175820205d4214809b004a0bac44181010136443c19742eb81a22a8c0df845505d611d4177887285d7196c0688aa3065e0bac8f183a703d91ba63bb8348879311141e44175820233d40ba8ca519422cb45e680250dd2311a0bac09b02020814068875102e90bbe3e983950742103417789c882eb009403e846f0136040410280d1154605d42558455110621ce3e98395074237a2436c1b703722c02391c4311b4d026e04d8d1c8dd30c8c10e8717133d026e012809b18bd0d56319843101822c22169c0a51ed2274213dc06d2231026e68a809b13d1078e0ec91d30579026e04d8025084a078c0de915706461f4413d828108a20c9c23a840d03e22e7c03c83d7089a19241c882d3156d09ee1918c33089607c403c8b9f1b263daa13bc0d9156d078e04d842522ae27541918b5119ba10640dac0a513a2213c41d934083570534509417588e601f2050d2b726161f9a04dc025036a317c8ab92ff0e1e2d8c3be86390fa227a421381bd1c9a34545fa8417043a078c228809b190a0ce41df8355111e21ec14d8299013209f45ec81d881370df4164821d082e29c45368427004a024403c872303e20264050809b173e07642268649028e0d640d5888f02ea05cc439881d04ee09ec43686e90479078e5fa8e4d186607c413f81e290cb20cc01b801302d920a6223864902ee06ae0d581e08e471c8c14d887d10524d0a391c76104f61c8c9a141b5804a317c8ab89e91c9a34545a8886517ea106410e81b51c7a33744278719210d06d620c8429229a1c3c0da829a9bdb09fc4204de7856a07626dbc043057936ce1c281e09b3b06f44914d6f83122b22699c2b50661345e25980729a1318cc08d47e18fc2049266fc6df22dd336e42c88970fbd31ee222844d1911206e13f841710351f7e19c83c11d75106e20d87de98db17ac8af40938ca2024a631c3c106ad318606081d8987f06740ee4c1b9836337c5fb87191a2d306e60d87151b6d306e66d8bf298070ef46c04a75a1f210cc53a4bed886610325f2c6b70e692f8600d801501fd2c5e23087d3037e43e458b9108977b0f041c54b738bb22d0e2d18890967b109422a87d3037e43e49928b178e522cd258ac44325990dfe0a68419036e0f0c1a985e506fd2b6687f8bba878710640a683c317752b4e3bc854f06911e768d4879c8ee7006400580c887db1dcc1f6410f8626043a48dcc7b123631fa509c1511685227621989d4912314ac947488388a621c61eb8474907319ec3a948218ede1efa0a5c70f264904e60a581388dab224c44d838704fa08dc179466f88521fa231ec6d50d2d11c69808df1162910de3b7933d0f7d0fb6318879e86ff223444e42dd9ea6302c2238c3685a7034c17942798c7a213204ac2ef0129054e0a58153104101f6012807d04f231845a98bf7239210640a681c7109e20ec9a1427988e209e417f807d06fe0f345a883ed109e213443d888d17ea106c10e80a311222c5a13cc07d004a0b7403e802504f210dc03c8b0f079a0c5410e82d2886f36ac03e8279004a39341e684370cdd09e60128bbd062a09e203ec47100fa113c2128be08f130e8c1794785868a1032391c871107119be72691e70f12028c56944a5a3ba1daa238cdab1a362d44789802522a6317c21bc625004a024403c8bbb110601e40a690ec84f3009458f809104f106d643e90dd03690b7663083cd15b10b4e7ae92a720a109e60808bbd014601e42528fae81230f3462f407d84f20094080807d0122082421b8db3194d024613c8025084a11c4169827908e210940128091163e2c9c58783bf062a087482892b72616379a048c279084a02445e283150f09024613c83ef07e601f421284710122009408083bf05ba01e47ae814d0cde40321f6c62517750b7613c84251c9902460128101177a0c540518a131f5e467c0489051000e00d46138f5d04da094c84290690dae367203ece8504f20094212847100fa0b4e6308c87077e) (ReplayFast.packedGroup 6 0x17f62fe86e89a7f01bc25b4d378dc61a5a4a1c5cb199d146628c89429a3f446c2d74d19a12612fc84b4d179b0a256a66dc95b2386129a4b1c42b06d2258a61acc0b1ef230d47c24cd79eca3d7c25e8f6085ef0bdc1454c97885e1fb2124d11b24da4ca20c2d2eb049211640c2928e927724ec2974c7b842631ea644c6390fd92d4e5a991a297ef01a45fb4c87885a34da42ec1bf10b92d4e8d7826f04e63a2a43acb5310e9302e60590b3097e42f263dc217057d31de6058f79186b12f47bf4c0b898a132c8574bf98e1e00aa5fbd3232526092a5e2c6ad0d620dca5d8c7a919392e8e20a841316212e862e385c3192d2e760a781ae96ff186430a861316752dbe2158da496d310bc9a287ec96a739ec5a9825b04e23d3a5a9ce7b1eae095c7b84b4f82d23eaa5a0cb411eaa093c7a24b4184ca09648244b0f849a16ba584c49d001a1a5a580c33f08b60eba53ac6b7219d1e3e30b86190c2a2d022b8c78f1b790026004800701fd15a62b88568929b185c30c86131691252641e8bb8928b1ad424c49438d6a35ea48dc3f907de0de244dc065010f00e4043489390aa0782444c039253d0d961b28d5a91031f4c19f928290fb21f4444888104aa09b48e0488990fa09d412f91c091033d04130904490fb21f4440825104d24702440d07704a63dc243ed05f209609747a348798d721e6243ac87520d241bc13a8f4c90eb21d47b2825f1eb921d6130825d210900f635886ad231e0b0415f803d1ce521c62e385cb197121b62a4811b0a3a16c2420c42d037a43e46d7840c9053171c5c947f3a0ea429412a826120ba00e47b747df8b8e32623cec6170c2a184c66b46e98c0a14ba36ac4cf1ec6068c80745e5a0623d8c0cb900e8b27170c2e38cea899f420c7ae81a5201911c62e5807b099d111e31f85928837170c64e437f9fca3dbc0818fb4860f00446bb42d1889206e416842ef88c21ba20e7c6310cae452c3f2910922ba0fbc3a5912081df02ac38c910b1771028632490df129a21fc0f087f305b205c497d409b81561c64238409198be026c0fd80ef08aa024404d80a1084a0cb443840a181de443c32b915b0e8a1d2c04d81f510da024468a8455128a0f5c050840f08522e7c3ce82ff039d028622a87f90f4a0f5c4a2886d1dca2e7c05083071865028622a87f90fa6052c05082ef21f23944318816b03562752183c449060e2d4c643837f17ed024604d81fb01de195c8b08d15221e456c3a2874b013607d422a87f90fa60244212832d08ea0e845cf84470fb2052c53a8e510c6205ac0d58c331a0e0c340bc8ffc869f112455a409181de443c04d81f51b5602420e7cbf518662d446c48d1b04fe112471287c90e2e189443e887b262243744a4841b069e073c055853519b90246077910f0cae456c3a2874b013607d468a84550ff245843e98091173e111c0a580a121f23944318816b03562d446c4887908e64012223c447089230ca223cb511286346a11bc301046d0e1e0df8b0903d90d365b192fd25fd03be07781fb01350b76752885b110a1d0418682391ac61f7a077c0ef18bd08de13f82d881df0d3404d81f5088e21044148b551746322463d83bf05ba1094077833902ee17941c340ef846e08e461b845101de45c22f2c14d08322254449883d1b4e439468f42dd97f208746448339077e07d45d18c7b16aa106443682dd08a203bc0a6817706a60f0c44485e50da920a65a8834d013607d443a894510522e7a43ac34d19090b7616e830d062e2ec2420c34d013607d44404447869a026c0fa82ff065a0cac44082dd85ba25142238b5517f230dc644837f843a09fc19c837e888f21045808b27161e111c58c484190da226c4208b4f16dd210620c87cb10da1d045b4884110522f12420c14b0fa2106410e827f108230d4387829910ea21f486f90dd156a31dc0e5863512352da65b48ded16fd226e5d0889b169f20a4605489b91361ffc5fb489b8e8210643e587ff04fe210464348819a322d3c5ce8c83077e20a21a6cc5f01222d441a68d1c829717ec0a5802a869b1f2c04d81f5089e220468a91570852336c44e841908ea1f444368b9f14e629bc66e844d0c9205343118bbb1bd2212486f8ab50ed6078468380d302e2345c13e82850502226c6df8dcd18661cbc0b58741061a400c808834d238e1e7c8094cdb96a2455c21480a11102345404d88798832113c21484750fa229cc5378bf51b12053418b900310f238540b58c3301de34fc66d82891b6537a621487d1043629b401f8c350786001c1558337010210326e6c6511b6615243dd84b10b7136fe09582c09a2f0af415f81230e1e00ac20683450722345c97a4db38c6245743f44d3f84821d3c17b4c358852053420c87e7264a1df43088ad906b121e6214830104fe400c0b58631264a1fa4387877d10f20a625d0c7ff1741220609a809a90530ce40a688810fbe094c4144881867210640a68ea51a7e0d4a3efc44d02ee2202183c7c908920c1c5938b0f0fbe0ce440d88948f3b11d42128b9f0f3a36cc619479d96a6321c61a814d02ee1e726d9cb51060f32141838bf49b5710a45cf8c331a3611248b08b51128718945dd884921be2ad46834307860e09fc20c81b908860ce43e486250e2e226c98888491286106c1a890e49b4f21244448da68f3b40343ce902e98ef2c9c63b86231775)) (q (ReplayFast.packedGroup 6 0x1f6c693406b8c1617e47a78da10a35000e1cc80e500de000c25c83f7080a39bc6ac8eb917060a84894859d09860eb477f806b0aea15dc1ba81278cd204d481040e5800601bc09384b92252039416a8d51098219a46aa42d5898a13343348eb4824f3c4c6a884bd1a990396072800300de12e41fb840505aa354426084bd1aaa049c6a642d58006039425c83f7080a132c26284cd1d363ad4093cb830542167403583ad0aea15dc106847306e90396001806f097210241fb80e51de22e0c89480bf005a04d416140e580de049c26284bd01ca3532093c00300de35442658e9b01cb04d403540af824e04cc161406f89724aaa035c6cb1705000e25c800323620392001c06f0b4212e416a8ea30b3a01ac4158ed700061a8476f8575004e3b1a035c5a11f5e2e0a001c2d50b4201bc7518e770db63b6c3008481042617e43eb860b08161af466f8ee31a6e391c35f8b83051a12e42ce9129054201ac4828ed71b161bfc0578ec7004e000c76f4027a3a63e6a001c0270422154c27f834b000502be16a85a100de3a8c35e84b9120a362c0138e770db63b6c0358ed70dfe2e0c1098d371c8e084430084810bf21f5c305840b19be3b8c2ce8553225213fc35f82a106960a342ba8edf00071db43c3807b125224b440a882f000602ba16ac06f0972133437686ef04e61bac13a826105aa3a7c7308e811c763d3c7dd8bd70cea484c59b8ea71d623ab416482e906fa16243b68eab0f561bfc490893485ab120425187d70c16102c30085f90426011c5c186bd054239dc894859d051a34dc66f834b0db613fc2a98f551c6e395c727881923fe394c48b876d09dd08f675381539e9e3982072c5a11ab21bb40a9867700de353410986bd1a6e350425c859d0aa60a841a585a11ab2039448b892f04be1e1c6a4836b1ac9054e109806f1a9a1af469b8d41042239dc36d8d610c0212042fc87d70c16102c66f8d690d7e12e42ce804700d603946ae89150dfe23243b68d6523a620646a485751a6a069c6aa40e59cee1b6c6b0912909fe2e0c14686bd0b42356420483f700d624141618d5d1ea647fa037c4810fae1f54109806f0d2e12d410987d50fae120403786970db61afc30085f90c16102c66f8d370bae132c34f8477097203946a08d691ac2149c69882d502a6096c6a2415384223d4c7a78d5d0dfe1d0c48f89010eda359412f8bd71a9103961098481081210143038039113608c41db9225028a008c97a80e480df175c26384cb0972012e35d86b70d3e11dc2938153009601bc03880651a7235046aa8d5d1aca34c436385251ac21bfc16a823d1f7635a211ec2110eda0e1433c822b90de08f20a9c67b0a4e1aec35b869f08ee121c30583f70bf2181c25b852510d200e4021803f045635546ae8d651a62358469a858703b234b428d8d850b3e1b0437f855b0a06023c69c8d691676313c51e80550eda054c33c48698a4a1adc0448d5d1ac21d5435b80890d761f447108d208baf168403f8d59097246c22d0c2130d6218f21d9cfbb07fe10141dc85270a4a3eec7018405032e375c1b483b280a33eec7718bd71dbe1db43538477090e01bc88f85a1246a463435f85271c8e3b6c6d8821100a20b542eb837d047a21a44358901235a1bfc76b84971b16040c92d45d78bf2181c89885870bad402612e8e469e5b3cb47454d378fae1f542408d36a00b35942c085551971400e017812080031c4400089009af716742bb8d7a9ffb168c7fdc7d50fa61b843de4fe18086430a7ddc7d50fa63eea7edc4bd17193eee36f859f0f793ee634f84cb23bd3ed674d85251d551b2e023840907ee1b2a5ebc7d50fa20dac5eb46cba0821b2c1614faf8d7a3ebc7fd8d8a9f5f10241fb809900d60b0a7d3cec71f3706946eb4f8998e60f14648463d8fae1f54240863c9eff06a40d18dd29ee706a47214f6b8346376a7b3c503091d3d5671d8e3f00d6392a7a7c7d70fa23d3a7a9c7d70fa21d546ae8f4f85661cda7a6c5251ac13cb60ce8e029e2713142658e9a9e0306746ac4eff9d8e13146aa4ef19de2355475a84bf1d3d3bc67788d4d09863a6a778c4bb0992354275dcbfb18720c0c6544e8580be488a73dce8300ba38da73bc7d70faa084c23f86bd0d2d39ce36286c71c7d39be75c8ea3097e3562332c69f0d3a3ab2043c063010d166633285989ccf1ae46fd4e5f8b161b343d54e5986d2467a726cb371c83147408d42d1887e104419c846705a2229a3c4c4010f1138f60a782791cd538ce3e98e5e8767484c33a822d08ae143c1ed83b2926313d44984e2980521a8c24845a786d6169a6d0c2b11b4123ce367917c8eb3140c017875911e52bc603e8af081df08740774e25a0c241642aa905c9c3f3db42aa8f7299fb200467e417f802605fa0ddc4250375386e7c387db1f1138660e48e1591c6197a704c4290fcd3816309863f23aa4cca700c62d03b137ee31385cf21c537b69a987350fae48ca6f4cbbb23ba2ad26e6c45f0fed0ade39382b69b7b1cb43c887ec849341941244d199a32132c262908e92c706f441a85f912c52b163118ac49b5f20247334c1d851230726d5c419269d369e203802b0e1e0fd41614da5882e4c1a586c41d161936262168dd91c6a0de26c2c5a11a7d2e6e32086430c7e2e6a6bdc57506e935de21f8ab49ac701b48cd4d5b81b23802374c6510b61) (q (ReplayFast.packedGroup 6 0xc3ea87d309b60da411686990cf61adc1eb87bd07420e7c2c4866b009e3a8c6ac8ed71c8e00a44798259117639b488382b1091e140c6c5466b89d615de057808a809f1b143e987d50f7a1624251804f0952230448786f1200e09843b08e4a8aeb015c25180030faa18043e986071d3e3b4c5eb8ed10aea374c26d867b0f7a462c3df457589461f5430387d30c02250472188b11719150601c8369129605b229fc0030de1122e2bb8d6480031a7c3b686f11216441c4958fb90922122c3c080011ab9129e7458e6d16a6095c0848e46810f13ac099808680df38ec12f8e8080af01bc1cc87d100ae3a8c7638edb094e3b5c2ba8e6d0dd6391c33584eb1ab214fc2a08bd7245a3b7a2a0c5411c8d14fe2758d590a7e1f6c76f8bd70a830974745453f89d635643e887d31a4e201c402854115e2329429f832d183515062a0807915f119ae76b80030fa21f4c335867919a220143348cc48cf3000c30585f90fa61ffc38b871517ba32d4158851a8cd7000c3e887d3199633244008669198115d61cc8ea3094e3b5c00187d70faa1f443b285751c8e0bc46d8866b145e33248bb87db0d763b7a335c7d10fa613ac29c85371ab2041c57b8af510022bb22bac3990eca000c3e8825904ae356474584eb17ae33243ed8ede894f000c3eb87d1092e1adc7a787350e6e362c73684ff051a00bc2ba848f1166129c4178e470a8e0bc46d8457580061a9c76f91d317ae375c745866b1c0613dc33c44a79e9e39b400188af22d623bc12c8e0309ee356202bc06f0d9a000c3eb87d100ae3b3c755869f094e3b9c24b86b71e9e1cd46c88e7509fe00bc3b38574894f1a7c36680030ec21bc4484916b11de382c27b84a71ac1015e36680030a56015c45d88c1220e243c3a186c70ece1bc434d875e8d8f14ac02b88bb220e1d0c460890f0d9a000c11e86ed0de209843b0859f0d8e39c23a1c0030fae1f4424b86b71e9e1cd43a184ff0ece35e48018e6080af000c477923b00a6015c6d68d3109ee366a3afcdb51d4e015c34f91c48e87000c3eb87d10fa61adc39a85330a62332c664880119811bb600187d70fa208f43768e611b46015c91d88bb1182441c48786f10ec239c424b86b70e6a35e427f90028ddb000c7a786eb1b3e392c02b876123891bae3eb87d305d23cea363cf4f02664474765459f9aba3d3c6a2423d8d3e1a6c11e44f7807213ac1db406f80de1d6c2cf44db808613da246ce8f04ea3572084c03909d646ea037c399091a19ec76380030fae1f443e987f109b63b7c0378ed7092e3d3c39a8d8b1cda1d7c66584eb0a7e35640848af689b71fc400187d323a62f5c6eb8e8b09b63d3c76b8757199613ac33cc1a31ab1136e74583f707fe1f4c73684750ebe1194655448d8732000c3eb87d50fa6084c26d86c70d2e19e45eb86eb0fe2123451d8ed709d61bb2375c81917ae474c1cc80030dd62d4c4158f4f1ed63a3a375c4eb0eb628ba33cc2130faa1f5c34b800f0466100c1cc86eb10321d0c33c808910571bb46ae46798fa620641a583691056000c33c4743800620641a5874306d220c433cc6790eba3d3c6e28e611db239e2418c7d310571fc454648198eaa2a0a3a1c39900ea2d4c7a782751d1d1bae00782330696000c7518edf0eda208c6eb836901121bac76b86ed9e9e2d4a044c4eb01111bae3ab8a828d8f1adc2cf87570cf30e643ad8ed68b3f1f4c917457784c2394a26dc6cd0f4a0e642518479000618043038ec71d3e16bc34f84db0d6e1aec7658ed10eaa1bfc3b686f1121629f448044db8d3e000c3eb860b0faa18042fc87d10fa6181c109869709b63b2c24b8f4f0e6a2b0c73484ff005e1d742bad0fd091d136e3aa86ff12a62a3452f87a71d3112363f8875715190e6637d84e907321ac400184db0aea0b5433b848d1d3e3b442bb8dd30b6e09bc7434577971a22bc8b588ef0b3e37fa246c6fb09d2136c2ba83990d620b5433b91eb1176441c137848d175e069474085b71b9512361cc85750df613a43d284db0d620b5433b826f23d622ec88380031d5a3a5424685b70aae3782246c0291c5212342bb84ff01c919de30385f90b02180425187a50b5e398473484b51cf1175e2aa8cea8b3f09641378e4323ae3a1a2bac4db0df613a41cc857509461f5430087d30c0e3984758894104b238ea2bac6fb09d2181c2fc86b105aa160426d839909461f5c3ea86010fa6084c2ba86d312821a5c2eb859f1ca6096473c45d79cd20964721459f8aaa29522bac6fb09d2181c2fc86b105aa16041cc82131cfa3b4c77c85550aea1f5c3ea8a550d2d15d636b82591cad136e37d84e907321ac42fc86071e9e45b437a86d309b60b542c085770aea167c7588ef91da6155467c459f8c02128c30386d30b5e167c0378ed08b3f162c68645778c0e17e42c08601094616bc7758ea71d9612d406d45758df613a435883991e9e45b437a86d30eae136a277c831175d0b563ea87d123a60b5226dc0031d563b3c7738ef700521a8c8f588bb220e46fc40b8ef323a6377a25bceb101b6140c6ca4399873204c41cc84ed1112180425186b11206461a057c40907ee02ba1ccc6b1094618042fc86071a9a0e646b286fb0dea13a436985811aaa16bc6b484b58aaa0eb62c58cea87331ac43ea87d123a6136c16ad1b90f3103963eb87d10e6901be3f887d10fa6) (ReplayFast.packedGroup 6 0x25b465d87ff1979021e01885bb0c0e17e42c08399009e128c2788003010e04246b282731cf104260848d5d04e639c2043c0310d8a013c0438eeb09de3572043c0310b76181c2fc85810732013c25184f1010e122c00181098fa215543ed8cba810f00c42dd86070bf216041cc84a309e2000c3e886eb010e35942aa8e211975021e3628003010e336c77940878d8a1d844b6406f96a635247a78261091a38dc0378e9512da1d543758e9280df16ec001860b0bf21aec8e98c092372372428d806f1af9016e1cc80310b76128c02784f10006182c2fc83bb04ea09c45a98d4d0b3e3d3c02d86bb23a630248dc8d350a3634b4037c5570a0632c202dcd4d0b76128c27885f90c0e4012027c0310b76021c01885bb073217e43038581009e016c084806f1c0504260d08e8a80b7015c6eb806f0336380a027c0310b76181c2fc85810072000c20483ff0d8a19940278ead00b648dc706811d021249f4729813304b639e208ec04f00723a5412f82711ca643a473c405b800622ec4609107121e205c6f080571d2a097c1388e531cf23d3c9138eeb12b63bca02bc4db06d2150435b80af0459013e33286c5006216ec30385f90b02128c0018601009e015c02d81710b1a48dc2d888bf118223a448786f1023a054c3b387d10fa639842aa8cef236633b20a9c0030cca1b1401892371182243c37885bb0c0e17e42c08f4f026615043b0819b1bb5047601880030d8a48dc460890f0c0e128c30085bb02e216c43ea83ff0fa610141d787c70db2047412f825b1d2639744ad8f4f1d1d04760d08e3680b7013c01885bb0c0e17e42c0803900b604740a98e3704e2493c71841538072097c12d924f1cb904766f5825f1be9016e01c80310006016c0378deb00ba096c6f781330a8236ec45c88a480df00e4098927c80b737e471d927d04b604cc7304057809e00c42dd86070bf2160402b805b0aaa15646fc8dcb1fc201ba02dc04f00ae180425180310b76181c2d785f90b0200e41d68e0f1cae49f412d81331cf9015e30084a3006216ec30385af0d8a17e42c080030b1a48dc45f88ed0bae3ac471d876d070a397a027c0310cca1b142dd86070bf21604001804f00ae48dc45f88ed00b615542ac8eb11b961db472f837d07063b84740867b09b5016e2c68601094616ec30385af19d5015e30084a3006216ec30385f90b02199402785af007210241ff80570212383c2c5805a8213018c93e839d023a04cc6138d6a80b71f446888ceb0efe15542ac8c5b06d2372a02bc0310b76181c2fc85810cca013c084827100ae016a084c601094616ec30385af1d2e12d4740405b8cee39f202bc03921d1013e36280310006494c370911b009e48dc6fa82711bde489c1638e0b23de366a027c6070946180401885bb223616c492986c50072000c3e988bf118223a448786f1009e016c084855500ad04267408ea704e2054a02dc763034243a472e404fa236494c6fa8271009e37bc3aa92271c15015e2c68cef100a1732027cdef1e9e381a018c00300ae013c02d80311d0e3b4c13a825f04e235547218e690dc23d3c91382c71d963b3c68b8dac80630424275803100b6013c1cc87d116a63d3c246823d8fb61d846904109a556016c018804f0732042400187d11a922d4c7a781351d1e1f6c03c8ade8213000c3e8827504be09c4084859f0fb61d846644109821224dc718422b8fa2485c7474089a206197a02dc05707323b8c763804f0faa0ffc3e9840500b619ec3de87bf0b46380c1d7808902123562044c19d1d15016e02b83991dc6013c7458ec700621f5c3ea805b008608ac3708ffd0806380c0448f0084573a2c723825d1ab24aa4253405b9d161df43eb87d507ee101410983750466003c01c86971ab21b848044031809e015c1cc80030faa0ffc3e887d3080a016c7518ec71d163b7c77186bb23a6375c3cc80310aa608f476b86a3092222bc8b5822b1c8e09744798d590b1212da115c1a3045508f67a784a680b7013c02d869f047a09c4740405b80b63b44043c6bb05a9016e027808723a61aec362804f00ae000c3ea87d107423a5c7408dc900621e642a98491115e45ac27b8b891ff637d42c4805b095113de36284a300060ffc3e984051cf638dc25482610b12352425bc7c109ee0eba1d0c27504be09c41158d41255238c2115d1d3021235a469a8b89033234e2043ce9504ea097c1388d651ca6021c73c404f80ae0e642ba8bd7009e3b7c77c822b1ca6098412d8d65255239e2027c57517ae015c1cc8003009e3b8c75886c50cca4abc6b484b70de2242c8838fdb23be37942a98fe1074112de3b0876701b63d3c73e43a187323b8c3628e0f255e35a41d081971bc90e869578d6917ae199400184db06d208b435b828d01b61d8406d8eb10fb61bc44858913220e19b48ef9273096d08ae3ea87d30dc20e7c3df404f8aea0e6400187d70faa1f4c02783a10d8a1a643de87bf0b12168c1be839f0d8e017433c88f30ea6230c164822a8d8f38ec6e08deb171a016c8e5469980060e642ba804f0bf2181c5eb858707421b8436c86991c763704727855b12c91a6636c857500060e6402783a10cf32f5c02e86650d8a000c12d923b1182243c37887610eb63b9c7a78e7487433a8c6eb8b8d115e45ac1d086e122fe391a1d0c7d50fa61ef43df8589073e23cc723404f8732)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11c35e912a805300c40008e7705420d2c0018553005a139427184d3009635247458e871d2a3a0c34e805300523a5c37082611c6d012e000802d09c6139473b804b0dc2013c13a825f1a81013e018804e8097000401684e309ca00c40278b5305fe0004016849509a613942a982750c0200c430385af000239dc35f82a106961f442cf8d651ad235546a8869b0eda11e42c5878719b229846888109125100b600083f700621af45c18003081200b448282c3126e015c028806b00022e0c016840907ee1af448282c3126e0bfc89484ff04ea012a035c22b1d29015e00083f7170600b420486bd120a0b0c49b80311cee1afc00185a10da21b4c36b80571a923a0c7478e871d263a5c71b84790dfe47ac10888bb1d2a1a843b6890080af10141ff86d30dae0ec402b86010c0e16bc6a08d691aa235541c0858b18e1015e36b825d1ee50146745804f9d8e06a46ac403180020a841fb8405006213846bd403180022e0c01886ca8097000473b86bf17060a34001859f1aca401c3ed869b0de22434336403180020a8420583ff17061ec409340298eda473c8c28786804f07141034001804e013c3878001005200c40a98eb880631ac42d08d5109da481c48180af010e3afa014c001009e009c00187d70faa17e43e88607042600a474d8eb908ee1a8c35880310b6e2f5c6e785871d822e342ad88af009601bc34b404b8d7e1b4436986d71d7e3b0c71f86ff0eda084440a4031804e3a0c01880271d06013c10987d50fae1ac434b800f1556008400e8403004e3a6c137825d1cca38fc03591f91812276c6d48d830652140c081896a80631b5c12e8e3e805300042d080291d16097472386e3006216840d48e8a805300a402785a10002149476d86ff1d461a8c5eb8edf00963b1c5d78555116622d448a892f0eae1f6c38e871f093e140c146834b233e362a025c5a1000613547dd80511dc6380c1d992131c8e04d41c28079159d00c6763911f1e5900a600085a11cda096408a8e468003009c0008fb5000200a40278761004e012c02b8ebf1d0609c412f80308097012c02bc11d1e99012e027869b004e000c6a88057220e242c37886c31ce6494c76140298002009c0148ebf04e60984018ce650dd638fa014c001009e000c0148bd70a4a3bcc3b0869b006209847274031a4260df41cf8ef70d861db4378896d12123b3c49984d50f56162459b40298002149413a8e9280031b9c000808d01ca2d4c027800101ba03943aa86c1011a012c096910704ea013c34d800307ee101474080290062048406d8d7c825b1b043aa86ff123e098413a82c71c6d012e027869b00064a446a6804f0d361c3c0019107125600c469682b11812467c35d804b069635942aa8e21093d039606e808d0d82013c3aa86ff0d36000c072890b1212441c48e812d17ae0b1c1168d4d1aca00c45c68d2d026634d2163d2010ce908b65eb9107009e1a6c00182611c76394c0188b8d1aea3704099c2b11cb104b66a2811504c238c2072c04f0d3614fa06ec08d0d82013c3aa869b004e000c74d8e651aa2037487e80030062360c15885a7233e3b041b48b8d1b9d037613a8e8281b713fc09682b1019a03748cf408d809e1a6c0138003023a3a6c7328133010e13ac75a895b1216441c4958031114a360c6e782b123a6467c760834b0aaa4962043c0390e7e182c300929f0a5d0006043811d000209cc6a64001810e1b0402787550d361c3c0018759011a09cc69685a71aca43f423b86c100062e3469a84db009615540008d6904b644146a0404b9aaa1354025408d85fe1b9c5a94057804e3a6c027870f000617e4303808d1d822e346e7805706d21604335822c810f009c02780030d363a6c3ac8d8304b609cc71f92b51aa1013e013800301b63a6c75e86b71e9e39940728eb9058e354401c82330696013c75f875d04e23a0c04683691d82021c6e7404f858e354453a828d092e360c01780e51d723d3c7328003009e13fc09088b3105e151c6d482f104b638fa163c0e51d723d3c1398e6481cb3d3c73286b701ca0b1c6a882591c7e14c48a042c79cca000c20483ff09da4acc4818e3f1d7e0bd416686c881b7084c2d080db1dae1adc7a78d371cda391c12c8153823a356206dc52502a63d3c7538ee70d823d3c1638d5d0052000c3eb87d507ee1014109848d04c2392c33a86e3242644fc447837d05ce0e7c7038eeb01b60b5426a8ecb0b1e4a6a16ac6e3227e18043038b371dda16ca163c4d90266226a0a9c40907fe135c0a98e3104c204742cf415384b609cc6a0811d89b246c208ac40907fe135a084c7111029021e34f8b8d1046441c339929080df1f6c52c405b822a283a027c7d70fa22f92018c02f1ecd009e0188399009e016c6ac80270732016c751804f1ab200c42dd84a309e2000c2fc87d10c0e160476f8555175e32ec457916b23d6067c7718e032236391c12c8e6d1e9e1f6c76b405b8d8a013c018800300b6353413082731c7639843758f4f1d563a9c4ad890922d647ac91b8eb1223637e202dc05b0d8a0e6401885bb0946013c27887d50fa201bc04386bb23a60dac8dc87a0810f0e64018804f0b76128c27886c500b601bc34f80030faa17e43038581010e1c3c35b8f4f09b604246b2859f1a6a155412d8b8d145a3504883809d121649546b041098fa21f4c1398e790aaa) (ReplayFast.packedGroup 6 0x3c600780f08a53003c719451b801e34a204ec00f0139140e007934c89ef003c9a244ef801e4bd2271c00f25d11366007918289af003c8ae44d5801e1faa0b7c00f02dd134e00786968047003c011438388460e0a25bc03b093512d63eb87d10d561cd2133c00104ce096c70942738002099c1398d3c8953206c45444a784ce093c72344a3800238c470b82531a8904ae09580cc893f00ec1db44858a92173c2c04483829e0722240c7d10297052c206447f88aa1ff214dc21d05350eb600786b70139083e00591a68067083c354803325f10df646c88ce811b0a0419482f8801f0234007837d14e50e8622e92ca815f193c3fa400f811a29cc007930d015d0e1632d915a86f70c8c8f0426b889e09aa1bac3d1226d008622a802085d311441938924858f02ec15e428d883a39aa135c3d10495098e2268ab484634594118826304ce093c83b42318462094413540af815e2a0a037c40900dd09d6239887c84c3099412782671ead0966822905104b23d02118d06904aa4212046c669011908ae0b681d8821336046bb40e588460b1a06ec0a500af171c115401d8c820e8200bc11f022e0202007c00f002e195c02b8a7304ea007406e8a86803b202c541401781ca14e454180e50212005c0078a730fa600742ef85dd0ca60a3406e41098a76039600e866914e60df40078455003a2a0c53986570fa603743fc8205037e0a345b940dd90162a4a00bc01704c102be4028a9880df000415f400f803a19a41c2852914e60eb400784b900de150c07284b90d12120423f863521e20dec43187010d49003e539800f145e201451d400f875a29cc1c2868f0d1214a43a9801d0b7613ac29884e906ea03742288109085209d400783bb040a22440b889e7051a02bc118884d107a211c47b81af0cbe053c32089ae851b120c23f84850ad615a4146423194e602bc25188051486268c24f8976801f1a24347875308a21a040078475064e0ba4118887c8947261452689af14ba127e0a78ac4875b29cc3e880e4870b14a400e85390a76005c13081090fa243c431885de81bb03745394375870a1f441d6409b883a026a06dc00108120fdc19382be804310a423a401d811a29cc1be84a7093e14c4523852b0ea2195c3e9868f0d0211fc22a87f9003a06f40f8827521e20084251873503ae3fa47cb85031fe500764d48a8301b6023453984a7093e14c452380a50ea227cc189801d1386128c32184491e6900760468a73094e202c54980db148e0294080801d001e032422a8375112218c42548a54894f129c54c44a9a2c6171c0a78f9c894f023453988051505036e06d84a682430c9c09044a7946614e44bf44a3893e14e44f989c301b225fa1beca1f10222a0a010c08d14e612040108017090a0df42d887b90319127e06d8a32892f068c800449581d60832248c6190741123620a8e3c870b18441c281bd21e1122e735814f1089102e2e1839f1aed100e219910886eb06fc1ba43b3968217921d6c6170c2a292a1d0c65f11c636aa1cfc8550cbd0e662248de8872f0f1c10e833907850e1630c8615133509de2248276870738b423a437d8b8629921bac7d321110bd62398f3e85cf05dc1e08fd885ab18dc05e81d8859b10d40ec42c787a24a5a138c42304e10a36318858684eb1f440de863921e109c619f83d106e908b619f83d1089e0eba115c14f1c31054e3118de880af06f4316805682670c9c880408d8a6e036c0998a0703fe265c0078017040202144b3801d0a6628ac06480a502a6023403c8d2a82a701e4696413381b6199c0a9822d002e06fc13089b712ce03644f2910f0265054e06d8153037a005c0a982610456259a130c13502560202116c08d00ae1f4451d8803146d08ae4cb84150a6628bc51583251c9227420a9c08d0fa228dc4068a2e826728bc4038a3a825b099c127907c824f192c2d840db802e003c25c91fd01b50486228917081b711fc24080db023a12e434086890df1037606e8a1910122a3206ec81101b9047660584c3099a13248584115897613047bd41098d1e1a24340869301ca299c53d8a7681cb03944028801150d0396546880b153903764028a26815f29440578a4e81b71a0434484b901b611fc2408c770de63e1206dc6810d1212e424080db0976131c3798f8081b711fc24084b90d121a047bb8f7909821bcc7bd40af900a2972056c4c71f01023624184850cce198c307408780d639fa037c017001e0212035c0a5258d015e3e9864f21e1014e1cb925080a31c0c38382f8809f19ec34287388097346466b40478b064bb42c240318e0620e439a402da2124bfc3158206805304bc10540038c5619ba000c0570002011c016802923a6014a000c00117060144000802923a600c400184e31f4e3562001c04f00061f443e9804a808f00b400082a100520dac8e98dc9008e015e0008b8300a313940568576809f00b400082a100520dac8e9853322521394271804f00a2014e13a81a71a6901460d38dd6809f3724023c1a51a9100b600080310006011c016853d0a263b2c37d8ec70ec2331a023c001008e000c027802d8052474c018800105420dac743802d2251013e3e887d3092a012e6618ccf10023332023c03100020a84014836b1d0e474c2ce802d89ca3dfc6aa4029800200c401486bd09b617e43038585008e44aa014c0010052)) (q (ReplayFast.packedGroup 6 0x3e2a136c26d04aa3d62368c42f0f3d031e20880c6803704d400d426784ce29ba366c41510963aa22fcc0ab1bee2ee200dc68b0d06003400a801b01061bd42fc401b80360a4e1498a1a8d9715242e785b28037006c4bd46a388ba0b1a2c0d2131a3d0ea61938946811f08942c0405587520e8c206400580aa023c00245ff868a4c9a2a5c54b12610e4621a8c88828b0e741c88144811b115c14082f3047e1f44219808d09de07043c2408d88661f4422b82811b4e44e40464197a02a065c7b7426f84de1a8a0eac5ff03a90ae600082b88907187c2414601837e3b2208ac4c302290fe61fc8788830b0bc40c2421984321802363c03724f917362e785cc8d8b10946ea4375889e0dd2242c62709091b0631a8dbc80df0fdc03740a188960282354c7d11ca10b7622182dc87bf1f446b942438d16090a1c7c3df071d078e21881e28d4b117c8a746a3837e2cd20c2c6dd0309088e00682228d2b06f45c24693800220d21b2c00106c91a462198b168a83116c2a042b78ca6451415b868e8bcb194c34787f88b57194c279c42908aa129a273c5490ba21a02253c69322b512063e88d9c88df10d487a8733018a1c8c8e98bde85f716ac3a882b70a350b9e10b82190fa6115420642c78fa22fb214ac45f0819052e21882c6829327d44f587ff13ed03fe3488683042e084c15e84e718f5032e3638080818f10fc6018aac8037052c08087d1018e10cc00d90f9029211bc363401f814a1a5200dc295018e052c080801b01961a8c235846d08a2113c36086c501fe01f404c91ed094e0bec080801f100a0c4c34a89c6803f007c00a818d191626ec27982e713f10bee22889f7100a27aa065c2950296032a14ac0c7086609bc080814b052a11541054295818e10cc137814b02021a920eac6050a5a16ba07fc015003607ac07f40cb852a04042f240c78202003400d84810196031c0ea82fa8903052c08086a90d9601f4240826f05291b2e0a5810104161aa60a581010d461b0423686a58d4a0812279c6a91375120621a820c852b0a545118805142911be10b8219085211b424041678c862f0a0a5c16702961a94237845f0d4111be0a581f3003e00540a586a50d96116c0c6816708de4bfc0808be109e6118c21a862b0da20c9450189bf13de05dc06c86cc8da3007c00a818d08de04045f08463191626ec4f581770d520c3c366cfd91fae0f546998d0a8d971a840b346c9856a4bfa279cb630295093e1b683d482cf052c0ff8a1a8297059c50d810109e61f4410b821908521b04236814a82cf1a8488786a1020213cc12784631b1e09bc219842f0662059a361c0d91c923912127c21704260bfc360824f08660af2360c217042610a415e80808d4706fc3e886c28d432a544038a7e8d2b334c34440cf884a0854174832708a231ec3639289019d17e610a821304e9129e10c821308560dc2237c3c5140510b622c8e54860714ec10143018c86457a166c30308cd09be0df826e852b20444048a8885272a3c4068a7e852310b4700426f8fa6118487c4267902229fa0b3c9fb0202003400f801b018e1a844d28167029a3e6212bc6390599093e12786c112b20c6c4b9424f92be285418e89ce81030204227824f08a2114c00a801f031a095c10a89bf13de08e40bb902684af27bc18089dc824708040918a8e849f02042278a02824729bc4008a948103020434586830de9020604080cf842a084c0678e6d1c2e095471840cf842a084c13384a71c4d02060068217002a086400d812308521a94206802b01021c3c8a680ce824727741278257042e005410c840d037a048c0404257884e108c127825702461a0c34a82130f3609bc14882950526415a091c00d0036048c06342919f520a447d9424f849e085410b821904260d9c206426f8fb62a3a12bc02b04ae43e2132c25b1e8d0966824825b20c5095e12781310bf1093e21189fb08de109c21182150426093c1e682591eba094c834424f842a084c127825904ae09bc79e424f803e00340b38215043a093c13286a31e3d1b1e10b8219084a31ec5fc840c8d8b1ccc2198c7a8d87114c21490f88d830c6419289d88d7f36e449d46a992e603644f543c98f520f221abc77d06ad13ce006801b018e227427946a5837a1f4421a90f88d4727340a689888d43269405189dc8d3f0ce45de469d8a3644f234dc7b50cf10be622b828105f206f4218840d068a0d1c1d680b50182008a34cc32302251a5e17c809d05e5032608a8f768023004400380c8856f0a2415b46938bba1fe2347c7b50f5e134a344c6431ab51a160518f9f26751996999866515691a0625686e8875b0a041d6408d8502023419483ad85e643dc1d682bc8cf3194c3fa4677920e0782339c42f0fd119b6327862b0ff21774890466b82f23872332c8d910b118de3a5874509a50ae615582b908191806369877709a517e600680150105179603e896e8bbb1b64884870302dd175e38186db09a507363b8856d0f41042e08590d70399173632592628b6f190c449865e8b4f1f0c44087bc8a33010428c84a10d721fb2007c00f161116860078d888b3f003c5b44581801e38d22bbc00f108115d60078db28ad7003c6ec41cf801e073a2b4c00f1d5d156e0078eee82bf003c0af4557801e3f8a121c00f0485151e007920e8a83003c84d453f801e37f229ec00f1b8d) (ReplayFast.packedGroup 6 0x5e4007820b020226d440784d11389111e0bc855c85f7141c22382fb134e13cc2aec1f1138113ce2238507134e003c279810104160e3e50e880f1022202454281d3152d0e2e1c7838a89e70bec4d384f309a3134440489c103de074c4c144f389e6203c26844f3938a07bc4c044718c6213ca1f4c65b0b1d0bee23c847d0c7e1654473885f11ca231c0dc86eb03c22ab48fb83e90db6184430a861705f626b44c98999084e26aa17dd1f705f6282c52d8a3f14ae109e32b858e85f7078422491f7152e11dc23c82fb084e11c428c8a490a6228d228cc65709e50bee51089ff13c6282421a86c105f5109e0fd842712d225744c086c10525141e0078a70894310d431c851904ae01142bf84a10d6a0e42223c00f0be2111c4dc899d001e07bc28344478cda20242238a1c89a31a7c4da44478c261914268865f0c2611dc23e847911ea23dc46f88d7088e157c2ae87a9028e05443be81f1132209c44c744d18c2619142f8847708fa11e432f88f511ee237c46b84470abe15743d4814702a21df4268466d8be219b44d6800f133a184c31f85f1130e11f423c8aa30f4a022604484468cdb19b4548868f001e26e440589bc8d1f1a3c34ec80b101e1a7234fc1ef12c11a760f88a168d1f003c534880d03e228421c6c239071919b623b847d0cda18fc30991d50aba1df45b1466d801e29e40e989b88be3003c23e847b03721bac32381790cda239c412885f03c20fa42f88613133a28440fd850780fa25c2268c9b304e226c2087c4b30109021e06c810e801f021c0078a1c810f07fc38086f908ee11f423d808703f208044aa8957130606dc31186490f96228446585050e1e2dec4c087ff12e9021e38086f903f2134427f869d0d1e141c4d680871535141e27f868f08ee11f423d87cb134206dc05285071196234c45088530c922a844e2469d96f61c3c54587cb0d3a1aa44d0469d8c9226f2268c69f16f61c3c29b847708f211ec34e8a39135a01ec31180a50a0a233c46988c5107e13443b381128d3b1a7c5bd870f134e1f2c0db86ff0d391a7e27f847708fa11ec347870913562a6c4e281b7014a1f2c324869e8e131ffc04389ac8e031be427f8081040207fc347897d1522269c043c47708f6021a1d8c47307611bfe4e08649152d1a3e34789ab0c46292236dc47d08f21b6a365c64b0d95003e00786f98a662912007c00f15010df68a491ab1c0101ae24c89450d721f92007c807101a2a4454b86f9086a1bb497f870f16c61df437f806b09fe118c4f887010622294c1be800f14c51c0623b847d08f6186c28288cf11b217242ae400f886a1a0c502864f0fa218b40de853708ee11e445685cf07aa124c007886d1b72427a1bec4350d06281497f870f16c61df41be8a53115a031c4fe437d88ee11f423d861b0b7e14141be855c8dff14dc51846eb8c8e19b48aa8d7680d714dc23b806b13821bac31581f303ee26544aa832500f6201c4d6869113161c640538cb68dd720344e086eb00d7270403581f712f91be64d3806b0a7625f2378c4150796212c5dd46ed88be146a375c1f313551b6e2d588e10b291436468850c8daf4b9473546a9836e1a72350c4350a3501ae23b847b1c8a188c035400d8652003234fc82d0a0d1a7623e847b0c460294451468f8c4a18844cc417d88fa11e40be859511ce217c556468b886a1a0e22d851a8cdb11f423c81790b2906ce03c83cd036518f6211917a8ac7158c2f085668bcb07446db816c84b3329c12c880f1012349a12ccca70bca32b2096c12d04b10aa615483648c6f03c40f645e5900232ba2eec0a51ab603641898f2e8baf2eec875869e8b5711ec23e889e8b4345841ea449387820f1462543038c561fb2137cc5f19e61dfc68d400f8c56167c0078671247e095c13787e90866124c3fd426f810218ac32787d30ada1f8c382826f0605003e315864f0fa644243f283ef0ff61e443c5856d21021b64384800e8b3f18ac28991090fca0fbc21786b90f8a4202289c5131289163e22a84290c6a129a2c5c58f0b1640ca2bac5751ede094c82e457584a209747a24469a09209a483a405d80ba11a22b5d0332072162c81a41958e060652046c6b30e0a008a006c00d0119129e00684a689e700342794569801a16aa2adc00d0bc90ade00682b685f7003417d4557801a1a722a3c00d0bad150600686368a7f0034347453d801a177228dc00d0cd90be600682f88a07003431e44f7801a1682277c00d0b3d138e006899e89af00342ba44d5801a15aa1efc00d07bd073e00681ce89a700342b444a3801a156a0afc00d02bd0d9e006855685cf00342a34293801a1502133c00d0a7d085e006853c81e300340784215801a146a109c00d0d5105be00685028293003427b4123801a13ba07fc00d09c5033e00688f08197003426b4081801a135203bc00d02dd008e00684d2803700340114015a3d21fa2006c01508c6003400d868b0d06085410b82130dea08c41ed83d90d42099c21788810c56442403b8366802b286c00687d100361a2c34182150426032c2358014801b006c1498081084a31ec387802b05ce0034067801b01fe0524185830d12e5003600d868b0d060854109800d002b1bd4118400d80360a4c10a800d094611ac065400d80360a4c040842518f61c3c01582e7001a0054091808284db4134136907f04a6))) (q (q (ReplayFast.packedGroup 6 0xc4c00f47cb9952202c656473d93a61f1c95c873d0eff32bc4028ca88e7b45840688aa308c2074c24983d50fbe1cf43bf8b4321511cae3958b6325fe1a6c39481488f8f274c4078809102219741068d2103a6348a3e2c0d115461ebc2a044ef8c6a13ba0afc15f056d072e6358d0103962d7a3dec4330bea15343f4875d22111a8e14086a28f6332540528b308f5700fc8c447a195ce2014571479b8a9a1c42117c22f154a053456542958fa60a0414a4789a2521abc43e47878e52432c1c8472b8c7210c41b3874b07221c4429e821289271cac2498c6e8e871d0c5c94785864a0c3c61c472b89261caa3c0c18b0306006a395c3cb18850bc6178872a8eff312c656877f19311dee1a48687116d1cc62e38ae48e570cfc1dc44e18e621cac011404989d613840244775830e05bc26c8096845717d42a7822a8c6f117431b476d8a9a16ca3b3c0c10ec700dc12b475f8bfa1ba2110c0b504411d76397879e8eb31aec3cf47558b8e34023a8c345058d11fe975932908fd1d0e3bf8b768e6f2be44058af28e4b2e9c4058ba48df32ea44008ba687370e6c57e880b15ed0e6e400880515e905d6253927f0dfe0e2c22981bf0be210a43e88aa301a21b640ba828107361b120bac65d0df21c940688aa30716114c25385f1085205d449f47258be21a443188aeb094e2d3444e82ff19b233ac05287248df319742f886910c621aa42ec8aeb0716129c5a68aa301a21b6422981bf113a10a43e887c30ede1ddc704840d054e0ab468686f9062630ba37cc6f91f611c9603c8f6909051c7e6d58c5a8e3b004c003816c8a33146437f4701864e0a040f144a7871607fc57584a708aa1bfc03e44a7871607fc2f88639094e341c37fcd0d100a344a0d9d14703651b0e31c81bd08521f449928b630d661ca4153894f002a0d8c3cf44a78852195c25346a98b26341a346c3cb029a1c921c5c38b0a661c02336d0df082219b21c5c38b1a19189629e82fc871732741c588070d510e2e3128d0c85b710f40bb838b05b60772336c8a70796119a312ccd9193a18944038aeb0dfe32743368b4d185e1b0c5cc466d8be21c043158b4d1a2630bc04d869117e1193631186f08c4b327440385f10e0232745758d130dfe19340e9868d086a1a0c5cc8c2f01b23204312866d07160b6e42d90df0f4a221445382db0fe91a3e15a8256827f04fc17942218182006a10fc21f04421a3a38bd10f181d15460538719053905063ba81410aa11c46397872900451c260e9820a8e032bac03e87010b7b16f440888091a1d1c06105820d03a617c237fc6ff181e0c9461646ff861e0c4c64d46f9814a336234ecc5b0efe33aa347c68f0d390abe15182af08191bae82a8e7e8db7202c03e40af871607743d2885b21be02bc44288a705b71cfc16d438b887e0f140bb81dd10b6216486f8885112e229c1c545f18be23442360c08b10f91aa68878d128d3f1f5489c400f842a2a8a002c00f000900ce00780328d3b003c475468f801e2072336c3c5190117c633685f08d1b10fc21e8b6c8cdb203468645f18cda327428385330be118966178625190119c603d81108c4b111461045f18c4a443c2f8462595d62d342838cd903f2343473f884f11a202943128671185e2e642f485dc8ce31c54285439b8736444a336c50703fe32722f8cd0d0ffe344a1f0c76b00b2043216dc3e105b516f664f8805193516ae6cc85a68b0f47746d5450788fa01f4575447d9a2211ee4058d0c88f305dc2db447781b2112403c830b156d111e1358d6306e90fd6219851a87df364c5dc419399ea457a09fc13f00da064a1c7c53d0a8e16ba0bec6530a9218c43e887e522121e441f783f50ab64d4489040e78d721262044c65708e1003e23d838f08aa11f4223800f0a0e02244e086430a821a1c34684770ab6294c2c38a6301ce05f43378a05042a4682044c38f08aa11f4223800f0cb62a8c23887a508f202242c28a628113141c31f80888b0b1d142ad450d8f4a4b0223ec38f261a11ee2c28a9688f316f428344778852135a007c5070cfa19ec1c7800f0c3211dc23d84470852135c52980e71c121c3c397872d13be143452240e7801e141c30c877d0292039c4fe44478a0e111c548438f871e141a044c00f0a0e186423e8479011114360558bb90a1a213a2b2c32d01c9039e07388dd10a6072a109c54d0ef5055e3e9912107fa0fbc109860f0e0a4422073c00f08ee11f40ab8564801f003c0738a708a0b19540b781ec81cf039c4d342fb8da6120437a40e785f6039c2de44818d5a1aac1c840e78b562a4417d85ab0cda17c432087cb08ee11f423d8481148a185440492ff143a1c3c0f885051382039c465466d8b86298a2f8c5c315222a5c2f88a628b7b171c52945ab90020bec2d5869d138116ae40786430f92185c0dc85ab10ae202c2de897d03f628942e1915f141a45844ff45bd8d122a5c88789ec8b0f298c2de8a5285f70bec2c2c507100a2a022aec8f50cbd058e2a486330aba1e547db8163190e19c42c342fb85f6141a268c5d123490bee4d384d105f62a4454b86390b0917c631985858ad20e3a2aec6390a921e540b185d10b090bee17d8a6289e718e428c44d18a0e111e4058a8082b3153c0c081592481039e0dc88a081c3039c070801a871f28744088a8085f7269c28382fb088e0e3c28382fb088e) (ReplayFast.packedGroup 6 0xaa641687e6803f14ac00f406f80de10946af8474820f171c66a401f803e1cac212865d055a24fc3fd83d7020e4a2401e916c820f0ab40838edd011613ac292865d003e1cac212893f07ae0aa401c822724fa11fc78885b48553197400f872b084a0ab449f83d7020e022c27591730ca20af4160840107f608140f686c706f21acc23f8819115a09560968755030b201406e41078cba0ab408380110aaa041c32e801f0e561094156893f013e0f5c0c2846b0551061600f824504c1041e32e801f0e561094156893f040a11ac55d818511061dd411289111026041c12a447f88aa16121d8c44f0d3d0e1e30b861519c90b163aa88010b8e33fa156c3b1233245b41d891c723321cac00f8651013e109432e8387058a1f445b192ff0c720aec04e8547055a14f43ce847f04611e7622790ad0a92062c2dc447f87ae11ac34a43878762471c8cc8651003e1cac21282c516c64bfc31c82570a8e078c29e83fb08ea1a5490292630f3d0b1639581b383e21d4a018c5c70b6d007e395801f070e00c41588011141e44948cc916d04e900c6395846d070e1cac00f91c70366109432e8031040a000432881bf157607b43ba840d030208941a44031870e1cac00f919922da471c0d984250cba0b1404e8031040a194439581bf157607b43ba82c708e606041a488ad10fa0a94363838f809203744028755191e0f1c3f940dd96fe348c6718b5701ba33e21c3c72b08da1cac0f8801f070e0ad41c743878ca207c41c3838fa5fe1d4a1c3d1c7233210940188b630c72095c36185790a920e3a00fc65103661cac212865d0fa611548b087f908fe1d1429f83b1070e41ac00f8011141e1e66239878f8f1e202c6468fd518751e3e61c8fd51915007e3a286510e5611543fc853f0cba10940d987d322c20ec41c3906b044e11fc17f931d058a4a24359801f0a0a11cc003883310f90e1e1c3820487631d14328872b08aa1fe43a5842503e20f7c3a9401f8e4a0ec44058b5d1876007c67243b199c630e400f8b56854b19742a141b385460a0c14283fb08021cac212865d045606cc1d89199238e45b43c782050e560a8c15382a50802109464392ff0f3211cc1b9478f8a0a11cc1b8803710f90ec632883b1050a0fec2ad906b0ea71c943218477080f30ec4058c3887630a141fd855b05461004395842503da11cc1b88d2f04a31b1c43e422b848a458479d41b3854e0a1439584250cba06cc8cc875322da12c436c878f04a208141fd84010e560ec432882a3054a1cac21283d7080e16d42d791a90a9208aa128c2a305060fec3958abb0a0a11cc128478fa2121f9c318933c84a30944203d11d10f9094632885af0a9220bc40588051a4d06ce15182a7050a102420383fb0cba156c3c7820525fe219c12885bb0cba06cc15fc4e70a8506ce39286430f3a21940d982be84a31cac1fd840708120a9415182850ab61e3c32e842522c20f5c10282a725fe219c32887f90f5e20fc43e86fb0d5e1f74273825110c920fe045868109ce17d441f48678ca21fe43d7916107ae3b342d1887d0d5e1f7428f82511a12219667f880b19f11e3e39583fb084a458432887f90f4a0a9c14181f10a0a07b40b885a30f1e11c43f3928516fe0f5c43185c70fe60f1c1e68c4290c72d1c63e8c5710c630a23c7c6510ff21e948b0878f10ca202c61c8c8b18ca218c5ab486598762d746468c6910c7110c2eb42f9864e048411f82f884b70c9c140842504b5027e015809f10bf1c3c45e436586ca0af2086c079021913663e8885e872b0e5426c485f8c62046a42ad33d0de9212e30a861319a9037632080dc9083186402b4775a51e060428284fd0ee912be25786d30b6920fe43281d8906720cc951837690730794004842512723ba4033863d1e1e464c97148358cea41949a546fd8cfe1bf2418cabb1d1a14123d5c54d0f7d02162a485830f5602122c1c03b006e160a3d5c06100ca4b7a0c5c18b0aa915d68d483b68aab2aec1028183844207440c185fe88d32c9462980a509062c9215fcc0504e62dda12dc1330f560afa12ac10504b504b6096905320da095484c435d823a3c6408a8f1684a70d742ba846884a3094c418835d106a09447a885551eb520d67a585551e8520c6134825d209e41242aa904684a73894418857504a6387a418d07b20ea1554839482d86c2103240bc817105920be41685c70fe60f341e38c40905b33f467d43a99ade0ea2415c3270502109497181328dab4a8c15e44cf8daa133c0d481a71e411fee55d82048c1318243fd482383ca081240ec45105021094099880f00a21cd240dc1c110cd206693782c0873f44348c885b4824b0044092426180f20982122d10d26464bac12293291d2109ce321839f0d1109961398d5884c3204c13082651e79096e783825b1df9205e40588051a05136e15e880f09b520567119208901f0b0c35b82bc821f49f408747fd88e61caa3fdc60715a61032087c681021e1ba226cce2b004501560c184d900a91fb619c814d18c506ce0a885c70366197a3f5c5c708f11cae3958ad70fc72044579472b8e561f2e44e87c78f961cf6408880f1a411cae32e872b0e7a1dfc3e586310d22082a39ec72b102220244078d231a4205f6219863102fa1fa439480cb0d371d2c34d472b8f8e1cf43bf87cb221e41ac3e2872b1952325460a8b31170e)) (q (ReplayFast.packedGroup 6 0x10943288039113a01a42a48631115a44243f4803d019612c405a893f161608c415282fb09a102d6212863122121cbc3f488ad0a921f44255846b07ae04442d785b90af220e40c582570ff501a601c889d00be1cac212865d00d211d449f83fb25fe18e45b181e30e5e0aec05a91ed04620e0c42a406980720024395846b00d2016a060c69306d61f9a034c65122c244841eb906b08fd017e395846d0cba12ac21280390fa22274152805f0a9218c42e884e7115a469488487e9007a0bac4a7405f80121cac239803908da1974255805f113a1cc403492af0e5611b400484730072227432e84ab00be1cc403480f5040a24f48db80db09be1cc43f980c10f42053c55340f5913a11b497f86c30d1d036e3958425001211b42398651113a1974255805f0e6201a43fc91210ad21ed43d7847f0c721c44835816b0fce08bc35689d5255e030680d825f201501a6152825309d221f2030cabb1fba20c202dcaf3100a2bea029d10d161d0126004839a807b1f5c896403980121cda00fc4810de5002639580090d8a0c9c14084250cba007c01c820500771c8c06284da80731cac1d48008803f1cac2128009064e1144362801f01f600f407e80f5013e1974102804900f20a9401d83d70072036c25a82651a8900e6212828107621144193840d00a600e4174880f0945012610286c508a20a043e8863916c60b1c01c8700807b0a0440a86d4807703ec07a86510d8a11441938281084a01bc4b18adb057a13dc13381d70e42153c2e88dec8073081406082210aee0d141eb401f8e56002409086c50a1e1b7489f83a9221e1944193809f08a20a04212865d040a0a94256801f006f1f4497f86390b09007e193881d070e1c9401d809900f2190c32f88fb1076044c191803680130024298808b003e002444e8407061613d4328865d06f235146a18be30bbe21c47b1401f801214c432e801f040a022c328872b0df6002444e865d037e00f43fe81e5106a1e3c43e842d00020acc15882a1124638e42938038807b2aec1228798803f1cac004889d036500766738d271cfe2d7a00ccba5100a2ea2004c72b00b60024072801d003e0124395805b00120394122865d003a081401e80190ea64bfc31c8b630e5228040a482610df613a4257403d8e56016c0728245013e007c32e80930ea617dc97f8b631402098401e85428093022c76684ad22764abc3af4009854a197400e820500b61cac212875325fe2d8c3978049001215cc970854700d2019c13084e710a9012632e801d040a1cac00f875325fe1cbc15284ad00b6027c2fe803d00921d9c957810e80931094024844f08ea0444923839d07260ae4130404987ae091443a403d8c721f44256865109d20bec35f875e807716ec96f82c48073177c37440379a422004691401d8e56007c98f81f108a6016c00e8037251e03e4951808b09ce07640c2875509da13ac09640378cba208c0c480930bee13f42828039006e00ec2a184ed09d64d247448254803b1cac00f931f084a016c229847503e2195404f865d0a8612b401e80d303ca139c5bf81850eaa0184072816b0bfe085c024822900f204442dc854d0f7a1e7c40b810d10160072088c7b30f760e52086cb5b1a4a2ba4633404989ce06143aa84ad0092092413084e9076501260c285b5009202640868837107a072a030c4ad084a114c23a93231106018413084e9095e1a04047c7ab0b6901d619b8c6b07862d7a01ec65d0a8612b4395842500b6114c00f8093157613f428288311106089413084e924164834355803c80c308941ad8369264e085a02fc7d1084a0acc1518181264a1f9c2068229044a0fb202dc72b00c2023c045805f003e020c9518009261a11cc0f281d909be07c42738b7f006e017c02d807501a60bfc1c78111085a20dc41d84eb107a23ec34087bd102e0b1432f87f30c820f3423441d9895a092427585b4830f1ef42dc41818fa20acc15182a914d9023e030808f0e56109432e846d095608143a987d125fe18e415a81d90d861484684408f8e560604030801f01e603e422981bf0df612b48fc930d084a11cc0f284e7011e13a434082530b6a17d416292850fd1023e37d84ad0ca2000415982a30d621c3420686f50432023c25781870b71060632e8181040a018407980f90e56114c0df8181003e4c3432884250cba11cc0f285270a42150c2738b7f03da09245fb85b50b7216ec3de801d101603720f6c87d00020acc15190d1081a13c404781870b72183c3bb863b0eb21f9a0c3c59b076a2b4a0c0c0610a421cac0f881bd084a11b43a992ff09b218e43618de680c31cac00f930d0ca2109432e80930c0a17dc03086fb095a13a42d792850da61fa437a867f0f7e2aec3a9406183021cac00f865d012617dc302930d0ca2109404584ad09ca13ac37485af00c21b1c12680832546283c9a481d9040a2aec239838e830319740c0820503021cac00f865d012617dc2a1851d030e17dc21281d908da1d4c5b186c30afe174427840558c1618340368054830f0ad4992875283031cac00f865d012613f4305860d0bee194422981ed106211cc0c081871b72150c2aa85a309e244bc43e455588a613f441884250dca1554305860d0bee44241538585802a1c422aac47315761e3a2a3d16723260af200ecb5d18d20074693437980f60ab6663880b1999) (ReplayFast.packedGroup 6 0x44243f486b3109603b400482cb037a00f439c42cb8c2a186459f40ed819a012c30a861903f62cfa06ec387019b012c06e80ed00120b2c0668ae1073a15a431c8be704fe0c141688b3f26720764426870f111a09ec704810f0efa099c62840cd809603b400482cb0ca60e3c06684710ad218e41ef8369054a029c5ab871901f62f521efc5690c72194c2388009057f0afc5f58b110763029416ec14f1082120c2f485e7109e213446888d905b9033602580ed05960e3c004835d02ce1c941b481f122c2059c392892700121cec05380cd16520ec411c8fac87631c645ac438f8ca61cdc2b484710c721cc41c78aa70156026c5dc8ae3109e213402b814f11a223642f485e705bb142c16e8560871f002455f42cb81ba339c165804b01ba03b40048c01071e059c5af81f117510e3e04d8d22859703b402d42c590762f52076c0dd00960b14076838f05a2110c1d882cb00950ec6329847102ee041c2db438f81ba339c076c04b058a0ec42b4863901da0e3c0fa8b04871f03b41d8804b058a0f7c04d83ed00de0e3a1f6c3b3071d0f7e0fa8ba481db012c1d88653058a15a431c916108e211240768b290fd62d1a076c04b07620b142b486390ca611c41ef806f089245840c5809b054a11e45e3406f8ca611543fc87b50f5e15a42fd832d01da1c44142806e87bf15a431c91610ca611c41d984490c86062c04d82a509222f021d9c65308aa1fe43da87af08e20cb43888e090f3e1aec6df43b1809603741d881f517510ec616280dd00960ecc1d883df18d60fb409a80e487db190c1d443df8c86124429c894287630ec41d9c1fb16bd0ec61968449076222b4072875508f2323a1d8c4490c860a846358bbb1092437c0f08171092216ec340894285bb1c3c16e43a9991e0fbc60043a3829e19da162c2c5073b33944058ce287372ee40558f9e858b012c162839583ea1c921aecbff10162fea162c04b01ba0e4c32984550ff21e948b0839506ba07ec162435da2c2190c4058c8b22be215c41e8bb906b90e561ca839d0846190c646839b17fd0e7621186431016322c5fd839ba2be05dc196885908ea225c1dd838c872b190c1ca8c69032632321cac6431016322c0c98c648727348c4058d26871f07d45b540dd900a03746714379883a122a1adc1b710a24ce206ec04b06b600241b5842906f207c440287ef00b62fec5ab80dd060a09fc318933103b10e0e40287ef00b62fec5ab836986d22f521bcc35b001220143f7805b17f6059c5d2436b900a20046904369929220da1adc44b0c822014400804b1a420d6c29c8cc686b70d6c1aec1fb16ad0d6e2e5865f11ee20f42488bb918ca2fec456832d03ea03940c58ba4866f171c248430b878e0e3217dc0a7014a2c4216ec77d1c110b46673916118f10b2e0fa8b8e858b348404d8b5c857f171c5f542bb8e2a30ea159cb1317722eaa158c2b1014a029c58342b193962a7a154c30506262ff2152c5c718522d1c5f5809b19f100ee218803a854315243de4069863a1542030c0690202018213dc47f2619099e20c87ec80bb1b3c02e4265889e18f212fc7d50a9509563e38fde84a70e8c13d4175801205d2126c3271cb5027e080809e8487194435f41cd8d72073211ac3bd05a108ae2e18e0484530f1c16e41ed84ce090a0ecc41d0d09075e323840a83ab10d41ef41cb9022338a0d9c43d08823092098c42f02921fa2025c1311022012c61c4131982a012e02581310f8e204406d8ba5087a06cc2a488ad0c8645843298ce31916319430a8177032616dc3d285bb0b9616bc2568cc683672e948b0843d1096062e64587eb19f104c63e381310efd061e01e80ca83032ee45e94131992a04c42248615030e06f431c8b6325fe1acc0c0861522c211243218c6f189605dc0c980390b6e1e942dd81d50cf106068b081630fbe06020c3d1610c86061c3ef8c6f166222b48af85871895061e30a9161089206062db817718dd04c60258b8681db41ac29f404b8f8e012c07680da8243204469140ed809603b4088c811187103b60c380ed139205c455d81ef009610f440887c515462d5c6718c8b0f4a186408885d720d63192025c04b1829015e30a80568097012c0c3877e80971dfc0768abb03de1f1455189c9124e32542d185a90b5a185402581210c624d4c0e7412195760f5424989c91546168c3ef81211fc9012e0c0810f0d6a1aac29c8135026232440258c7706ba04741658f56830f074c95c418597722eec5db4181915a1f7a090c7a5124e034c4e481710b46218c2e39075026a0b2c84141119d762d5c6458bfb078a2c32058c461017202c408b850480af02ac02b410f885e1e4c3f3410d829e311207dc615106e20ec46688fb0a1617a432f40db9022202469140b58cba1f1c049c709041901a60348c13063a2eb2034c313060a2f3a030c325157a0c645d9405f89aa095a01fc235008600fc12b4035806a1d8a01cc65109b24b62004c0390012443c02d40558056217c6d34053a21a014c3744049a646018201cc0390cba12ac3958425048a113c024889d00be1364290805480bf091422786510cea109402f847501ea0814124806103122fdc0c3405f848a0f443de805e80ab09142558061040a18cc1aa803d0456024c02a82be80bf09143288675248a0e742dc4049807209148b080488073017c32e84ab0e56)))) (q (q (q (ReplayFast.packedGroup 6 0x3417c84f30c2a005c97f872916c61acc21a81bd083632740bc85b7087211242228c1518de0a042ab874d006d0036028865d05f2003410340899796026c38b400d802e00340d78089160a185415f863f0b86197c47a88f7107a235c1598bb9026e0d4a15fcb670136443c5b6408981122e5a0d7c017001a185432182bf0b8605e41f5865f0b6e23dc47c83e707ba1124222883d10ee222c42382dd16522c4458d871900d22a9c195802101ca0c5c1dd8b21053206bc1a88da485bb18545dc82dd1cd60c1a1f5c017001a0afc0bc85c30c8618542db83dd08920ecc8878b1a8767185432f88f7107a0fac7358bb9060f22b45f542bf802e003415f82c597e22d3404d910f185d0afe321861516962fbc946838e801b18540068b990c7e170c32f88f511ee20f446b82bf115a2c1409b8b92857f170c30a863f0cbe23dc41e82be81132c0c2e1863f0c2a197c24888f511ee2dd441e88d7115a0c1a006c65d058a0eec30a86430112170c0bc865f0b6e23d447b83dd0892111486f883d03be034c00683b3115a2ca471e8c7c87672ca42488c42801b0f441d9800d0409022630a8643169a02246408301088a05dc42b85b7107a164c456871e81132d3432e82c507a2316c24880890b250be6028801705f211f21f5c6150cbe23dc41e849117722efa17cc72502f2170c30a82f90b6d0dae41e8b571776319217cc44904cb443c203405187d60be41b580cd002e060420592ff16c61acc39c83ed1736185432f88f521be005c5cd8019156a077c8af84390892034c64780ed00a20cac132805a86d70fac00b840b07da0fba17cc18107d6005c1f68b9b0c2a102c066836b0cbe23d486f80190fa22ad40ef915f0892034c64782f901d9102e1d485bc87d7005c1f68b9b07d61bfc30a83ef0cbe23dc41e8b5f17720ac21f7c61506d70dac00c43eb802e06041f683ea84f3053413c43ed8b861bfa1f5cb9b0dfe006430a81790cbe16dc47a88f707ba1124226844521be20f40ef80d3191e2d7c07689d1001a016a1d1c44907450f7e0bd817916f10ece6028bbb16350ea60fd84a680eb385403a43938b8618541c7ce1517710e1e47b88d7107a23d45dd813718ad0e0e0258c8c86d705e422685b680c301845584369a3a237321a9c8ad16c90cde6788214860f2c0c09b8b90827f118409f89c885e30c745e840958b560254145830713910ba6212822507a24a52165c425044a0f4492142a382f605e45544283a5fe06f421188810e0e03ba0b2c4230322083c19f83d10685057623081bf08562a8c06891d11b1a1b6401185ab0ede0a8c6e140e182ca057426980e1139108963e9842b10ba0a0c22d833f037e38ac1138225042a134c69d82f113910b16010832d040904de0db85451cd6120c0a78136857f2c145dd8b76853f206c0b6404b82f6012a144cb5f1a46029434c41378abe0f8c09b425b8a02157a0e5c50f05d2096c120871083170c5c14d4163976231ba08bc1cb1929012e03c83c70361005e0258017022e04868878ce6822f005c02bc80519c5005e00b804b221e033200bc04b002e07c488781f5001206fc30a805b0302045c02b8b5f0eaa0ec468040578c82201402b82a4822f10a426c863109f64c9402784d681f7185415f8abe802f005c025865d022e03ec329845f1eea1fe439287470e9a075410240fb822e005c004865d0df208145b58aaf25fe1c3c0538bd5053e03ec5bb88ad1051045e025910f002e1974105804b022e005c004826500120ac40c0864302c6048464741638012185422688050706062c97f81630e1e0b12132c2b103021f4493f81bd25fe2d8c38786b30e720a2413282c5053e31aa162c805053e3192158cc01100a2fea0c0c36b072504868af82c510b5045e00b805a81d3115c8bd40178096197400b80e9022e194c22f8f750ff209543a3874d03a9045e00b80cc81df18e497f804f026103a600b928a81bb2ee45fd40cd8cba1dfc6d7812080eb06045994031879a1e8a00bc1fb0096005c018910f175100c63f78018802f012c00b82a5221e2d7a00bc2b100960cac06680dd002e190c0258031221e0ea202bcbfb00ae33e2018d16101ca348c6358c01062e03ba00bc04b01ba190c30a801700ea0b2c018915f00de22b486f87550ab901d63218dab1092437c8af8c8f0ca611c419b8c7c806318546358c430ca611c40bb84450062315a00bc28108a20cac214847507764584072800d01d2045c00b82bd058e086c03a40dd88a20cac2148475077618544028369191603941a98c6505ba2fec20c814d109e2134055821d10f6223406e43699d4a05dc42b8859107a211c5dd8c65115a33e42e38b9c86a70cac072800d18ca034c2528daa819b0334887839285bb2eec5dc8bc085a303dc2be870f0e5e00ac6b38d99024603a434b42cb991e01bc62142b397762ee45b042b18096443c3ec8801072508de2218239046d0a964028b56819b2014690404b819a308c16586530096033430a82d10ad211c431c82b300120a941588b1b05ba30a2159c0cd00960b2c16885690c72194c238916106a60a9415981f516e10ace30a86430566197a1a9c06f07650b460668406856723d447b90df107a457c15942cb819a03b214fc0a7062a2f54708829a81db30e44028c3c81bb0d4c1ac83eb0efa398c14f40cd819a184402580dd0852) (ReplayFast.packedGroup 6 0x5dc0eb403981d2109c07480ab007211542178657261a0b9c3fc87450fce363439c40e9804e328a055c039085e0cfc05583d103f6458409e802102ca0cac580826b2526004c0038b4e815714d40138c930e32009c1098b2d015610745dc809b109e304443d80e8842700e4217818b8c720a9a01cc535004e00e40488bcc807300e4013818b0122311a0c5c091038a324c38c80ab1772213c43d818a8073009c10982b3069a4bfc5b186b30e724bfc3828b630d6618e40de86570fea00e48e842b3804e084c31c8435054d084e0488b2c813b10bc29e9109013a44da0afc2b30e4e1cb40af853f0f1a084a159c635192e307427787930e9a0ada10ac7270e5a0852153c7e922121acc14941d5881a0bb41dc40278a6a009c66e41cb8e5a13ba0dcc5c11c79022627e850480eb229c2f58950804f345486a802717ea2e7c0f78b510136443c6194027a1aa345423184ff00ea3744013843f0fa2195c8878bf518be3214619831b056610bc16d8b5101a606f431c92ff16c603bc027878d06ce023438381950fea16942d34075a1aa116c2318657054e0a4c3fc867b0cfa07545a84027a1aa118c0ed802700ea022468a845f05f22d443298f750c7210d40c3c53d0ff102261e5834b09fe061c5f98c31011206e20c3c34b05f22d4434d81bd0c722d8c0c382be837306e46458c6d039501d603a90d485f310fc5fa8d07063619b455a4075a21e01d201fc4350c724c0c01f4075a1aa30cc1e5843f17ea01d416ec8a721be2ad48b08d06853b363427140e980560c5c3e8818b01d20a720e5cc3117e631740e58c82859b1fbc4f442c5a5b60e3215fd2ff1f2a2d8a15ccb2d179a026c6b642b386362c32153c9e9221e34545fa82a5813630ca055cbcd01562cb2074cc4704fa10bc074429b885e146a13cc191204d097618a8df10535092e19c83c8839710f41de8339095201d202ac00316f61acc214862b0fa20804228832705021b1402a82c7002a07fc1af84a303960d2400587731055077e28e85a483472dbc32c41378502115c3a840c9986a0474064412f837a10c414a410f8096045c083c04b167e04dc2e180170096015c0d7812f020e196c55183850db211c40df842908aa1f4c32e85d91b1a47443e1876f0eee3824206873905020a9c15c8ee5224604b2083c65b08e2043c66c810718a205a631f84908293170c0bc8148825f49fc00b8057035e07d4025865d167e186466c85c3171e05e40b481910346314445685d9221e170c5c781790c32068c62888ad0c7e11540ef83bb004204bc7728f3704ba40b20efcb8f0c32077c22285b68347061463c4169802e012c66c8057035e07d45c781790b862cfc30c84550cba09e462888ad01ca0f442ec832d06560594097824b045a40d479b92930346004c0038169200109e60bc839902920eec611832b0041077e5be8c07074631d20ebc30b25b608da0d7c04b073906161e0814984f22eea087c7d3085e21741c283d115461c2c3db82150292043c35b8dc280af012c02b8ce6827b18c43ca834080af012c02b4137802e3364025c65d0096118c06d8137027a074c12a413d802e012c4088d0d102218540eb8ba4826f012c4088615026e04f42e1863f1022118c32e825516ae22b467c8e151d5104f62e1863f16ae12446324137802e012c4088d0c81f70f2c20884668113438403ac413087a0b32025c00d009601d407d81d3019901d6025801701f604f40d7880500ea2cc430a80890c7e170c32f88f511ee20f446b8185177204dc4568bc880eb18541f6933f00e906be09e804b0c2a005c5978c9b179e18fc2e1838e827b03ec025800d002e2cc430a80cd0d2218c45d08c9d0c7e197c47a88f7107a235c09b8c9881f71f1c025c00d03e2077c00b800d009604f40fa81af15461e9432d847101a2114c30a82c50b2603ec31f865f11ea22441c988df02e22acc5a3428991be0e220efc017001a012c09e81f5035e196c2388b57251a077c31f80fb083a0eca0efc61515d60ec467441af83ea2a8c3d2865b08e203440df861502ea18fc2e181af0cbe23d447d88df1076077c5538b47156605c44e480d306f5077e47d883b11ee235c41e88f5070e04dc835852915ca30a40528313268106be5ab81f502ea170c32d84710c2a06bc1d88cf8835f07d4579413d802e0fb409e86150dfe0ac4028863f071d04f600b804b07da003430a81f502ea18fc09e88050cbe23ec41d805b00f20a2209ec3ed03ea05d431f86150cbe23d447b883d11ae01445dd813718ca22b467c4051854a2d7a025c00d03e2003430a80170302012c405813d00a218fc2e1865f11ee20f41ae8bb916b904f640586150cba07d4283863f0b86197c47b88f9107a211c2e181f50c2a2d7439b8bbb158a31a40a382e90705012e00680170096014431f85c30c2a0d741c78b5680a307d42f8404b8cba005c00681f50a0e170c31f86150cbe23e442388f70cba005c00681f50a0e170c212818101a22a8c36c8453037e18541b587370b561004140804b1916092414982e9044a0f441d78bc504a10036028800d05f213cc5c38051001a0be427992ff16c61acc3878435037a1f4c30a80170c8606bc39c87070e0632742e181790cbe16dc47a88f70872112486f88df119a1fdc20681df0f4a034c2cb85ed0a16026412b813d074a0bf460a41af80a2)) (q (ReplayFast.packedGroup 6 0x64404a809d0096112455a885b110a05e42e1865d115a176408880570f82042481f81170a6a016a08bc27f08920364182919d05ae40c43f88473191e0e0481a4111884e13cc087404b8e4a012c21380188097012c5c740bd86e200041578faa813b1f1c04e889d01b502763e380cd00661974103842f0012025401981bd0c7200345b192ff0f261e3405e845b11024a6438382570aae0db404e40bd8b1222b45b189d3085e064409a8449017a036e0258116817b0b5405e814706de162432e85d90b2618fc0bc867701b63e948128465051e2f4206dc65d0b261764818400d974a20445c340098066036c00484ff08c60032004c0db001211f466c86350a31002608c8111001104b62e38755100a33e2004c0db00120252091c30523390026004864308ee016a004c0170ca6163c00484490c861cdc1ae931f1ab6036413f83052421046606d80330e4a005c31a85690031036e04a803301b634344088c9c81b7044432e820901b600245fd8ba5019a197412a863925fe048c08c87e28247197412a92ff0c7200245fd80cd15aa04660b381170e4e1a6c09840db8cba09544568811170e036c088c535002d036e64c861315ae1f7c13940a9815205540e440958066025423180db001a308a06dc407084e03b204ac111182900ce06d8033012a07d460a40958066025407681190096308a08cc65b0b1e101a04ac03301b60254609865d041a074c60b4095983220146094033812a07d401940bb8d0e290205ac80b18d100ce01980db189502c63bc8348812b00cc56680b1012a196c01980db0cba043c625858f18d21b6c63240b181b600cc0f88c4a812b00cc01ccc6b100a3192019c0b1006607bc0fa865d021e02ec12a4033816202d40f880330cb6043c2c78736806702d40f880330162196c3e981bf021e00e408c82e90596051c04a877d0b1e05d41158cfe823307c4087865b0b1e05d42e1863f001206fc0688aa30e961e943e1825f10ca32341c1817b0512210a01cc0b1016a00cc0f8810f0cb6163c0ba8009084606fc32e86db01a22a8c5ab874b0492108408c83d1044a0ba401c8251045904662e18c8b0f8605ec1e3825f1c7a219204ac56f126100ce05880b503e2108c32d87d3037e0344551874502320eec1e88095002e248c2c7873701a21cfc1ae8865060a171c03c803306f22d7208cc0b1016a108c23090d880670d7413f8865129a19743e486db083e2d5c645811903b2028c0a784431092213c42687db0e260d6c43f887b11b20cf419d919d05b20a5c2b380d501ae08ec0194119a6762bfc5f540958db211840df8094816b02d4058409381260952058c0b1019a07c402840eb8f522b42058c0eb023210bc0fa80b100ad046632e81f504b1042644e82b081d7015c0758805030210bc44e914d17f61c3c02d806f860a01ba075c181085e22748a6870f00b60ac4154806e81b7036c4088c6481b7036c075873c81ef10bc05840eb885e0bbc05c40c1901a2d5a05dc42f05dd02e608781d300ad02c617780cc80df09fc0ec4027887e0422007c535001d008609d9178801f009c21987d1016200840df800f05020ca41d080eb08ba1a8c6cc83ad05e603dc05c81230dba01b43888637034617cc64b400f804207d41e7813d001e0f644f480b1115a009c83580210f8a05742ec82a52105003e058802720d600840df8433067e1164715800f13d10086058802708661f4405d832d00420a04126845105a100860588119017600845cf8c85186634541148d1c8043009c456906b065a10cc010845500de03a4772912301821764152812c8177009c0a582810652081c05d863903c62d8a0a5c20702320f646e8813d13d2009c08c8b6301624bfc31c8a010e5222b48358187026a052c81783fb0ab606420c3c171004e04640eb8b94823302c40138565023104f609e8321061230c208cc11913d104f6608830d1941046609e820681d317ec301818707f902c604880b113d24bdc01340b19946317c08c83d50796009c0c5821321aa2e7c3488631004e10cc0b581ab040e196c55180d10db20acc05887af0e221f9c09a80e88567176480a82a59bc61aa2109d29d031707bc5cf802703de04641ea818b21aa4bfc5b1872901960f2c34d86570e96084c3fa86470f4a064c642428d8e5e1e441c84213985634141888191172a31fc6158df30469062e97f8027023207bc05d82570e3a445c3c3863907aa0f2c219872f21aa2d8c99e879f00ee2d8c31c802703de06f40eb8657172a17640c587710fea40e481a852d0b15075e328872f0a7e14e42ef934b0b6612c43cd418b972a1764354903482330b3408c8ca2827b009c219818a8233046468a8cdd18be30cc5cf843d062207bc3268b50823310fc68e8d1518be30cc18882dd01f503a616082c30d760fec50940ab86da095a050c41d0735009e0138d1480730f4419f8bc50dea04643698374804f00e40fa85350072009c64989e903de0ae201ccbf5173e03a405080ab007207ec6428ea510ae20f44568cf3051a2d4201cc0391a39028607480ab01420cac07240a181d202ac1e8813d03f622b40728b51186633cc17f827f0e820284424828c827b03a401c8c3703f62d5404d853519c102ae04880e880732fd45cf80e9015600e422a86530ff21e9498f873f0b1e07ec887813d054a337209ecb271632) (ReplayFast.packedGroup 6 0x6042148057001201bc02d403b802e060402b84290012016c076803b00a202e400cc1f1003102e600b81810852002402d8057113a0ac4182827f082e4534387868910ae21dc10e829880df005c8a6889d0e1e0ac4051825d267500ee00b914d113a1c3c03782b0801b0ef40064017802e197412a803b03a60024106403b8cba005c004820a802f005c01d80b387d202e201dd10f002e07c406480090e6e034439f8407007602cc069835d017e05d2069c443067210640db933b014609fc1828849109e2c5443f887b0bde1f343e7812305b20a5c06980d501ae084411d89c9043e05c409c403b802e07c4064800922c217c42e18168802f005c279800924fd005e392801700121cdc0ba85c3035e190c24880c908ee101c36283270075005e392835d04ca002439b868901b2112442d888521de048a006c41123b50026004800d0052005c05a803903f6043c2c7865318b5005e006801701c2015c0fd889d079a014415880db0c320e5c07840e1802e00340fd80e2802f03a4006818101c203d422a865301661fe419c83bf0f6a1ebc00b81fb019218641e1839704360d7419684e1037503a61a583bb07ae036e00680f50852036c02b81fb113a18d402882b10fd210646d5814d043a1df481540db81ea00348b081fb01d2041c6d5814d113a18d442680ef0cde22343be80da81eb06048b080e081e3323c4028c8a81df00245f840e980122d32070c00908f6002468840db882e08741e68358801b14d406d40098cba003400480e1015a01440c0832b08a21864214847503ea0eec0148019029200e2070d10f00130034070800901d2014401c861901e220140778c3c81e303a40068051001200e40708619187203be1cc81f5003103a600680e101c60384004800d0192101c05a861907320e5205ac0b518c9038e213810e817f02cc0648619017d038600680e110222cc4004863f0b86124462540e18f8e00340708b570c32002406d8c3918ca227421e8ebb0de102fe2e180be81c30024006863f18922cbc2e18490819b030c08640bd817a32ba061c14d02a22caa05fc17b030900360fd865d015a02fc00480c316c610d431c85890cba074c153800d01b6064424983d50b8605e416a857b2069030e0fd87c6817f443c0fd80cc817b16240b14037886200da05bc80b22a102c630f8ef48153186c05440ad819a27a2055c1c1026d00261a58008813b050c05840978bca05aa01bc1bd006d01ce0ab87f4802b1f5400a405f99321224648404ba2660b3a014c04b00521f2c06d404b8052012c1a580090cba1144126805f035e1a54087405f88560a04228824d064e00ec10280bf1b4e0d92014c029035e00a41a58009085e015c02f833f08be03a478a80ef021d017e0148057002e0d2c004810f01de0d341b44029816e18d421787e90f1a45343938131017a02ac025834b0012197403980cd0416081c014815f0e9a025c094811f0aae3734352805f0322361a039c635085e0d2c00480e1229a1c9c09888ad0156012c32e832b08e6081406193190a621bec2ef808b00e60ea404e824110f902760c88861206a038c812407381560d2c004832b08e619740258205085e453406193190a62022c25584510c6a1fa4393813100e602b437d809c80e712c4039409d8096027443e40e384d23cda056c2410f7644da039c517085e1f4412b836305be103414382e100e6017a055c34b001202ac32e80e104aa108c22884750b86171c2e58865055a02b423e40e1915a164c0af812c8157012c1a580090cba14c4055872504aa108c228847501ca0eec05981770602216442381b100fe0ab2055c535085e1974025834b0012082c1028451015611d2064cb5710162d72059cc8b10163232055d14d16c6145c0554097850e038c27c80b3012d02f633d867d039502b676a836d232d02760368253222e3eaa049cc350192047408a80ac80770a0401d404b8126012c2c4834b001202f421180e103021f4445680570c6a1fa404e8ac881c311740df80d115460b8c07840bd8cba095407b80b8813b13d407a4093813a07c432e81ef0126033204ec34b0012197405e849502120d2c00480d10e9a1d1c55187d3017a012c2c4845d0cba272404e820d2406446c30082f307e60a1c070834304460952070c11101c20cda088cd8d0ae21f0a084c0bd019903d60df888681e31d342d540bd869600248878181021e0d2c0048ac9084606fc3e886350fd2012c2c488ad03d2275a04ec401067e04fa025c04b03ea027400b84a7021d0276025809d0be20fa437f409d813a02de1a58009221e060204ec34b0012195422e81bf013a29ac31a87d109ea36e46bf860f0e9e1d242a684ef0e5a008a04ec34b01fa0022047c08f0b61012e04e810f0a6a012a04ec1ef00970d2c004865d0716005c106845d02b2030c07880b70a0900ce24b8f368013002404e8589012a00cc0258449021203d40c081790b86162405e87a5157217842db40bd81ca0f4419f844f08461fe413584470c06083c05e40f5884622b407a80570c6a453444e8727026204440fd8165045a1b841354111913a0cbc07240f5915a0394213810f01ea0a0a084c009012a00cc04e8109030206bc2c4804b022218bc29a84550fa606bc32e84ab0cae13d4986874b0e8a0a743fc411188aa1124432850d0cd5042601980090b12))) (q (q (ReplayFast.packedGroup 6 0x21c56e80690c52331c08a832505de22740e9829b081e2f6c59c8c4d014604740a683cb07ca10ec0e38c73109a085444683570fc901a60438add00ee118402d8cb301ae3334315869103a60a6c5ed8ba31672313418c8e45109e20f443d88a901f60f9c0348cc681af2034663408781ae01de03b8b39010e331a03bc12d1716016c0fe81ff00ee3242043c12d19662e2c02d811915ba01dc0528c910102333473f884f1076021c08d411980b608046488115171610fc231812d1966016c08c8bdb03fa0fd407f8b39198e117c3118c1f06223e2437886cd189a22b465c4119998e016c08c812d1966026c08d412d8a66016a08dd10f183d035e0fb805a80ef01dc56e40d382f60f140dc40098012035c069411983fa2ce2085d2ff1c1249ec08c407788c632cc08d8b390216331c88780768237046c659814302162ce402d8cc7025a1a2c08a4143826e443c66741378fde04b208dc11b183e016c663812d022a117c350411b98e6016c057812c821710fc20a8623014a3914424883d21be22a460f830f01b2119c61f810a81db1274733849a81d7188c46b883d1cd6053c2e0854507c6096c44f405798d203ac63280b50236015c09b8acd02922c843ff8c6b0bc61cfc22a864f0842315c735884f1076212486f861d221e301422480d901da0c4c1a7814319ee07745e0869d189a09f40b8842522c2174c25686090b61052605a81ff01d504de05a820101d5046e0fc80ea8233003c106411795b2099a07cc4550ca64c7c3fc873f0f4a0b1411b40f39a464b5c64540d197521ffc5d340b7816e0302066c62b001d023e29d800e81131f4409b4049827e012404481e7011d02ee57980f915ad023e334875e811307ac024c13f00920224079821702de153c33486e88113012432a80890a5d012604780bb00920fdc1f983f1037e10bc163813f0a6607cc095816b01a219a433381f703f219540df80cd03120794297824309f61bf421b87390fc9033656480610662012c7d88f9903363e82061c0cd01862c7205dc13f0b9a045c3b786270caa173c96f818903ee15242c1804907e607e40f2853701a220844a086d305fa046405d80610662499c26740bb885610cc05d4119822e010c12786c0822f12140228dfa822331940a6811881fb1d843ad8f9080ef04446484049827e01dc0c4804903f20f62029c6270235012603b8053009204fc29d81890caa07e40f28669066a14bc2fe858109fa13ec17b4049827e14dc37d853b011601dc0c48053050201240fc833310e903e64038afa80ef04fc068928f01e62b240fc80530812100429981bf0cce19a42da80f9050a023c3f4910900ee253c15586e10da61eec1ec8230811f04fc0fc808e81f30a2c383910900a1014e09f865500a6181c305852f0cd207943744053827e07e4029808f81a20142029c13f0caa18ac02980fd05fa14bc2fe84fb0cd216bc370807680a704fc0a4808f03ee06fc42e862b081a19543348537022e4424835835f06c21ca407c852f0bfa482c029815481f304fc0fb80f903ca16d41cf815584321b02047c85d027e146c31585330caa19a408b91090f26013c39c808f03ca06520a5cad7078a2b420a4c13f037e103432a8149029604fc3158533262d052e09f8655029218ac0df80158fd2442400a875c8293173c2e682eb25bd051e2188c6082870c4c33840d7829e035a09fc02901e200e209ec7ff15e504e64068ce4826f1f4c0284133900e2d7a096c111198d04a62c590a282471ae4181411f974a20345d3411d882a1a3208ccc6502a22d1205fc5490a9e05b2046c0030f16173c2a4864b0c564c943e8860f011a1eec05f85b2822f18ac33940bd82c602f464f4115901a3332088c807199d043e4038c3c80eb19242268be903c100360bb800d00ea08d2086cbfb18021ffc5ff41098226435c0e34033821200cc0d481a71e3904267989035034a3ffa083cba5174e1c545c740f782f205ec5c04025804a00e207ac31304ed03c600781f504a903be060830d018903b606c8449267237740914009801206aa007c009001d03ae004826e8123002404840e9801246d2071c0091a3503860048c8481b700245cf40d78012315206ac00917e9034e0048b1e819300245a840c5801230ca060c0091a2902be1e28177087e0c3c06c80ae817f36e42e640b984aa4cbc02840b5989631a44068c648167443c02840ad81822d7204ac533229101f6355925680471f543eb802280df117c840403f807e0bc4654405d8a2a46aa02dc0091985015e3a18ba680a3014402b880d1006348a02bcca90ffe32ba028cd211a4e201c656403f864a0c645fd40258012009201dc0eb15f500e60048aee8053002403e4019814a339a00bc0c508de1ccc09940098012005c0148c651022312a004c0290032002400b8b77016600e2004c0170072443c01d8019002e002404a803f113a05d462886150b8609ca01fc03b002e02543448857107a00e400c803f267613cc590403f802e2f0201dc01700122b3200cc0b5002f005c32e80ad002e01bc02880190696005c0c08057113a01bc028803f00760b24158800900b601e41e68315043a017417a85310115017603c80091e8202e401a808300c649f403285cb00b902e603c800920ba3d0401a808b0106018c93e84dd09720176822902320b605dc02e406f802e) (ReplayFast.packedGroup 6 0x68c0f981910c9602640978050813302740c882eb131a4462037c06f00a1020e007862d037a077a037c06f00cb4c4c14a401f81d6003a00bc017005a007a01dc537001d007e00781f3003e003c01a81fd01163b3404185d300ca0a84093401f801e00d40fe81a307aa124c21886ed03e60e2c0c887c10076007c045808300ca02ac2ea871d0d92380200fc7c10322007c81c908d07be0c9407b401f832202f40798861064a40ba00bc067001e007c0fe802d03460f54249801708621bb40f9809901570e2c0c887c102510266007864b01323c6c15085ae8133003c04985370071007e0078537003d00ee01d82a32071007e00781fd005a068c1ea8493002e10c437687d103e618b40de80390156007c0c486690132055406a8f6f02463db2055c00f03fa0f5424980670a4e12c41c5819102c604741bf80ba8073003c21884a106aa00e2033c669001d00b600780b30156115c0de8281058e068c21881f303560054700822100ce0fe415a802c802b003c0fe80b3034602ac0de828108ae10c434f81f3002a0d541468233050247ec0d84015801e10c431681bd002906ae00780b308ae10c4140862d037a06ac0a38161002906ae00780b303fa068c21880ab0fa206f414084570d3e06bc09b828d046606ac0d8c1ed028506ae00781fd035e068c0d541af801e02cc0fe81a307b60ed41408457086218b40d785730c4906be00784311c0206b633481628167068c059409389e2024a0d5c1f323f506a614092e321ed069e85290a9047a429a0d1c1ff001d0686869800724d10676066909681a303445d241999ed22a820cbc43325e24424388876f0ed9006e0e181c10035064e29585270091063e4038af282ff05fc90a4135888a28a207dc1fd011503ae0fe8ac0805f170430f814f0a8a19140db8179089a098c6f4866b0cca215c42c87a7107a235c42388250906157c0d6859501d61a9c01780fb026a207c3c1413f83e604fa008c0110ee6063a0c5c0d504ed06266dc8d3e830f19a47b14185993233fc4068cf88303055c56b8ac706222bca0bdc5250a461fd20bad16100a105c68b08c8a804f1044013416fa21e30520b4c16902de040408c8f8682df3e0c06690be82d7192c9098581024d05a67c590c5022a43020b3c1671f0e3df40918f8a82cf059c85a80cd2171059e096805b2189013e343867b009e038a07ecb49029a00a662c814f1645002624c86b9096e251435e91430012059c0148f8b1e8e3e3c1a887db0cce19a43f28f85015e3162014c0090cd2059c25b8945022203f439f87611f0e040401441678012035429d822e82cb02bc5724141823a03540d841378502115c47e829e81f3050409b80f9024642520b1c1d10065057633480af02b9057e02d80cd1f8105760698f7881e303c47f48fed01f23fc2078c0f11fce048c7f740f181e204047f5415982b23f1c7e280f11f8105660ac8fbf01f23f0a0acc10102463ef20abc785182a0c4c65441298ad604a48508591215504a62c6812882ab04c45794149882a0c94169414388661c445ef40478c4e011a0a0d093212e03c484c4137a122040484741358972123a02dc4c900b504c6377805a825b132c02d4123898e016a08ec5c500b5046e2df805a8233131402d41158986016a080c4c100b503ee25f805a81f312f402d40f18976016a066c4cd00b5023e31880cc802f023c00b4025804a04c2077c5a9028103a6299800e81cb115c0ea40c1871602042f840af8b92016a03dcca900f6039461c80c1015e14ec57940e5a21e01ee0288ca901ca03044568cf900f6172407740e5995231940728d23221e30e4006878501d1039607280e9811e2bca072cc65088a32a475290df114e03ec1e2824b1a1a0304325864903261e9431587d103b6040401f820308660a840de80e90c1e14742d7407b885e03041e28177115a33e42468b5703fa2bcc0728d2300ea01ec077c53700b5039607280c081d30f1406081770b76174c02d807b00ea348c072c6ed015e30e2071d1090da21f92007c00f0181038607080e30eae0e9c7c581031f99038e7c68ff702063f3a070c0fd0eb61d847fc81031fa5035603d805a813340dc852819f1ee100ce06a80990065036e1e58acc81ab00cc0cb819b033e3c8a066c78b197d03265c38807175103164038c6a816f33e40a78b56813306640d0819d1e4d024663283cb195100e68b4812309390096066862b0049000600091290b3a14445f140299f2214947c1400f805200e40078255005200e400780e3016e04540488455005200e40fd80f10846039423a80db01920384222817701aa4bdc07780c51dca08e4717902703224c7c329873f0ff21e941858895113220f44428aa105b2026413e836481ab00a401c80f101ca035418b910f01b603840bb80e908aa0314772823901f209e208ac029026a00e205bc0290072003c05b80e281af2eec0a6884480ff01fc02d40938126016a069c48900b5028e18989e0814315246f64073a5fe2d8c35986a108b618ac3278739009e0d3403987f50b364742043c41501a501de58683e7014101a616f90fa80b701a4667805b026e324202dccc700b614cc02d81ff167201a46678077010e33340fc8b8b0c9232cc2ee8c1f00aa2f6c18e841d0369021e03487ff199d01de56e820100b501a602d807724e201dc230805b1546)) (q (ReplayFast.packedGroup 6 0x154c0b3910f158e10f4231818115e604440a385db22c21a6c568814b0d9a2a9c0e992ff00e62abc394800d004a2b320a3d0b30eb642dc097c52502d1048601b818e814300dc050411991fa004a08ac6fb0dbe05a2088c03702c903be07789c882172b344568ae481fb00dc57987ff15f1025e3e8809681e700ec0c4404f803e013a036c06500d900e644e8038807b018c01e40e5803e1a4200ac0151699038e00f840281bf019407940d5805a051a02ac89d00a901a6072806880f301e40b040cd900e048205bc0fd18a102c65ae814f19fd02b65a38c29172634043758cfe812b00dc06f406b81b205ba030c0ad1661015e0b18c8a80531b5c0584021806e0182000c0330126027495085130a9a000408586b901c500060108093013a144c02692a10a9e153402e81010062000443c80290a2644d40358057034e068c0ba849280d701ac5ec92cf015e0552035c0af030900a61bb809522f10086049809d2542153402e8101006200042da806b00520254010887912364b04028804307a246a4074849a812b0254055402980d64a842a786072416040401880930002027401981cd226a00a40d185a100a100a60498513009a015c066802901aa04ea014c0930a26013405b8765025e11cc01440578222406c83190c706a2015a088c761047a044480e406b8126027401980e900d503363b080cd022204ea080c11502d6040408c8d52822b3b146ab81151d6d05ae75980cd1a9d05a603392ab012504e64038c4b029a2cc2064c0c91749047e08f8b86803300646718af3014a2d5a00cc019009602ec34880a115ad006602587b1100e04e40388019026504e609c80a50159035e67180d718c9035608a90188117339401b8ae101aa05b4671816902d6019c0c1803715c2338c191803b10e61bec045812e8307010c5c7803715c22cfc5ec8ce305fe11cc0cc804b0d8a308c07a86470be200ec439827b0f72091437d808b0f12024a0b6c1a302d105ae67387ff19c905a667181391929035601d80d4804f0f2c0134167803e01aa0b1cc8f100e31ba0b0c32302bb02947b48ac482b71ffc5af41559a021ffc67f40d78c46035a00ac015094d048e6ac8d4d024635520a2c0370405037606e8ce2828700c430740fd87963252061cf0d1f9603347e84029822200a440680c2805300a41a5815101f904ee7938f2902023c9209bcf371e66048c79c40618662018400b4103820604dc762805b1d4104de066812d1d39040e6ab8d530246352a04bc23d1ac9013602680670df605a2026c04d090e1bec0338166809b03a409d804d1dae3a9c3578502809b050c09d804d006e14742938137028a0554029809700ba45248a190c51f9a407c7fa90cd020615645724155a2522cdc0d0826c826f00dc0a1804d01aa019c85a819f023a40f409b8aea828704ec0268f7d1f16357435780e90932127403180071c82434a09dc04d02763df46ae81431f2603a40a2c0e7006214742b6414381d23574373804d2252050c0318e4d04d9050e8948f49006e3574373804d00ba126c8a484991e12001c795867b06a204c41368af319c6319495e80ab05f504ee03380d5019a00dc2928af30eb6432209bc0331b7104be0978137022a067209bcf6102023d92097d0991ec6046484a4017802e424c84c805b1ec904a6057811d19d5049e4038ce681432bcc4068af880db01b405040f38a9203ca050c0630141003e0cb800e81f703ec00740ff830e003a07bc15d001d011e023800e81e749d4007407380e6003a060c0c1001d03b6076800e80a7014c007408d811a003a04ac095001d015602a800e81d71a0c00740bf8dda003a05ec37d001d02ce2cf800e81570a44007409d8b9a003a04ccdfb001d000e001800e812f1664007408196f6003a038c0ff001d01be040800e80db192c00740658b9e003a031c627001d010e0fc800e806f14ec00740338cce003a018c663001d00b6316800e803f18ac0074017802e42440968f62802f03340918f5e802b07f40074013801e18b40de81f3050207f421881a3002e004c00f8d97002a3804110802d08ae0d142068607028a00c40078dc91a9206943348e86805b003c1e9819103590056007801f0026005c0d181fd086207cc0de919b07b600cc00a9213092600b2019c00f0066068c00f8431002e0a040de804308ae09041d5881b044201bc3309125228a00dc0284043801e00cc0fe81a303e6007c2188017050206f445b8687213a0b7c8fd82bd008606a2019c1a3037a10143e983ff0065007e00781fd003e068c00b823f09260f4c0368071002610c40f981bd0cd200b61c580ab00ca04a200fc00f002e01b40fe81a3047e0f4c031843103e6007c7004013801e005c0d181fd086207cc31680131c02051c952802d047e01b41e9801f8cd2007a016c00f0442060c2a7866902d5004e00780170026001c038806d0e3a02fc2e781268027003c009864b002e068c0fe843103e606f4110802d00de44941729145001e00b4019877b068e094c12086cb02da010c0a1805080df10c414081a902c2025a019c281058e0142016c2810dc222dc04483aa8027005c0d18431037a002c009854f02b604ec016800f0c961b8437185b8805b22dc0448136803f47ec0194017801e00b40d183d500ce007c00b8431037a026403780328133003c0338017005a) (q (ReplayFast.packedGroup 6 0x12dc000813f000e03c4004816d00a2047c0c29161221e028406980af0aea30340bb903a801300b40748b6325fe00d405486b3076e1ce400785b50db21d7a000c00701d2001400481930092147c00084b7024a03c404d893701f100060df8089012600040198167028603bc0284009828a001e00380e900fe068c00292ab0126000424c914901ce1bf409d82710011001e95580e900fe01bc04580290346001404985132292013409d87150161001601d800501d2001c005807f00c6019404286fb0a3a12c42598013013e006c0818d5308e6011437b8d468027019437d805309b2008c6ac812300da1ae404b804c801700ec002806300ca001c04280e90a921bec04e86e902d244a488d827501b1001e002803b0df6022400380650a92149428f86e902d2014c01b8100800f00ec00280650a921bec07480890026018c0128049013a1ba40b480370202050c01e84fd0a42001c47f923f008a05141c880e10f02047c03d8c8a800f01942a48099008e033c00580070f760632012c0050112147404a80528027004c012851d00a6070c3d680a301bd009602481690082042407640138a4a147c0b487ad00a50016074803b002601fc012806f0346443c060808b0052010c002807d160a00e458d40058076004c03f802500de443c060808b00524c3402181a3000a1bec08e874500561cd435a812e805700ac089804c800b041c00280398c8e03aa015c0671f921d847e3402983462d5c0148038804b00ec009807f002a068c0128c391a46338c5ab807d005600e60218ba48057028405d40258076004c00a807f0086009c0128b71171e2c14068802b115a03f420c8b76804b191c0758c23187a2c6c02c87ff176a009461d4027985e2e64689864901d5005603f8043004e068c00e80bf002a336402a805917e1007603f801d171e2c14068805900aa2daa00ec11d00fe05e401c8b5f19ce016460080550d8a00741dd884d108e042a02cc41d00e603f201cc17908a2098c03a885b077620ec362804b00f20bfc039847508520432013c07f174a348c686817904c6047403a8857077620f436281a301ba2d5a009c01300e2023465440138072443c02888ad018e00ec00980590192009c0628c6480b300ec8878051115a004c09f813100fe047420a805901fa033202cc09101ad004e00980c9027e01fc05b401398963254657844d014e004c5e8807f156a020402c8078814f32bc22681531661023e0878c38807300ec03f8105018e03ec053813f00ce00e408f86470222305461c880d187500e6082803b01c622b4146803916c61ca404780cb022a02b406486470242044460a41218c8e009c0888c04814f04140a2811701ca22b405b8131014e01e403e812719c502de6548b31195e325409c8120814f20ec4558837107a041409880a7082a06cc05b8466826304cc5ab411780c2022c03e8117195a00c469040fb818e00ec08e810500ee036e03f806701fe036c07d804b1f61046e08d80d31f7d0496089815880b73e9477d805b1f4502b62a08d70806f139424f4003815a000a00cc037003101ae0358002824305740014119806e05fa018c1490005003e018800e803b007400141178332000a089c037024904460c58002821705040014011806e0042084c03723f504160ab800281c3038400140c1806e030207ec2d3000503d6084800281d703d4001403f807e000a06dc0370fc1012e01b804a810b00dc018808481b30984001409f813e000a063c037071502fe01b85f081770f8400140a980620652053ce450005029601b8b3c814700dc8f640a181b2000a04dc1050005023618f80028103029c001407d814a000a03cc113000501de01b833080e70c7400140718646000a017c325000500ae18980028053000c01b806f221e348461c8e7f01b2112442490df156a04d40b885f0804b000c040870f00aa009403c814d029e30144568c28804b028c001400d837a0462002c2bb1845000e01b800d006e00940748ae10086068c01480730c4603f4557808100061c3c3be802f15d600ec00288ad159a045c568802b0119001601b80e912f22b840128af315ca0444069814f0ac6235446d88dd21be2344413885323ee1dac28480a902e600143a08070805f00dc012844d01d22b843118de9005e042a039c037154d00a601b813d004b00dc57d8031006e00948878ac701d22b840378af90c422bcc38a81a3154e456c39f8029159a00ec5dd884f104e01c601b8af302620c343b44029806e00940d18aa7221e2b1c0748ae115e6026c55f842500de2be42108bd900e21ee414983d1067e2bac11383730efa1e5c0148ae480e300c401b8ad1004a443c56380e915c22bcc0378af90e2a456c5ec86d9048e08e41e3807300e201dc03e847320f101de239907680e300dc0388af280e700c401b8025221e2b1c568823915e60c348ad8bd90db2091c0748ae100de2be438a907100fa41bc038c03b0261009601b800d95ae00dc23180bb006e009457280a108c622b45668073155e01c421a80bf01d62b1c0c0800d15a101c601b8073155e02840128ae5115a2b3423180e915c22a9c0e7910f0e1e2b1c0c085f9157e05f40388aeb018e2b42039c0370142009457288ad01d22b8457980e503a62afc553831b0e32036c03b4025807600dc050812115f61bec0748ae101a6) (ReplayFast.packedGroup 5 0x4074803b0006031c68680c10086005403f8026800700ec00180070016076c0bc92ab038a00ec0028001025201fc2ed80e91e6e00441078f0522c601f4793814f19a9001e00181c5001200ec0028001025201fc2ed80e9000e05140068f79001e03dc02f803119f1003e01d8005000204a403f80e919c63254066802f100e03fc67380e500ed003600181c501d200ec00280010bb601fc003801f028a04a40898119001a335464a814f010e3e7400c8c78801b000c0e28009007601fc00280010bb601f408d8cf900623262005c003038a002401d80e90016044c0218003038a002400280010076176c0748b93171e01f408d400b807601fc00280e900862e4c07b8b8e801300ec0028001025201fc2ed80e90a2612dc8a480e702ce3c9c70d80b08007000c0048b05008600145a3803b01d22cfc0698b57000204a403f85db000e059c37d8146801300ec00280010252176c07481a3027e032408f8b93174a2e3c05986fb01a6051a001c03b000a0004094807f0bb6076c32381790026068c0448009000633e4075800d1851002600280010076004c0d181790c8e04a4074800f086202f400486fb001605a43d2817a8013001401d80010bb6068c04481db025201fc006810502220022006c00d03224aac79b40138c8e076c01d807f01d22d5c0758b1b221e04c400e8b30801f05e401d8005000204a4001800f1621000e01d8005000204a403f85db01d200b40de81a3011200fc06d8077221e01440018167009e2464955813701e605a2007c005000200ec2ed80e916ae2cfc095804b0e32046c2898fc8801715143359159087e01aa000c067000100260478c14800f014408b910f0209000e0d192ff00a1000601d86fb255600042938525096203a400280070206004c001802d034604fc0418db91ae201fc02880c9026e2d8c97f8435001e05dc7ca8021007e015c19f8069002d000e01980e900021494293800702060024095800b0116004c28e80050b4a35c402880430a1e000c03f80f6802701fc091400b8962002a004c0010a4a149c0038103096203a4004808b19c62cfc00f87d11b72003c0258be70026016c20e8073003603d40cd8f04801300042928527000e040c00280090026034c67c801b1e0e1d6c785401b82be04b47e340139e06057c7df4009896203a4025807d0012002e00f87d11b72003a004cb5700c22d74439815a800f03a4002816700ba144c8a4849b01ce022c02680e11a421f6c38d80c317f601f406a8b56800303a40028007000201fc004809302ce01748a48185027602ac0a880b48013000409f8007001214ac0528e85006a02e2004c0e9000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32121 : (runProg 6 (evenMask 217) (s32121,get4 s32121 0) p32121).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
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
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h12 h20 h60 h64 h76 h80 h103 h104 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32121 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u64 Z3267 64),Z7181,(R u1 Z6 1)⟩,⟨(R u80 Z823 80),Z4496,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u93 Z1493 93),(R (R Z5507 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2320 109),Z6270,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z180,Z3538,Z7625,Z180⟩,⟨(R u93 Z1070 93),(R (R (R Z4711 u60 60) u120 120) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5695 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2509 113),Z6496,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z353,Z3767,Z353,Z353⟩,⟨(R u20 Z1202 20),Z5068,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1931,(R (R Z5851 u60 60) u124 124),Z1931,Z1931⟩,⟨(R u49 Z2687 49),Z6720,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z551,Z4043,Z551,Z551⟩,⟨Z1369,(R Z5254 u120 120),Z1369,Z1369⟩,⟨Z2183,Z6066,Z2183,Z2183⟩,⟨(R Z2967 u60 60),Z6850,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3327,Z7285,(R u65 Z32 65)⟩,⟨Z901,Z4547,Z901,Z901⟩,⟨(R u29 Z1510 29),Z5553,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2337 45),Z6368,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z259,Z3594,Z7698,Z259⟩,⟨Z1121,Z4755,Z1121,Z1121⟩,⟨Z1763,(R Z5743 u120 120),Z1763,Z1763⟩,⟨(R u49 Z2527 49),Z6546,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u104 (R u80 Z388 80) 104),Z3821,(R u104 (R u80 Z388 80) 104),(R u104 (R u80 Z388 80) 104)⟩,⟨(R u20 Z1219 20),(R (R Z5124 u60 60) u124 124),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u104 (R u103 Z2007 103) 104),(R (R (R Z5869 u60 60) u120 120) u124 124),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2757,Z6752,Z2757,Z2757⟩⟩,⟨⟨(R u12 Z575 12),(R Z4175 u120 120),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1396,Z5305,Z1396,Z1396⟩,⟨Z2224,Z6122,Z2224,Z2224⟩,⟨Z2997,Z6920,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3401,Z7390,(R u65 Z68 65)⟩,⟨Z980,Z4604,Z980,Z980⟩,⟨(R u29 Z1557 29),(R Z5594 u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2385 45),Z6422,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z290,Z3649,Z7782,Z290⟩,⟨Z1144,Z4815,Z1144,Z1144⟩,⟨Z1826,(R Z5779 u120 120),Z1826,Z1826⟩,⟨(R u49 Z2576 49),Z6592,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3868,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1286 93),Z5163,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u104 Z2074 104),Z5980,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2796,Z6795,Z2796,Z2796⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4243 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u12 Z1416 12),(R (R Z5440 u60 60) u124 124),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u12 Z2246 12),Z6184,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z3048 u124 124),Z6995,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3488,Z7519,(R u65 Z116 65)⟩,⟨(R u20 Z999 20),(R (R Z4681 u60 60) u124 124),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u93 Z1595 93),Z5645,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u80 Z2468 80),Z6456,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨Z328,Z3718,Z328,Z328⟩,⟨Z1177,(R (R Z4873 u60 60) u124 124),Z1177,Z1177⟩,⟨(R u104 Z1855 104),Z5810,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2616 113),Z6666,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z503,Z4007,Z503,Z503⟩,⟨Z1342,Z5209,Z1342,Z1342⟩,⟨Z2159,Z6016,Z2159,Z2159⟩,⟨(R u64 Z2851 64),Z6820,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4360 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1470 29),Z5475,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2298 45),Z6224,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3201,Z7107,Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 Z3274 64),Z7216,(R u65 Z20 65)⟩,⟨(R u80 Z827 80),Z4519,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u93 Z1497 93),Z5526,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2324 109),Z6278,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3563,Z7639,(R (R Z191 u76 76) u84 84)⟩,⟨(R u93 Z1083 93),(R Z4718 u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1723,Z5701,Z1723,Z1723⟩,⟨(R u113 Z2513 113),Z6510,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z365,Z3793,Z365,Z365⟩,⟨(R u20 Z1206 20),Z5092,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R Z1947 u40 40),Z5855,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2719 113),Z6726,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z557,Z4130,Z557,Z557⟩,⟨Z1382,Z5271,Z1382,Z1382⟩,⟨Z2189,Z6078,Z2189,Z2189⟩,⟨(R Z2972 u60 60),Z6866,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3337,Z7321,(R u1 Z39 1)⟩,⟨Z928,Z4553,Z928,Z928⟩,⟨(R u93 Z1530 93),(R (R Z5569 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2357 109),Z6382,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z265,Z3615,Z7715,Z265⟩,⟨Z1127,Z4772,Z1127,Z1127⟩,⟨Z1789,(R (R (R Z5747 u60 60) u120 120) u124 124),Z1789,Z1789⟩,⟨(R u49 Z2532 49),Z6554,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u80 Z393 80),Z3842,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1230,(R (R Z5135 u60 60) u124 124),Z1230,Z1230⟩,⟨(R u104 (R u103 Z2011 103) 104),Z5875,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨Z2769,Z6758,Z2769,Z2769⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z4180 u60 60) u124 124),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1403,(R (R Z5311 u60 60) u124 124),Z1403,Z1403⟩,⟨Z2231,Z6136,Z2231,Z2231⟩,⟨Z3018,Z6956,Z3018,Z3018⟩⟩⟩,⟨⟨⟨Z87,Z3451,Z7494,Z87⟩,⟨(R Z985 u84 84),Z4615,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u29 Z1567 29),(R Z5604 u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2398 45),Z6430,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z295,Z3661,Z7823,Z295⟩,⟨Z1148,Z4828,Z1148,Z1148⟩,⟨Z1833,(R Z5784 u120 120),Z1833,Z1833⟩,⟨(R u49 Z2586 49),Z6634,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u12 Z460 12),Z3877,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1304,Z5176,Z1304,Z1304⟩,⟨(R u109 Z2110 109),Z5988,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2829 103),Z6801,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z693 u16 16),Z4314,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u20 Z1424 20),Z5457,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u12 Z2257 12),Z6192,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7017,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3500,Z7567,(R u65 Z126 65)⟩,⟨(R u20 Z1003 20),(R Z4695 u120 120),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1637,(R (R Z5650 u60 60) u124 124),Z1637,Z1637⟩,⟨(R u104 (R u80 Z2479 80) 104),Z6468,(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩⟩,⟨⟨Z332,Z3729,Z332,Z332⟩,⟨Z1181,(R Z4890 u120 120),Z1181,Z1181⟩,⟨(R u104 Z1861 104),(R Z5839 u120 120),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u20 Z2635 20),Z6678,(R u20 Z2635 20),(R u20 Z2635 20)⟩⟩,⟨⟨(R Z507 u76 76),Z4015,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1347,Z5217,Z1347,Z1347⟩,⟨Z2165,Z6024,Z2165,Z2165⟩,⟨(R Z2863 u40 40),Z6825,(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨(R u80 Z757 80),Z4404,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1476 29),Z5479,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2303 45),Z6242,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3207 u128 128),Z7130,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 Z3284 64),Z7234,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4535,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1501 29),Z5537,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2329,Z6350,Z2329,Z2329⟩⟩,⟨⟨(R u65 Z221 65),Z3569,Z7645,(R u65 Z221 65)⟩,⟨Z1108,(R (R Z4723 u60 60) u124 124),Z1108,Z1108⟩,⟨Z1736,(R (R Z5714 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u113 Z2517 113),Z6518,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z3810,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1210,(R (R Z5099 u60 60) u124 124),Z1210,Z1210⟩,⟨(R u104 Z1951 104),(R (R Z5860 u60 60) u124 124),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2742,Z6735,Z2742,Z2742⟩⟩,⟨⟨(R Z561 u76 76),Z4143,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1388,(R Z5294 u120 120),Z1388,Z1388⟩,⟨Z2209,Z6088,Z2209,Z2209⟩,⟨Z2989,Z6874,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3384,Z7336,(R u1 Z44 1)⟩,⟨(R Z932 u84 84),(R (R Z4579 u60 60) u124 124),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1534 93),(R Z5577 u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2361 109),Z6404,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z276,Z3633,Z7735,Z276⟩,⟨Z1133,Z4799,Z1133,Z1133⟩,⟨(R u103 Z1808 103),Z5754,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2552 113),Z6564,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u104 (R u80 Z397 80) 104),Z3848,(R u104 (R u80 Z397 80) 104),(R u104 (R u80 Z397 80) 104)⟩,⟨(R Z1251 u120 120),(R (R Z5145 u60 60) u124 124),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u104 (R u103 Z2057 103) 104),Z5960,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨Z2779,Z6768,Z2779,Z2779⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4203,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1408,Z5426,Z1408,Z1408⟩,⟨Z2237,Z6148,Z2237,Z2237⟩,⟨Z3038,Z6975,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3456,Z7501,(R u1 Z91 1)⟩,⟨(R u20 Z991 20),(R Z4660 u120 120),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u93 Z1581 93),(R (R Z5622 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6438,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z299,Z3675,Z7844,Z299⟩,⟨Z1160,(R (R Z4846 u60 60) u124 124),Z1160,Z1160⟩,⟨(R Z1841 u40 40),Z5788,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u113 Z2602 113),Z6644,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u12 Z475 12),Z3882,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1327,(R (R Z5184 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2133,Z5996,Z2133,Z2133⟩,⟨(R u103 Z2833 103),Z6808,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u80 Z708 80),Z4333,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1440,(R (R Z5461 u60 60) u124 124),Z1440,Z1440⟩,⟨Z2270,Z6206,Z2270,Z2270⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7024,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3510,Z7573,(R u65 Z130 65)⟩,⟨(R u20 Z1007 20),(R (R Z4699 u60 60) u124 124),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u80 Z1646 80),Z5666,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2493 49),Z6476,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z340,Z3738,Z340,Z340⟩,⟨Z1193,Z4896,Z1193,Z1193⟩,⟨Z1868,(R Z5843 u120 120),Z1868,Z1868⟩,⟨(R Z2649 u60 60),Z6690,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z512,Z4031,Z512,Z512⟩,⟨Z1354,(R (R Z5232 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2174,Z6046,Z2174,Z2174⟩,⟨(R u113 Z2927 113),Z6833,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4411 u60 60) u124 124),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1485 93),(R (R Z5496 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2312 45),Z6250,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3216 64),Z7152,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3320,Z7259,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4540 u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1506 29),Z5541,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2333 45),Z6358,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z247,Z3577,Z7667,Z247⟩,⟨Z1117,(R (R Z4728 u60 60) u124 124),Z1117,Z1117⟩,⟨Z1759,(R (R Z5735 u60 60) u124 124),Z1759,Z1759⟩,⟨Z2522,Z6534,Z2522,Z2522⟩⟩,⟨⟨(R u80 Z384 80),Z3816,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1215,Z5110,Z1215,Z1215⟩,⟨Z1969,(R Z5865 u120 120),Z1969,Z1969⟩,⟨Z2750,Z6741,Z2750,Z2750⟩⟩,⟨⟨(R u12 Z568 12),Z4155,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1392,(R (R Z5300 u60 60) u124 124),Z1392,Z1392⟩,⟨Z2217,Z6106,Z2217,Z2217⟩,⟨(R Z2993 u124 124),Z6905,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3394,Z7351,(R u65 Z64 65)⟩,⟨(R u20 Z941 20),Z4587,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1553,(R (R (R Z5581 u60 60) u120 120) u124 124),Z1553,Z1553⟩,⟨(R u109 Z2365 109),Z6410,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z285,Z3642,Z7754,Z285⟩,⟨Z1139,Z4806,Z1139,Z1139⟩,⟨Z1818,(R (R Z5771 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u113 Z2556 113),Z6580,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z429,Z3855,Z429,Z429⟩,⟨(R u29 Z1255 29),(R (R Z5154 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 (R u103 Z2063 103) 104),Z5968,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨(R Z2783 u120 120),Z6773,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4235,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1412,Z5434,Z1412,Z1412⟩,⟨Z2241,Z6156,Z2241,Z2241⟩,⟨Z3044,Z6987,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3463,Z7512,(R u1 Z102 1)⟩,⟨(R u20 Z995 20),Z4668,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u93 Z1591 93),Z5636,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6449,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z308,Z3710,Z308,Z308⟩,⟨Z1170,Z4859,Z1170,Z1170⟩,⟨(R u104 Z1851 104),(R (R Z5804 u60 60) u124 124),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2612 113),Z6658,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z491,Z3990,Z491,Z491⟩,⟨Z1333,(R Z5188 u120 120),Z1333,Z1333⟩,⟨Z2152,Z6008,Z2152,Z2152⟩,⟨Z2844,Z6813,Z2844,Z2844⟩⟩,⟨⟨Z722,(R Z4354 u120 120),Z722,Z722⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z5467,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6214,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3158,Z7057,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z3530,Z7583,(R u20 (R u12 Z158 12) 20)⟩,⟨(R u20 Z1014 20),Z4707,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5677 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2505 49),Z6484,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3760,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1198,(R (R Z4901 u60 60) u124 124),Z1198,Z1198⟩,⟨(R u109 Z1906 109),(R (R (R Z5847 u60 60) u120 120) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6704,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4037 u60 60) u124 124),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1358,Z5247,Z1358,Z1358⟩,⟨Z2178,Z6056,Z2178,Z2178⟩,⟨(R u113 Z2939 113),Z6841,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 Z813 80),(R Z4454 u120 120),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1489 93),Z5502,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2316 109),Z6256,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3260 u128 128),Z7163,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R u64 Z3268 64),Z7203,(R u1 Z14 1)⟩,⟨(R u80 (R Z824 u76 76) 80),(R (R Z4502 u60 60) u124 124),(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨(R u93 Z1494 93),Z5516,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2321 109),Z6272,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3539,Z7636,(R (R Z188 u76 76) u84 84)⟩,⟨(R u93 Z1076 93),(R (R (R Z4712 u60 60) u120 120) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5698 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2510 113),Z6500,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z354,Z3769,Z354,Z354⟩,⟨Z1203,(R Z5069 u120 120),Z1203,Z1203⟩,⟨Z1943,Z5852,Z1943,Z1943⟩,⟨(R u113 Z2708 113),Z6721,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z554,Z4047,Z554,Z554⟩,⟨Z1370,(R (R Z5255 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2184,Z6068,Z2184,Z2184⟩,⟨(R Z2968 u60 60),Z6851,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3328,Z7309,(R u65 Z34 65)⟩,⟨Z908,Z4550,Z908,Z908⟩,⟨(R u93 Z1527 93),(R (R Z5556 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2338 45),Z6374,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z261,Z3595,Z7703,Z261⟩,⟨Z1122,Z4758,Z1122,Z1122⟩,⟨Z1765,(R (R Z5744 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u49 Z2528 49),Z6548,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u80 Z390 80),Z3823,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u20 Z1220 20),Z5125,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R u104 (R u103 Z2008 103) 104),(R (R (R Z5870 u60 60) u120 120) u124 124),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z2758,Z6753,Z2758,Z2758⟩⟩,⟨⟨(R u12 Z579 12),(R Z4176 u120 120),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1400,Z5306,Z1400,Z1400⟩,⟨Z2225,Z6124,Z2225,Z2225⟩,⟨(R Z2998 u124 124),Z6922,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3432,Z7489,(R u65 Z69 65)⟩,⟨Z981,(R Z4608 u120 120),Z981,Z981⟩,⟨(R u29 Z1564 29),(R (R Z5595 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2386 45),Z6424,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z291,Z3651,Z7789,Z291⟩,⟨Z1145,Z4820,Z1145,Z1145⟩,⟨Z1827,(R (R Z5780 u60 60) u124 124),Z1827,Z1827⟩,⟨(R u49 Z2577 49),Z6596,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3873,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1287 93),Z5173,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u104 Z2082 104) u120 120),Z5982,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨(R Z2810 u39 39),Z6796,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4244 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u20 Z1418 20),Z5448,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u12 Z2249 12),Z6186,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3049 u124 124),Z7002,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3491,Z7546,(R u65 Z117 65)⟩,⟨(R u20 Z1000 20),(R (R Z4683 u60 60) u124 124),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1606,Z5646,Z1606,Z1606⟩,⟨(R u104 (R u80 Z2470 80) 104),Z6458,(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩⟩,⟨⟨Z329,Z3719,Z329,Z329⟩,⟨Z1178,(R Z4885 u120 120),Z1178,Z1178⟩,⟨(R u104 Z1856 104),(R (R (R Z5811 u60 60) u120 120) u124 124),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2617 113),Z6668,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z504,Z4009,Z504,Z504⟩,⟨Z1343,Z5213,Z1343,Z1343⟩,⟨Z2160,Z6018,Z2160,Z2160⟩,⟨Z2853,Z6822,Z2853,Z2853⟩⟩,⟨⟨(R Z748 u16 16),Z4379,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1472 29),Z5476,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2299 45),Z6226,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3202,Z7112,Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3278 64),Z7220,(R u65 Z21 65)⟩,⟨(R u80 (R Z828 u76 76) 80),Z4527,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u93 Z1498 93),Z5527,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2325 109),Z6280,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3564,Z7640,(R (R Z192 u76 76) u84 84)⟩,⟨Z1091,(R Z4719 u120 120),Z1091,Z1091⟩,⟨Z1733,(R (R (R Z5702 u60 60) u120 120) u124 124),Z1733,Z1733⟩,⟨(R u113 Z2514 113),Z6512,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3794,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u20 Z1207 20),Z5093,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R Z1948 u40 40),Z5856,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2720 113),Z6727,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z558,Z4131,Z558,Z558⟩,⟨Z1383,(R (R Z5274 u60 60) u124 124),Z1383,Z1383⟩,⟨Z2197,Z6080,Z2197,Z2197⟩,⟨Z2978,Z6869,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3372,Z7323,(R u1 Z40 1)⟩,⟨Z929,Z4556,Z929,Z929⟩,⟨(R u93 Z1531 93),Z5572,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2358 109),Z6386,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z267,Z3617,Z7716,Z267⟩,⟨Z1128,Z4774,Z1128,Z1128⟩,⟨(R Z1791 u39 39),(R Z5749 u120 120),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2549 113),Z6556,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u104 (R u80 Z394 80) 104),Z3843,(R u104 (R u80 Z394 80) 104),(R u104 (R u80 Z394 80) 104)⟩,⟨Z1235,Z5141,Z1235,Z1235⟩,⟨(R u104 (R u103 Z2013 103) 104),Z5954,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2770,Z6759,Z2770,Z2770⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4183,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1404,Z5419,Z1404,Z1404⟩,⟨Z2232,Z6142,Z2232,Z2232⟩,⟨(R Z3023 u60 60),Z6959,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨Z88,Z3452,Z7495,Z88⟩,⟨(R Z986 u84 84),Z4616,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u29 Z1568 29),(R (R Z5605 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2409 109),Z6432,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z296,Z3671,Z7825,Z296⟩,⟨Z1154,Z4831,Z1154,Z1154⟩,⟨Z1834,(R Z5785 u120 120),Z1834,Z1834⟩,⟨(R u49 Z2587 49),Z6636,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z465,Z3879,Z465,Z465⟩,⟨Z1307,(R Z5179 u120 120),Z1307,Z1307⟩,⟨(R u109 Z2115 109),Z5990,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2830 103),Z6803,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z694 u16 16),Z4316,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u12 Z1425 12),Z5458,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u12 Z2260 12),Z6196,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7019,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3501,Z7568,(R u65 Z127 65)⟩,⟨(R u20 Z1004 20),(R Z4696 u120 120),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u80 Z1638 80),(R (R Z5651 u60 60) u124 124),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2490 49),Z6470,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z334,Z3733,Z334,Z334⟩,⟨Z1184,(R (R Z4891 u60 60) u124 124),Z1184,Z1184⟩,⟨(R u104 Z1862 104),(R (R Z5840 u60 60) u124 124),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u20 Z2638 20),Z6680,(R u20 Z2638 20),(R u20 Z2638 20)⟩⟩,⟨⟨(R Z508 u76 76),Z4016,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1348,(R (R Z5219 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2166,Z6030,Z2166,Z2166⟩,⟨Z2893,Z6826,Z2893,Z2893⟩⟩,⟨⟨(R u80 Z758 80),(R Z4406 u120 120),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1477 29),(R (R Z5491 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2304 45),Z6244,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3208 u128 128),Z7131,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3317,Z7235,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4536,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1502 29),(R Z5538 u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2330 45),Z6352,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3572,Z7646,(R u65 Z226 65)⟩,⟨Z1111,(R (R Z4724 u60 60) u124 124),Z1111,Z1111⟩,⟨Z1737,Z5720,Z1737,Z1737⟩,⟨(R u113 Z2518 113),Z6520,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z3811,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1211,Z5103,Z1211,Z1211⟩,⟨(R u104 Z1962 104),(R (R Z5861 u60 60) u124 124),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2743,Z6736,Z2743,Z2743⟩⟩,⟨⟨(R Z562 u76 76),Z4147,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1389,(R (R Z5295 u60 60) u124 124),Z1389,Z1389⟩,⟨Z2210,Z6090,Z2210,Z2210⟩,⟨Z2990,Z6875,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3385,Z7344,(R u1 Z45 1)⟩,⟨(R Z933 u84 84),(R (R Z4580 u60 60) u124 124),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1535 93),(R (R Z5578 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2362 109),Z6405,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z277,Z3635,Z7748,Z277⟩,⟨Z1134,Z4802,Z1134,Z1134⟩,⟨(R u103 Z1809 103),(R (R Z5758 u60 60) u124 124),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2553 113),Z6574,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u104 Z398 104),Z3850,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R (R Z1252 u84 84) u120 120),Z5147,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u104 (R u103 Z2058 103) 104),Z5962,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨Z2780,Z6769,Z2780,Z2780⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4207,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1409,(R Z5427 u120 120),Z1409,Z1409⟩,⟨Z2238,Z6150,Z2238,Z2238⟩,⟨Z3041,Z6979,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3458,Z7505,(R u1 Z92 1)⟩,⟨(R u20 Z992 20),(R (R Z4663 u60 60) u124 124),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u93 Z1582 93),Z5624,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2420 109),Z6440,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z300,Z3679,Z300,Z300⟩,⟨Z1164,Z4853,Z1164,Z1164⟩,⟨(R u104 Z1845 104),Z5797,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2603 113),Z6648,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z476,(R Z3958 u120 120),Z476,Z476⟩,⟨Z1328,Z5185,Z1328,Z1328⟩,⟨Z2136,Z6002,Z2136,Z2136⟩,⟨(R Z2835 u120 120),Z6809,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u80 Z710 80),Z4334,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5463,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2273,Z6208,Z2273,Z2273⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7027,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨Z139,Z3512,Z7578,Z139⟩,⟨(R u20 Z1008 20),(R (R Z4700 u60 60) u124 124),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u80 Z1649 80),(R (R Z5669 u60 60) u124 124),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2496 49),Z6478,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3756,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1195,(R (R (R Z4898 u60 60) u120 120) u124 124),Z1195,Z1195⟩,⟨(R Z1894 u39 39),(R (R Z5844 u60 60) u124 124),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R (R Z2675 u120 120) u124 124),Z6692,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u12 Z513 12),(R Z4034 u120 120),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1355,Z5242,Z1355,Z1355⟩,⟨Z2175,Z6050,Z2175,Z2175⟩,⟨(R u113 Z2928 113),Z6836,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4412 u60 60) u124 124),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1486 93),(R Z5499 u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2313 109),Z6251,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3237,Z7153,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3321,Z7272,(R u65 Z29 65)⟩,⟨Z883,(R (R Z4542 u60 60) u124 124),Z883,Z883⟩,⟨(R u29 Z1507 29),Z5545,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2334 45),Z6360,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z250,Z3589,Z7674,Z250⟩,⟨Z1118,Z4731,Z1118,Z1118⟩,⟨Z1760,(R Z5739 u120 120),Z1760,Z1760⟩,⟨(R u49 Z2523 49),Z6536,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z385,Z3817,Z385,Z385⟩,⟨Z1216,(R (R Z5112 u60 60) u124 124),Z1216,Z1216⟩,⟨Z1975,(R (R Z5866 u60 60) u124 124),Z1975,Z1975⟩,⟨Z2754,Z6742,Z2754,Z2754⟩⟩,⟨⟨(R u12 Z569 12),Z4156,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1393,Z5302,Z1393,Z1393⟩,⟨Z2218,Z6108,Z2218,Z2218⟩,⟨(R Z2994 u124 124),Z6906,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3395,Z7355,(R u65 Z65 65)⟩,⟨Z954,Z4588,Z954,Z954⟩,⟨(R u29 Z1554 29),(R (R Z5584 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2381,Z6412,Z2381,Z2381⟩⟩,⟨⟨Z287,Z3644,Z7761,Z287⟩,⟨Z1140,Z4807,Z1140,Z1140⟩,⟨Z1820,Z5772,Z1820,Z1820⟩,⟨(R u113 Z2557 113),Z6582,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3856,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1266 29),Z5158,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u104 (R u103 Z2065 103) 104),Z5974,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R Z2784 u120 120),Z6777,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4238 u120 120),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1413,Z5436,Z1413,Z1413⟩,⟨Z2242,Z6172,Z2242,Z2242⟩,⟨Z3045,Z6988,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3464,Z7513,(R u1 Z103 1)⟩,⟨(R u20 Z996 20),Z4671,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u93 Z1592 93),(R (R Z5640 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2424 109),Z6450,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z321,Z3712,Z321,Z321⟩,⟨Z1172,Z4862,Z1172,Z1172⟩,⟨Z1852,(R Z5807 u120 120),Z1852,Z1852⟩,⟨(R u113 Z2613 113),Z6660,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z492,Z3994,Z492,Z492⟩,⟨Z1335,(R Z5189 u120 120),Z1335,Z1335⟩,⟨Z2156,Z6010,Z2156,Z2156⟩,⟨(R u64 Z2845 64),Z6815,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z724,(R Z4356 u120 120),Z724,Z724⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R Z5470 u60 60) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6216,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R u64 Z3169 64),Z7095,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3531,Z7585,(R u12 Z159 12)⟩,⟨(R u20 Z1015 20),Z4708,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5688,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2506 113),Z6486,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3761,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1199,(R (R Z4902 u60 60) u124 124),Z1199,Z1199⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5848 u120 120),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z6715,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4038 u60 60) u124 124),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1359,Z5248,Z1359,Z1359⟩,⟨Z2179,Z6058,Z2179,Z2179⟩,⟨Z2942,Z6842,Z2942,Z2942⟩⟩,⟨⟨(R u80 Z817 80),(R (R Z4458 u60 60) u124 124),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u93 Z1490 93),(R (R (R Z5503 u60 60) u120 120) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2317 109),Z6258,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3261 u128 128),Z7165,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z3272 64),Z7204,(R u1 Z18 1)⟩,⟨(R u80 (R Z825 u76 76) 80),(R (R Z4503 u60 60) u124 124),(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u93 Z1495 93),(R (R Z5518 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2322 109),Z6274,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z189 u76 76),Z3540,Z7637,(R Z189 u76 76)⟩,⟨(R u93 Z1077 93),(R Z4715 u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5699 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2511 113),Z6506,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z356,Z3773,Z356,Z356⟩,⟨Z1204,(R (R Z5070 u60 60) u124 124),Z1204,Z1204⟩,⟨(R Z1945 u40 40),(R Z5853 u120 120),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2713 113),Z6724,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z555,Z4048,Z555,Z555⟩,⟨Z1380,Z5263,Z1380,Z1380⟩,⟨Z2185,Z6074,Z2185,Z2185⟩,⟨(R Z2969 u60 60),Z6863,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩⟩,⟨⟨⟨Z35,Z3333,Z7313,Z35⟩,⟨Z926,Z4551,Z926,Z926⟩,⟨(R u93 Z1528 93),Z5558,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2339 45),Z6378,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z262,Z3613,Z7712,Z262⟩,⟨Z1124,Z4761,Z1124,Z1124⟩,⟨(R Z1787 u39 39),Z5745,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2529 49),Z6550,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z391,Z3829,Z391,Z391⟩,⟨Z1221,Z5126,Z1221,Z1221⟩,⟨(R u104 (R u103 Z2009 103) 104),(R Z5871 u120 120),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2760,Z6755,Z2760,Z2760⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4178 u60 60) u124 124),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1401,(R (R (R Z5307 u60 60) u120 120) u124 124),Z1401,Z1401⟩,⟨Z2229,Z6126,Z2229,Z2229⟩,⟨Z2999,Z6925,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3433,Z7490,(R u65 Z70 65)⟩,⟨(R Z983 u84 84),(R (R Z4611 u60 60) u124 124),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u29 Z1565 29),Z5601,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2394 45),Z6426,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z293,Z3654,Z7818,Z293⟩,⟨Z1146,(R Z4822 u120 120),Z1146,Z1146⟩,⟨Z1828,Z5781,Z1828,Z1828⟩,⟨(R u49 Z2578 49),Z6630,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z455,Z3874,Z455,Z455⟩,⟨(R u93 Z1292 93),(R Z5174 u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2084 45),Z5984,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2827 103),Z6799,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z671,Z4247,Z671,Z671⟩,⟨(R u12 Z1419 12),Z5449,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u12 Z2251 12),Z6188,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z3050 u124 124),Z7003,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3495,Z7552,(R u65 Z118 65)⟩,⟨(R u20 Z1001 20),(R (R Z4684 u60 60) u124 124),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u64 Z1624 64),(R (R (R Z5647 u60 60) u120 120) u124 124),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u104 Z2472 104),Z6460,(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨(R u103 Z330 103),Z3721,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1179,(R (R Z4886 u60 60) u124 124),Z1179,Z1179⟩,⟨(R u104 Z1857 104),(R (R Z5814 u60 60) u124 124),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2626,Z6674,Z2626,Z2626⟩⟩,⟨⟨Z505,Z4010,Z505,Z505⟩,⟨Z1344,Z5215,Z1344,Z1344⟩,⟨Z2161,Z6020,Z2161,Z2161⟩,⟨(R u64 Z2855 64),Z6823,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u80 Z755 80),Z4384,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1473 29),(R Z5477 u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2300 45),Z6228,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3205 u128 128),Z7121,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3279 64),Z7227,(R u65 Z22 65)⟩,⟨(R u80 (R Z829 u76 76) 80),Z4531,(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨(R u93 Z1499 93),(R (R Z5529 u60 60) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2326 109),Z6284,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3566,Z7641,(R (R Z193 u76 76) u84 84)⟩,⟨Z1095,(R Z4720 u120 120),Z1095,Z1095⟩,⟨Z1734,(R (R Z5705 u60 60) u124 124),Z1734,Z1734⟩,⟨(R u113 Z2515 113),Z6514,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3795,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u20 Z1208 20),Z5096,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1949,(R (R (R Z5857 u60 60) u120 120) u124 124),Z1949,Z1949⟩,⟨Z2731,Z6728,Z2731,Z2731⟩⟩,⟨⟨(R Z559 u76 76),Z4134,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1384,Z5279,Z1384,Z1384⟩,⟨Z2198,Z6082,Z2198,Z2198⟩,⟨Z2979,Z6870,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3373,Z7325,(R u1 Z41 1)⟩,⟨(R Z930 u84 84),Z4564,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1532 93),(R Z5573 u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2359 109),Z6394,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z268,Z3620,Z7725,Z268⟩,⟨Z1131,Z4778,Z1131,Z1131⟩,⟨(R u103 Z1796 103),(R (R Z5750 u60 60) u124 124),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2550 113),Z6560,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u104 Z395 104),Z3845,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1241,Z5143,Z1241,Z1241⟩,⟨(R u103 Z2015 103),Z5956,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2777,Z6761,Z2777,Z2777⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4187,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1406,Z5420,Z1406,Z1406⟩,⟨Z2235,Z6144,Z2235,Z2235⟩,⟨Z3025,Z6966,Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3454,Z7496,(R u1 Z89 1)⟩,⟨Z988,Z4620,Z988,Z988⟩,⟨(R u29 Z1569 29),(R (R Z5614 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6434,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z297,Z3672,Z7834,Z297⟩,⟨Z1155,(R (R Z4835 u60 60) u124 124),Z1155,Z1155⟩,⟨Z1838,(R (R Z5786 u60 60) u124 124),Z1838,Z1838⟩,⟨(R u49 Z2589 49),Z6638,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u12 Z471 12),Z3880,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1316,(R (R Z5180 u60 60) u124 124),Z1316,Z1316⟩,⟨(R u109 Z2121 109),Z5992,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2831,Z6806,Z2831,Z2831⟩⟩,⟨⟨(R Z695 u16 16),Z4318,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u20 (R u12 Z1427 12) 20),Z5459,(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨(R Z2263 u60 60),Z6198,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7022,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3505,Z7571,(R u65 Z128 65)⟩,⟨(R u20 Z1005 20),(R (R Z4697 u60 60) u124 124),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u80 Z1640 80),Z5658,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2491 49),Z6472,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3735,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1187,(R Z4894 u120 120),Z1187,Z1187⟩,⟨(R u104 Z1863 104),Z5841,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u20 Z2644 20),Z6682,(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨(R Z509 u76 76),Z4024,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1349,Z5229,Z1349,Z1349⟩,⟨Z2170,Z6034,Z2170,Z2170⟩,⟨(R u49 Z2895 49),Z6829,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z776,(R Z4407 u120 120),Z776,Z776⟩,⟨(R u29 Z1483 29),Z5494,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2306 45),Z6246,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3209,Z7138,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3318,Z7241,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4538 u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1503 29),(R (R Z5539 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2331 45),Z6354,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3574,Z7653,(R u65 Z232 65)⟩,⟨Z1114,(R (R Z4726 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1749,(R (R Z5722 u60 60) u124 124),Z1749,Z1749⟩,⟨(R u113 Z2519 113),Z6524,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z380,Z3813,Z380,Z380⟩,⟨(R u20 Z1213 20),Z5108,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u104 Z1963 104),(R (R (R Z5863 u60 60) u120 120) u124 124),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2748,Z6737,Z2748,Z2748⟩⟩,⟨⟨(R Z563 u76 76),Z4151,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1390,Z5298,Z1390,Z1390⟩,⟨Z2211,Z6096,Z2211,Z2211⟩,⟨Z2991,Z6876,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3392,Z7346,(R u65 Z62 65)⟩,⟨Z934,Z4583,Z934,Z934⟩,⟨(R u93 Z1536 93),Z5579,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2363 109),Z6406,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z281,Z3637,Z7749,Z281⟩,⟨Z1137,Z4803,Z1137,Z1137⟩,⟨(R u103 Z1810 103),Z5760,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2554 113),Z6576,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u104 (R u80 Z399 80) 104),Z3853,(R u104 (R u80 Z399 80) 104),(R u104 (R u80 Z399 80) 104)⟩,⟨(R (R Z1253 u84 84) u120 120),Z5148,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u104 (R u103 Z2060 103) 104),Z5964,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨(R Z2781 u120 120),Z6770,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z618,Z4211,Z618,Z618⟩,⟨Z1410,(R (R Z5428 u60 60) u124 124),Z1410,Z1410⟩,⟨Z2239,Z6152,Z2239,Z2239⟩,⟨Z3042,Z6985,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3460,Z7506,(R u1 Z99 1)⟩,⟨(R u20 Z993 20),(R (R Z4664 u60 60) u124 124),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u93 Z1583 93),Z5633,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2421 109),Z6442,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z303,Z3707,Z303,Z303⟩,⟨Z1167,(R Z4855 u120 120),Z1167,Z1167⟩,⟨(R u104 Z1849 104),(R (R Z5799 u60 60) u124 124),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2604 113),Z6654,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z477,Z3979,Z477,Z477⟩,⟨Z1329,Z5186,Z1329,Z1329⟩,⟨Z2150,Z6004,Z2150,Z2150⟩,⟨Z2841,Z6811,Z2841,Z2841⟩⟩,⟨⟨(R u80 Z711 80),Z4336,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5464,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2279,Z6210,Z2279,Z2279⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7029,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z141,Z3527,Z7581,Z141⟩,⟨(R u20 Z1009 20),Z4702,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z1654 u128 128),Z5673,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2498 49),Z6480,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3758,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1196,(R Z4899 u120 120),Z1196,Z1196⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5845,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6694,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u12 Z517 12),(R Z4035 u120 120),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1356,(R Z5243 u120 120),Z1356,Z1356⟩,⟨Z2176,Z6052,Z2176,Z2176⟩,⟨(R u113 Z2933 113),Z6837,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z811 80),Z4414,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1487 93),(R (R Z5500 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2314 109),Z6252,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3258 u128 128),Z7158,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3325,Z7275,(R u65 Z30 65)⟩,⟨(R u20 Z894 20),(R (R Z4543 u60 60) u124 124),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1508 29),(R Z5547 u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2335 45),Z6362,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z255,Z3591,Z7680,Z255⟩,⟨Z1119,Z4732,Z1119,Z1119⟩,⟨Z1761,(R (R Z5740 u60 60) u124 124),Z1761,Z1761⟩,⟨(R u49 Z2524 49),Z6542,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u104 Z386 104),Z3818,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1217,Z5116,Z1217,Z1217⟩,⟨(R u104 (R u103 Z2004 103) 104),(R (R Z5867 u60 60) u124 124),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2755,Z6748,Z2755,Z2755⟩⟩,⟨⟨(R u12 Z573 12),Z4171,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1394,(R Z5303 u120 120),Z1394,Z1394⟩,⟨Z2220,Z6118,Z2220,Z2220⟩,⟨(R Z2995 u124 124),Z6910,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3397,Z7357,(R u65 Z66 65)⟩,⟨Z962,Z4593,Z962,Z962⟩,⟨(R u29 Z1555 29),(R (R Z5585 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2382,Z6414,Z2382,Z2382⟩⟩,⟨⟨Z288,Z3645,Z7776,Z288⟩,⟨Z1142,(R Z4809 u120 120),Z1142,Z1142⟩,⟨Z1821,Z5773,Z1821,Z1821⟩,⟨(R u113 Z2558 113),Z6584,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3861,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1267 29),Z5160,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u104 Z2067 104),Z5976,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R Z2786 u120 120),Z6793,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4239 u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1414,Z5438,Z1414,Z1414⟩,⟨Z2243,Z6178,Z2243,Z2243⟩,⟨(R Z3046 u124 124),Z6992,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3465,Z7515,(R u1 Z104 1)⟩,⟨(R u20 Z997 20),Z4672,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u93 Z1593 93),(R Z5643 u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2435,Z6452,Z2435,Z2435⟩⟩,⟨⟨(R Z322 u39 39),Z3715,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1173,(R (R Z4865 u60 60) u124 124),Z1173,Z1173⟩,⟨Z1853,(R (R Z5808 u60 60) u124 124),Z1853,Z1853⟩,⟨(R u113 Z2614 113),Z6662,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z495,Z4003,Z495,Z495⟩,⟨Z1336,(R (R Z5190 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2157,Z6012,Z2157,Z2157⟩,⟨Z2847,Z6818,Z2847,Z2847⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4358 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1468 29),Z5472,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6218,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u64 Z3172 64),Z7096,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3533,Z7612,(R u20 Z160 20)⟩,⟨Z1042,(R (R (R Z4709 u60 60) u120 120) u124 124),Z1042,Z1042⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5690 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2507 113),Z6488,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3763,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1200,Z4903,Z1200,Z1200⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5849 u120 120),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z6718,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z531,(R (R Z4039 u60 60) u124 124),Z531,Z531⟩,⟨Z1360,Z5249,Z1360,Z1360⟩,⟨Z2181,Z6060,Z2181,Z2181⟩,⟨Z2946,Z6843,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z818 80),(R (R Z4459 u60 60) u124 124),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u93 Z1491 93),(R Z5505 u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2318 109),Z6266,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3263,Z7176,Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u64 Z3273 64),Z7215,(R u65 Z19 65)⟩,⟨(R u80 (R Z826 u76 76) 80),Z4516,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1496 93),Z5523,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2323 109),Z6276,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3542,Z7638,(R Z190 u84 84)⟩,⟨(R u93 Z1082 93),(R Z4716 u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1712,Z5700,Z1712,Z1712⟩,⟨(R u113 Z2512 113),Z6508,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z359,Z3774,Z359,Z359⟩,⟨Z1205,Z5088,Z1205,Z1205⟩,⟨(R Z1946 u40 40),(R (R Z5854 u60 60) u124 124),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2714 113),Z6725,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z556,Z4123,Z556,Z556⟩,⟨Z1381,(R (R Z5265 u60 60) u124 124),Z1381,Z1381⟩,⟨Z2187,Z6076,Z2187,Z2187⟩,⟨(R Z2970 u60 60),Z6864,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3335,Z7320,(R u1 Z36 1)⟩,⟨Z927,Z4552,Z927,Z927⟩,⟨(R u93 Z1529 93),Z5567,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2356 109),Z6380,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z263,Z3614,Z7713,Z263⟩,⟨Z1125,(R (R Z4765 u60 60) u124 124),Z1125,Z1125⟩,⟨(R Z1788 u39 39),Z5746,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2530 49),Z6552,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u104 Z392 104),Z3830,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1229,Z5133,Z1229,Z1229⟩,⟨(R u104 (R u103 Z2010 103) 104),(R (R Z5872 u60 60) u124 124),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z2768,Z6757,Z2768,Z2768⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4179 u60 60) u124 124),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1402,(R (R Z5310 u60 60) u124 124),Z1402,Z1402⟩,⟨Z2230,Z6134,Z2230,Z2230⟩,⟨Z3011,Z6948,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3434,Z7491,(R u65 Z71 65)⟩,⟨(R Z984 u84 84),(R (R Z4612 u60 60) u124 124),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u29 Z1566 29),Z5603,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2395 45),Z6428,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z294,Z3656,Z7820,Z294⟩,⟨Z1147,(R (R Z4823 u60 60) u124 124),Z1147,Z1147⟩,⟨Z1832,(R (R (R Z5783 u60 60) u120 120) u124 124),Z1832,Z1832⟩,⟨(R u49 Z2579 49),Z6632,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z459,Z3875,Z459,Z459⟩,⟨(R u93 Z1293 93),(R (R Z5175 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2090 45),Z5986,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2828,Z6800,Z2828,Z2828⟩⟩,⟨⟨(R Z692 u16 16),Z4250,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u20 (R u12 Z1421 12) 20),(R (R Z5451 u60 60) u124 124),(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R u12 Z2255 12),Z6190,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3051,Z7016,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3496,Z7559,(R u65 Z125 65)⟩,⟨(R u20 Z1002 20),(R Z4694 u120 120),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1627 u16 16),(R Z5649 u120 120),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u104 (R u80 Z2476 80) 104),Z6466,(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩⟩,⟨⟨Z331,Z3724,Z331,Z331⟩,⟨Z1180,Z4888,Z1180,Z1180⟩,⟨Z1858,(R (R Z5815 u60 60) u124 124),Z1858,Z1858⟩,⟨Z2628,Z6676,Z2628,Z2628⟩⟩,⟨⟨(R Z506 u76 76),Z4012,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1345,Z5216,Z1345,Z1345⟩,⟨Z2162,Z6022,Z2162,Z2162⟩,⟨(R u64 Z2858 64),Z6824,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u80 Z756 80),Z4396,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1474 29),(R (R Z5478 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2302 45),Z6238,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3206 u128 128),Z7128,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3280 64),Z7231,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4534,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1500,Z5536,Z1500,Z1500⟩,⟨(R u109 Z2328 109),Z6288,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3568,Z7643,(R u1 Z195 1)⟩,⟨Z1107,(R (R Z4722 u60 60) u124 124),Z1107,Z1107⟩,⟨Z1735,(R (R Z5706 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u113 Z2516 113),Z6516,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z3799,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1209,Z5097,Z1209,Z1209⟩,⟨(R Z1950 u40 40),(R Z5859 u120 120),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2734,Z6734,Z2734,Z2734⟩⟩,⟨⟨(R Z560 u76 76),Z4139,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1385,(R (R Z5282 u60 60) u124 124),Z1385,Z1385⟩,⟨Z2199,Z6086,Z2199,Z2199⟩,⟨Z2982,Z6871,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3375,Z7332,(R u1 Z42 1)⟩,⟨(R Z931 u84 84),(R Z4576 u120 120),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1533 93),(R (R Z5574 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2360 109),Z6402,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z270,Z3632,Z7734,Z270⟩,⟨Z1132,(R (R Z4781 u60 60) u124 124),Z1132,Z1132⟩,⟨Z1799,(R (R Z5751 u60 60) u124 124),Z1799,Z1799⟩,⟨(R u113 Z2551 113),Z6562,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u80 Z396 80),Z3847,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z5144 u120 120),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u103 Z2029 103),Z5958,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2778,Z6766,Z2778,Z2778⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4188,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1407,Z5425,Z1407,Z1407⟩,⟨Z2236,Z6146,Z2236,Z2236⟩,⟨Z3037,Z6971,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3455,Z7498,(R u1 Z90 1)⟩,⟨(R u20 Z990 20),Z4656,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u93 Z1580 93),Z5618,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2411 109),Z6436,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z298,Z3674,Z7835,Z298⟩,⟨Z1158,Z4839,Z1158,Z1158⟩,⟨(R Z1840 u40 40),(R (R Z5787 u60 60) u124 124),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2591 49),Z6640,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u12 Z472 12),Z3881,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1317,(R Z5183 u120 120),Z1317,Z1317⟩,⟨(R u109 Z2122 109),Z5994,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2832 103),Z6807,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z696,Z4326,Z696,Z696⟩,⟨(R u20 (R u12 Z1430 12) 20),(R Z5460 u120 120),(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨Z2269,Z6200,Z2269,Z2269⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7023,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3506,Z7572,(R u65 Z129 65)⟩,⟨(R u20 Z1006 20),(R (R Z4698 u60 60) u124 124),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u80 Z1644 80),(R (R Z5660 u60 60) u124 124),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2492 49),Z6474,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3737,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1190,(R (R Z4895 u60 60) u124 124),Z1190,Z1190⟩,⟨Z1864,Z5842,Z1864,Z1864⟩,⟨(R u20 Z2647 20),Z6684,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R Z511 u76 76),Z4030,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1353,Z5230,Z1353,Z1353⟩,⟨Z2172,Z6038,Z2172,Z2172⟩,⟨(R u113 Z2921 113),Z6832,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z805 80),(R (R Z4410 u60 60) u124 124),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u93 Z1484 93),(R Z5495 u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2307 45),Z6248,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3211,Z7139,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3319,Z7242,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4539 u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1505 29),Z5540,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2332 45),Z6356,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z244,Z3575,Z7654,Z244⟩,⟨Z1116,(R (R Z4727 u60 60) u124 124),Z1116,Z1116⟩,⟨Z1753,Z5732,Z1753,Z1753⟩,⟨(R u113 Z2521 113),Z6528,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u80 Z381 80),Z3814,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u20 Z1214 20),Z5109,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u104 Z1966 104),(R Z5864 u120 120),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2749,Z6739,Z2749,Z2749⟩⟩,⟨⟨(R u12 Z567 12),Z4152,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1391,(R Z5299 u120 120),Z1391,Z1391⟩,⟨Z2212,Z6102,Z2212,Z2212⟩,⟨Z2992,Z6894,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3393,Z7347,(R u65 Z63 65)⟩,⟨Z936,Z4584,Z936,Z936⟩,⟨Z1552,Z5580,Z1552,Z1552⟩,⟨(R u109 Z2364 109),Z6408,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z282,Z3639,Z7750,Z282⟩,⟨Z1138,Z4804,Z1138,Z1138⟩,⟨Z1815,Z5768,Z1815,Z1815⟩,⟨(R u113 Z2555 113),Z6578,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3854,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1254,Z5150,Z1254,Z1254⟩,⟨(R u104 (R u103 Z2061 103) 104),Z5966,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R Z2782 u120 120),Z6772,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4216,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1411,Z5432,Z1411,Z1411⟩,⟨Z2240,Z6154,Z2240,Z2240⟩,⟨Z3043,Z6986,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3462,Z7509,(R u1 Z101 1)⟩,⟨(R u20 Z994 20),Z4667,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u93 Z1590 93),(R (R Z5635 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6444,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z306,Z3708,Z306,Z306⟩,⟨Z1169,(R (R Z4856 u60 60) u124 124),Z1169,Z1169⟩,⟨(R u104 Z1850 104),Z5800,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2605 113),Z6656,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z478,Z3983,Z478,Z478⟩,⟨Z1330,(R (R (R Z5187 u60 60) u120 120) u124 124),Z1330,Z1330⟩,⟨Z2151,Z6006,Z2151,Z2151⟩,⟨(R u64 Z2842 64),Z6812,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u80 Z712 80),Z4352,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z5466,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R Z2290 u76 76),Z6212,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7056,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z149 12) 20),Z3528,Z7582,(R u20 (R u12 Z149 12) 20)⟩,⟨(R u20 Z1010 20),Z4704,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5675,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2502 49),Z6482,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z343,Z3759,Z343,Z343⟩,⟨Z1197,(R Z4900 u120 120),Z1197,Z1197⟩,⟨(R u109 Z1905 109),Z5846,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6696,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4036 u120 120),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1357,(R (R Z5244 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2177,Z6054,Z2177,Z2177⟩,⟨(R u113 Z2934 113),Z6839,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z812 80),Z4418,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1488 93),Z5501,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2315 109),Z6254,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3259 u128 128),Z7159,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3326,Z7278,(R u65 Z31 65)⟩,⟨Z900,(R (R Z4544 u60 60) u124 124),Z900,Z900⟩,⟨(R u29 Z1509 29),(R (R Z5548 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2336 45),Z6366,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z258,Z3593,Z7688,Z258⟩,⟨Z1120,Z4754,Z1120,Z1120⟩,⟨Z1762,Z5742,Z1762,Z1762⟩,⟨(R u49 Z2525 49),Z6544,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u80 Z387 80),Z3820,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u20 Z1218 20),Z5122,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u104 (R u103 Z2006 103) 104),Z5868,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2756,Z6751,Z2756,Z2756⟩⟩,⟨⟨(R u12 Z574 12),Z4172,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1395,(R (R Z5304 u60 60) u124 124),Z1395,Z1395⟩,⟨Z2223,Z6120,Z2223,Z2223⟩,⟨(R Z2996 u124 124),Z6912,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3399,Z7381,(R u65 Z67 65)⟩,⟨Z979,Z4595,Z979,Z979⟩,⟨(R u29 Z1556 29),Z5593,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2383 45),Z6416,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z289,Z3647,Z7777,Z289⟩,⟨Z1143,(R (R Z4810 u60 60) u124 124),Z1143,Z1143⟩,⟨Z1822,(R Z5775 u120 120),Z1822,Z1822⟩,⟨Z2575,Z6588,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z446 65),Z3866,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1281 93),(R (R Z5162 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u104 Z2069 104),Z5978,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z2787,Z6794,Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4242 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u20 Z1415 20),(R Z5439 u120 120),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2244,Z6182,Z2244,Z2244⟩,⟨(R Z3047 u124 124),Z6994,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3467,Z7516,(R u65 Z115 65)⟩,⟨(R u20 Z998 20),(R Z4680 u120 120),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u93 Z1594 93),(R (R Z5644 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6454,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨(R Z323 u39 39),Z3716,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1175,Z4866,Z1175,Z1175⟩,⟨Z1854,Z5809,Z1854,Z1854⟩,⟨(R u113 Z2615 113),Z6664,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z502,Z4006,Z502,Z502⟩,⟨Z1337,(R (R Z5191 u60 60) u124 124),Z1337,Z1337⟩,⟨Z2158,Z6014,Z2158,Z2158⟩,⟨(R u64 Z2849 64),Z6819,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4359 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1469 29),Z5474,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6220,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3183,Z7101,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z3536,Z7618,(R u20 (R u12 Z161 12) 20)⟩,⟨(R u29 Z1044 29),(R (R (R Z4710 u60 60) u120 120) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5693,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2508 113),Z6494,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z347,Z3765,Z347,Z347⟩,⟨Z1201,Z5067,Z1201,Z1201⟩,⟨Z1924,(R (R Z5850 u60 60) u124 124),Z1924,Z1924⟩,⟨(R u49 Z2682 49),Z6719,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z550,(R (R Z4040 u60 60) u124 124),Z550,Z550⟩,⟨Z1362,Z5253,Z1362,Z1362⟩,⟨Z2182,Z6062,Z2182,Z2182⟩,⟨Z2965,Z6849,Z2965,Z2965⟩⟩,⟨⟨(R u80 Z819 80),Z4471,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1492 93),(R (R Z5506 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2319 109),Z6268,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3266 64),Z7177,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32121 ok32121)
