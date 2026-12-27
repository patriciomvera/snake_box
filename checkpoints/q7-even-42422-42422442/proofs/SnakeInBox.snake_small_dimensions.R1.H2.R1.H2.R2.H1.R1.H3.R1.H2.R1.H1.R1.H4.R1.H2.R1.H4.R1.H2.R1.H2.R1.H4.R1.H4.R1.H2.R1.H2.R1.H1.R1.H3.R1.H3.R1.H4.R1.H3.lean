import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s24656 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900815587817930787) (lf 57349) (lf 57349)) (node (lf 10330573028832560971784) (lf 963882478899740748) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1548461) (lf 129754184122416) (lf 1548461) (lf 1548461)) (lf 16443547845)) (node (node (lf 1122313) (lf 109960827043856) (lf 1122313) (lf 1122313)) (node (lf 15503515783) (lf 738675561106538518) (lf 15503515783) (lf 15503515783)) (node (lf 48933703852101) (lf 9076680879959936892964) (lf 48933703852101) (lf 48933703852101)) (lf 16443662515)) (node (node (lf 1171471) (lf 85768349941788) (lf 1171471) (lf 1171471)) (node (lf 61026184060967) (lf 1071965573368102982) (lf 61026184060967) (lf 61026184060967)) (lf 5436416017) (lf 3211529)) (node (node (lf 83418980840614172431630340) (lf 810743596881182766) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 6936804533563976614036) (lf 8781388847497343172622) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 119311441666201) (lf 3227975))) (node (node (node (lf 1335435) (lf 13423370312) (lf 1335435) (lf 1335435)) (node (lf 1269907) (lf 882790748243132424) (lf 1269907) (lf 1269907)) (node (lf 1441187619047702576) (lf 135253084520516) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 15638257831)) (node (node (lf 9731907717) (lf 711652312464211992) (lf 9731907717) (lf 9731907717)) (node (lf 12416491657) (lf 13288824902) (lf 12416491657) (lf 12416491657)) (node (lf 114912455614601) (lf 8781587024572645507120) (lf 114912455614601) (lf 114912455614601)) (lf 2007221)) (node (node (lf 6420178585566483398790) (lf 95668115193886) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959783715651750) (lf 81372987424776) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 64327135043605) (lf 3473693)) (node (node (lf 6641530511650192507012) (lf 963865984212058158) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802102669479) (lf 9076536755975767752724) (lf 135802102669479) (lf 135802102669479)) (lf 14832803997) (lf 3342697))) (node (node (node (lf 10000343173) (lf 6346382602065745772560) (lf 10000343173) (lf 10000343173)) (node (lf 855771350710796430) (lf 882790748511567884) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 117111478853765) (lf 135255768875116) (lf 117111478853765) (lf 117111478853765)) (lf 1071986469458493610)) (node (node (lf 13624270987) (lf 954846689523925016) (lf 13624270987) (lf 13624270987)) (node (lf 11745468587) (lf 792724804284579878) (lf 11745468587) (lf 11745468587)) (lf 8560226109437932765320) (lf 16577896633)) (node (node (lf 44533509398537) (lf 954849988864278558) (lf 44533509398537) (lf 44533509398537)) (node (lf 11215908654132681342992) (lf 6493992581253686394892) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1761367) (lf 3375405)) (node (node (lf 100615582834835) (lf 100064014368822) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416639129) (lf 8560027923010472411158) (lf 12416639129) (lf 12416639129)) (lf 106994141370981130044981282) (lf 3359103))) (node (node (node (lf 2617368583) (lf 94567664025616) (lf 2617368583) (lf 2617368583)) (node (lf 12148121765) (lf 891797947900542990) (lf 12148121765) (lf 12148121765)) (node (lf 1035945575462789314) (lf 7969786163542802956324) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16040935598)) (node (node (lf 86321394720901) (lf 711654511487467548) (lf 86321394720901) (lf 86321394720901)) (node (lf 90673421238059478307651596) (lf 1107982275759226928) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 121510062301381) (lf 2007277)) (node (node (lf 936845489248239752) (lf 819749698637578284) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 31339638579237) (lf 96766553096206) (lf 31339638579237) (lf 31339638579237)) (lf 1108003719927611542) (lf 3506491)) (node (node (lf 7896026202252887867526) (lf 116554675683392) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564843) (lf 135250937036836) (lf 1564843) (lf 1564843)) (lf 1876069) (lf 10939924496)))) (node (node (node (node (lf 548871) (lf 918829992434565166) (lf 548871) (lf 548871)) (node (lf 119307280507017) (lf 14362083414) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362592303) (lf 107764488110136) (lf 4362592303) (lf 4362592303)) (lf 7449944167)) (node (node (lf 9739988966106397196292) (lf 7822338300747308433424) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416508069) (lf 891797948437413910) (lf 12416508069) (lf 12416508069)) (node (lf 48933166948361) (lf 9002902910864219226148) (lf 48933166948361) (lf 48933166948361)) (lf 1675403390463279156)) (node (node (lf 25840603750411) (lf 918820092333621276) (lf 25840603750411) (lf 25840603750411)) (node (lf 61026049777679) (lf 1044949473161969744) (lf 61026049777679) (lf 61026049777679)) (lf 114912656949392) (lf 3244301)) (node (node (lf 99516339626131) (lf 819750798149206062) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857884217955877012) (lf 96766955749396) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 14564368537) (lf 3539277))) (node (node (node (lf 1089541) (lf 1335422) (lf 1089541) (lf 1089541)) (node (lf 156134677913620) (lf 1044920334828765192) (lf 156134677913620) (lf 156134677913620)) (node (lf 581699) (lf 130855172161606) (lf 581699) (lf 581699)) (lf 16577781959)) (node (node (lf 13490004101) (lf 95667712540696) (lf 13490004101) (lf 13490004101)) (node (lf 15637881009) (lf 15838961772) (lf 15637881009) (lf 15637881009)) (node (lf 119311039013061) (lf 8560226106682844512324) (lf 119311039013061) (lf 119311039013061)) (lf 16443416757)) (node (node (lf 783713206245908614) (lf 819742000042917918) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8781505959233624260750) (lf 118756383326216) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 121510599237829) (lf 3195173)) (node (node (lf 7822230220957683957892) (lf 12080119860) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361651925142) (lf 101165136543766) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 794711) (lf 3539315))) (node (node (node (lf 11074117765) (lf 702640715162943504) (lf 11074117765) (lf 11074117765)) (node (lf 303139) (lf 1044920335097200652) (lf 303139) (lf 303139)) (node (lf 7822338331541218279556) (lf 6494001601647080685604) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15906726093)) (node (node (lf 42333143932939) (lf 109961363914776) (lf 42333143932939) (lf 42333143932939)) (node (lf 15772016811) (lf 972868789379727398) (lf 15772016811) (lf 15772016811)) (lf 15772262603) (lf 16577798361)) (node (node (lf 97316511015049) (lf 86869875097630) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879686289) (lf 7674584201973245181964) (lf 11879686289) (lf 11879686289)) (lf 65426915254295) (lf 3359023)) (node (node (lf 118208171548823) (lf 12214845494) (lf 118208171548823) (lf 118208171548823)) (node (lf 1515701) (lf 8560172038198548529174) (lf 1515701) (lf 1515701)) (lf 1876163) (lf 878285499884830736))) (node (node (node (lf 4765048839) (lf 7527055287578597376016) (lf 4765048839) (lf 4765048839)) (node (lf 15369412773) (lf 1071941932995690510) (lf 15369412773) (lf 15369412773)) (node (lf 1035945575395639430) (lf 9076590807967389319204) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7449944145)) (node (node (lf 112710479126669) (lf 7527046286976412385308) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390243469) (lf 972878684984377400) (lf 97318390243469) (lf 97318390243469)) (lf 130306155323533) (lf 3187075)) (node (node (lf 10134659219) (lf 7527172396562072010796) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864357) (lf 114358739402766) (lf 64325255864357) (lf 64325255864357)) (lf 53332287348809) (lf 3408193)) (node (node (lf 13745439023113) (lf 112163608428616) (lf 13745439023113) (lf 13745439023113)) (node (lf 1400987) (lf 108862791794726) (lf 1400987) (lf 1400987)) (lf 7047258149) (lf 107212585041944)))) (node (node (node (node (lf 1204357) (lf 107214598307894) (lf 1204357) (lf 1204357)) (node (lf 828746454143238280) (lf 117656200675414) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4228243487) (lf 127555697705016) (lf 4228243487) (lf 4228243487)) (lf 7449927751)) (node (node (lf 9740205143287027277830) (lf 117657408552976) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11879637129) (lf 1071941933532561430) (lf 11879637129) (lf 11879637129)) (node (lf 57729796874249) (lf 9076770951952484466724) (lf 57729796874249) (lf 57729796874249)) (lf 1675403389523623988)) (node (node (lf 9961448981879765196806) (lf 954848891365916700) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 97318524477583) (lf 1071975468972752984) (lf 97318524477583) (lf 97318524477583)) (lf 14430150867) (lf 3244303)) (node (node (lf 117108525703317) (lf 109962840309806) (lf 117108525703317) (lf 117108525703317)) (node (lf 34638441930791) (lf 127553281785876) (lf 34638441930791) (lf 34638441930791)) (lf 1810635) (lf 3490145))) (node (node (node (lf 4630585349) (lf 6641512492847125954576) (lf 4630585349) (lf 4630585349)) (node (lf 846763051944411276) (lf 698136016963354636) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1728707) (lf 129756331606096) (lf 1728707) (lf 1728707)) (lf 1621353597059760200)) (node (node (lf 13490135177) (lf 810731502253277208) (lf 13490135177) (lf 13490135177)) (node (lf 1044936280432230564) (lf 792723704772952100) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 119310502109321) (lf 13798700558169410289718)) (node (node (lf 26939175854093) (lf 109961766567966) (lf 26939175854093) (lf 26939175854093)) (node (lf 3288719405) (lf 8560226073697495678984) (lf 3288719405) (lf 3288719405)) (lf 121510330671253) (lf 3326245)) (node (node (lf 30238650343447) (lf 900818889976905780) (lf 30238650343447) (lf 30238650343447)) (node (lf 1515577) (lf 134150485868566) (lf 1515577) (lf 1515577)) (lf 712735) (lf 3309941))) (node (node (node (lf 13221798021) (lf 7526983229984559317008) (lf 13221798021) (lf 13221798021)) (node (lf 1400995) (lf 698139315632504846) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 7969741127546529169444) (lf 1630279) (lf 1630279)) (lf 15906676909)) (node (node (lf 42334217805837) (lf 117657945423896) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 1107976778201088038) (lf 26941055082509) (lf 26941055082509)) (lf 59928820162629) (lf 2007225)) (node (node (lf 114908697043081) (lf 783720899605282860) (lf 114908697043081) (lf 114908697043081)) (node (lf 7717969971) (lf 8781388846397831544844) (lf 7717969971) (lf 7717969971)) (lf 119311441649815) (lf 3408183)) (node (node (lf 100615985488019) (lf 954873077803057216) (lf 100615985488019) (lf 100615985488019)) (node (lf 499755) (lf 107763145932836) (lf 499755) (lf 499755)) (lf 1892547) (lf 878296495001272336))) (node (node (node (lf 13355786375) (lf 98965710602256) (lf 13355786375) (lf 13355786375)) (node (lf 1368103) (lf 747682760227078164) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 8560118002699601379364) (lf 57729259987013) (lf 57729259987013)) (lf 7315726385)) (node (node (lf 112711552835717) (lf 95667980976156) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739076749) (lf 972885282054144068) (lf 130303739076749) (lf 130303739076749)) (lf 8117504253868195217548) (lf 3293443)) (node (node (lf 14161207443) (lf 117659287601196) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 135249460641806) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 53332287332377) (lf 3522881)) (node (node (lf 48932092846103) (lf 13422559304) (lf 48932092846103) (lf 48932092846103)) (node (lf 4362575901) (lf 130853024677926) (lf 4362575901) (lf 4362575901)) (lf 7852564517) (lf 810742501865848876)))) (node (node (node (node (lf 1204359) (lf 918844280247222307) (lf 1204359) (lf 1204359)) (node (lf 972878684850667656) (lf 10402988040) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12819226783) (lf 135252279214136) (lf 12819226783) (lf 12819226783)) (lf 6912794663)) (node (node (lf 10268778631) (lf 7379400274593406222360) (lf 10268778631) (lf 10268778631)) (node (lf 15637733513) (lf 11141341222) (lf 15637733513) (lf 15637733513)) (node (lf 128106595147973) (lf 9076843009546522525732) (lf 128106595147973) (lf 128106595147973)) (lf 16443662549)) (node (node (lf 96216999387271) (lf 6420241643651337650206) (lf 96216999387271) (lf 96216999387271)) (node (lf 96218744414351) (lf 1108013062084804712) (lf 96218744414351) (lf 96218744414351)) (lf 14430134419) (lf 3277079)) (node (node (lf 99516339626117) (lf 117659421818926) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424633258023) (lf 6493992585651732906004) (lf 65424633258023) (lf 65424633258023)) (lf 1663131) (lf 3178857))) (node (node (node (lf 2483200005) (lf 83572547584016) (lf 2483200005) (lf 2483200005)) (node (lf 8117414155484147122316) (lf 738675560435449868) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926681079912863791333380) (lf 130856380121176) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040960235)) (node (node (lf 9597722763) (lf 819738701508034584) (lf 9597722763) (lf 9597722763)) (node (lf 1044936280432214152) (lf 972867689868099620) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 128107132035209) (lf 16577781943)) (node (node (lf 44533509398543) (lf 918821193858514974) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737416605713) (lf 96766418878476) (lf 35737416605713) (lf 35737416605713)) (lf 9003002018649834406036) (lf 3260711)) (node (node (lf 47830836371475) (lf 954862083492184116) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737953542169) (lf 6789140491931134230550) (lf 35737953542169) (lf 35737953542169)) (lf 942181) (lf 3449251))) (node (node (node (lf 1543577607) (lf 6641602564839673528336) (lf 1543577607) (lf 1543577607)) (node (lf 10773348927599370608674) (lf 747682759824424974) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12027736550504384708614) (lf 9076545771971115532324) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 8523735087)) (node (node (lf 95117487743115) (lf 963853889584152600) (lf 95117487743115) (lf 95117487743115)) (node (lf 59926403915789) (lf 936845489918836784) (lf 59926403915789) (lf 59926403915789)) (lf 114912724082885) (lf 1908921)) (node (node (lf 936828446616682632) (lf 98967589650476) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12282388627) (lf 82472901722126) (lf 12282388627) (lf 12282388627)) (lf 1108004270019068102) (lf 3277113)) (node (node (lf 118209782210711) (lf 14227767360) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548467) (lf 127554355527716) (lf 1548467) (lf 1548467)) (lf 1925283) (lf 900809545336029200))) (node (node (node (lf 11208417415) (lf 819734305474789392) (lf 11208417415) (lf 11208417415)) (node (lf 10847144912192639614982) (lf 936833944576983060) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120453641) (lf 7305793448880598712356) (lf 44535120453641) (lf 44535120453641)) (lf 1657384043480219696)) (node (node (lf 7527046280383705464964) (lf 98966515908636) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 1107993270875504708) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 6510223437) (lf 3482023)) (node (node (lf 29139004497941) (lf 963864886713696300) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973625493) (lf 7231862345302922264590) (lf 101716973625493) (lf 101716973625493)) (lf 119311441764553) (lf 3293509)) (node (node (lf 48932092846089) (lf 13691240524) (lf 48932092846089) (lf 48932092846089)) (node (lf 12685058221) (lf 108863462883376) (lf 12685058221) (lf 12685058221)) (lf 15638241477) (lf 918841537910636588))))) (node (node (node (node (node (lf 90117) (lf 900815593925050414) (lf 90117) (lf 90117)) (node (lf 84122774184073) (lf 112158642536524) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548445) (lf 130853695766576) (lf 1548445) (lf 1548445)) (lf 16443547813)) (node (node (lf 13745036271623) (lf 7896107262643771342864) (lf 13745036271623) (lf 13745036271623)) (node (lf 100617059360903) (lf 747682760361295894) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874309) (lf 7969885242734605287460) (lf 57729796874309) (lf 57729796874309)) (lf 1108019665060905138)) (node (node (lf 17043571204107) (lf 7527172387765978988572) (lf 17043571204107) (lf 17043571204107)) (node (lf 61026184060943) (lf 1098987171132375110) (lf 61026184060943) (lf 61026184060943)) (lf 6510223377) (lf 3293449)) (node (node (lf 86321931657363) (lf 7379517380278345973806) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857885867424759972) (lf 9002749776382260445198) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14564384921) (lf 3260743))) (node (node (node (lf 1597579) (lf 13691543628) (lf 1597579) (lf 1597579)) (node (lf 1269899) (lf 891797947497889800) (lf 1269899) (lf 1269899)) (node (lf 1441187619047669808) (lf 114362497499206) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 16577847527)) (node (node (lf 110510650499205) (lf 7527046284777389129752) (lf 110510650499205) (lf 110510650499205)) (node (lf 15637880997) (lf 13959913552) (lf 15637880997) (lf 15637880997)) (node (lf 128107668906183) (lf 9002947953457562779696) (lf 128107668906183) (lf 128107668906183)) (lf 16443416757)) (node (node (lf 711647915559436422) (lf 783713203023888414) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8781442908838841073806) (lf 96766150443016) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 119311307530437) (lf 3490077)) (node (node (lf 7822122132367603810436) (lf 95665968119854) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135801968320663) (lf 90170020102166) (lf 135801968320663) (lf 135801968320663)) (lf 1810637) (lf 3285391))) (node (node (node (lf 11074084997) (lf 7379400270195359711248) (lf 11074084997) (lf 11074084997)) (node (lf 87421510402190) (lf 891797947766325260) (lf 87421510402190) (lf 87421510402190)) (node (lf 125908377247941) (lf 134156391448686) (lf 125908377247941) (lf 125908377247941)) (lf 1941613)) (node (node (lf 7453250302387237781643) (lf 963853888912883736) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11611234443) (lf 882796796832153638) (lf 11611234443) (lf 11611234443)) (lf 8560262138234951729288) (lf 2023657)) (node (node (lf 79724190736521) (lf 954849990877544478) (lf 79724190736521) (lf 79724190736521)) (node (lf 11879702701) (lf 6789140486433576091660) (lf 11879702701) (lf 11879702701)) (lf 5973401623) (lf 3391789)) (node (node (lf 118207768879251) (lf 109963377180726) (lf 118207768879251) (lf 118207768879251)) (node (lf 1515703) (lf 8707601875600417259542) (lf 1515703) (lf 1515703)) (lf 1892581) (lf 3383707))) (node (node (node (lf 4764852231) (lf 774698309201002512) (lf 4764852231) (lf 4764852231)) (node (lf 11611185285) (lf 936833944174329870) (lf 11611185285) (lf 11611185285)) (node (lf 963880284776317062) (lf 8560081973902582349860) (lf 963880284776317062) (lf 963880284776317062)) (lf 16040902830)) (node (node (lf 95117487743109) (lf 6420241642551826022428) (lf 95117487743109) (lf 95117487743109)) (node (lf 90673421238059478307602444) (lf 882806692436803640) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 130306155323589) (lf 134156258083004)) (node (node (lf 1204243) (lf 900814488306450476) (lf 1204243) (lf 1204243)) (node (lf 64324987412517) (lf 101164599672846) (lf 64324987412517) (lf 64324987412517)) (lf 1777753) (lf 3522875)) (node (node (lf 7896026205551489900678) (lf 116556688949312) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564827) (lf 96768163708966) (lf 1564827) (lf 1564827)) (lf 7315726437) (lf 13087408144)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11678277678) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 119307280490633) (lf 14362329174) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362592287) (lf 108863999754296) (lf 4362592287) (lf 4362592287)) (lf 7986815079)) (node (node (lf 79791760533807327459983364) (lf 918813495263854608) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11208532105) (lf 936833944711200790) (lf 11208532105) (lf 11208532105)) (node (lf 57729259970569) (lf 9076689887159191650340) (lf 57729259970569) (lf 57729259970569)) (lf 1675403390463148084)) (node (node (lf 81604190059559036492267526) (lf 10469769244) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 91277957943850287122169894) (lf 1071971070926241872) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 14027423888) (lf 3293453)) (node (node (lf 117108525670547) (lf 900815587818078254) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857885867424645268) (lf 101165002326036) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 14564270233) (lf 3277145))) (node (node (node (lf 872488965) (lf 1597566) (lf 872488965) (lf 872488965)) (node (lf 156134677913612) (lf 1071941932593037320) (lf 156134677913612) (lf 156134677913612)) (node (lf 1614019) (lf 135253218738246) (lf 1614019) (lf 1614019)) (lf 15503777959)) (node (node (lf 10268844169) (lf 783709904489005080) (lf 10268844169) (lf 10268844169)) (node (lf 15637815433) (lf 15973179502) (lf 15637815433) (lf 15637815433)) (node (lf 128107132035269) (lf 8560226107782356140102) (lf 128107132035269) (lf 128107132035269)) (lf 2023543)) (node (node (lf 783713206178758790) (lf 10603724830) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1450033) (lf 135249057988616) (lf 1450033) (lf 1450033)) (lf 134704738771141) (lf 3227941)) (node (node (lf 7822230220957885309060) (lf 98962489475124) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076626847213796245654) (lf 108861718052886) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1040481) (lf 3178869))) (node (node (node (lf 13221601413) (lf 6346391609265000529936) (lf 13221601413) (lf 13221601413)) (node (lf 319523) (lf 1071941932861472780) (lf 319523) (lf 319523)) (node (lf 8412634141899923931268) (lf 6789149506826970382372) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15906726061)) (node (node (lf 24740957921293) (lf 7822320290746845429784) (lf 24740957921293) (lf 24740957921293)) (node (lf 8633859947400709554314) (lf 1044926383417786406) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 13758980235) (lf 16577798329)) (node (node (lf 114908697059465) (lf 6715398563727063498796) (lf 114908697059465) (lf 114908697059465)) (node (lf 97318457409680) (lf 7969732107153134878732) (lf 97318457409680) (lf 97318457409680)) (lf 65426780905495) (lf 3457327)) (node (node (lf 100615582834823) (lf 963870382258569270) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416622745) (lf 91270471270436) (lf 12416622745) (lf 12416622745)) (lf 1876131) (lf 878287698908119056))) (node (node (node (lf 9597689991) (lf 95667175669776) (lf 9597689991) (lf 9597689991)) (node (lf 99517413499013) (lf 1107970730014720014) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646665) (lf 7231952429390097743908) (lf 1646665) (lf 1646665)) (lf 7449944113)) (node (node (lf 112711552868493) (lf 94568469331996) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577765) (lf 1071957876786708536) (lf 130304007577765) (lf 130304007577765)) (lf 130306960629957) (lf 3195139)) (node (node (lf 12013707411) (lf 7822320301741961707564) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864341) (lf 127552879132686) (lf 64325255864341) (lf 64325255864341)) (lf 53332287348761) (lf 3440961)) (node (node (lf 31337759301653) (lf 918844281589432392) (lf 31337759301653) (lf 31337759301653)) (node (lf 855787295240175770) (lf 114360350015526) (lf 855787295240175770) (lf 855787295240175770)) (lf 7315693637) (lf 783715955829489692)))) (node (node (node (node (lf 1335429) (lf 109964249595968) (lf 1335429) (lf 1335429)) (node (lf 972861642219094152) (lf 698134917183275016) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8523341871) (lf 129754720993336) (lf 8523341871) (lf 8523341871)) (lf 7449927719)) (node (node (lf 9740205143287027277828) (lf 9664462864) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 15637815463) (lf 1098963531296833558) (lf 15637815463) (lf 15637815463)) (node (lf 57730333745161) (lf 8707908128071660404772) (lf 57730333745161) (lf 57730333745161)) (lf 2007283)) (node (node (lf 87420906365067) (lf 963856088607408156) (lf 87420906365067) (lf 87420906365067)) (node (lf 131403519221927) (lf 1098997066737025112) (lf 131403519221927) (lf 131403519221927)) (lf 16309199059) (lf 3490067)) (node (node (lf 99516071190661) (lf 900815591442022446) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772698647) (lf 134150351650836) (lf 31339772698647) (lf 31339772698647)) (lf 1810587) (lf 3514795))) (node (node (node (lf 1409392645) (lf 6715299469142098378768) (lf 1409392645) (lf 1409392645)) (node (lf 990878240020267148) (lf 698139315498287116) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1613893) (lf 130855843250256) (lf 1613893) (lf 1613893)) (lf 1908967)) (node (node (lf 7379382255801213173892) (lf 810731504266543128) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1044931881714614408) (lf 828752501791981604) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 128106595131529) (lf 16577880279)) (node (node (lf 44531361898509) (lf 900806793335734302) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737416622097) (lf 6051171644292049518604) (lf 35737416622097) (lf 35737416622097)) (lf 134704470204565) (lf 3162407)) (node (node (lf 47830836387863) (lf 116560312827956) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953558581) (lf 135249997512726) (lf 35737953558581) (lf 35737953558581)) (lf 1040415) (lf 3342709))) (node (node (node (lf 7231862348606289805445) (lf 86871082516496) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1466531) (lf 698140415144149006) (lf 1466531) (lf 1466531)) (node (lf 12027664485213765386246) (lf 8560036937906308562980) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 15906480301)) (node (node (lf 81000833945388945089052676) (lf 10201333784) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 59926672416805) (lf 828759098861748272) (lf 59926672416805) (lf 59926672416805)) (lf 44535388872717) (lf 16443580633)) (node (node (lf 114910844559501) (lf 783720901618548780) (lf 114910844559501) (lf 114910844559501)) (node (lf 12282405043) (lf 9002749775282748817420) (lf 12282405043) (lf 12282405043)) (lf 135804116164807) (lf 3424567)) (node (node (lf 118208171532435) (lf 109959619084352) (lf 118208171532435) (lf 118208171532435)) (node (lf 516139) (lf 108862657576996) (lf 516139) (lf 516139)) (lf 1892515) (lf 783715955024183312))) (node (node (node (lf 10134610055) (lf 810727106220032016) (lf 10134610055) (lf 10134610055)) (node (lf 10846928735012479320070) (lf 792718756500865044) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 40136939708425) (lf 8707691955289546227748) (lf 40136939708425) (lf 40136939708425)) (lf 7315529777)) (node (node (lf 112711552966797) (lf 783712103512260636) (lf 112711552966797) (lf 112711552966797)) (node (lf 6936768500368374268044) (lf 1044942876092203076) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 8707854107422429315212) (lf 3318163)) (node (node (lf 7748434236364146507923) (lf 11543511084) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 6125057700878335901710) (lf 99517816152213) (lf 99517816152213)) (lf 53332287234073) (lf 3547567)) (node (node (lf 31337759285257) (lf 13422805064) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094074925) (lf 135251071254566) (lf 4094074925) (lf 4094074925)) (lf 6778560549) (lf 900814494413422636)))) (node (node (node (node (lf 1335431) (lf 918844288233209928) (lf 1335431) (lf 1335431)) (node (lf 972878684850651272) (lf 738675560167014408) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 11806208975238779568176) (lf 108864805060676) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16040927463)) (node (node (lf 110511187370119) (lf 702645111196188696) (lf 110511187370119) (lf 110511187370119)) (node (lf 12416589989) (lf 11812429872) (lf 12416589989) (lf 12416589989)) (node (lf 110514274869385) (lf 9003074047650059616292) (lf 110514274869385) (lf 110514274869385)) (lf 16443662517)) (node (node (lf 96217938927759) (lf 94568603549726) (lf 96217938927759) (lf 96217938927759)) (node (lf 131404458746023) (lf 1099009161364930670) (lf 131404458746023) (lf 131404458746023)) (lf 1744981) (lf 3424537)) (node (node (lf 117108525670533) (lf 11677728814) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424633159703) (lf 6789140490831622602772) (lf 65424633159703) (lf 65424633159703)) (lf 120960373571738) (lf 3211625))) (node (node (node (lf 4630683653) (lf 7822104113566684741648) (lf 4630683653) (lf 4630683653)) (node (lf 1302559) (lf 747682759690207244) (lf 1302559) (lf 1302559)) (node (lf 97926681115941660810297348) (lf 135254426697816) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906726091)) (node (node (lf 11476770955) (lf 819738703521300504) (lf 11476770955) (lf 11476770955)) (node (lf 1400875) (lf 1044925283906158628) (lf 1400875) (lf 1400875)) (lf 128107668906121) (lf 16577650871)) (node (node (lf 26939175837705) (lf 116558836432926) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362477613) (lf 101164465455116) (lf 4362477613) (lf 4362477613)) (lf 9002984002601856041108) (lf 3309863)) (node (node (lf 84022336846697872777953286) (lf 963869282746941492) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1405154423445291032) (lf 7231862349700968775702) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 827427) (lf 3187075))) (node (node (node (lf 2617319431) (lf 774698305040252944) (lf 2617319431) (lf 2617319431)) (node (lf 10773348923200854310916) (lf 792718756098211854) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127008023060679) (lf 6789194542823244169252) (lf 127008023060679) (lf 127008023060679)) (lf 16040935654)) (node (node (lf 112709673787531) (lf 963853891597418520) (lf 112709673787531) (lf 112709673787531)) (node (lf 90671650296583557193433100) (lf 972874286937866288) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 114912724082829) (lf 1777849)) (node (node (lf 7674638247921714299016) (lf 810742497369554988) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 16308953267) (lf 6051207674188580175886) (lf 16308953267) (lf 16308953267)) (lf 972895731106496662) (lf 3359035)) (node (node (lf 6715326495144419672198) (lf 786496) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548459) (lf 129753378816036) (lf 1548459) (lf 1548459)) (lf 1990851) (lf 900827137522073616))) (node (node (node (lf 13355901063) (lf 900799095143661584) (lf 13355901063) (lf 13355901063)) (node (lf 12282355879) (lf 1044920335634071572) (lf 12282355879) (lf 12282355879)) (node (lf 57730333745223) (lf 7969876235535350530084) (lf 57730333745223) (lf 57730333745223)) (lf 7986913395)) (node (node (lf 7527046286980976582794) (lf 810733701276532764) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707709976289488437388) (lf 936857584546742342) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 53331750395921) (lf 3514795)) (node (node (lf 46731190542357) (lf 94566456492076) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025301) (lf 7305649321597894688782) (lf 134702591025301) (lf 134702591025301)) (lf 14564384981) (lf 3342661)) (node (node (lf 10330428896601853558792) (lf 954875277631717452) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12685058205) (lf 114361021104176) (lf 12685058205) (lf 12685058205)) (lf 16443613413) (lf 11544059948))))) (node (node (node (node (node (lf 90119) (lf 900815587818102830) (lf 90119) (lf 90119)) (node (lf 101715094462613) (lf 14227865684) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564735) (lf 134152230699056) (lf 1564735) (lf 1564735)) (lf 15369543845)) (node (node (lf 40133315338247) (lf 900799098767605776) (lf 40133315338247) (lf 40133315338247)) (node (lf 8486322024707295297670) (lf 792718756635082774) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 8560181053094384680996) (lf 44535120437257) (lf 44535120437257)) (lf 2007157)) (node (node (lf 17043571204103) (lf 7822320292945868685340) (lf 17043571204103) (lf 17043571204103)) (node (lf 25841409253391) (lf 1107994370387132486) (lf 25841409253391) (lf 25841409253391)) (lf 114912724066449) (lf 3326217)) (node (node (lf 99516071190675) (lf 100067235512366) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759956) (lf 90169885884436) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 14564368585) (lf 3293511))) (node (node (node (lf 1335443) (lf 1335392) (lf 1335443) (lf 1335443)) (node (lf 1286173) (lf 936833943771676680) (lf 1286173) (lf 1286173)) (node (lf 1441187618913452080) (lf 127556637229126) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 16040911047)) (node (node (lf 10268778629) (lf 774702705234247704) (lf 10268778629) (lf 10268778629)) (node (lf 15637717129) (lf 14496784472) (lf 15637717129) (lf 15637717129)) (node (lf 119310502125705) (lf 7674737355146901635140) (lf 119310502125705) (lf 119310502125705)) (lf 16443547861)) (node (node (lf 783705509597364358) (lf 98966650126366) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8781505959783715651726) (lf 101164197019656) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 134704470319301) (lf 3359007)) (node (node (lf 7822230220957885309074) (lf 819754094670823476) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 7010591510958326464662) (lf 91269531746326) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14832738461) (lf 3457393))) (node (node (node (lf 13221568645) (lf 85771570872336) (lf 13221568645) (lf 13221568645)) (node (lf 104464276209814) (lf 936833944040112140) (lf 104464276209814) (lf 104464276209814)) (node (lf 117111747289221) (lf 135255903092846) (lf 117111747289221) (lf 117111747289221)) (lf 59930564993069)) (node (node (lf 1155085) (lf 83569326686232) (lf 1155085) (lf 1155085)) (node (lf 15772000427) (lf 891803996086911014) (lf 15772000427) (lf 15772000427)) (lf 8560262142083443769480) (lf 2023641)) (node (node (lf 97316511015053) (lf 963857188119035934) (lf 97316511015053) (lf 97316511015053)) (node (lf 97318524526737) (lf 7231862344203410636812) (lf 97318524526737) (lf 97318524526737)) (lf 65426915254343) (lf 3457325)) (node (node (lf 87421443301511) (lf 918834387998048310) (lf 87421443301511) (lf 87421443301511)) (node (lf 12416639129) (lf 9002749780780306956310) (lf 12416639129) (lf 12416639129)) (lf 1925349) (lf 684626310546522128))) (node (node (node (lf 2617434119) (lf 783705504295010320) (lf 2617434119) (lf 2617434119)) (node (lf 15369347237) (lf 972862741193359374) (lf 15369347237) (lf 15369347237)) (node (lf 1035937878814244998) (lf 8707655926492527198244) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7449976937)) (node (node (lf 112709673787525) (lf 6641602571436743295004) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739125925) (lf 891813891691561016) (lf 130303739125925) (lf 130303739125925)) (lf 114912724033677) (lf 1720444884563640382)) (node (node (lf 1543675923) (lf 11543248940) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286629) (lf 107761669537806) (lf 33538930286629) (lf 33538930286629)) (lf 53332287348821) (lf 3350935)) (node (node (lf 7896026205551422750854) (lf 117654187327552) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1466539) (lf 101166210285606) (lf 1466539) (lf 1466539)) (lf 7852597349) (lf 89619862126608)))) (node (node (node (node (lf 1106053) (lf 13087653934) (lf 1106053) (lf 1106053)) (node (lf 119309428007061) (lf 1032288) (lf 119309428007061) (lf 119309428007061)) (node (lf 8523358271) (lf 114361557975096) (lf 8523358271) (lf 8523358271)) (lf 7047274567)) (node (node (lf 9740205138888510980100) (lf 918813497277120528) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637733541) (lf 972862741730230294) (lf 15637733541) (lf 15637733541)) (node (lf 57730333810761) (lf 8560262117887677497380) (lf 57730333810761) (lf 57730333810761)) (lf 13724904574675183108148)) (node (node (lf 9961376916589078724614) (lf 10470015004) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 91277957943850287122169870) (lf 1107999867945271376) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 14027391120) (lf 3162383)) (node (node (lf 86321931657349) (lf 95663954591790) (lf 86321931657349) (lf 86321931657349)) (node (lf 1499191) (lf 114359142055956) (lf 1499191) (lf 1499191)) (lf 977398781112287384) (lf 3318163))) (node (node (node (lf 1409359877) (lf 6346364587667236257808) (lf 1409359877) (lf 1409359877)) (node (lf 103914386137229) (lf 1098963530357309448) (lf 103914386137229) (lf 103914386137229)) (node (lf 1630403) (lf 118761215164496) (lf 1630403) (lf 1630403)) (lf 9076870068535266164902)) (node (node (lf 110511187435657) (lf 7379508360984463310872) (lf 110511187435657) (lf 110511187435657)) (node (lf 15637880969) (lf 16510050422) (lf 15637880969) (lf 15637880969)) (lf 114912455598217) (lf 65428660084791)) (node (node (lf 1187857) (lf 86867861569566) (lf 1187857) (lf 1187857)) (node (lf 35737416622125) (lf 7674728314962298044424) (lf 35737416622125) (lf 35737416622125)) (lf 119311307415701) (lf 3260709)) (node (node (lf 1237015) (lf 7527172400960118521908) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 114359276273686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 794655) (lf 3195253))) (node (node (node (lf 11074183301) (lf 6420178585559972954128) (lf 11074183301) (lf 11074183301)) (node (lf 1351843) (lf 1098963530625744908) (lf 1351843) (lf 1351843)) (node (lf 8412670170696942895236) (lf 7231871364596804927524) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 130307900154029)) (node (node (lf 42333143965709) (lf 7896107267041817853976) (lf 42333143965709) (lf 42333143965709)) (node (lf 1417261) (lf 1071947981182058534) (lf 1417261) (lf 1417261)) (lf 1053954476615417994) (lf 2007273)) (node (node (lf 114910844559503) (lf 7379481350381815316524) (lf 114910844559503) (lf 114910844559503)) (node (lf 1466419) (lf 8560027917512914272268) (lf 1466419) (lf 1466419)) (lf 119311441748167) (lf 3244337)) (node (node (lf 118207768879239) (lf 100064014630966) (lf 118207768879239) (lf 118207768879239)) (node (lf 1515673) (lf 96768029491236) (lf 1515673) (lf 1515673)) (lf 1925351) (lf 774708755769425936))) (node (node (node (lf 10134560903) (lf 7822203192758487072784) (lf 10134560903) (lf 10134560903)) (node (lf 125905692565637) (lf 10403086356) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453701) (lf 7305739405685070168100) (lf 44535120453701) (lf 44535120453701)) (lf 7449747505)) (node (node (lf 95118293049477) (lf 774704904257503260) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577741) (lf 891820488761327684) (lf 130304007577741) (lf 130304007577741)) (lf 130305886822541) (lf 3219847)) (node (node (lf 14161191059) (lf 7822338316140471222316) (lf 14161191059) (lf 14161191059)) (node (lf 64325524299813) (lf 129751902421006) (lf 64325524299813) (lf 64325524299813)) (lf 48934106505241) (lf 3473729)) (node (node (lf 31337759301641) (lf 918844283602698312) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362575925) (lf 127554489745446) (lf 4362575925) (lf 4362575925)) (lf 7315693605) (lf 783720904101576748)))) (node (node (node (node (lf 1597573) (lf 10939531328) (lf 1597573) (lf 1597573)) (node (lf 972878684850667668) (lf 698136016694919176) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12819292335) (lf 130854232637496) (lf 12819292335) (lf 12819292335)) (lf 7986798663)) (node (node (lf 84122371432583) (lf 9664708624) (lf 84122371432583) (lf 84122371432583)) (node (lf 12416508041) (lf 1107970730551590934) (lf 12416508041) (lf 12416508041)) (node (lf 114912455614661) (lf 8781695104366632828964) (lf 114912455614661) (lf 114912455614661)) (lf 16443662549)) (node (node (lf 96216999387275) (lf 963856090620674076) (lf 96216999387275) (lf 96216999387275)) (node (lf 131404458762415) (lf 1071984265065775208) (lf 131404458762415) (lf 131404458762415)) (lf 14295916691) (lf 3277077)) (node (node (lf 117108257235077) (lf 918829989951537198) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424767508519) (lf 135249863294996) (lf 65424767508519) (lf 65424767508519)) (lf 1728715) (lf 3539297))) (node (node (node (lf 2483134469) (lf 7379382255796850196496) (lf 2483134469) (lf 2483134469)) (node (lf 990895282651873428) (lf 698140415009931276) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 46734412161093) (lf 134154378182736) (lf 46734412161093) (lf 46734412161093)) (lf 1908937)) (node (node (lf 1138699) (lf 7379517368183718068248) (lf 1138699) (lf 1138699)) (node (lf 1044936279761125512) (lf 882795697320525860) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 128107668971721) (lf 16577880247)) (node (node (lf 26939175854089) (lf 900806795349000222) (lf 26939175854089) (lf 26939175854089)) (node (lf 4362477615) (lf 6051198665889813790732) (lf 4362477615) (lf 4362477615)) (lf 9003002018649834406084) (lf 3211559)) (node (node (lf 47832447000599) (lf 12080382004) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772813337) (lf 6125057705276382412822) (lf 31339772813337) (lf 31339772813337)) (lf 193520556769360) (lf 3162487))) (node (node (node (lf 1105927) (lf 711647914417700880) (lf 1105927) (lf 1105927)) (node (lf 1351717) (lf 10403037198) (lf 1351717) (lf 1351717)) (node (lf 12027736542807803314182) (lf 8707610890496253411364) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1067481769849749676)) (node (node (lf 81000834017446539126980612) (lf 10201579544) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926672416781) (lf 882802294390292528) (lf 59926672416781) (lf 59926672416781)) (lf 59928551661581) (lf 16443449529)) (node (node (lf 114910844559497) (lf 7379508371979579588652) (lf 114910844559497) (lf 114910844559497)) (node (lf 12148170899) (lf 9076536751577721241612) (lf 12148170899) (lf 12148170899)) (lf 118211661586583) (lf 3178809)) (node (node (lf 100615985488007) (lf 13690830912) (lf 100615985488007) (lf 100615985488007)) (node (lf 1414164371881738282) (lf 114360215797796) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 1990891) (lf 878297594512916496))) (node (node (node (lf 11208351879) (lf 7527091316375616405520) (lf 11208351879) (lf 11208351879)) (node (lf 10847144912193109418018) (lf 882790749048438804) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 48933703852103) (lf 9002839860469435924516) (lf 48933703852103) (lf 48933703852103)) (lf 7047094321)) (node (node (lf 6346382602072256233604) (lf 783712105525526556) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707655931444491223180) (lf 1071964473856475204) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1712209) (lf 3326211)) (node (node (lf 1220629) (lf 11543756844) (lf 1220629) (lf 1220629)) (node (lf 134702322573461) (lf 6493992582353198022670) (lf 134702322573461) (lf 134702322573461)) (lf 12691760790363645214744) (lf 3178821)) (node (node (lf 48929945329673) (lf 7896161336625625464904) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094074909) (lf 101166881374256) (lf 4094074909) (lf 4094074909)) (lf 15906709733) (lf 900827139401121836)))) (node (node (node (node (lf 1597575) (lf 13422362659) (lf 1597575) (lf 1597575)) (node (lf 1286299) (lf 747682759421771784) (lf 1286299) (lf 1286299)) (node (lf 11806208975238779568176) (lf 114362363281476) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16577798375)) (node (node (lf 13490004103) (lf 702645113209454616) (lf 13490004103) (lf 13490004103)) (node (lf 11879620745) (lf 12349300792) (lf 11879620745) (lf 11879620745)) (node (lf 119311039013063) (lf 9076861023945032040484) (lf 119311039013063) (lf 119311039013063)) (lf 2007269)) (node (node (lf 96217938911371) (lf 774706003769131038) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403384938639) (lf 1108016360619688046) (lf 131403384938639) (lf 131403384938639)) (lf 64327403610181) (lf 3375389)) (node (node (lf 117110136348821) (lf 11677974574) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123407855638) (lf 7305649324896429572116) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 14832804045) (lf 3260777))) (node (node (node (lf 4630814725) (lf 7895891089861657165840) (lf 4630814725) (lf 4630814725)) (node (lf 1288063580368977934) (lf 792718755963994124) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 117111747322053) (lf 130857453863016) (lf 117111747322053) (lf 117111747322053)) (lf 15906726059)) (node (node (lf 13624254603) (lf 900803493190172696) (lf 13624254603) (lf 13624254603)) (node (lf 3154485291) (lf 1071946881670430756) (lf 3154485291) (lf 3154485291)) (lf 8560262142083443769540) (lf 2023669)) (node (node (lf 44531361882121) (lf 10603986974) (lf 44531361882121) (lf 44531361882121)) (node (lf 3288702993) (lf 135249326424076) (lf 3288702993) (lf 3288702993)) (lf 9003002017000365523092) (lf 3326247)) (node (node (lf 84023517546404981246148614) (lf 98964503003188) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416639157) (lf 7305649325995941199894) (lf 12416639157) (lf 12416639157)) (lf 942183) (lf 3219847))) (node (node (node (lf 4764803079) (lf 7379472327789397770256) (lf 4764803079) (lf 4764803079)) (node (lf 10773348927598900822020) (lf 828747553117241358) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 118210990497927) (lf 7231916400593078714404) (lf 118210990497927) (lf 118210990497927)) (lf 131407344877742)) (node (node (lf 95118293049483) (lf 83571340214296) (lf 95118293049483) (lf 95118293049483)) (node (lf 90673421238059478307651620) (lf 1044931880975925296) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 130305886871749) (lf 15638143161)) (node (node (lf 936845489248256140) (lf 810742499382820908) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 8929043885775664726162) (lf 90169483231246) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1108004270019068054) (lf 3391803)) (node (node (lf 7895918115861830975622) (lf 1032256) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548443) (lf 130852890460196) (lf 1548443) (lf 1548443)) (lf 1990819) (lf 918813493921341456))) (node (node (node (lf 13356032135) (lf 9664200720) (lf 13356032135) (lf 13356032135)) (node (lf 11745419399) (lf 1071941933398343700) (lf 11745419399) (lf 11745419399)) (node (lf 48933166964745) (lf 8560172045895129923620) (lf 48933166964745) (lf 48933166964745)) (lf 1666396741098692658)) (node (node (lf 7527046286980775231620) (lf 819740900531290140) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1433647) (lf 972886381565771846) (lf 1433647) (lf 1433647)) (lf 5436448785) (lf 3547567)) (node (node (lf 46732801155093) (lf 98967723868206) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915996881045) (lf 7969732108252646506510) (lf 103915996881045) (lf 103915996881045)) (lf 119311441764505) (lf 3162439)) (node (node (lf 10330573028832560988180) (lf 954875279644983372) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1548469) (lf 118759067680816) (lf 1548469) (lf 1548469)) (lf 15906676933) (lf 13087637548))))) (node (node (node (node (node (lf 286727) (lf 900827139535339566) (lf 286727) (lf 286727)) (node (lf 119307280507029) (lf 14228111444) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362592311) (lf 135251742343216) (lf 4362592311) (lf 4362592311)) (lf 1892455)) (node (node (lf 40133852274697) (lf 112159850332176) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879637157) (lf 882790749182656534) (lf 11879637157) (lf 11879637157)) (node (lf 57730333745221) (lf 8707755005684329529380) (lf 57730333745221) (lf 57730333745221)) (lf 1675403390463279188)) (node (node (lf 25840603766799) (lf 900805695837372444) (lf 25840603766799) (lf 25840603766799)) (node (lf 34637770711055) (lf 972891879123910736) (lf 34637770711055) (lf 34637770711055)) (lf 14027423944) (lf 3195149)) (node (node (lf 117108257235091) (lf 819750796135940142) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002839869819446395028) (lf 91269397528596) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 119311307448473) (lf 3342663))) (node (node (node (lf 7158066364012550996100) (lf 1597536) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1279055281468375052) (lf 972862740790706184) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 565315) (lf 129755660517446) (lf 565315) (lf 565315)) (lf 16040911015)) (node (node (lf 110511187370117) (lf 774702707247513624) (lf 110511187370117) (lf 110511187370117)) (node (lf 12416589961) (lf 15570526312) (lf 12416589961) (lf 12416589961)) (node (lf 128106595147913) (lf 7969930296323065118788) (lf 128106595147913) (lf 128106595147913)) (lf 16443547829)) (node (node (lf 783713206245908618) (lf 810734800788160542) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8781505959783715618958) (lf 114358336749576) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 117112149942421) (lf 3178789)) (node (node (lf 7822230218758660702340) (lf 819754096684089396) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361651925158) (lf 96767089967126) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1810589) (lf 3482023))) (node (node (node (lf 10000375941) (lf 702640713149677584) (lf 10000375941) (lf 10000375941)) (node (lf 104464276209806) (lf 972862741059141644) (lf 104464276209806) (lf 104464276209806)) (node (lf 8412670172896167502018) (lf 135256305746036) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7315497005)) (node (node (lf 24740957888523) (lf 83571339952152) (lf 24740957888523) (lf 24740957888523)) (node (lf 11745452171) (lf 936839992360697894) (lf 11745452171) (lf 11745452171)) (lf 8560262142083443753096) (lf 2023609)) (node (node (lf 114908697059469) (lf 963857190132301854) (lf 114908697059469) (lf 114908697059469)) (node (lf 11879702673) (lf 7305649320498383061004) (lf 11879702673) (lf 11879702673)) (lf 48934106488855) (lf 3522861)) (node (node (lf 100615985504407) (lf 12214599734) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416622745) (lf 9076536757075279380502) (lf 12416622745) (lf 12416622745)) (lf 1990885) (lf 684626312694005776))) (node (node (node (lf 4764917767) (lf 7379481334988652527632) (lf 4764917767) (lf 4764917767)) (node (lf 12148056197) (lf 1044920335231418382) (lf 12148056197) (lf 12148056197)) (node (lf 8486466154191170060422) (lf 9002803831672416895012) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7449976913)) (node (node (lf 95118293082253) (lf 7379472334386467536924) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739125901) (lf 936849887965347896) (lf 130303739125901) (lf 130303739125901)) (lf 121510062301325) (lf 3162371)) (node (node (lf 1234013787166769171) (lf 94564442964012) (lf 1234013787166769171) (lf 1234013787166769171)) (node (lf 31339638464533) (lf 108861181181966) (lf 31339638464533) (lf 31339638464533)) (lf 48934106603545) (lf 3375425)) (node (node (lf 1253401) (lf 8456503360) (lf 1253401) (lf 1253401)) (node (lf 1466523) (lf 107763280150566) (lf 1466523) (lf 1466523)) (lf 7047258181) (lf 900827138058944536)))) (node (node (node (node (lf 1138821) (lf 900827139937992756) (lf 1138821) (lf 1138821)) (node (lf 119309428007049) (lf 116556689047636) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228309039) (lf 118759604551736) (lf 4228309039) (lf 4228309039)) (lf 7047274535)) (node (node (lf 9740205143286557491204) (lf 116557896908816) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416589991) (lf 1044920335768289302) (lf 12416589991) (lf 12416589991)) (node (lf 48933703852041) (lf 8707836070477622345764) (lf 48933703852041) (lf 48933703852041)) (lf 13724904574675183108148)) (node (node (lf 9961448974183116652550) (lf 954848889352650780) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 97318524510351) (lf 1044953871208480856) (lf 97318524510351) (lf 97318524510351)) (lf 114912656949392) (lf 3211535)) (node (node (lf 99516339658901) (lf 95665967857710) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772796967) (lf 118757188632596) (lf 31339772796967) (lf 31339772796967)) (lf 1810643) (lf 3408225))) (node (node (node (lf 2483101701) (lf 6420151563962208682000) (lf 2483101701) (lf 2483101701)) (node (lf 121506572181645) (lf 1107970729612066824) (lf 121506572181645) (lf 121506572181645)) (node (lf 1663171) (lf 127557308317776) (lf 1663171) (lf 1663171)) (lf 1908841)) (node (node (lf 13490069641) (lf 98966247473176) (lf 13490069641) (lf 13490069641)) (node (lf 828759099600830600) (lf 747687708499165220) (lf 828759099600830600) (lf 828759099600830600)) (lf 128107668906181) (lf 65427854778423)) (node (node (lf 9346855575561) (lf 86869874835486) (lf 9346855575561) (lf 9346855575561)) (node (lf 26941189365777) (lf 7674737322161552801800) (lf 26941189365777) (lf 26941189365777)) (lf 134704738771093) (lf 3309861)) (node (node (lf 17044108140563) (lf 7822320306140008218676) (lf 17044108140563) (lf 17044108140563)) (node (lf 9076653868811560468630) (lf 127553416003606) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1040471) (lf 3277173))) (node (node (node (lf 13221666949) (lf 7379409277394614468624) (lf 13221666949) (lf 13221666949)) (node (lf 1368227) (lf 1107970729880502284) (lf 1368227) (lf 1368227)) (node (lf 8412670172895966150788) (lf 7305658340891777351716) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906676941)) (node (node (lf 42334217707533) (lf 116558433779736) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926403964965) (lf 1098969578946330662) (lf 59926403964965) (lf 59926403964965)) (lf 1679437) (lf 2007257)) (node (node (lf 97316510998665) (lf 95669054717996) (lf 97316510998665) (lf 97316510998665)) (node (lf 3691421747) (lf 8707601870102859120652) (lf 3691421747) (lf 3691421747)) (lf 135804250415303) (lf 3391797)) (node (node (lf 118209782161559) (lf 13422362688) (lf 118209782161559) (lf 118209782161559)) (node (lf 516157) (lf 101166076067876) (lf 516157) (lf 516157)) (lf 1990887) (lf 774698305241579536))) (node (node (node (lf 11208302727) (lf 7895990169053459496976) (lf 11208302727) (lf 11208302727)) (node (lf 8412526040113556504708) (lf 738675560972320788) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964805) (lf 7969822192339821985828) (lf 48933166964805) (lf 48933166964805)) (lf 7315726417)) (node (node (lf 112710479093893) (lf 774704906270769180) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304812884133) (lf 936856485035114564) (lf 130304812884133) (lf 130304812884133)) (lf 8707854109071898132676) (lf 3285391)) (node (node (lf 12013723795) (lf 918828888426643500) (lf 12013723795) (lf 12013723795)) (node (lf 64324987297813) (lf 130851414065166) (lf 64324987297813) (lf 64324987297813)) (lf 53332287332425) (lf 3506497)) (node (node (lf 48929945346057) (lf 117661166649416) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362575917) (lf 129753513033766) (lf 4362575917) (lf 4362575917)) (lf 7852564549) (lf 878297596391964716)))) (node (node (node (node (lf 1138823) (lf 13087014976) (lf 1138823) (lf 1138823)) (node (lf 7969822186296669536392) (lf 698139315229851656) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12819292319) (lf 134152767569976) (lf 12819292319) (lf 12819292319)) (lf 7986798631)) (node (node (lf 9731907719) (lf 954842294296150032) (lf 9731907719) (lf 9731907719)) (node (lf 15637880999) (lf 11007123492) (lf 15637880999) (lf 15637880999)) (node (lf 119310502125765) (lf 9003056033251550101540) (lf 119310502125765) (lf 119310502125765)) (lf 16443662517)) (node (node (lf 87420906365063) (lf 85770363469852) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403519221903) (lf 1099005862830047336) (lf 131403519221903) (lf 131403519221903)) (lf 16309215443) (lf 3162391)) (node (node (lf 117110136316053) (lf 116559910174766) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424767508503) (lf 6125057704176870785044) (lf 65424767508503) (lf 65424767508503)) (lf 1728667) (lf 3162467))) (node (node (node (lf 4630618117) (lf 7526956208386795044880) (lf 4630618117) (lf 4630618117)) (node (lf 990895282651873420) (lf 10403020812) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 97926090784102505085681668) (lf 135253889826896) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1925227)) (node (node (lf 1006739467) (lf 7896026202248525037592) (lf 1006739467) (lf 1006739467)) (node (lf 1044936280432230536) (lf 891802896575283236) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 119311039013001) (lf 16577781975)) (node (node (lf 44531361898505) (lf 918821191845249054) (lf 44531361898505) (lf 44531361898505)) (node (lf 3288719377) (lf 90169349013516) (lf 3288719377) (lf 3288719377)) (lf 8117540287063797563540) (lf 3227943)) (node (node (lf 30238650327059) (lf 12080627764) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953558553) (lf 6493992586751244533782) (lf 35737953558553) (lf 35737953558553)) (lf 843877) (lf 3252619))) (node (node (node (lf 1006706695) (lf 6420241635954756255760) (lf 1006706695) (lf 1006706695)) (node (lf 10773132750418740527108) (lf 738675560569667598) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 98531217821732469624815622) (lf 9002758795676143108132) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1957999)) (node (node (lf 86321394720907) (lf 954846692342661144) (lf 86321394720907) (lf 86321394720907)) (node (lf 59927477723173) (lf 891809493645049904) (lf 59927477723173) (lf 59927477723173)) (lf 1495254455284244492) (lf 1908953)) (node (node (lf 792713258540826760) (lf 7527082324569524437036) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 16308936883) (lf 6051198666989325418510) (lf 16308936883) (lf 16308936883)) (lf 135804116066455) (lf 3211577)) (node (node (lf 118208171532423) (lf 112158642372672) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564861) (lf 118758262374436) (lf 1564861) (lf 1564861)) (lf 1925315) (lf 107212047908880))) (node (node (node (lf 13355835527) (lf 7896026197850478526480) (lf 13355835527) (lf 13355835527)) (node (lf 10847144907794593103878) (lf 891797948303196180) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874311) (lf 9076626836764408348708) (lf 57729796874311) (lf 57729796874311)) (lf 1657385143260282928)) (node (node (lf 7526974222789667537028) (lf 7379508363183486566428) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707709976289488486540) (lf 1098986071620747332) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 5436448841) (lf 3350935)) (node (node (lf 46731190509587) (lf 963864884700430380) (lf 46731190509587) (lf 46731190509587)) (node (lf 103916265447573) (lf 6789140487533087719438) (lf 103916265447573) (lf 103916265447573)) (lf 12691792317210304249880) (lf 3195205)) (node (node (lf 48932092846101) (lf 13690994764) (lf 48932092846101) (lf 48932092846101)) (node (lf 4094009373) (lf 107763951239216) (lf 4094009373) (lf 4094009373)) (lf 16443580645) (lf 918828892922937388)))) (node (node (node (node (lf 1204363) (lf 13423108168) (lf 1204363) (lf 1204363)) (node (lf 1302683) (lf 828747552714588168) (lf 1302683) (lf 1302683)) (node (lf 1441187619047702584) (lf 130855037943876) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15638257863)) (node (node (lf 84122371432581) (lf 711652310450946072) (lf 84122371432581) (lf 84122371432581)) (node (lf 15637815461) (lf 13154607172) (lf 15637815461) (lf 15637815461)) (node (lf 128107132035271) (lf 7674674293757002055728) (lf 128107132035271) (lf 128107132035271)) (lf 2007253)) (node (node (lf 96217938911367) (lf 774706005782396958) (lf 96217938911367) (lf 96217938911367)) (node (lf 7010555477762724118670) (lf 9076428662987640897544) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 48933972254741) (lf 3391773)) (node (node (lf 117110136283269) (lf 954858786970566702) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107859607) (lf 8560027921910960783380) (lf 101717107859607) (lf 101717107859607)) (lf 1810645) (lf 3309929))) (node (node (node (lf 9463472261) (lf 684626316653428752) (lf 9463472261) (lf 9463472261)) (node (lf 105014031999119) (lf 828747552983023628) (lf 105014031999119) (lf 105014031999119)) (node (lf 112713432342661) (lf 135255500439656) (lf 112713432342661) (lf 112713432342661)) (lf 16040943819)) (node (node (lf 11476787339) (lf 10201071640) (lf 11476787339) (lf 11476787339)) (node (lf 90068884478223274941366282) (lf 1098968479434702884) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 7969930299079227113608) (lf 16577896665)) (node (node (lf 44533509398541) (lf 10604232734) (lf 44533509398541) (lf 44533509398541)) (node (lf 4362477585) (lf 6125057699778824273932) (lf 4362477585) (lf 4362477585)) (lf 9003002018649834291348) (lf 3162411)) (node (node (lf 87421443301523) (lf 100062001102902) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416639157) (lf 7969732112650693017622) (lf 12416639157) (lf 12416639157)) (lf 843843) (lf 3416479))) (node (node (node (lf 1543626759) (lf 7527046280379342618640) (lf 1543626759) (lf 1543626759)) (node (lf 88255274414894044026257412) (lf 882790748645785614) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127008023044231) (lf 7305703376888051138596) (lf 127008023044231) (lf 127008023044231)) (lf 131407344877742)) (node (node (lf 112710479093899) (lf 711654509474201628) (lf 112710479093899) (lf 112710479093899)) (node (lf 90673421184014633310388236) (lf 1071953478740197424) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 130305886871693) (lf 1108019664322756792)) (node (node (lf 936845489248256136) (lf 819749696624312364) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1482805) (lf 91268994875406) (lf 1482805) (lf 1482805)) (lf 1108004270018969750) (lf 3473723)) (node (node (lf 7896026205551489900690) (lf 963886874261880896) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564851) (lf 134151425392676) (lf 1564851) (lf 1564851)) (lf 8929278100447367282850) (lf 918841536031588368))) (node (node (node (lf 7305658333200028598407) (lf 7527172381168909221904) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15503581351) (lf 10403102742) (lf 15503581351) (lf 15503581351)) (node (lf 57729259986953) (lf 9002893903664964468772) (lf 57729259986953) (lf 57729259986953)) (lf 16577896691)) (node (node (lf 7527046286980976582788) (lf 819740902544556060) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 26941189316623) (lf 1044943975603830854) (lf 26941189316623) (lf 26941189316623)) (lf 6510223433) (lf 3178761)) (node (node (lf 46732801187861) (lf 7822230230848925761582) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322458773) (lf 8560027918612425900046) (lf 134702322458773) (lf 134702322458773)) (lf 14564384969) (lf 3211591)) (node (node (lf 10330573028832560988168) (lf 963882476886474828) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12684992669) (lf 127555160834096) (lf 12684992669) (lf 12684992669)) (lf 15906676901) (lf 107214061174830))))))
set_option maxRecDepth 524288 in
private def p24656 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe5413c4d3585fa197a699c61908ab10a422a468f885201a422b425f8be2097c3478d318e5a1ebe3d187ae9a5f0f741f482f29a5b093c31385de9a2309e4686c6630dfd2c7e09f8141163d33ee04687298e5233663de87008e9b1edc3a64cb38cc61e62612c42908aa2fbe0468bed8efa1eec37f4be9885612c4022844c97cf102420e4439884e10e25d2c72716df1eec3be4b6d8b2616642784b6b800a03525b4c24904b52d9e03680b296cb0c7c32f4b5f884e179c241843896b31c243954a7f86ce17a401c825c916b179c24386308e630eec39987bb0ea91c6e0b481a281ff091420c866081f703ec00780fe8ddb105c65946a58d4a1a642ef46eb8f221e4c3b74245843e09120d5c59f0d3e1b8a0d2c1a5002206aa31fc04f0891155e380846980161bb437544638c7e1332094c0bd09b603e2041c07b010502163dc871a810710b42ab862908d1001e02c805b00ba015c09680850276020c5b38bab17f22fa418881290c0e001a1d1c5e904b5001e1498c25000e0004143873117a504a602a8293184a093c0038001050a0a1c1d18bd3185617a43058462810704ec096805900b6015c02a808314fe2d645d28ba7062204a4672841704890bae2168d10810710b409d813d025a016c02b805501060bac5fd8b6917d62d7c3158d2d19c90bae041813b010a04b402d805700aa22d45af8b6517e218941758d07092a2f9a5b2c0550c560a4c6728d2f07462dac5b78b710c16341c32f84950c722d9466c8b6c96bf2fb45af831717e12fb6189831116dd22d65b08be318060c746974083827604f4042812d00b6015c003800101062fec5b48beb06220a4c61782870c122f54398c5e908c718c43cd86ed0e52096c166834a810704b402d805700aa3434041873108c60a4c6978b6a8e6334545f6446386220a4c5b540839a1a10b45f78083010a04b402d805700aa33ec3988b5f05d604a45f3849508c607640e488b48e6304b402a862b0e6234be672862b085a34b609481d908d133ee686813b010a04b402d80571a5a0bac67d84950a1934b6188862b00aa1cc6683849516ca1cc41438b5c9a1b04ec02d805517c618ac68384951a5a2fda004c00900023432695c35b07d5349e216849f0c3e119a67ec353074d30a602781a6984f345c3ab478b8f761e62377c6ef0f1615d260dc16903c11d663d1875897df04ec02c805b00ae01541c68c1b17de2d645d28ba70622339260dc38d027604f4042805b00ba015c02a80070002308c5b38bf917d20c4412782850b86173430386270c420a1c6148c2517a617a4398863118361e6c376872904b60b3416c8d27184d2fbe09d813d010a04b402d805700aa10b46978beb15322d7c5f18bef024a003c06082eb17ce125468384630b86155422584e10b350bae02a842d025a0bac5f886251a5611a25f7cd2f00b6015409e8beb00ae2d7c68a8bed02762f8c042812d062e2fc41758cfb092a34843328bee85d7015468a8bed085a04b469584690b8617343148bf319fa133c26a873117de2f2c17586549a57015468a8bed0aae34ac5f94d2f871a04ec09e805700aa33946978bfb06222da2697c055071a3394315813b00b6015c6978cfb092a341a697c38d00aa339404280571a5a0c4c1888293050e2dbc5b5873116b934b6315842d0276021409680551a2a11a45ff8557180e34ae67e84cf0a1534a6215824d00a2009a693c4e30ca9349628d85749a4712646894d2189c614223d8cd1d0c611bce37987b09a3f29a42cd4d1d9a2e1e6a68dc60500a2112a68cc78d0ef1345e3de87289a2b127c689c61f1a0d34462a8849d08cd343e0b583ea99c701341bf81a68e6318242f380070002338c31880cf0f42096c37bc6f70e61030e11180c29a1b179c3188cd50875336626a8cd89a171e8c3c54d09885a118a683c42d08c93416315832099f310b467c4d0384c6009a680c5ff0ca933fe31c865a99fb182c66c4cfb96ca2fdc1888be699f318ac2324c1b983633945f34cf7849e0a1267ac16903b533ce1608343064933c60cd818b004d33be0c38195004d08d62d0823499db167429b4ceb8c5233a6216846899cf10b4315846899cb093c31582848e131edc3844ce38c123362670c58b195d1c563d1871499bf1ef43bb4cdd8dd21e3a3a1c7bf0e85334610e8cd099b71de43c6872e81e716940794cd18b4e334266cc0090002179c21c8cd78c6233563bb87bd0f35334e10f82230245334620182368f4b188c32d45cf8b9e175432d46f98df21e92667c3e50651333607782369997094412983ea99930b0417b4cb78802194c371473f880e32da38fc7690dd31efc38f42bf8dd21cfc15f4cc784c20fe41794cc582e20912661c3710ed21d3e3df874e8fb710bc218859a8fb31f6c3ec802699830d4c65fc2c107f20faa65ec33b067e217265dc3fb031e108a65cc23704660fec0d34cb7869e0e7265ac3c1043132ce10f81c704891e5e300844c8ee31c9c331c7bb0e65198633085cd0cc5049e093801702511bf637e87708b831ba43cb85c08e971e9c3a547498f861d22658c169004d091e10f82468f83144429c472584ce0ad2391c7c30e491bee3e187c081e7087407983ff046d109620483f1065a1084065876f04561bec3914235843a064411a4423843a08d21e7c425079e108a657c0b1043532b61db84070845) (q (ReplayFast.packedGroup 6 0x7840b184689c1f2f6423b8bd29c172f5c23a8bd29bff035c0134df581562202457c36b115d37660878d6b04ed36c66d88c8308ee32326e6c4630c320bfc6e1c7870e7a09da6decdbd190611b463d4dbd890211d463c4db1891a11d46424d9b8c56119a6cac61f08cd042608484688aef183422a878316de342c3cc85771ab6146c2f0844c8d0f12243434d6380b6358a6b6c47f1ad9097e124825e9973087465c4d778c1e37d26b7c6111b2933360348dc28f7f10ac70547bd88f637623ddc0571bbd1ea602d8d968b7701942dd4793885635da3c8c0691b611e362148d6e8f0b01a46e643a384920e8a3b2c5a519990966124825884af092412b425d8492097221bc427086d1cfe1d9873e84e7092c13944578852115a13bc24b04ed09d6125827488b310a422c4761890e37fa0b3c79302cd1d7e3c987908deb1d9437a47058eca1c12378c78d0de11d763c687848e171e3438546e78f7e1b9a383c7bd0e0d002e3dd800a8cfb1ea433e43d58ec20f52389c75f07a91b9e3ae83d482cf1c4c0b3400b8dce002a378c6f100151bd637a800a9ab308746de477980c61de2699c0691b351bce23e86f2871710b41c54285849e0a1231fc24d1ab1096e2f6825a88c701a4699442f885e118a175c42b0c7d0b2e03d82ea82e708840b9425184a20b2a266c42f099908c610e8230846708741194239843a08e2137c24d04dd11262158448889f10ac2274467885a119a1aec25306b9090e10f82428483087c120444b8856112a223c42b088d339603e8ce49a3710ac68d4cb78b4632da706c06300d22dca705c4e5089538261f283e1074d381e18e86609c0b06fc0134cd5890e33526c6c5e704f3183c1258df304f10bee0b48d8c85eb0bd41ed82fa9c07126c6834d75890e35d2700c0b7021d37fe01d8d749bfb068400f80f49bf701c46d6c6251a0d363e3058df31ae11e2e6c784548e671834399878b1ab533062fe8dac8f6f1054660477d86be069a39ec7650e791cce12584290e661df413c8457071a15040f047118f6e1c440864df983c237de00f812499ab00ec45a8cd51ae937d669b8df3996618c26f8c00f0249352e2f3860d1a951dce2d287729abb18a46ae4d75884e179c6ba47a180b618c43d08de29bdf1c7c20d4de1885237826abc16d0b3514c62988d569bdb151c4f7443b884e10ea6f5c24b04f136ee125860f1b7537a630684549b2b092c3bc83091b29379e3068d849bcb04bc0464de3805a07d40474de18a8e115a6c0c24b1b01377e3078d969bbb02f42cd4ddb827602326ecc5e51ab5375e03981e08f431e843824dd59a1a02226e9c61f08d6341a251c07b09451e8e03287a29b33187c232c42d00e21192386c7bb0e191f0e2fc852d1b311d6e3e1875b07a9365e1258d969b87151c6e14dd18bea024a6e7c7050eca1e1c229c42908a5370e21486191b8637361c98d9a9b97082c02080b29b9310b430f84a708c914fe35d83aa8a7714ec2c7853e9b8f0dac4184db980d236e26e2c6bb0abd1136215844c9b87362c22b4dc188aa36fe0878d690f0136f62d082328e2f1eec38b45bb8b7616dc6ddc39304f136b6215804b1b5936e630a8d8b1a6d369e02e8da7011d34de1258d369b6f0dec0d24d6782ca06f2251c61f085a128c6b34db58ba2174c0134db385fa04926d8c429073635bc6cd8d8b9b161e126d7c42d0bea012c24c8dad89da112a2a9c5530b351de630884548de7017430a4687806214746bf86870de61de23dac7bb0f6936ae05c8145024934de30b8d36812718e432a4091812200040494da9884e00c421d4da78e0a1d943c38d329b4b18e432f4da3840a306a6d0c61b0cbd36662158d9899b30b241f5477799b21dda6cfc0311afd367630f842d094611926ccc04f1b31366e125861904f13666257844c9a23092c0f683931a2202426cbc2ff04ed36563c28d8b04ed185621486150a8a115a6b0c79f0c611cc61c9836b0e6235826c9c00d003a1804295844c9b2314b40d14d8f99be1dfa6c6c37b034d362e3c6873a9b130bb427680f89b0f178c3184d858e0a1d943c384549b072dbc3cc4d81860209da6bfc4270bde147421d4d7d80fa33e26bdc57d1af314442ae4d778cfe18042ef4d758a3e10ea6b9c6010a562fa23cbc42b0f2d35c61cd8d60969300bc0158b489adf18542a584569adb356c02e879f0e07023c1d6c78d0e050eae1d583df075929fe1248a7e9ac3092c6b04d6b8e6e35a63db87109acf15442334d65802200340ed4d63849609dc686808e9ac3183c032827888c310b423047a3849605940f5839304f206f439c87198f461c621c5c07708c9067e133819f070f0e2c1ec83869abf07242ae4d5d8a9e11820f1c1e3171607d460741e383e607e45c741df83c600640ef47a782d206823b9c01f01be32e23a2c7a70e891d1e3b987469ab718343184d598c0a09ba6abc5270b35355605c80f4850b105c20c82849aa710541d245dd8bba009a6a8c16903b9353e28184fd13ed353606789088f431d943d04d4b8c6235263cc87bb0efa115212dc249006a0b6412d4d4782d2069a662c0b901f11ee610f8cc50b351d8e1ea87730ec51d4e3dc8752846f087411b4d4585421b7a6a1c0b901ed3506111821d01ed34fe28986829a7b1a1c3cd87ad8f7a1eb269dc0b9024534e612882c3004d309602e8c249a6f) (ReplayFast.packedGroup 6 0x17840f0417180c209e46f581710bca1cec3ae84630dc232222f0c0af015211ac00f8d8902e20e545e9846316de1e646c387bd193a1af464d417180c209e46f585e30e76321c3ae846282670a9c0ae809d016211ac252849b0266312c6388c6b00c2179c0b8816903c20e3413c417198e2183c387413382662f620b1c4370876133c26885e119260bb40494133979601840998c7b0bce35dc0418c908267183c0308bd10bce363466a8d77071a07840b4808317410436153815d013a02c42358bd502e21ce43c981330e2204346278dbd18990436125810d02c6109c63c4711968e2cfc5a284630bce2dbc2bbc7991ab5058e05b806117ba043463c80370aed04ce23580b10e72027405780a909621d640b181f702662d1c59f8b3502d206e439e4133826602dc3e28c4f172e018c30684551aa21e0411d87108f8b04345e9479398da312c0868b428eb3320c628810d16951ce66428c53021a2d320b1c163168e2cfc0318db90c1a118c6b7873d16aa2dbc5a8838d0c461e640f087bd1b0e00945a98b4f0de318e43c9416382661f1c41e87c50de201845ee810d02c605a40f0838d04f237ac2f2873919121d64299877d07751bc662780630a8a183422a8c5916de1e6435e87bd18ad058e05b806117ba04345ce8033106e0e341ca81e11916058c378879f0c62179435e8c88906f00cc5ee8061016e04cc6f5873508d2058c0ee823b1c39043603080b70266118c39e8781071a35a40ef823b021905c6153815d013a02c40578bd5094a126c0b8471999be1e6c45a4577939e1dd4331800b1bd6058c0dcc38d03c105c60b881b902d238b46a841b9970a2f3c0fb8bd682e3387c71487c50f8e058c0b4817117a206e45cb8b35173e018405b80371c7106e65e887c50f8e00ec0dc8c5116963234030871883732f4428f883b0a6e1674711883682bb21dc14c8bd50aee06e40ae8877119227ba599c5e50c61273e01b89ce93df0a4462d49c38bde10ea464c8c913de06d40d989c3166624c25c0c1b508ad21de718815d1c2a38c40ae8577054e36c238cc0b71c7105760ae871917aa2e0436e815d17aa06e438c857716b62e047178e2b0f862d5c6b98b8316ee0e1c43b4b8197b62dfc0388d8b0cd22e02457c0450bf2112a43bc1eb115d05765ea85771c62383c15581b90e322e8c0ae8876974704e45e6487797460ab471a8d730f860e1c5e78b8510ee2f7a5eec60f0c32321243bc1eb1b8d20ce41981b310ed2f1e17f8dd8822304e4088471997aa38c470541b996ba2f1c71881b90aee2f74107820b03ce0a645e9806317462e145e78bcb02ca0e4c23187830e3206f42a586c917c12f766f68bd505222f726f6c20f1b632f4c5d18bcf103a2f2a62dcbc10cea2eda5e3ce3103722f1a599c417048120761c9873c8e1f31ac5cd8c7119aa31ba37ac35502e506e65ea8e371c6206e41058e0b17a906e60dc803f0dea383c2fc858908991bd6718857717aa08541568db0837315dc5ea8df518b6082c1078e371c6206e45998b7916b62d5c5bb8b7b0dea2dfc3698b83070e0dac2908589135d1bd60338dec83732cdc5ea85771bea38dc7188bd1174602dc01b84d3084e017c4f7881d048624c40dc8bd300161bd43ba87870e1d38e671289ce9c6f38c471acbd308da2f426f6c037139e18343c54dbd8c1a018c01b878b139d316e7188bd51bea316c5e3c57717462f4c6f68bd697732f045dc8bbb178e2ed42f380611aed316e6de80711b2a316c63d8483191938ce1e283aa9c33059401980b708d137d65ea8e1f1c3237d23cbc5330f2d38c60388d089c5f01c46ca4e198132383c02285f9089a16247078bd51b2a382a707cbd51c3201c47074e218996030a70bcab70b352d0626984388e1f10e42db84548aef385c14c82ab0aee028403680111c4207841c68e2f1b2a010401f8bd50e1e1cf45a08b728e1f2dec5a381330e1d38867178577007e38845ea4e2f80da385c6ca8577008a00445ea8dbd041238a2716ce2703c138ae5bd846d16f1385e70b806d0aee0044714c1e103ba389e20b82469c4b002c3ba4e2389a62cda70bcbd50aee011401f8e171c43027c4408e1f96ba04cc59b4e1780da385a5a0c881027204cc5a08291167d385e6848e17190a120c63c4e1d80c204346b487371bd634cc3078c8498b712342408c7c8aef15dc62d82ad179d316e5ea85771c3a01b470f8e21052a31c433a8c5a9c43342470a4e1f854e2f3a70ec06d1c3338645ea4ddf80c2377a70dc60f04ed362e312846697b72dfc23b8b7a8223018417f82771ad604422bbc06d17aa34242bb8e1b04120574059473d88c6362c699415d85562f545e98bcd02ba1cf42368bd1198219cc5ed4e1b97aa15dc0368d091c161cf615582991c2915de0368d091c3615dc104873c939f134c5af473d96ba2f4c5ec80630c1a23245ee845505221e1c5e589cf0e7a0edc69945779c362f5c2bb89ef119215ac4f84e1b80da38666848e0e9c2f11dc2368c7c9c2b2d745e98bcb179a384e0318dcc9b87370c2314e118bfa112a5eecbd90cea2f322bbcbdd03ce080c0558bd716ba2f645e98b8500c6183466a845517a22dbc2bb87990f7a2f7c28188830a8a1af45f04bdd80da119c3128bd90cd22f72387cc5f16f6313c5ce8b4704960bfc0308033016e043c3878d690e6e09cc13b838d0b7e))) (q (ReplayFast.packedGroup 6 0x166a637c53518db013c7084c6b84f60c7a634c07b1a112fb602d847d0c32023c5f6845698cf17cc4644c6596a60da438a4c6380ae04d40444c6183e62244394809098bf01cc6584c5d8282024262dc61904ed3166464813b19f5315e1d6809098ab05ac1ae4c5380ea1782297c52f19c51d2e2f4802f0e021bfc68b86630746097470d83f3057a1d2a628c02f027633ec5dc4c4f8bc20c740ec812a989b07e4003c08f000e02423a5c60f00b6386c6f5834f081e1c4e186874b0e25312e0968c24989301dc6d64c27805a378c3bb8d74938714844e14bdf8f3e2f76307863097b7183c45a4bd9816e09cc5ebc10b17a706dc23443058bd200bc30780570e021bfc68b8663074609743dd8e1b1bd60d3c1f98305060e2f463ad874105c106ee01684891065042637f87170cc61c04125884f072605942df8273021206ea5e5c36704ad2e663028b98978f17c41b78089178b1ca412e47398be61ce25e1c15f01f52f06340835c977f012c2244bbd826a30925ddc02d03e635b25dcc5e911912ede3028051089d2ed63738769083d2e8e0158c2484a309441f54ba18062023a5cfc02b00ae37925cec16906f2069a5cdc551092e366a5ccc051089915362a6859a8303060412e4b97862236aa5c2c3ad1ac12e0e24a87be96ff17cc4194b7d8be610e45b484cf059a33125bdc5f909561efa3cbc04f0f2d1efe02587be96f317c44644b778bf22cfa5bac6131b012dce16880d496cf01f46914b5d8c261ea25a9c36916a52d6e03d8d1296af133c5aac5f308712d1630f8b449697184c015812f16952d4e2f8825c968317cc5a04b518c2200ac09e8c248f8f13243204715984e0eea0c0c7150301147e28f87c6969f184c13b4b4d8c26016c09b8b4b86122d1e0468d0d04ed2d1624f838a968705340924b3f8932112a59ac0570ef22fb4045420984122d9a4f7c46d1c251afe035814301721afa464c03505a22da2448c03b10ef0d9c12e484f80ca0e4c6f5477d8efa1e6a41ec1c302e520ee01e85f310660d9c41bc77b0dee0972419c51f08751f1e2f98b6919b610ea0d7c1af00151f1644188350366213a377c4bb0a8e1bbc3c147938c1e1e0653f85e90f611df668b825c8eb3133c28447158e2a1cb23a8c18f07f616942114739807a10ec12e851b0ef90e76373875107391c4602d8de28373198c35f8d33003e06e2360c61900d20c046e146bf8c3201a43318db304ed178618e862719ed12f63068d48837705940f581ba8977019c6f0400380062d72173c2e7017718f405d43bd80c61de41818dbe847705a4614415d8592177a001c0030476018c0ae846b17ae12ec2588bd91a962f420b8c533089d058e181886a8007000c0b1829917b1058e5ea823b00c60574235860d08aa2dbc3cc8003052202bc3de8ba302c605c205dc0bb04a108ee5e9800300de339a0b1c545112104462688b5e821b01946dd40098bce363a001c15d0c6a05745ea810d001211ac5bf8c5318c6384c642849b18fa129464682b1016202bc0b18bc10006185c3638c98800704e40308d9702222f1c39a800319be35fc64b823b0d82326211dc39b078620ca0b1c09d0162058c5bf8c5318c60ac4088823b0786077a004c10d056205745ea800908d61afc25e83bd0cea317c3c886c70bc11afe235849b179619d462e85e71b1e1b1c6344009821a05740048bd48bc301846458dcd18d105c633a8c690d7a319a004c2b108d600240b844bd8cea2dd20b8c171077b19d462441718c1e19d462f846316de1e643188d870bca31943708c668013027405880a908d6129424d817116b62dcc5be8b790c1e179c66a8b5702d2368c1c683bd04f2069c28d800882e32f2c33a8c6118ba183c03085e7116a335413c8799071a198c6ef8bb71b462e62086c10d17b1058e3038ce8821b0434153815d08d6058c5b98b7700ca183c6dd83930e761d7413c846b0bca179c5c18b791ae6126c5be8de116f5058e086815d17960a9c0b18171054e31ac2f3860f013a11ac3188d8f0f3231dc5b7846319d631b20b8c60f00be02c42358dbb07261cec331875d0f32118c0b884bd094a363463c4171835a07c445a8171075632042a488b6897b363463d41718c6217942f386bd18fd058e153846b093612c40b18c6d18de1e442318c7716de1e643de86bd18e9058e307839302e104360868b5c82672dbc231410d82ba11ac0868bc1176a183c0998bbd08c62dbc3cc81630e1e2eea0b1c46b09622efc3de8d87178a1b845e14133854e0274235849b19d62ee2086c2a702ba027405880af015211ac5ea810d0266178425e8711190a314c6388c7d00c6118c6b7873d0efe32541c6839519be078464c8169173e00ec0b185210d7e325a388c711189e31340318d4a8e232f545ee871118da31ac23185e70e7a1dfc1c68cdf03c2007c0b4866f173631cc01d82ed0eb11c4603087111a6e1ce45e947598872133c07c473988c62dbc3cc86310bca179c63f86bf19011c4639d86630eba1e642318c790e1f179c31845e1826604340ae8bd9054e027405880af015211ac5ea85e118da312c39e838d03c2007c6c4866f18e51786258846b0bc2313c62880630c1a11545b787990f7a361c62b86e118a91786258809d016202bc054846b17aa2f742f08c830e7a0e340f0801f1b1219bc64745e1813a02c42358171071a) (q (ReplayFast.packedGroup 6 0x29a453e8a910f7605940f48acd037a0e3467b4e4d8cd62c42722c05700b229941658a529b6f19ac5804629800a314c5498db714322a6c58d813b005636cc3148e2d19fe181c3138ac500b636fc0468a610dfe198c3dd4629800a2a4c6db8223044234a43178afd0c5236b26dccaf11c5a2bb26dbca19153600146298a93163604ec0158223044234a402e808d075a1e7c6db8af11ab617943678af69b6f286454d800518a62a4c58d813b005636e268ec3ad0f3e1c3a58dc223044234a454d8a471482325c58d8a4a992f19ac54d4b1b80622c6a549cc5315362864002866b1526291c51c8a4b005e2c6e7168a43192e2b422eec5fd0bb92a4e54d866b18a628640028a93163601746288a9695272a6c5498e2d15552a4e5498ab899f333e41594cd58952138c2958446992f04b4669808298a72a6c33a8aa2989f390c5434c4d80562b4258dc62f0b32164c2cb8e1718a219ac02d805700b22c045628a61151217841cf82b895a318346124a9398a219ac02d805716222b246fa8a6494d7050409d8a44949b04ec51b43bd99a6127454d83e907ba0f8c1f383250106219c6ec862b19ee366c165854f07520a24179887b065a2172041c135027628c2029c0b702620ef2002ca9b0442088c0298005142628846948a1b177219ac68b8a2b0f36088c1108d29143617a46ad86751446020c5124005800a2a7a314cdb30247130c3128cfe800b2a6c6d983e904420f7410e82231a520bcc0028a390bd200bc314879b0f3e345c1d6825d02460d7c0f381ef03ea28d451988b5809e1e9a314c223044234a451c85e90cd6356c33a8a4b14862914041c4951b5900162fe862901060012314c223044234a42fe866b0cea2af45ea85dd89c6024a041c5e9177234742ee4005827600ac1688bb918a219ac395872f000a017402d8709075a03542678655010618e458040539536014c6d94083810618943148b1c8743017422b405380a61c041d68cdf0f3e2c6c45a405399aa00c462685e700a6337c3cd866b116a17746ad86070c1e29340418a4316022c145628b9f0742314c53040838ac6165c1118ce901062b442ae8b1d149e313c5cf8a6a8107020c67f8a4b1c8a2a42526ccff15d5014e01885e708661d8421d8d7f0a362a74526813b000e02340f3805300b608745678db714e1014e526813b011a017400381ef03ce0884111824f05122a4c53b80531c992a4e10e821f1525293610e8a33149a0dec0d281e7040a023c02c8a349527325c0d2837b1525392e110821d009a068a66acc4d1426287c66a860f143a0a2450d8bb90e5e346458d4cd5806e179c110821d0c6233543cd8a1719be345c21d8d7f18ce146c5168a1b06f601340d44c4d8bce088410e8c4d0c6233543cd879f19be345c1d68e4b1426285c01b8c67087635fc50d851b145a0134727c37f0351313630386091c9e1c0467f8c4c9c9f337c58d4e4d885a009a725c03103f2001c0914c4d9456292c0188c4c963718243038b1b19fe28aa58dcd9f0dc233fc58d4e498c7234b2723c5fd1c7939160f780069c87088410f855103b939062f385e915aa014455845dd8c1618c22edc2210446176c2ee4e3f8bfa12a471ec4e3089538ee02e8e3983f2023a6dac221044636d2343c5ef0d0d38de34f85389c6b1ca40444e1d9c3a096a6d9cdb3153538be09f84d310bd36ce6d98aa89c5b12746d6495780b207a404448a387ba08741f388e912da05fc4518957078e0e02451c8a311d138ae05b813101a938a65508471154d388e050885f027e2a8a6d9cdb30ce22a9a70fc46b0922312457f4e1d8e5e0eb40034e159c2a2bec2478afc9c2b11e423e8b069c1f10e4705c777011937d6111821f063a04aa6b2c39f1ac937b6110821f03ce07cc0f48ab315020e7c0ed4de580b62dd26ddc223043e36ea6f0c12b1a3d228e0bd88a29bb3376418182ff159937662cc85930b2e29641808d1e9b9b088c10f812a9b8f2b0c17f8a5e96cb0fa41f18b649b7f088c10f812b19a60bf40968b468ff3343404647f78442088c3fb87f9004d1fee11082230ff61ff63fe80269b7b052c6694dbb829604826dcc05d0c1a179c5c2808c9b67164c1ee86cd0dc51fbe11082230fde1fb401341238446087c0488c63025a048c5184db181a208aa6c7c6bb03b215723a9c7530ed536062d080c10b3535de6688047193135d60e981d7004d14de28885790a6d1a9e1bf86028d371a6c35385de9adf105c0ec82449ad3105c0e382409ac307241214d49839209121e8c41703aa090211cc0ef04710b8e2ca855c85bf0b8c1e882de996315f46584cab87ee032c1154ca98b5616b44974b3199522cc42398caa9933169c64c4d37879a0d1c193418f831e0e1a675c3ef065a33aa641c3db07ae09f464146038c0609ba67ac5a719750c9e13e82ae86470c9c1f08322832306446ac4ceb857a0b82673c27b075532c60c88536993b073410c4c9b81d2334264cc4030845041e083888097a30af45e84c97873e01e467a4c958c0617fc3714c93857a0cc41704c91880608d2647c2831aa53236283816081b3038c06c802699170d2413082ae991317f42264c8781d60582642c51502e5320e08c831e990309841c14c7f8a22156a63ec0e719a131ee03a802698f303ac17b4c7782f208a20cec19d084531d608d832498e718a42324c71899a) (ReplayFast.packedGroup 6 0x5dc36b8e1482ef2a6c0418a6b000a238c0638177148601741108223057e28e46948341148202343808cdf10310afe02e8db30bea2a6c017808d0e021bfc66f8b6f16aa29043368a4b0c721fbc2318a3a82ef2a6c002808311c6031c6d9859907d20f742c9802b086e095415f82f302ee13c45768dd116a22bd20bbc08302ee2a6c21b83dd07d209541798a6b11c6087421f88e910be1fdc4b4815b009e11044b688a308d229da21fc42b07ba0fa412a82f31536020c5358221044610fc01381610f9910fe1ee83e904aa0bcc54d802b010629ac471821d009e10fc222885d11ce25ac0ad846914ee05ec0bf80910e52095a234c02b0446087c02e8b5118b202342db87011a2e095c0958dbf02fe29c453e827b0bc110de54d8083000a238c0638db30b320fa41ee85930b2e10dc1798e1700ba00ac53585f516a2023455e86ff0c7237445b7894c886f05dc0158a9b010629ac6d9800511c6031c2cc82210b26088c69484f108d20a34562805b011a1c0437f87070cc638ac5ba843688d301742cc80830b26088c1108d2909e205dc0158a9b14d6001447180c71b6602345a887010e0e38ac21bc28d049a088411184371ba2098c0138635103510de2cc83e907c6164c2cb8223043e0c846f0417782ee1bfc5b786630e022a6c16882cd010629ac6d9800511c6031c2fa843708d22d444818abd0c7237444a6cb6d0fde118c55747ef88560f9c2cb87ef1a59240e5a88cdf059a00ac2cc82210b26088c69484f11ba22bd440cc94d087111a616882cd0b3208842c98223156e34a42788dd116022dd41468ac4886f2a6c041800511c610dc063417795360b44041800511c6031c0bb843780ba016c562828d156d05de54d802b010629ac04640c78b32088410e8593044629245148b0915fe00ac5358479085201744b1897f05a22aec1268d2909e2130457989031032206c0638027009a29ec0bb8701011905de66f846902ee10da4bfca4914522c2457f8a6b12c6017423c802b0b32088410e8593044625fc55d824d1a5213c42608af3120625a440d8027009a09ac53d89ad02f205fc0458777086d25fe4b1805d08f200ac111821f16a2023462c8b150e0216dc3838e2b14ce36fc095831d1595258e02e84790056088411184d315e634a455d895598b225362db8c2491c700144718aa6857f121415f491992322bc42428b06923312242478aee91c718d468948c995c607e4578487b811a34345ba4865809e29e242dca7903e62b9a42bcac7090a2b0a3ffc05b1baa2dd23f7c6930d861a0a15fcc6719b62d02041c00501062a9a064c221043a01341bc820d0341020e0d78a9b07d208841ee83e3044603241798d290106284c5158a21057e288c1468321144e014c6e68a148de728ec5668ac500a6296215fc24d0442088c379408387ba0fa406482f3035e2a6c15f828d1bb2020c1f18325049a08841118263004e055c3ea4637864237321a0c02b0062290215fc3dd07d2032417981af04460fa41f1821f02560a3419040c99b662a6c15f80c9149a06bc6d982bf019218d454d83e907c618dc1908325051a212c1a0474d997a21ea1a0c6d70d860d0231bcdcd1536055c2a7c54f066a0cc442d454f90ae0cec432453d929a0cec4c545218c2230921a8c5f318b10d065a28a93068232f44b1833d10f50d060968aad1542153c55242bf8bea164c2cb84e3095631b422386d71c6d032654d81af1b660324509425f96b20352064ca2114560fa41f180c9051a0c84151828d143a0c043708a1f049a28842c98597145a097c0268267142e14f4290836b12fd097e1108223004e1fbc19d87fe819328ac2fa8a1b1192133c32a8637019217d450d88c9099e195431b85f305a2092401b842707ba0f9c6338727052e287c37082bf145a0e0c2e083690c22097c5118435093e255215fc6e1145a19ec3618a2e8193286c2f982d10492109c51583e9043a0f8c10f8a1d06420c043098c671232238c393872b055e033406486630b821d341d88341057e09d41a8840b07e22ed2464c5f3119217cc16880370e561cbc3848d191c5610e450a8b451446289e36b846f144d2a4e549847d08e62bc2549caed09122bf2425c02f005628e23e7c46b08e636b457f46a7809a1a9a0d7c005035e2a9a379c42d1a05153e02e8bef0de50e862a083a0835f186c67f8db2800b36cc1f4822107ba088c0028a93035e153c69482f30bb9153e2358dad0a9e124c245847f1b71153e5118471144106be6d98a930c7200142358a9b07d208841ee83e70b2e088c58d842b0bfa34a417981af1426286c51282d1006a2ee423b848d027e1cac5118a270e1218946248d8b142a056c2a78e2b0f9a133c2ef84470d321a0a0d7c3dd07d2088c1108005163634a41798a9308d62a6c10f8493092211fc5358b07148a2d245ea8afb04920b445dc8c491b161c9c397815b14c615441d687cf109602dc02b8a8b035e318a58dcb1b091612445774b1b944a120c5104a93800a11ac54d8a93163611fc6db862f19f12c6e58d8a9a9527001454d8a93163719ac5154a93844608846948a9b091618a63358af4877b0fa41f18223043e04ac682838a800b2a6c0028a1918a62a4c58d802b027618a41de8e5395a236da1dec629143200146298aa507d20f8c111821f093a0ef4683862b06423946095815699ef)))) (q (q (ReplayFast.packedGroup 6 0xfa41ee80830a7a0bcc132826304c2193412682a5054236d42ed85df085a1fb41a8822104461f644078813153a02ac1dc87e68fdb36cc00280a30bc20f741f4853d05e6098c6da8265049a176c041864d0bbe10b41528a9b06a20cfc409453d9b66001405185e11536088411187ed049a010c14582a5004e10b429e835110260ce43fa453d885a178411082230a7a0d443ec453d87d20f8c0a58a55063e0d4454c82ff0a791fb66d980050146178454f8a9b000a028c0418a37099e00dc54b82d118ce1cac3848e2b01411f9654b8a9f0b9300f42f987fb18cd02866de8a548107001404180a30142142209fc5c9027e11c42438afc8b932bb4579847b15e104fe09f8afe8107088411180830b92172c01340839b6600141f4822107ba088c3f280270bae1fb415280828fdb088c11087e5004e175c6d98655044608843f280271b6a36cc00280a30bc22a6c1f483dd07c60bcc14587ed0ffa2b0c3f88321100e2bd23f6c3e907c61fb456583e907c60c8458a8807860220323fec42d07d20f8c3fe83211b76376440384711b6d1ff66da87f187d20f8c3f6cdbd063e36923f2cdb307d20f7412685d9010517862fe8045095a38f21a8ce29153d04fe2378b0e81470014051824f0bc204fc5228db30fe218e42cc859309e22a6c1f4822107ba088c14a828b05e61fb41a880270b9219521a8cbd515ce0f7410e83e70082028453c83811c460d9c47280cd10b104fe2cc8593000a028c12785e109e22a6c1f4822107ba08741f38223146e04fc14c829505160bcc3fe842d004e010405080a9014a0e043f2880909060d4453a8841105a05e442c480995e62aec1688e2e8ffb19d45798abb15fe134c01b82d10be62da423687fb99b610e23f9c47709062bb23f8ca9b0fe21fcc52487f78cd6292a3f9ca9b000a028c3f8828b0ff61fcc54d80050146093c3f883dd07d20a2c17987fb027e1fdc05088608ff72c2c3358b088fef088411187fc8fe70b443368abc8fe3001414c80a28fdb29141688bd486a30d44520474d878a073c35d83a882ef010410a40a382ee028c27b44698e9a28da051c1770146334a0d7c49b1891028e0bb8a9b000a06bc1ee83e905e6028c23487eb015e31223f5c5990b26165c52182d11c2d11a605087fa82ef028c1ee83e9035e0bcc5518005153636cc1f1831f08d205dc6ec85d30fbe00d416887e117721cac39787091a321fac4e78dc68fd704fc2fe80450bc21f34057844b099e38ac53080451b6a380a3f0ca6705fe2b2a3efcaaf05fe295a2e9c6391b4105de54d846907c60fa418f80a307ba06bc1798005043a05dc2e987ed0fd60b440688ab71012380c5b64637955e377c55d417795462a6c234813f07c60fa418f80a3000a088411181770c6d1786110822308560114013446987c60fa418f80a31546001454d8a43147628c409c82ff085a088411184691b6a009c68380af0fa511a6050886a81472a8c0028a9b07d208841f1822308d2178418f80a3147628c409c82ff101618de43580a1004d028e1f183e90bc20c7c2cc846907ba06bc1798aa3000a2a6c2c987df0fc213c431b84d30fe21fcc1688969014638ba3f9c13f155e383452b8619016e0bfc6e047f18442088c41180268fc30f8c1f4831f0fbe04fc1108223008a009c40f80af0fc11f7e110822308da18dc0228db5004e176432f8dd9101518de55a8a5f15860b4417f894e8bc311a41ee83e9035e0bcc5518005153636cc2cc8593146e04fc27b85e10c6e13c43ef847708da2bca3efc13f043a1f7c05480a10fcb21fc42180d110b91f7e11082230fbe009a31bc2210446011401386370fbf1f7c0578cd28fbf1fcc3a6c2d1152d18de1ee83e708d611dc23a8c8915762c3c295852d05a22c5c53d838906de1fc22f0cdb307ba0fa40d782f31546001454d8221043a164c1f38597044637445b680450966322401386d7055a1a7c29c8383034202ac3a684ff0fc913de1f483e30c6d11a61ee83e9035e0bcc6d985990b2610ac2e485d709e219521a8c2d1156906be5518223044234a42cc859309e209340028043004e05dc54d8a37044608841268043004e34a454f813f09a611b43ef80af103505de2168aa081070bcc32a400595360fa41f18223043e020c0bb8a2514d606bc585800506422b1c0958301018f056c4354005810605dc51288e315f601742348a9b14d6291400280c70442088c12784f717aa0b4414b8ae70fee1784013842b15de11cc1a845e180ba1784027847315dd1fde5738a7910b61fbe71a8bca8bc30b440468c590e0217cc68b8aef1796219227bca9b01060014471828d018d10de30c8c2482ef10dc0bb84698442088c4258d29068105de21b88e302ee290c23c8a9b010629ac6d98c250c0e184421fccff149505de54d80050106238c063817709a610fc6d98a9b0cda2bd4222c6390c36196a21fc43700562a6c0418a6b02ee133c00288e3018e36cc1f4822107ba088c69482f31ba219b427b8abd160201744aa443782ee08841118a1309a628846948437143505de54d80050106238c06385990442164c1118177087e286c69484f11446088c1108d29144211b44f486d7097d10fe0bb8437953610dc3368a2a886f0f741f4825505e62a6c6d980050106238c06385f50c7237445b687ef057f1b6415741779536001404188e3018e) (q (ReplayFast.packedGroup 6 0x16642c98597026a05043358d1f161620b40068cd28faf0e8c5d284548f23014c3c887d71ca5206e16680fc8f9b1fdc10e82230f9a03dc07e8147101f0bc45ea47f789d213b457747d7955200a4018802f0cd61f5a181c599043a164c2cb82231c2e0c0c57647d7843a088c57a830315791f3610e822314be0c0c52b479180a62aa410e8223114611a601484688de3051c6694469806200bc56a8ab1060713b4064c2f101f9014e002805300ea0c0c064885f15810326002805300ea0c0c55480c908d21bc43c8802b0fee28f23c8c60f000a0154041808d0dfe198c70d87910602309456b47918c1e020c6128b008de3001402a808315ba29245658b15005621ea234c005001a1f3423488e515fd11a623f886086070324002800d15520c0c23487cd119a218457f446980a62aa431c800500e601d40648055010611a43788a43158a2a24015808d0dfe198c70d8d7105fa206c58246f18106001402a80c900a601d40398aa90c7211a46268a3688d32bfc5248acb151e00ac30c8791011a2c6437f880f10350c0e5548639000a014c039807501921bc43eb830315fe2b2c547879110362c62181c0c900a61bc4002807300aa003404183030e760eb43ae808d01220d04015802d03ce290c51a8a3308d2183425d8a468607032402986f10fae2aa431c800500e601d440d8303158a2a246b88b0486070014029807300ea015404183030056023437f8b6f11c619d45638a8b0f222c32471ca850f1a2b823ebc00500ea015417e87d715fe2b144718e1a8faf001402a80830fae2924565802b0c322d1a3ebc00500aa020c3eb88e31c3619d456048e3800a0154041873b075a02340158a368faf2914563802b0ff2386a378c7d7161211fc57d4303949228d451d8a4f08fe1e42029c0c9000a01540418aa90de2014c57f8ad714c2290c05b8861173e1bfc331870d1bbe2b1408782fd06062c043138da490c3124457d846b0916216c5764053800a0154041805308fe18345d1860d08fe28c46c288608fd7179c21c4053800a0154006808315522b745248a670056239404686ff0cc6014c5478079159601fe30c87a880a72aa456e8a671492001400688e500a62c5431c8083019202040d6807f0c4e34d4554800d11ca0154015808d0dfe1c3470046f18192001402a80831552212c3e6808d0e02345c3788aff15ae1fac1d18ab68de3020c4258aa901921f34568800501020acc1408079010601544258aa901921f3404686ff16de1c0468b801b15ba2aec5248a67151e319c62c80530f1a2bcc2f88b1516321bc458b47cd9a5e001400687cd11c611fc472c8cd08f22c22471caff0922122c57d8aed0bba36da466c47f08fa11cc5878e3f15e522de52b87791579228e3e68ad715ba2b7c3048c2481930014040807d01920aca432c4951c8d203656e848b15a91f2e3098b7504ee0c2452d40c987c6001403b83e900fa0c7c03d80550106020455482b7101a19743e580c915be2b545608a5b15ba28f42458b4a819303244328a690cd6299a432c8610dfe198c42f87bb16ba2c5242fcacb0cd62b323e5c49510b50326554846b10b60d0442f886509161f2c5618a8701921eec53a873b075a255a432c85f068229245478acb0fc22bcc05b848910c9217e533848b14bd2036040800500fa0adc03b807b00aa0034041885f101a228c533849114c5228e23580811552228c2488b1b09262a2c5228ac719122c1c01580b705fe14b40058a790dfe255a451ca49151e2b2c3f08b09005602dc247886580162c3c37f80c912ae29ea406c07700f601f402a886514922a3c5338acb0fc22032432c05500fa01ec03b86751017298c5458a45158e218401580b705fe202a430cb9f146d217e1f1800500ee0fa403e831f15522b0452d8add147a2b640158491169a2b7c32ec6390c4a197242dc4e31a35216656382ff14c51bce3798ac08f0717f42158ab90926093c2cc82210b26165c111804f0fea009c70b80790c1a2a040f7854709761e0c6858d251912113c27184c49087189c1898da4908307c42a388b7119a0e4c23a8ac6905b13a46a0482399a6050c0a480048bb30fa41f183290b2e156c5468a5315062a245488a950a8a0c244cc45d78442088c2eb85d9004d15860d685970ac20f8c1f4831f14b62b5c5608adf15c20c242a589989037188c32f480f85fa203a40cc5331c9d204e0fa8d6c830317c41b78180901f198c13b480d80562e7c05b880b80161bfa404c2ff03da0e4c6318d0d04e5201e3948a7e8ffb1dc45b447fb88e611523fac2210446093c03e80268fe317cc01e87ed99f62da23f3c317024d16fe2c284c48217016c046400b84961c34331827704e6042c2df81b700151f966da8d068fb30bfc43447d788f2387a3e8cad916162dd456347cd95ba11fc56b47cb8916124c57847c98e8a1db22edcdd910d514f62b681b3151911a6110821d1b21099623c8b50814711f466640a183de151c5f64083800a2a6c51b8131027629540358a18800b020c00280a3153628dc09880a08107001404180af01522a6c1f4822107ba088c1328027049a0bcc23487cc84cb028c0028083094236cc2f080b1015e12e42358a9b07d20f7410e87c90f9628dc54f8aa71542179c13282f30fca03443e8426585160a8454c8a9d00d21f5c1db8278810736cc00280a30bc2) (ReplayFast.packedGroup 6 0xc0c0dd8a6f14f2050404687f10e021bfc1668cdf0cc62d545ba84cf1ba229f20ddc04b1232016c02480291552115c38086ff19be198c5ba84690282185c0dd843915722c4426787f1059a374230bc049155216dc2f98277157a147e17e8da488d32f545bf8b0688af02346f18141160d0c0e48c805b155229d455a8aef15e20c0c0a08de30ffe2f1c37f8af515ee198c31c85df0cfe2be430b87a91b7e297a159c053001a345454c82b300a600340028049008e012c22b851f02820a5c234451f80a60034002804905662a6422b804b0052147c14b86f103ea02443808cdf1a2e1c5c5718b7f15651c5e0068005009601240148717156a270c3668abe8e2f18a45a986cd15ed1bc65788ab915d218de2f98c608c5317cc448451f801a00140238a6c88d32bbc53c8bd515ce20ec5834457801a36721dec00d000a01241108597043e349c15783cd0d960f0c36e81db0ab90c1636e82ae837b1c9c38b81bc860707d41de8af0856700346e9805381022aa402982b308d63304406830308fe12442458b1b0fee2bb4182800d009233e21dec1e703d2313a182c42d1552087411187f5105a03f45618147059a0bc43078a5f156a1ea4017877107450c0e1598053155211ac660880d010208741118af308e6121457f8b09085a13a418187f508d10c0e2448b0f090a2c242398aff006211ac1f483e3001a011c18187cf14f62c541de8a67064a015c18280890ffe1bfc56587170c56366c67282cb0a820e346b38a8e860b079c0f48e43151d0c0e096813519a6299a159caa700a60204554821d04460c0c2168783056600a4018802f005a1fd43fb845701fa1bc440742b38f060c0c0298aa905660c1428f8637060a2aa43fb842d08a21fd46fa804b008e012452f8aef15aa29d455a8057026a36e404681f50e022f1c68b87cd15ed147e0298303056610b428f87f5009618a456a451f80a60c0c3c182b3060a2aa428f86f1161619ac56c451f95aa2b0c3c8805b15aa297c09a851f01191bc62fe8b828a3f2b546ec87d6860b2aa43fb80c5043a088c006805500fa01dc07e8d410de20bc40968865156a0234561830514bd0ace3c1830300a62aa41f4821d07c6088c28f82b3001a015403b831f0de213a432e882d01fa04b416682f1011a1fc455887df0fad1bc656c87bb158d0ace28f87830606014c55482b30c6f1bc4563805b0c6d1bc61f483e30cba1bc418f46378c1e18da3ddca63026a1fe43dd463795520fa41f1865d1b7e0c7a159c51f0f060c0c2168053010218dc5608ad900b621ec02482b290f72aa42748221043a088c416802701fa04b412682cd0fe22ac231bc7911bb218dc02b87d710bf04d404647d78dfe198c70d885e8f23040431bc66b0f21147e3c1830300a618dc54d851f00fa04d43eb451f885a1fd4024804700fa37d43b0851f15b2218609a8a628a3f04b4554821d09d238b407d82cd0a3e015c09a8c2715b5147e52b851f14c91d86539813514a118de0298303085a1fd4023862b155218dc539866b19fe29f231bc303085a1fd402980490bce01f43c180811552087443d87010dfe337c68b86630e2e218421d89c30ec218dc6fa88a317aa0e8c1668bc291472aa47168ab916261f361d185fb059a024a31bc07d085a1fd402485e70c6e011c04083e9043a0f8c451832519ca0ae41e0839f0f9a2ac456c8adb04ba12740bf88988f9b18ac3e6807d0cd639345858cf7093a15046cd48a382021e4433586f115b121ee315807d011a024402b81f50f9a37d43ebcc970f211f3602b8e4514c51e462cc85930b2e347c3788b0a8f0719d454d46379bda05f412e446981fa0bc41594457956a29d42ff82f104de0de415b430380a60204554879108d2115c0148031005e00b4181863709ea1e0c3c5c4ed153d1e0e10e822301fa0bc455a8a6f0bfa3304227852d098918de0408aa9043a088c3fb87cd01fa0bc45ea8ab514de17f42278e3f0a662ae43c18abf0c6e32cc3de44579552087411184570cea1e2c09680f7105a03d443082cd05e21dec3eb8bd48f1719d422b8ad10f15218626787eb0fed1e2e554821d04462bec274882d028e03f453082cd05e2015c55b808d0e520e8a22bcaa90c72003402388610f16133c072845719be1fac33a87f690c30124023800d059a038c22b8d1707462a5a22bc8610442087c380877f011a023c09a81e71542183422b854119a6077452881e914a52186111821f00ba016c02b8ac514c20c74090478b8092011c025821d043e03ec096878b0e020234048805d00b601640f38aed14ee2adc5628a890bce31846b28ae48f172aa468b878b14ea2ad42f4825d0caa0dbc2fd8af68f17337c2f38ad114ee2adc63089c30ec22b9458186d515f911a6554821d04462b5c02e878b08d2023438083ad19be345c3cf886110f603f47208d5a90f7133c27484ed15b22d7c56a486195520b3417883a3156111a610e822308d11e2e02e8aa9043a088c096878b005200c407b84ed15a91e2e0968aa9043a088c3c580f7105a03d426784ed15b20b341788ad516be2ac43bd87d78dee0e8a3c5c12d0c1a08740248ab10fae012c56a8e410c1a133c3c584388f23014c5548791025a218456b8adf00ba228c014887a91472b7c416866915b121ee3068aa9043a0124558866915b213a43ebc0fb059a1f5a430c12d1552))) (q (ReplayFast.packedGroup 6 0x1a415943af807a0ef21cdcab115aa00f422b434193860dbc41b4305813a0012181c85915b106ee30c80690cc634d413b416383762aa410e822301ea0bc40b141bb8b32164c2cb8acd15ea2c2c58089ef1a3d058e6ec83e907c60c84435812b02b6014c393866316ea1f4409c8a5882b72bbc09c8a5e82572f5409c8a5681fb054441640c7803a2862029c03d0be62da2014cad700d22b7c10f806b00da296c3e58a8506121cec490875d013211640d988a8803b2aa40298029003a031c36b8a9306063852064c12d105a020a063ca9b0052014c0408aa907d20f8c21687f501fa00140418077063e0d046ec80c7085a00a43fa8aa900a6007418180c91586122436b8ac88193014c54d801d085a00a43fa80fd0106001403d807715520f8c1f4831f06820c0c064861f08d604ac02a85970dae056c365855d08c1056e0ad848915ea23243ff415b951a2024574412b94be29645348a5309121ffc0f68a650dba297207ec01d08d62aa4660842d00521fd402980810442088c07e8b4500ee2464013824d060903f6554842d00521fd402983e907c60c7c1a0801d08d6014c5ad842d00521fd454d8dd907c60fa418f801d08d62aa466083e701fa215c48c8d5d075e2a8c2428a8715f20e6c4c240fd955210b401487f500a6020410e822309d203f417882be803b2a6c0148aa900a60fa4110821d07c6088c00e8303019204ac21687f5093e2d1418f865d1bb2200c013805500f6056c274882d01fa04b416682f10e2d056e1f183e9063e3764400880507ce020c04687010dfe198c386815b0f9628ec52c8a830c2e1b641d2898282b716642c9859714962b3468f8bd91521007600e812b82562a8200ec01d0052014c554842d0fea36bc21f816319a604b40dd8a9f085a1fd41118221004e09340ad821d006202343808cdf1b7e16dc21c84cf01fa0b34381415b82b62b0a0ddc05b1531058e21680290fea058c02d805714b1058e1f1842d00521fd41f4831f1536088c110843f004e09342eb801d00a62aa46d7861f0cbe058a0adc21d04462abc0ad81bb0fe110fe00e8053155236bc21680290fea2a6c1f4821d07c6088c02a807b00ee1e0c18f83411bb2058c17882a301fa133c2298031011a1c0437f8cdf0cc61b3421f4453950e2b0c57a8ae30c26344221fc031087216dc2f78277159d0d0630f8da482c71e0c0b1866d15de1f4401887f882c708741118abd15ea00bc3f8808d059a1c0407e8cdf16ad056e5578ac3005e382c5aa401d82562a6c0148aa900a602041f483e3000a020c00e8453087e058c3fa807706820c7c0ad8d2f1ba2176a0b1ca9b0256001404180551552014c0408a430056023437f866302c601d45628b75088a2c020b1c08307d20f8c530815b088a2c041928162868300a454d812b000a020c229843f00aa007455480530bea02041f483e30fea01ec03b8b3f063e056c1a0808d0e020a8c2348a3b146a28c44048a3e88d30f9c1f183a5043e11a45618a8314b2109c26980b70fba21445e9887488d318442348a8709ee294a308cae314ba13de26987d888d30f8c1f383b1072620241d28a5f09a621d2229c055003a2bec3fa807b00ee202a21fc005003a020c54d80291552014c04083e907c6114c21f861f0fea01dc18f815b10ce36946ec443f82562a6c029843f1551114e5b6812b1536014c5548499087f11143368b0082572a6c014805315520174095802b005a032422980830682212c5198a450f860a8c5238a3f03f2024437f8b6f0c2a293c30e866d087d114e095802f152e2aa4014812b0062087411182f10f1603f2064c02f00620874111830306822ad427480c88257017401480531552087411184690ec204ac18184e9105a051c07e812d059a0bc404686ff16de22dc3f88a5f0ef22bd2095c76108d2017454d802900a61e44146812b0f06023437f8b6f116e0174046870119be2aa410e8223184a13dc30882cd01fa133c2768b5515e904ae127845100ba02041108223043e01d469d8027025604b4215808d0dfe2dbc612882108a6184425f85410442087c3648b1d0f1a2a4413d81e48f230fa41f1821f06421bcc3c88c4b024d1e463798c250f070504430476180a611145544717953e1c0e3f88a9688d32aa4029844508d1185e05b8bd688d30174041808d0dfe2dbc3318a9b00a611a430b8c250b6e18445258c59051a22da234c083000a01d423446f38c221864566461788a21bcc6ec8c5a88d310dc61286111599115e554821d044603dc07a84cf059a0bc455885f3077b10e466d8b68860712ac72341bb899e206a014ca9b001a00140248047009600a402981bb06060ef422b8469052e185c02e87030e2e07cc3b0808f0cfe1bfc5b788b68ec32bd452f813516691c5e0068005008e00a453e87610a411c0e5758a5d0de318445de467f8c5207cc381872e8c2f2bb453b8ab714c22b942f9813518c113de38086ff1a2e2dbc22a85b70c222da455e446980a606ec1de8457001a00a4669812d154214845554457801a001402586d715250ef602983030c4233fc5544303860606ec5548053088a0034002804b15862b142398029159a13dc3088bbd14b10c0e006800504e201240298081057d0ace30c8dc283770034002805301020acc13883bd1b3a016c30f8049008e012c0148013001a005455485f51232) (q (ReplayFast.packedGroup 6 0x200612a83828fff05d411447fb8a1630323fac5a30fe91fe665589508de71b8c1c386430de51fde0c983808feb0fc41078cab12dd1fce485820f13ed1f9e16383ea88bb073422e855e86070f7c1f2830289e7163c2ca84f28fc71ba419c87e28fcb09541c347e38ed210823eec2530f990d0616283ea86170d041854745838a3812158c1bf190908e608f87dc8333066411c406f856201bc15c47218e8a1c823f0c1890332009a3efc71f084109f61c283831c960faa13ac66304e9027613e809d05690f6e1f283db07051f7608e80268fb322e44e581b312511f5e1ab86828fab18d436f47d388a600f441b47d192be0edc45247cf84c20e1a3e6c355004d1f2e1fc8cbf19960d5c2ef47318b3a10f439885348f8f09f408f83228f8b06240134329858e0ca20aecccb02ba0faa3ddc40b080e24a23d4c333067225423c5c4090f151e4611b8423008e33123c6c71f079d1e2e20389868e070d5c1f543898e060e223c1c04b089d1de6274850a873316841cc4773858a1f1a38bc5850e2d1d9620b83ea8ec30b14320419d87f60672398c59509dd14ee0cb853a8e2f10f429d471186a614f2381c3e505f11bce12a82de8d971ad435c85de8c7f0fec211410980ca042230ec039178d185e02d88088c2b08746c0461180b638e22fdc47d1c7517d601a8e1c8bb7121c61345d9890e36322ebc4711a951666007877282b701f40ad40298be200a22cbc05d0ff5164e2888cb08ac30fd463b40078056001a29ec3f9190113de249871089d700e45e544dd806a2d0201dc03b1065127e0258d88890301846cb446983d61cc2232c3f71b61116603a8b9688af05343f34453807a2d52222c06918b510fe1a38c82885b12246cf419d8b4206721f3c07b17350dd610e876483cb17fc0f2412b86ea04aa057c601015d0f8e25988ae877b01f46cd43af80a218fa1cdc41f0e3e36c21ccc423046e02e4678435184f6354a181c35506050d0637d86e507321d6a190c56b0b690c1620a8c6a86070c8419280b918f50a162d28236841f033411541e580920bc4137417189ba13ac2cd41638bf639220adc62b050a091209fc02f0bd235b2095c16b178103f602d8e1a818f337c68b8738815f013c0b840838966366202ac06d02d2080c0f0402986de097200ec5fd19a900161c982788007007450c8003018e2aa4014809708d6115c0028db501fa3304683805515fa2bec2408aec80ab0154578847515dd0156237846d160d00a60018457012e02bc24f400388ae2aa411082230052001407e8d4109da000c1278027085a0a641a040038052001410f8d3b0052001422b8aa908b2000c2358d4109da0e6c111821d01ea0b3426780fd07d208841f1831f00aa020c3ef87d30faa009a041c00308d62aa422b8029000a03f422c8d41099e13b4111821d01ea0b341cd820f060a129c1de8af280ab056c182812a80530274001c0c715520fa41f1859700060014041807100de01ac036831f0ab600a402a816315ba2b5c5428adb027e151c4414163818e000c002808307c601bc1f4806b063e015401480710b2e01b42ad8aa9043e1f8409f816301321f120b1ca8305fe294a09fc13f0bc20c0c23b848d15f90156038859700da156c10f886710de213404c853d105d00a600180051552111402a83e300de0fa4035831f00e22b5c56086f300510156002806b07c601bc1f4831f0106176a001c457018e2aa410e8597044603f407a845919820b340f28db500aa01c4037806b00da156c001820f027e186c30e81630ac21762107c223043a03d41668d41099e2aa422c839b060a114a0f2caa908ae330422c80fd03ca083c0598341085a1fd41e682b0868335045548223043a03d416684cf08b2031c09f839b087e2aec57983058be60eba107c4571a822aa4111821d01ea1934166845901fa031c02a807100de01ac09f8b6502c60e6a0f2c4571552088c10e80f5059a330407e80c707c60f9c2cb8299055a11940f28055088a01ac036809902c6156c1d28ad7150a2b4c4208ada83cb031c554845708b2330410e8465055a0a6411083dd07c6164c1f38597043e02cc36686c30a6a0e0c2ac83a70352079410a40c98be600f41a040c7818e032403884a508ae1f92083c0b3041e0ac2064c01d143211a41828aa908ae0324083800519820d4424fc2210446207c410802686a31fcc57d847115dd041e0648469060a041c1a8867515f50d460358a55060a11a4064810700de01b402a845715520874111849f06a2025c0418139198203d407b845915de0b342678bd50bce0eba24fc429155211c423b8aef158e2a2c2fe8be91982092c6ef852d148a1cd470c8a7886a3025c440410787c601bc1f4806b063e087c56b8ad914b611dc4c88931012e041a064c457060a1b5c55483e907c6178407e80c9000a01bc035831f093e0d4454d449f80d629521a8c06f06a22a6417f809710cd11a636b8aa6860b1b5c110822308d6031c25884b708ae0c1456e8aff161211a424f8acb049e009c4118a67027202bc3f1449f88d2384c4118a6688d301bc0358acb1c26299a22bc00d007e0012182c457015e0c1222cc21d04461162182caa9043a088c182845985e203d222bc30508d602bc21f839a88a72bb45618e1314bd10fe10e822301ee133c07a82cd077a179c1d7867517a90ef633a8aee8567) (ReplayFast.packedGroup 6 0x241df80bb001210541a983fd00de04b407a802106a209ec1d386a1070a0e0c126826904ce1c6c2cf87f3020a28dc13586490205041620a8cd902071b2c3628431085614d2010c12d00de02ec1fe800906a6105407a83510fee1bcc0e581c1102e20540108027146e1f9a07ac2f90ff100561a983fd0d420efc1c2838306a2099c38d4009801233440628cf50b4e0ff4037835f0d421b8c3ed864313b60f242e883cf182e1da43a180f5099e13a42768c0d18121fa42f7846b002a25ca07ac12d01e90026004806f1106174408183c91675040e4b980cb12150026096806f0176002435083c908320cbc6aa82468013188c1e4806f0012334459d818f0b66067a010c9670196240200ac7d305bd00264e389db0f760ff400485a70d421b8c01084ed09d2133c03787db079206744418015182e0f3c6068c090ece1c8c08189411292140428e85af1266303c2bf8944820701bc3ed8bf511060ff428081030b6608f40d888dc8207109c0818105026e2c9414e8381179e2ea4124803d08a606dc71240218792220c09689db0042005407ac50b1a9e3032010c9290b66273200ac3b7113e16cc46e4009825a01bc07d85a3002a031444183fd01761a841e486e3065e0c0c327864909d213b407a8d550fb6005c00f80210446076c34584050e06177c319827f065217446068c0917522f946088c190a020022202c64307be101418a838304aa0a7c34882df0ea2303460a866918211a463a18769101a21ba345c3c9025a30145fa8bfb17ee2d845d385ef026e017c59180b308d618d45ff800517c609fc14588370bbd16e634885b90d150b761f782dc8ff70e1402683828047005c00680f8802b008c00a80f48ff30c0c07a822307d51fde13387f68fe70ff4354859f0dc51fa628089f08c47220c2e8c9c713b60edc46943298ba2188c19480268fbf0b1c06f8e208fb70cfc19e89668fa306d40d889448af315e428887cb887a33b20eac1d5191d1f1628885790eb7167421e85348d5707540e88026865f011c024838686070f9416380f505f3011c40142db801a049205dc3c9017509ae13588ed019a25ba13ec7df0f6d09ae0658d4c833316941fd8198817701bc181826b05b6169c1fd812d0d421b8c1a582f919ea06746688bf5018a02ec13e86ab0ea20af419789da8ea31f444b3427d86a6105c13e42f985b60fec2d386a10dc6190c096806f06960c0c135821d12a2268c4c686f3081a0fbc3db88ab0ed21d0c31f82f9130d18fe1a9875a84d70b6c66880c500de0c0c1fd863f04d61d4415e886f0d420cbe1f787b7065e1da23dbc3ef08411d46037897b0b66247231fc9a30b66248a1bac19d07f608742d2875106ea16643e2863e8f53105c40f4765882e0e9a3adc41705751d062d78a08884b01ec0f0434d86a61d92197c743069a1b9a181c7a9065e263215dc38307d6095415d82dc85b7242c1fe86a100de1d0419787b701960af416d8303057a0fdc212875a8f6f04b4037874106960cbc4b386f312f62fd42d987d1123a16bc6b78976865f0ccc19789668e8301bc4c683f10f521d044d18769081a10823a0c06f0dd21fe2209c72105c10c2e209874906151c7603981da85b70fdc38e8741044e1edc16d430387ee0e0c1c2825502ea0c0a1a6c34d10020b6a3e0c57b0f810c0e18182268f6f05d43f2475b869a0d4c3ad840f137d1bee2688452861b104c32c830c89df167427746e583b20902355c40f082627322abc557011d104613882ae86071c8416d426b8822104c4a4419f922e032c4bd418f923a032c46f406f87920fe43558261033e08743db85a70d421b8c3258651031e14f4037881710221fa419f87f280df0d541ef825305820d0c13583f904c20bcc10e806f0606186c3e546ab87920fe40cf86a104c2063c29e825306ae0d4c2d386e30c96194465b821d13b61f6c3c5833f0c86177c31987fb079e1d9c3b686fb0df2266c50686590cee1b942d7850109fa1aac4ff89eb0afe1b7a037c0dd05da01bc01347fb91a60edc4e347f391220be61db8bf4833f0f240cf86a1196e242427e8883120204b429e83530fe61fea0cfc2f90ca21a8465b812d116e22941e483f9058209841a182f30a7a067c1ef83571a8603dc42c8cf2914b22dc1a183f90582098417986a111060f24130853d070e0d5445248b78792276c19f83f10d42098429e838706a605d43c588af884222a63b486e904510be6350888307f21b8c2cf83c904c20fe429e838707b60d5417c88a5808e068a451c71f083d22462d38cd105da1b8a441c6f313b521ee1f8817b045121d62858bfa90df279c430c5b31259216618f80231c9109ae1fc826b10411a5e28b86b30d2e1f5a42bc5830abd21462388b2e909b10d4653484b860231121c0c38100da076a420c03f016520de1ab8382906711ac318482d80820e1a411c6430cf1208607682f2903f1aec0ec83a89037101c1db841e901f35bc46c438186aa05a41c0480d879e10841f887f391360edc47e46f399ea0cfc1e5890b0fe6202c506840d08421da435086f312e5202e1f883ef11d91fce19f86a1196e2834405840d08421da437487f290170fc448548098cb2198460148059bde089a3fac583039208520cbc6a3032e0e1a379c0cb06720fbc1fe86e90e861fd43ff86f28fbf1f24675420f8fbe083a401c2670701))))) (q (q (q (ReplayFast.packedGroup 6 0x17fe18f8cc90bfe0bca29cc3f11152243a177c539116a14d2172c02f00b61ff46f540a785ca0bbc1f5409b814e026c013493180ea24c24ffc031090a016c70749f585aa03524f7c0b9008e209a4f5c24707ae08da4f4c3390f1a32aa34cc17907721e3411341638d32058a42fc05710bd278603b8d0893bf377c6868c6293a330dc5b88137165518ee0a38cc4899b18ec05e84cc938711e462e4827904e317a38ec8270e391bce41386f28d57209c3554745904e1d121c0c82707010dd641383748473209c11c415d904e05721ccc827073126ee4138e4882c7209c0b146cb904e1b2a4d6c8271ae926664138cee8d37209c34d4991904e33c206cc82701b1262e4138d388d4b209c35245df904e177a013c827004d1bee24286fa8efb183c02d85e9005e262c6f58991011e0ed43be8bdc932317a45c2498b8c1e17a46f942ed85da22924c3c05b0e9620524c2c0711c051a362f2868d1665260e09b8c24847705a41038551084a01ec6a8841707ce08ec1df8cfc847714b4103823a92ff14b46144811805e20424bdc169040601040634777876601ba10bc1f9042d137626e87771121205602d881486b70d6c3b4496d88f21fb2420cd830f791ee60a8884082db05b43dc83d70845039641380db01c925ae41380e11bfd23165d48b2503d22e2a38fc71f118917fe41385ff1c9123164f089e50ace23124b4c3390f6d259e3678cb692c7046c6b44679867e19e2375c503067e1baa4afc5030b69256e16083450649107e1f683b9083d255e20c8c74929b1aec4a6482b81020ae2413c82b104d243e1f8890e92ab2fcc622830916e1130e2c284c2905716ac4154921823624820dbc3f7036d25361e18ce68ff313e43fc46a388fe2cb229dc6a30b1214ea4a3c6a107fa0e123e7c3c90f9d250666e85b49267052c2864931863a0492491c4191a91248620c824690a3122c4284919867e0f3a487c40d083d188e2f686228b9b170c2e68654920704bc04448ed80ae04dc248808c8b9301642e448e98cc62dbc5c08dea8fdb017401787ec8b9300bc0f6808e8a93134c2e444d58bd613522a2c5451756152461545458a8e15145d9480d8bda2032473c2fd01f90c0618080fc91cb04ec02d8b468e331c646bf44d5806e1352377c5970ee907c60f886ee91c70e342a0805491b3017401681f3011d165e5b78596919b01f471648c980b207b4441411180620442461c37f03c923060268b9c917b179c2458da8916f01cc60d481f80b604bc40f48a5828a331240cc05110312246015813d0119135626a84389107122c5d0486f9b061d5242cc55118d120f635b85588ee31864240877100a520361698b688eaf018c6f447558bce11c46ad462385a6188a1ddc39307761d543ab86630b751d5e3ab87550f5a198c406468d8b7a1a3239bc4811c561c2439b482196d6022240fc0b70612043a40bc02b1bb52056017808c90230164047468f8c321a3a406c68d0b7a213a401c5950b2214d2400c59d0a691fe627f850310fd16e669885b88fa30cec3db47418d421f422fdc4011121166601785fa87d308742cc418f8782063a1eec5ab0e810ac60c382b0805300e4014400387d2000c32183dd05ed1fde0348d848e6701a439941b980e606e202fc03d16f9002e02f800a8fcf1f9c4e8857111791f9e2b9856f11811f6e1f887da8893154422447e18ad615cc2b889f48fbb10342048407131108ae1fb822a832f0f2c0cb47db914608aa381c1850e051f662d585ad0b52251a3e9c5ab0b5a2152224c07b08cd0196276806487130e2422447d187fa1b8a3e6c3330672254a3ddc3df07ae0e0a375c5b50dd60f3a3c8c01f002203e23c1c16d03451d4e2d386e28ea3162c26240bf817e0faa1a6c21f06990e6e1fb839a8e7f0fc4115472980ba175a381c5190e051c8e68d844705d618041c347218b4e1e4238fc71f118215ac4ef471f8ae21594461438980a20e2238ec3fb0fba0e141c1824d0fc1039607280268e070d5441e45fd979e0b6460943f98bfa111a032c5fd0f050016032800487130fe4025804f07111bce66587cd07d50a1607482848dcf184c3d141738b1e05ca372c75f0b691a5600c800d03511a46232871f0f6d1a2e206840b129106de0688647036d072e0e5828307550c0e18187d88b2716842c9467f806219fa311c08f0e522da22e8c3c304f63824182412182421c7228ec26310411406076818d046103d620380f485b7003c16d4121803e00640904431937222c42b389ba88570f3410c43819932060c1c08d68831f07040c74405839a01ac10c426982f209a21b8c3ed06e10ea602682f2874f0fb41f7895a86a30d641a843819aee08e21adc2bd07e61b9a1a8c3c306a10cbe007801f034d0ca664c8d77034d0c0e3e888d285f310041f540f5876603d216fc01f00320492107c3f1041d09ae34f8cb684d305f448742498772228c2b0423d847a2832078c26301e20bd211ec659133508a61ac83a88447101c20689cc842f11f430c8d6282e305c429a41db882e1b920dbcc930e4236c20d8c3b31399067e0238dfc831f0d641a8410586b20faa081c35b0d2a34fa07ac0f50e7d010e021821681eb1d4c20d40bb87ea05fc114406f880e107a010c5af1375002600483bf07fa008405d8009082a0d4c10e8cd9199609ec1d386a1070609a441386ca8043) (q (ReplayFast.packedGroup 6 0x311c5d984691729017e3078ccd0f02017a00bc0450016301c0a4806b0c1e17a40d7849b188a02cc33382a7188230646448017187612343c0800500bf2e541018bb2802f126c2be89e08017005c615800b1656017c6108083187e05441f142cb85a631020a8c00b1656005c615805f1842020c0a842ad8e96032202fc05f055a30da02fc05f16e2002c5958017185619b46228c49094e050a156c05f16e2002c595801718562d140a8c74b187e03263358c4480bf005c615800b165601c402f8139186e1d2c6228d150cd630fa02fc00b165600f400b8c2b00e2017c61b86751b9230fa02fc00b1656017c59e806105fe04042198017185601c4195827109421d2c3dc8151188a0c8c5ba88670e6a345c406805318820b34274886901f610d443685931c61017e03085f300162cac00b8c2b05a2319c09880b70e4e097c33184d316ea30dc3a58c448017005c615802f019230841568c3f0c3e0c2c2448485187630dc1658b4517662dc402f813500162cf2185c2ad187e032461085f3005e016c00b8c2b11de2cf402f8b71168a30dc0a08a1f13fe1fc462284cf09a20b346e88c4080bf04d402f42ad8192308400b8c2b0ce20ab43358c4105fa197462240c980b6005c61580c9187e0c2c5ba8ddf188a2dc46248411892a0f8e33a8c36861700bc39a86631a2e1afc5dc880d08d60afe59e810799823102064c0810656095413882be80bf0bfc00b8c2b0be6017c406805318820b3406482ad020e30fa156c05b091603f433186be820f0204195825504e237446228a1d055e122436e8c3a8193133c27489ff186d017e17f805b155a1c9c3978663075a2dd413b885f188a181c2358489090a30ec61b842f08c215342738506801700f417f8c67016e002c393401784aa005c02f80c9165611f461d86dd06561042064c05f08d6005c30c80690192308401e846d08de30dc61d83e3055a3064083873503d7345c099cb530da6311a083c2770902213c17e8b71176601ac6f882088193017c2358017008a17e4226851b01920f8c61b8475187635cc3e18c470b722e52064c0170bf2017c2358045089a146c0648c3708ea30ec10482ad1ae61f0c5d98c19188e2e5401c816503d60602064c0170c3201a42f08b7b18822cf412d81070e4d017e00b861900d20cac12a81331656017c61b83e30972032461085e116f6310417a8b3d0616096c42e87270cc60cdc13b40c9802e04cc5958451103a03241568c188267005c30c8069005e147c61b8133167a23bc09d88e50bda287417e8c410ba6311228fc02f002e186403486c10282311440a861b0e021bfc68b8663101a09dc28f8c40826700bc00b8b7b184217cc09986ff0e4e1dd442f8b6908a62dc416684cf0c7504ce30c8069020f198c5ba8277188a0bf4330401780d230fc2f48107002e2cac33a88ef0aee30da00bcc3f020e017c61b8017177204cc3934107987e1864195825504e211ac23f847708e211ec5958c37184230ec1f18017008a041c5dc806b0e4e2dc43318480802f30fc195825504e22cf42bb846b08fe11c423d8b2b184230ec1f1803f09ca041c00b8023177e16841ff852d084515de59e861900d215dc595802f0d7e198c03f80fd16e20bf40a380b9024a01cc5d988e90fee023a35fc02f0bd21bfc393808d067a2da22bbc5e90aee06ee33186bf1bbe2dc202fc05f028719d461f405f9c262dc40dd8b3d007e1afc0a187270eea017c61084b31982310415685ed101a0b4c60c803904b22e541b48797188d06ee36081bb188919ce3668c46837719d461f861b0ce6310431c86cd0376311c3938b7887c718640a8814b167a2dc4168803509021cdc3b88735099e308468b83e3074630fa064c8e3172a032441d8c470da630ea471c61900d225ec39a877f1bd6238c347481d98560ab45d9881d1831287e0a08a1d902a34346f2463b8c76051c6bb80fa9437154461d4a198bce0a9c14e829118322f845f9800510762f6c5d98a17972a25ec3cd48c189ba19fc59e885193de2e5226dc1f503de2e544f78bb2885f02f426d842e8ea7100c3a945238896113427084d90a46166a40fc54d0b191ff629680648023004400681e086130c2440f8d6b08890a0e1a48c868007088406c8002820b1054160831f050610043fe80d9044204123fec401082a0b040018d2b0ff909f6196827c902f120c42847c180b6205a29fc3c50a7d1dce2cf87c08e3b004438e4757840a230226fc4770ead133626f84cc8c9b19343b9474b894237ea1fcc05b0e9509f6204827c87130fe41c440f587da03d2477c03518b120a6200865318f1097e01a825f16d10dc61d9834f06e11d963b28828915f1a8465b48a387e222ba34cc3f10d31209635e8cb68ecb16ac41245b986de16e4014430b91de2cdc1698b3884a70fc4451887a84670af432c830a844f032c11340258b4e08ca00dc24f0036009412981dd0eca07823eac3c30fa914fe0e7853e8f831a7c3e0424987ea092238ac36714fe07dc38a4a158b5a284e2d98a0c91df0b6416a8bcc814b029413182ae8a7713fc4404325819e033447740f7864a26ec18f4017802e003407b41978a76346c0cb4a09819a1f6a487c409065a1a4245ac41902360902454c32d17cd1f8e28c81d30ab91c7600f80190e3908ae1f880cb0fc608aa2ffc2c10bfd1ff6160895b068a) (ReplayFast.packedGroup 6 0x30fc23d848d185630dc2f0874b188201463328c44806700b414e8c06805b00b405b8be100a200cc5b88063187e2e5403284b11ae6311c1f1814b05420a2c1048c1917e611a45d94065805a018c61f8065011502fe092823f017d042e2318bf2811702dc5f08b991a36167471b80b717c22e64031802d0a4a3512016c03316e2018c0168c2b187e04dc045810a826f0f8c61f402d9656018c61f83e300c630fc05b8be1026e02245ca802d00a2018c61f8e3f102630ea09bc063187e17942f18131988e1b84620410b892a0e2a064c52b173102de0198b7100c602dc0838c411656002c5f98c3f019230ac23f867500ba30dc628866b167a311405c8147126103260058bf3187e0324315831d1b4902de61f80890bc20f8a019c063187e02dc0198b2b00cb12b41f14033816e11ac0198be100162fcc0318c3f172a00e402b885f18a2042c3808b3d1882345c0328029188e058c064410b80c6041e3388c3e816f00cc5f08063187e041c59580570ce231046608b3d18a202dc335847f001a31146d68c2a820f011405b8107167904266be8c2a816f17a409880b705a2097c33884cf1c223102083ccc1011319c4620403380c630fc5ca8605011200cc0168b3d16560a2c5f98ddf0e761d740838c2b09be30dc25687be81130224595828b01122cac3028063187e2fcc6ef87350e761c1c3ae81071856137c61b84ad0bc2346c3df8c41099e2cf409880b713e9041e0318c3f130a022e31280c8811318140288063187e2e54556813500d607cc0fa8c1918760a245f98ddf0e760eb4476810b186e11ac291406b80d602242088c2a811301ac23589df17e604d43388b351882311431c86270cb501ae63186ff16de277c5f98d1b1afa30ac33884df1882138c61b4063972a01ac5b88089180e018c6158083165600b45b38bf300162f84691807b1766185c1518c1880c70224603806b16e22e540318c3716f612ac59e803301162fcc0838d1b05a62f82083c08b17e62dec59e80b70262133c2718c4113ea1c2c397828d04b62f82045cb7b167a12ac30c800b17c2216c68d8c41099e0b5439b40638112301c031829917e6002c1528be080c72e540448c0700d62dc4031813901162cac0168479086e2fcc08486dd1832236421987010b6e345c083410980d6022427a815f1656301c5ca830b1875022e23584b3095e2cac61d802d086e07d45f9808b0e021bfc68b8b6f08aa16dc083c297051a306443b8be08113086c5ca806b020e10bc61b8b71026e00b402b82a9053e0a4c60c8be117e605241b380890e02042468b8bb304ba128c2db8c2b086711e44c1442f96f61b7459e8c1900660aac5958149053e0a4c5f0836704ad041e083821b85562caa083cc3b00d62dc45ca808100ae00b40fa82a9053e0a4c60c821b17c20d9c12b8c3713a2123c04581510e0230ac68b849904ba20d42f6810702b1095e5f98b7100ae2dec59e89030e021bfc68b866304ae097412d82cd0b6e310413b85dd12a9054602b808b0dfe2dbc231829317e501ae5ca815100e601ac03b807517662cac6158bf3005a0284217415182a210be36b8c3a82a3348c0a88c2a82c30a7c603415182a22f841528b2b051a2fcc5ca81f5005a11f46d34151972a05445f98293180e058461b8b7b168a2cf461582d385a200e414c8b2b0276017414b8c1902921fba0b0cb9502a22fcc1498c07007217e40b082d3187612bc14c8b2b02820a5c60c814906ce10bc2958447089a133c0258b3d05a2095c395872f0e120eb4410442f972a30641b38b2b04aa311c1c3861d1062017410884a318550b4e5ca815117e605841498c0705a610bc185c5630102050424781f5106a0a5c10d42d38ac62e540b08293180e00e423584b309322cac615814103ea270c2908701188a345c18e8297195e3064417833109d5058627a8293180e18841278039025a0b4c61d830b08d612cc24c8b2b02c230ac0fa805d0a42188c30e8c451882311c31c86a500c90c2e14982d31876301c185842f85322caa185c12d09ea00e4040848f03ea05840488cc10e02310468b880c85a704b427a8c07095e0a64595816119822d9c6208c2b0bda0b4c4b641518016301c1558b2b061630ac24c8d9518922d142a08c45186e184c1548c1902a21e8c2478a1b17650c2e0058c07007206bc61b814d095614320d7c00b180e0aac59581af08f204b40a288150a422cf43808c451a2e0c5c2e9825b188106060058c0705562cac01785f9001a01cc03b8bb31856028461d84af0f86364c2268b95188e146c0f48165030106be0058c07002e30fc1558b2b055230640d7846b08f2123c6158c3b1b2a31243e185510a8231145ca86e7176506be00b8c3f0016301c1558b2b055230640a4802f00b6023c38086ff1a2e2dbc5a98c47035e2e543cb849905ff118c61541af802e30fc0058c07055230641558b2b005e016c0a4808f0e02345c1b384eb04ba0b342db8d6305fa0d2a0a8c00b180e0aac595802f00b6052404786ff16de15043478d23185505260fc81f318761f0c5ca40178016301c00b8b3d0172051424f805f8cde310200bc1010016005c5958491027a19a44c340178c1e17a40058c0700d6052400b8c2b08ee017c2588c3b01620a9c60c8ccd0f022ecc5ca81690e65017e022800b180e02cc1538c1900be30ec6b982091b96))) (q (ReplayFast.packedGroup 6 0x146c5db40b7803a1ff40444039803a013c0b489ef004e2dc409a8065187614b41038039176d0196615860d010200a4235862f003a158c0fc84c5012213941d680af0f3e2ccc6234033806a30ac01480b7188a0a3c60c8065187612a40198c36816f00d461580b71876019409c40b7805212a43348c3680cb07e409f828717c100d60148495186e00d4025405f8cea301a01ac029092a30dc33a8c070067210c02f4029803a013c3cb8c470bca00a40198035165601945f0802f16a6345c3cd80b7191231043328c450192356c615807d1b590326249847f092230ec61588cd186d02de0328be1005200743cb8c47006a2cac0178b531a2e1e6c39687af06d2146c296868d092630ea032c01d0f2e00a41d8862f173214b436f4035806600d4031c28b17c100d60318c3b006600a400e8797188e1794032801d0f2e311c1b48b5304b200d459e829119820b2c60340659a2e1e6c3de810880c700cc00e804f0a5a0a446448089180d00ce00e8797188e00a42f28bf3016e14b45cc8be1006600143be8bb31656080c0314033803a02dc2968b9917c22fcc0148797188e00cc595847f005e30ac5a9823b0e4e2ecc331810c80672fcc00e80b70a5a00a410580631766043439a8d170065018e027844d0b9605a40368063004d00ce00e80b704162fcc2968b9917c2002c603804f1912310417580290f2e311c12d8033167a02cc2728064816f00a41d8862f003a1e5c36f4033853a053c5f08b3d006a2d4a014c01d0f2e311c2f28c1900522f841268b990a3614b414d82a1051230ec6038b2b17e6124c5ee866b0f321e743cf8c450cc6342c1d68ddf0f822dc459e8c4913de136c2a285748053306400e804f00522fcc1478c07006614b4644808880670a54595802f051e301c019801d187602dc5d9805903de314431182be816f093c0278169040a01e41cf81e1004e018c2938d7d0ab1018e02782eb00730fa438d4029983200cc00e8797188e1794307800b180e0a9c595802f00b600a461d8bdd04f21e6c3cc879f1a2e198c1d683a304ba09dc047836306da103c15e81ef073900a60058c07054e2cac02d860f006600740278aad041a14b41758c89188200b401484e509b213840b48b3d103e2ecc12d85f5185623a43934033803a2ab40198bf30016301c1538b2b092611fc2488c3b185630dc106852d05d61364270881e80670a54595847f021100b63378c368053013c296897f05d6068c1bb84e509c208da00ec01d185600e40948bb3019200a460c802d180e018c61f8b950066311c5dd8469016e2caa019c039003a30ac0148c190066018c61f8b951ae614ac5958b9908fe23644038be0807300746158039005230640198063187e2e5423584b1165623641d6879f16661b3c6234129825203260198063187e17a42f28be10192311a094c01d185600a460c803300c630fc5ca812917c229fc39783ad028e311c6b98b2b08fe23620a3c0291832018c61f8b9502522f8453f8d170f3600746158039006600b46038bbb16662cac23b80450412055461b4129803a30ac0148c19005a301c0318c3f172a2eec14e8b2a803b00a460c8033005a301c0318c3f172a125c00e8be1050e2e645f9852b188e11a4028c859176500760198497005230640168c0700c630fc5ca801d165601146b98c4700a22ecc23480b785222fca028c209089205543128c37009719a4622401d807200a460c8063187e012c5f9801d0ef9012e01984971af900e60148c19006600b46038063187e2e54306860f0c1230ac5f98c45092e0a1c1f383bd05220c4c5f08bb30a822cac6728a7f00b207a40b2838d037900a60168c0700c630fc09b802d180e04c45ca80b717c201440948b2b00b600e4007800d00962cf40a38c4700521c9c3978663075a09dc40a8b9f05fa04b40928b70828f1b540194039816e2f840318c3f00a204a4595805b172a00e4019802d028e2cf40a48c470c0214ac2268497095230ac61b826508660fe4448414980c630fc2f481491729051e05b8be100c630fc0288129165617a45ca8147188e05263d88028828f018c61f8b95007200cc300852b089e11342728497186e30ac00b843316e104a601682a7180d014605b8be1005a301c00e82a7165500762358063187e09c4019802d180e016c23f8491185630dc028800f001a012c7168b3d003a1c9c331827705fa2d0c4aa401d80662e54014825b188e00746204051806600b46038aad10ca310402882cd05b22cf43df84e502a6170c5df8023025214a42a6846680a321946208063187e2e5401c8033155a0e8c393866304ee0bf402886250cbe171429140b7805a0a6c603406580e230dc23b8c2a806700b46038065183202dc0318c3f005a301c0328c19026e30ec0198b2b09262e542f481470f422fca0a3c02d180e019409cc28f183104de3078131851e2fca032c0651856018c61f8c3b00662cac249802d180e2e540988be10efa1e0438a8bf30c120e34622831319c904c60318c3f187600cc5958493005a301c5ca828717e6183c27b83ad0f3e2ccc6c3813080cb2e5461d80331656018c61f849300ba019460c8de711b101960318c3f172a30ec0198b2b005a301c03280b785362f82032c1f5027d00ce61d803317c201940168c0700c630fc5ca8291054e2fcc3c98c18811735f45f9406580c6) (q (ReplayFast.packedGroup 6 0x1a3a01ac005184212d4099872f1a321d64229402b802e2fcc0028c21006211cc2448c2b1876128c5d986d303da0e4c6328c46802f00146108299051a0a4c14b8b2b17c2301c60c8031002e11cc2448485185630ec61b84a3168a2ecc5b881ed18c607ac380401780562e540028c21051a2f842f98299165600c414b8c190526301c1278035185601744778b3d00be1c0466f8d1708a620340298039099e310416680171ba21484622405f800a3084018885f0b9202da01cc00518420a345f085f30526301c14c8b2b006a30ac02e88ef167a00c4406805318820b342748dd10c7631143788b70806b00146108299165600c414b8c19051a2f8401a87011a2e2d4c339403580562e540028c2105322cac018829718320a4c603828d17c2093c42f85c916e22ecc5a289ef186e152459e402b800a308414c8b2b00620a5c60c8293180e0a345f081f30c521cbc1d68c6316e200a46158b45186e005c2428636805311cc46c4017986e2cac0a08293180d00160028b2b002e30fc014829917e500a600b8c3f000a2cac00ec2ab054a301c0058be0802f00745f08005165600a42568c37005630ac01a879916de137c5b8801717e60a4402f4035803a2f842f4802908d600ac019cd5b185500760148005165600740198c470a6602bc353837f01e602c40d24033805211ac0158c2b0c1a001459584b1187600cc5d98841097500ce0028b2b00660a2c5f94033800a2cac014801d02d2080c0198c470bca01b4235802b0e6630aa019c53319c500ae0028b2b0106126c0148c3e800b001461f8035176600ac615807b1a4500ae00e8005187e00cc5f082a318322ab4027803517660a345f9805b04961f0c61d81f9049a05d4214847d00722dc44f78827167a02d4060802b000e155c10b87010dfe1c1c3318d3307220e3c0b3853117322edc25584cf186e04f406980d507ee0af41ea403980662f840028c3f003a0a345f987c3187611f41518c1903f2058403f813518ae1cea01ac01d000a30fc3e18c3b00662f841518c19006a30ac051828d17e500d600e8005187e1f0c0198be1054602040d68219187630640fc85f9009e12646918b6716ee1e5c226801917e6311c28d83bb06be0ebc07981a0806700740028c3f0f8630ec0198c2b09322d9c5f98b5b176607bc01a81811a2500d600e8005187e00cc6158b6717e6002c60384990f2e311c0178035186e095c1548369183100d600e8005187e00cc6158b6717e6002c603805b09321e5c623802f0f8630ec247808f0e02345c5a982a9183100ce00e8005187e1f0c61d847d00ba11440178033176615140f78dcf011d00ce01c8bf3049e00740028c3f0f8630ec23e805d006a133c0178081009e05a414b80791832009c0fc8599006602d438086ff188e1c1c68b870d0f2e12ac61b806516e227442198151021e16dc603833116d10196127829313de301c59e8b1f16e500e600e8005187e00d42fc804f155a00e461b84ab09b214c42264039805e00740028c3f0f8600e461d4035805e00740028c3f0f8630ec2fc804f16ee112c61584ab186e00d45f98039814218645d9843316e201cc0d74035803a001461f87c31876013c5bb8c2b015e311c0198297183100ce2f8802f0b320da45e24005803a00a4235800517e600d4615860d00ca02bc6238033095230ec01c8be1027e1ef40fc81ef0f3230645d98b6f00f20e7c1d08da2807301940148033095230ec0028bf3006a30ac306846b00720a245db80791832146c0f88bb280cb0194019cc37000a2fcc019805e80cb00a4235801d095213942718c3b167a31040328be10bea079c0f780911765019627084e5005212a421e800517e6020400e804f00720a2400c8079043232e40d14005805211ac00e860f000a019438086ff1a2e2dbc035843d014e12a424a84e509c630ec6158b3d188212ec12d8bb30eae2f82053c02900d610f403286ff0cc603f417e80050102007402780a717c20de414d83af180e03cc1418ddf03521a546fb8b70814f30dc03580650dfe198c07e82fd0e02345c040800b005e0e8c00b8c07059a19bc62084ed02b20d2a035c065075a1e7c014846b003a02bc62385e517b9019602d802908d6020400e806517c200bc40a808f03ce01ac2548495187630ac0f78bb3012202bc62384bd0f7902460b4804f087a13942708cb90e3501ae61b801713a10196002802908d60a6c60387c1167a0074002837903ca310414d8671180d0016307802908d6007460c80650efa301c5f0824d014e01ac59e82e9075e1a9c62385e5166600143cc8bb316de27bc04884e502a62edc0ce80fa812311ac04089d108c6024461581f9092e30ea053c60f005211ac00e86ff075a198c3cf810d16662ecc6238169015e1a9c079881880d700ac02d846b112218440534065983218bc040832b00ca2cf415b802b005211ac01a8c2b00ba31445f0803900ea01e45b88bb303da01aa032c0c9006a0192064c32b0c5e020415b40b7976627bc5b840659832032401c807516e204d403280b718750326195862f1055029e61b84a9187500e60198c07006a30ac02e860d049e00a4235801d155a18141448c190cd6311401c8b3d005604ec338808d18820eb44dd879f1666311c3538681014e0c6c330403998561834040802908d618bc01c8bb3016e30ec26284e503e2) (ReplayFast.packedGroup 6 0x2cf400d88508017004c0028023000e30dc0058c0718422cac0188c3f00c2003c3cd879f19be0eb43f584fd0119003e00980050016301c01c8c210e1e30fa003c0231656001c615805d00bd001e0058c07000a30840118b2b006200a40098c3f093a30ec00386070c1e182409b8bf3188a3064189807d108607e46728ce9050e31046b78be108ae2dc402b8883006a1c02003c0051842004c61f85e71be600a424e8c3b002630fc0028c2100462cac0188719188e002c603801716e2053403b802d00662cf400381e703f207bc0fa8c1917662e54030837b051e05a45f980fd1bd60bf41c681251b46003c2aa81a70c2a1e9a019c00b180e008c5958013187e11646d588e717e500b60028c210026347461f40178052127461d8013187e00146108023165600c438c8c470bce005c45e851b170a008c5958013187e001461080570bb62e545cf8883167a079c0fc81ef008e306417d8bb2802f004c61f80051842179c66b400b80162fcc0098c3f0cd63114313802d188218e400b831d0cbd005e0098c3f002e30ec0148675186e1274615860d000a30840118b2b00622ef45b8402d8026041a015c05919d215445d94017802630fc3358c450112004c00280230052158c091400b800a30840098c3f0bce2f740118b2b000a30840098c3f0cea30dc01480171856127461d800b17c2093402d87990f3e198c1d68ddf11061f045b884db1679008e0148013187e0014610802d17e600ac61b84b718762f6c014802b186e12846158013187e00b45f9860f0046301c0028c210f3200ec0dd8037167900ae011802b180d00b60098c3f0046301c014802d0c1a30ac25083e2805b008c60380051842004c61f85e7005a19ac33a8c45186e1d2c019803b800a30840098c3f0bce1e6c66f843b0a361e645b78029096e128461d8c2b0e3200ec25d8c47172a2ecc101897b02d2338c5f0402d800a308401e80628047004c61f80231882012c01640238052004c61f8005184201a414e8be100d631141488bf30046004c61f860f000a308401e80290dc2311c38c8c3b094a30ac26f8b71062e1982025c029002630fc002804b184101ae0098c3f000a3084014866900d330dc025c4b7143230ea014c06900d630ac0028c2100522cac0188013187e1e7c1d6806d009630da036c06d167a004c61f8005184200a459580310f36337c3f584cf00e6301c0a9850880e71e7c1d687990cc601ac6158005184200a45958031002630fc42f8b7118920e2c622862b06022fca036c013187e00146108029165600c43cd8cdf0fd6133c3cf83ad00d630ac4e78b9f186e2dc41c5862b17e6016c046812d0a1101ae0028c2100522cac0098729187d012e4768b711892012a034c0051842004c61f85e71ab618c46158065802630fc307808a80c3016c0984039802604dc61f4029802630fc01c8c2b0c1a00a45f9800518420a2c14a8be1183201843aa8781142d01865d9806700bf004c61f80050bae308201cc08b005300a45f080051842004c61f829d180e00e45b885e71bbe198c3cc8bdc807300a45f0829d180e00ac4998c368057004c0a14029802630fc015879b005100ae00b8c2b00e2002c6038005184200f40098c3f155a337c68b87eb0746133c166802b0f32198c02f8c410b9a119c01c8c37139e2cf401f814f01f203ec05e8c99045e28642a68c3a807309c43a5838b16e2018401c405f802630fc0028c21007a00d668b83a319be191c3f5402b802630fc014c0051842179c5ee4023800a30840098c3f0bce1d745ef401d8baa195200bc0051842004c61f886f002630fc0348de88027004c5958017003a2fca009c0131832008c1518be08047005c5f980131832002c1548c068027005c5f9805b000a3084018801300461cec1d6875d0c22023c61d81ed1766128c17f401380262f840028c210062005c5f98473091212146158c3b186e128c5a2829f00562eca011c01717e6016c0028c210062008c3ba877b16de1c14308808f011a30ec0f381ed025a017c5d984a318561a3c2a081b88047004c5f0801717e6016c0028c21006200a461580351766128c03d8c3b1a2a10b461b8c4700ca16dc2f5827700463102032c005184210e401d84d109a62e5462088c3167900d60148c2b00262f8400b8bf300b6001461080310726213c2dd82730c2610e417e8c450ba631042688c37053e2d14015cc070c2e2dc2014c01317c2005c5f9805b000a30840188aad0f0a11146998bb305fa0e3401587870e0a1844014808f011a30ec5ca81e7025a01340b4852f188e17bc6d4851b034e0dcc1be803500bf004c5f08b71026a058201ac073017e0482015c0170215008e17e801717e60a7c2e9884b180d004e00b8bf300b6001461080310be600ac33f8b9500261c0437f8cdf1a2e2dbc029825d16a60b341b08365006a30dc0118b4505fd008e62385f7059a00146108453099e198c00b8bf30016301c2f9824b084e2dc401c8093188213541678645167a054c0118d151856186422285c1060e1d8c33e403997e631144aa8b4e806b00146108453099e005c5f9800b180e016c01884dd0df62cf462080471ba20bb46228b4d16e1004e00b8bf300b60014610802b0cfe2e541d88031010218442e4808f011a30ec5d981e7025a05a42518c2b006a30dc4e888c10026006c06385410efe)))) (q (q (ReplayFast.packedGroup 6 0x1d34090802902760f94703864083eb101c12441f380c207ae2d5890c831316ac4db406980d214ec0308069108a21c405b8881111e15bc0fa406980d202de2bd85110b3e100434f8773035632dc63740698a06018405b80690a1a30b42d581890ade27ca0c4c5ad128500ae2bd8d790af61adc01540d58392035205bc06103e6018405b80698b06259c03440b78a06143461685030a1a087c0308d6f016e32dc32988250d9a1a4c61887e3185e0d740c4800f8582003a0c4c6610cca30ca05bc1eb124602dc2b785ab031102de2d580b683eb250405d41f38af605b60f981c902d907ce2bd851103e605b6200816c83e71a7c2cf82ee83e316ac44b41ed8b562212090c4010d3a048205bc9d3132627b405b8906831327f448889e3016e267a034c1a50a821fe42878b8d0d8a1b5c36786db00d200146178c35181a182c2f2867b06d61a243d587b30f6a1bdc3588a7f072e0e545ea8bad17d6346c1458551031107ae0d287f90a1e30b45c680690ade15cc2d588d683d313e444341e18a1e1fe461641c399ca0ad2059c0b3164d06ee0e681c30375018603081bd8b5622520ddc0ed19a105ce35b8172837322242b7887e817b0efc05e41af907215c4447419d907e15c444b41918b1e15720c5c40d083d062659888170d4632920c0c17111760ecc45941738d661af40b54171876e0ee44d3416d9af205b40d5402b8a2200ac0918443100105be22d802882db1944325812282c30b041a1816082c704740b1803c82cb1d4c328864b024605940144041808200920b5c13b0ea5059e1ac83a482cb145c34141638a3231c20b0c3ff0a3902661e3834304c20264193415f87da1dda0a9c1cd02a503b606e80ec81130d6417c40618b5a018203ac50b0296276404488be80c3018403a81598b5624fa03fc571140d01d66bb807f02aa169c64c8cd101ba00dc12282430cc204940a4807700ea1a5c35087410ca2192c17880290f761adc36c862c82ab1064123824503a600f20a5c4fb13a90186281813701e6052c2d5892f067e32646688155030603745fd850f004e160c22e86c700c1055609b8cd101ba32640c18027039a160c2fd86d10d7a0864038855e82a7070c01340618b02009c0308c9c822315bc426407f87fe16842bd807f0222108a0a8c0dd0186164403f414f8b0604dc6b081c910ae1f8c6af80770b1e009c05c807e8297160c09b8d6103920f343fa8219080a060c0588027017201fc2c7855b18e61572095c261198e0bd437083da803b04ac62a87530b8e00720a4c019001a069a0a3c01f02d609420a1c60303ca1d4a0a0c3b902f22012076c0ed004d01ae31786cd00d504a628a8128827f0fbc28180cf0c8e135c3c486fd0e8e04fc1e987d0827f033c32382e0827719443258028826704cc1ee8a1082730f0c3508710826f0ffc28041358c8e09f2099c5ab141504c60b7813081bf32640c18cd11aee02bc06f8056826301e40f0412983161f2a091c6b70d6600a2090c6510dc502de20480b6822308b40cd810d00c600ec03b8c7e821f00dc12040ef81be03bc01340bf8b42075c01b8031017d03f611a819107b20f5c07080d701f9008e0118d61031a060c07a410d8a22168410e824313d6377401b4023839235246b0802307be0f5c08b842302e6017a084c0f5048604244f5410b8d9e1d4a084c0d7006d041e28c81d303121bd2082c5110d3e06ac2bd817081fb0ac407a8057048103d608b8113004d02be20c80ae81cb045c1e840d98062356206acd5f0ab61adc1c54045808a01c405940d387e20ee46f7856081930cfc10740c7815a07246af86c7043103060da80f4817f110429b40bd86a61ea2032c34500c902de199820e816b02b410940af807a0902053c59d0d3e200c29a84ef0a26028e32480288137060c02f409186860c12046c6191022165c37f408b843a05b42cd40898ae230b2041c4030e4101fe1ff823680e70f7c667406d82360c8a035c8230ea501a6034806b113205fc465406b82f205f4482406991ee22b40bd89ae800f1d9400340658eca0412001c7650005018e3b289ee80c31d9404d405f8eca25aa02dc76501c901663b286aa80af1d943a240518eca0e02025c76506e900f63b2823880771d941cc40398eca1b2a01bc765135900d63b2899880671d9434d40318eca2642016c76501b100ae3b286a480531d942ef40278eca009a011c23107ae091200dc3fb0509005e34f87c480270af4186400f88320be2005c5a30dc5001e08f811d004e1aac1a84005802630fc0028c21000e122c5958483186e11c4615874b188a003c5f0829d0015003e0078c19000e11ac0028c21002630fc2418c3708e230ac032848b165601c42438c3b002e301c6be815517e6372c5ca8a7f0e4e198c4278050802f004c61f80051842001c2458b2b090630dc23882ad1855003e0098c3f000a3084003848b1656120c61b847118561d2c62282a7001719ac6034007800a30840098c3f0bce008c5958031000e30dc0058c19001e1c041d68cdf1a2e1eb43cf8111139e310459e86e1188e2d4c5998be10b7a1a241af81e4801f004c00280230052001c26384c1186e30845958031187e23b45b88077001e016c5f9862b0055003e0098029000a008c00384c1098e2cac0058c19184230fc4648bb30aa200c461b88ed16e2023c44881e703e6) (q (ReplayFast.packedGroup 6 0x4c4ed40318c6600a2009c97301322484009805f10161e2c19d87d10ece266c0488a0c80270264009811b068e09ec12b85d100da0b243d24013813200c402f805b13ee168c20b821f0676202c4cd84090fa21d9c3b487490dd21d0c009810103b6031404a887b07fa0d4c3a08643140a1aa41df82ba812b016c02f89b51336102419d80d30189024611989c680b72854048893d003e046c20c88d3048207140df805b0129024650a801f0b460cec02f880b127a0244111809b01aa1edc3b38749027e088c19d87b70ece031409a822306761edc3b487430dd21d0435086430b5e0f2c4d182bd05ba09543ff838681ab03dc3b3874901aa04fe6b0899b0202004e0098a0c81ab202c07b87670676035409aca11134208cc4e540d581aa16bc4d1825f139903de11187d081ab16bc4de40c5922e16bc489409b867622ac46e88b904661d9c0bd40918dda237444f85af101d022e3f282dc80bf100c14289f7006325cc267801f07de0cec018822300be0244045820711fa0edc20e87670466248447940918446022c2d9813e8117088c48b822d1399017e0188647099e007c04c892119a203144e3899b076e022a018c0910676191c267801f03ce100c04c8417006208d402f8329193233440e8815104820b9c0a28c0080770ee4661803a8133285449e4091840e242a045c3ef0115010620185a7192a010202bc0d51ac101361f2835701ed007e4fb801f13b5012602b8218803f2834469804d009216cc04880a5125231f446f83470156103400f892707661f6c0ab853880930124485820712e501364698a0d14260f34055804d13360d2419a8808809b01340c7809b0b5e02640e48583043102664bb81b71225013666880c5133604d448e802307b9007e3508099009a1f3c00f8184827f247409f88de831f026c2d9891d036e237a04dc95104ca23ca048c34504f6063c04883c10135055e0ba80c503f23232052c8b50832046c0df81c50415026e08c8115014a009a026c3450582013204ac0ab068e055a024c5a719a2326465d809b0092025469b4185830a064c013404d813201320d8c1b1137909960db82071319022e64987c9011509863fd878284bf10241d9834f06b6022a12cc3451991095e1a3830481130b0420a808881cb131c30f84be81c31034064405f806208bc45a403b87720fb420d403181ca389c089803b01b200c41ec80e100be01646424145828a3342128c1e30a9d0916204841e80df05c412283cf00de0ce44b0424f84961f3465642358b4e0fec11a424d877226da125c96102f62622122c3ef07da257211fc037047716ac10642358d4208d43a0423987e223e211ac34d077e18f468083da800f058400380908463351c11481a6845f35dc6a38c98841b16a450541ed8ae21baa01bc03703d9082e1a2895b005a10042e785fe840f191c19d820a827f0cec348403782da00dc2d5820d037a0ce409f41d783b2253201bc069124200da0e9c6270482074c0eb84010b9e081a116c3b70735082e1f7869107a6082a10dc27b0569085e2d588e0841b01844ba420b88ca03442094209914215cc49a4207805a04ec17b82f5058a262c1368028806700cc3eb40cd819a033c47541f3864a212406888628223262c088406780ce07ca0f1c33f03c507a6281853a8287140c0f440498092050a0fcc3cd19c1004e198801283ef0184099404589360112048c2c1012107ce30c88e883e3121c38c40b78fa2253a01bc069006e02da0bdc40902f502de05b81ed8b5627e205bc16d016e042c0f5890f03c316ac4ba417b865a1eda05bc16d040602dc085c5ab133902de06b81eb049216ac4db8335016e0426451817b140d035e2d588d481170fbc454404d805a331a01bc5a719a235dc02680d7021200dc0458519099a042c3a986bd0ab9013602681e9009a01841a5850b0a9e1984650886b0cb22252026c50300c2078402681e3867a25920f0c33f009b01841a58874808309bc0268049004900fe01f8040838718f43a941b98d8e1b6c2af41af8d8e1b6c2ae419783c62c8459281f7165105461108d0e829709841ed8cc68223009c07680c281630b0c0a84075839202ba030c061115e02c443e8061016201d465486a1079635241ef853c80eb018405b86a10162052c088857f00e904e63508196822302c4030835f0a82143c0f687e7186a30740f085ef0d8a1b6c36b8005181a30bc33d860b02721a22058c0b103e6018445780b70222081c3e984191a9206ba0cbc3850ff61c6a058c1f901620184088c35f0a8215ec2bf850f0ff207b436286cf0db61b5c61a8c1d000a3034617867b0c16044409cc7ab0f5a1ed43cd87550d62308c1cb8551175904462f78688816307e403081f1027207cc0588197022102c603081f10a160f2c13086350162070c3a841118796143c3fc81e1022206e2103c50b03d230b20f8c20703e6142c0f481af185907b62238601071104460f88723022207b2103c061016f15ec34b85110fe602dc09d845b107907ce0f98068840b16ac49c4203881a10244ce41f383e6018405e88af0b5627e44e48407019107e64578061837a01840b6c5ab13b90186281806100d316b40ac4061831201a42bf806103e605b42d5857f140e02ec37487690f1e057c2da89c90ae21aec20b81db03b2363c6e288d505c6064428b845b0a7e) (ReplayFast.packedGroup 6 0x3584011851900d9008e2c180571a92358401a80a70b1e165428c83d707c2045c011802d0751029e0e48212813f002c63e81ea811b079c00a408b83ce08fa03dc21f02c501d6239808c80cb08840a3405f8b3a041202dc0a5003d01461ae815c8057054c2c1842a8017002c0344023835208846ab4013878a072c20a8013004d002e01185a900a204cc288857d039200ac005859f0d3e1dcc28581430a6a06540c383af00ea2f5400f834b04a2328c0d78369193d00ae01185a9026616242ce821f039214442ad8d7b005613242a940359ac2045c0898035039215f405a805a80a316ac02f80230b12014407e807b0086271447f89c1121e258202fc5ab0116008c2c4805f014e25e202fc023011602ac02f8065013d02ae2c480fd122a029e28880c700b5027e490801e811716bc4ba80230116027c02fc2fd003e0fcc1a7840f00a2097c4eb80d10c8e017a04fc0fd1219022e2d7807b80461624045806500f6010c4c4407b92c62722032c05100460e34490899512a632444c788f50fba0ecc1cd405180461624028823b00b7144402b40518d3e1624056805b087a1414072864f014d007606f801c8047027c01180650b5201ec099401d8832087c64c8d7719a2014420180f9058e00741f5409f804601942d2823b1ac23524491858305be0f5c11b80ef079a1012011c065004608ea04dc9710b5e25d204bc5a903ae04ca045c00b136d019603285ab140d019603281eb003e02ec3748769047605b46b7801f02be16ac125406d813e03d2032c9230475010e0e3806c80170d7c045801519ea002c2d68064801716b40058043042d002e2d680970086081c10287d90016005204bc5ad008624aa032c91b00871a8400a823b079607242c18703015e064c0218386809b16c409940158b5a00540ac404b858e045426580db018500f62c2875a802b08fc00a83fd047600ce2cf821f0209006e01b8064802b08fc1af808b00360d4c1df81d50096005200dc35f011610641e483fd0b461d043278033023622d400d8347009a04e2019c35f0116168c3a0864f0c921a841fe83c90066025c01e8633053e20dc0144097853a02ac1c1838702aa0d5402a80ae807b00cc1af808b07fa0f2420c821f007a090408e811f06220c3c39286f2807b00cc1af808b0b461d0435083c9012e00f41f48cd10e3a04cc212849f09d213042c681e9185a1f8405b409786be022c2d187410c9e19241fe83c902720d5c014809b017900ce1af808b0b461d0432786490d420ff41e480970d8618cc32d80290f8e0d5c019804b04c2251a04bc35f0116168c3a086a10792025c05580bd82aa08ea04bc64f07fa0f2420c8097056e09040268079009604e205bc5650ad2232a055c2671059025e08f811d0832087c15c8097056d026e13f8724812f0c6413386f2812b140c44a403d8832041c0cc803d0fbe043a048c6350571022e00f80688063140c429400b8d420ff4005864f0c9200c2044c175114500c61e585830d2e048c01886de803f05b40c4801f021501962d488d0803f007c04485ab115e08fc032820c8113022467a85ab121a16ac032808b012216a44bc4091921e16a4500408b87961a841fe8409001625d4321832d057a05ec451876902ea1d0c04540898b5608fc0448c9b12190226204897511aa0cb4451810902ea16a43b98a0a80cb160c04d81930136072404f8212803f008400f8251011221ac03283cb19ea02442d5884881231a841fe840907e2228c21081750ed20e1c374874304aa16ac39f886303e60af4446809105b9022600f808912fa33d447885ab12a6080c11540898312022467a81ea8113102411581e080f7020c6b04039868200e2024c6b50205007e06b801f10d6007c02480658b5621ca024c23b047e168c457834b07fa0cd410f80bd020a16ac43c819d195a1dbc37284ff110a15fc5fe401f8042007c4be833f0a0608fc2d1821f07fa1a843a08643009204cc2b583210dd61e3c3ca83b10e861bf40328953049e0fbc31f4065881a02da024c23f0b460ff419f821f017a04143ee80490ede1d7c4af8571132d01263e88cad1295007e00f80218b5207da00fc1890812140c2d5801f02660c843ca86fd0fa225d200fc23f0b460ff410f80bd020a093c3b7875f00fe257a009c1c10451003e03d81dc8007000c00f81e700260d2435083c90f9e14f40a5835501ce038c0d187f30d520d24095853d005a0d5c04b813b0502322a006c00d0341000e00980ab05820d1400189e7001e21844ab8419063e16bc0e989e4801f046c43040038156007c04a8003044601941db800f137a23ec1298539137205d43b98020801f007c04a80130156000c1a282c103ce012410f895702361064007831f03a604c445a4049844603142d9804880cb088c069400380260d14160840100ca045408c8003011200b4013826305e5034e4d2824911f9031612488de8157276c062801f012a103405589b5066a1034069890a818b279c00f8013137a268c204833518fa034c48b40ab91e609244c040498492245a00fc01f11a6004c65b869d0d261004075865304b2198432680290d9a1b444b380ab069203c415b882905020b0c0248013069220a4161840101d6194c12c8e508137358438180f4812b31f400940918c86002a036c0ab1969017e1988bd080b714142c387308027))) (q (q (ReplayFast.packedGroup 6 0x1b603783b300e9016603f808a806b0164036803500e902d606586988153002400d406380c608e4039406387da0fd4031405d825a03ec02e8b3a812f002401940679aee0434117824280bb033402e806680bf000c00d4059815200ca013c05902ce009a02ec05f012e034402e405f819e032c02f402f805e302a04ac3b707720252051c64f014502c631a843d0985012e1e1804a815f0fc40a040ad82ee0862055c02500ae0ed4019400b801606c2054c00b04d1029e005823c814b002c18140a1801610c204fc00b0d15027600582228133002c4fb40978016222a04ac00b1349024e00589be811f002c4fd408d8016283a045c00b13c90226005893680fb002c4934077801624b203ac00b116101ce00589aa80e3002c4de406f801622e2036c00b113501a6005891c80cf002c4b7406380162402030c00b122d017e005890880bb002c423405b8016263202bc00b11a5014e0058a0280a30fdc113404780161fa2017cb25179e00bc5f282af056a18640238c0900a62d8c02b80511849014e5e78b2500b6014c606405b82020cac30c802f08f2118c61282b30e7a1dfc096813d081e345c59d80b9093e304c2f68b6904ba0af416b834f0cce1c4a02bc433025e30345bd8b3a80a30ad45928bcf17ca0abc0238c090bf211ac23c8c0d16f6014c0288b3b16c6348427183090692024c60a4053829a12ac6908050808f186402e802f08e6011c5b1805308a61dd43bd866316de1c1413b8d330d1e205404782fd071a150409681e700ce0b7c6eb8ba880a7011c5b186190b2e11cc2f9805d005e1bfc3938775102a023c029825d0876033c166817d1676015c5c5404788e617cc02e802f00b610ec21c84cf00be1bfc3938815011e2e7c029825d025a079c59d82cd02fa1e445c580470e71017e30c859680b718643774057808e11cc4528063099e2ea4229807500ce1dd2028cbcf182617b430c8b25005e2dec59d85fd04b60b94393872d0e5e0e345b787af075a014460b8057181e028423e8ba90bea1a3c5cf81e7032e150445b8b6280af17b43e18b8b06de1b24002867b0d1101465bd8b3b164a014423e86d3181d01463cb8b2500ba186412d87270cc609dc17e872f075a2dbc2f682e5071a17d43f6868f173e079c0cb88c5025a15045b18d931bf1008e00589450b5e252200ec00b1215000e00580028027002c00980230266010c00e81c904a203fc1a5823d1805010e00580988057002c1d34029801627c2009c023026605cc01181330056004c2c181bb1932334442b82e3030603b40288028802704dc2c183ff0d76073c009819101ba08da015c023026605cc0118133029e049c0118133026e02c40a988570b06064417183ff0846010c0388137004604cc058802a80a3073403b8856808706340c181108053169c090801908be01f4038804300e600a40b240438b4e04841ff821d0b9e05ac02886d10d9a0c5415b40298d261b843b080288013002c0044033801626d2018c00b140900b60058972804b002c4e340238b5e005a010c00b1279006e0058892802f002c506401593b6002e005802d0029002e2d589b70016006c4908068801716ac00b800b005a00840b68181004627a445381f512c1008e41f81f510f1005e00b890c801705b400b85a9001607dc0998d6f004616b43e988a1123e0ee44f440238b5a238200bc02300ae005a00fc21d0806017a00bc5ab003e006c011808b0086009400b808d00b6158c2b58573026626c42bc8129017e066c057401f802e008c046803100b600cc206801f12be1e5437e89690046005c046895900da008a02dc01f0066006c0118043011a1bac04b8170809709ec31a82b5013a02a402c8351004d010e00b8023011a16b449240338046023400b89a8806315c44d9401f802e008c0468870802f006c011808b003e012c00b4025823a1f7a00bc23b003e008c04584030066100c0b68023002e062c3b7875f003e08ec288808b0b5a00c466885b50d3e158c02d40178476007c011808b080600cc00f8023011608ec2d6816d0772079c0128017041100963758854803f010c2d5823b004605b41dc85ad0112006c03083ed011602340f38025012a01bc3b7875f003d01be40d806e8113250c0f6885480df0234037887880ff16bc4ee402583b6047c0ec85a50d76339c36d8d8f1b8a1f8c171851701de009461484f309e2193c324816f0a19016e0d584ed1001008e2d5802d11a9002e005802303ed006e2d5801b133900de0e38e32803716ac00d401f80fe16d200dc01f006e04b400d808b0b5204cc0fb8337069602545fd869f0f8a143200fc037003601a400f8a070ae2140c2da87950dfa09144ee4037803601a400f803703d615843748769048a05b201bc01b0116326c0de401b806e006c016889d00b6231c204826b114e0cb445185a902ea1dcc46d405b806e00b444e8069003e235c0bf88c708120cd4451402d8016008c010401b805a006c010800a806f00dc02d88d4806f00b401b823a80db03cc045405b81e6002a01bc03700c2002a02bcc9b0115012e025828501d210fc06c4043993600b201ac17f119d00b611f80238b5a008c1a4800a8047008c00580a500d1008e005802306be016c0ac402382b2008c0b6858b008602b404f87dd0b5608ec4ce80a7066a0222011c09f044a002c11d858300ae) (ReplayFast.packedGroup 5 0x6e00380090006000400e81330b62006603b80950111002e48c8014800f002400381750ee600cc0be8030800f010c00480010006169c0038025006600541a7840702be0cfc00c876d0d0a1be43a98cb70c86192c6a786770cae029c20c816100f633ca003c043025a01bc000800303ce019c64c8cd11aee020c045801f0291000e0f3801d0016025a000c6ed0006006c00a833f00020f0c0138bf480030f0c00380030d3e00ac3768035000200541a1802700e600dc31a8cd10ea630443bc86691819009e00180a9004d00de054801b009201cc02e8585087a1c5c3ea803d033e1ae405184f2806b105c18b8246804f01fc02b400180360e34621802704f62fc400080470a1a30ca000c6350b0a10f461e8c39183e183c2ec800103e1009e013801a8057006c02d80a70cc2300c1a5826b004f142c6a78c32800f000c0548035006e105c02b8061000e00ac0138014805700d42d38403078600dc20b821f024235dc0d380390461009e00d805b08060f0c0548041069600ac01d876d0df2009c01f81a70462054403286bd0385009e15c8091008e01aa003c037000602a40308149065e00d402b801b07860054003827b00560cfc02080270076012c01f876d008e086c37c806a80c3326401a403b88420f3c206824c80730d6401c4035806e000c05481a5006a35bc01d8061171e1c7c05083c317160ee402b406180360e342c686c50dae1b3c4b3800517222e4c0f1860b0bca2e241a5883305fa09ec3cc8275170d00ee001801b0152069401a8133003a015c01d8b8f0006006c04b86db17160ee400a403b80ae159c38f808d01c2023a01bc417038e09046b78003003602a401d83c5038e026c00181330036018408f811d038e00dc0ad831117f22e9c2a58547000a1b145fe4037878a071c01b80270d8a02b204dc01b00c20b6c053866105be06a410a82110b161b14023850d07560a446504093927602ec03e4045808a007203fc3b90065013e04b805e808b05e404b400d805201d40ff400b80da01fc34f800d0266016419f809d015e032c04d8cb70b5e002a006c69f0b3e14443b9857b001a0bbc29a804f012604b46a7850b181a30b45d681b903de01145934093825a1f14286804700ea02ca03fc0030036015c01880150156007419f807e80e7006c2868047181901460ba805080db01b404983b500e5018619f801480b70cfc19b805a8017027403080530016282204ac09f0191022e05c8d3b02aa0492043cb25181e07bc5d4407f8f1a21ea014c56d0051009e20b802680cf3584033403b825a004a00cc3ed0075003600c800c80db02540364075810e00a2037c0030151)) (q (ReplayFast.packedGroup 4 0x1da43748033017616bc0028132800f0084026800300ae04b4205833f009e01bc009801d041e0264205833f07da10843b486e9025a01bc009801d01760016018826b0ee601440164003801600540028007000232640048002800f002400689190ed602143b486e9000a001c0998c99003a0114049801100321a7c38b400d83ce01b41dc800100f90016004800d000a002c03e83b900ed002e003804c800b0014042876b001500160ba8007026600140fd854304010016003813302ea0044006801f000a07f40d98022800b02040f780070266159c2b181e7001a006c004840319a235dc0028d4702d235440d5800f00f207941e1802e800b021c36386d90da2001200fc007026605d400881e7001a02940ef8ba903fa1b1c36c86d10ace00160028baf1762182c33d8026802301d40148200801b00440f38009000202ac00d8175000e04cc02c833f12321da43b6876b0e9e1be4042801f004a16bc0da80c106e207ec0fe86ad0d5e1a142b386870ea6190c006808d0c6a009c5e48679087a13f402940278bca34f4419402580020092008c1e700120004055812d000e04cc0d680550022351c0b4842500b224643b58085001a18d4058850b0b7d007e2d78070803700240f381a5012e007400381330006000400d826b03c616c403b80b500d1) (ReplayFast.packedGroup 1 0x5f002a000c02b812d00de004c00b833f00de018c00e80070002027410780990842))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24656 : (runProg 6 (evenMask 217) (s24656,get4 s24656 0) p24656).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h16 h39 h47 h56 h80 h84 h103 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u47 (R u45 Z2297 45) 47)
  have u41 := (R u47 (R u45 Z2302 45) 47)
  have u37 := (R u47 (R u45 Z2303 45) 47)
  have u61 := (R u47 (R u45 Z2304 45) 47)
  have u13 := (R u47 (R u45 Z2305 45) 47)
  have u111 := (R u47 Z2382 47)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u126 (R u124 Z3291 124) 126) 128)
  have u112 := (R u128 (R u126 (R u124 Z3302 124) 126) 128)
  have u96 := (R u128 (R u126 (R u124 Z3303 124) 126) 128)
  have good : Claims4 f s24656 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4381,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z591 u16 16),(R Z5806 u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z7429 u16 16) u80 80),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u113 Z2556 113)⟩,⟨⟨Z141,(R (R Z4860 u39 39) u103 103),Z141,Z141⟩,⟨(R u84 Z972 84),Z6238,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1829,Z7529,Z1829,Z1829⟩,(R u113 Z2928 113)⟩,⟨⟨Z300,(R (R Z5143 u96 96) u112 112),Z300,Z300⟩,⟨Z1155,Z6586,Z1155,Z1155⟩,(R u56 Z2049 56),Z3352⟩,⟨⟨Z483,(R Z5516 u112 112),Z483,Z483⟩,⟨Z1354,Z7091,Z1354,Z1354⟩,Z2277,Z3645⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4560 u39 39) u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z5990,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z7451 u16 16) u80 80),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u113 Z2605 113)⟩,⟨⟨(R u84 Z179 84),(R Z4936 u127 127),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1029 84),(R (R Z6314 u16 16) u80 80),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1851,Z7663,Z1851,Z1851⟩,(R u126 (R u124 Z2985 124) 126)⟩,⟨⟨Z347,(R (R Z5227 u39 39) u103 103),Z347,Z347⟩,⟨Z1196,(R (R Z6749 u16 16) u80 80),Z1196,Z1196⟩,Z2156,Z3455⟩,⟨⟨Z506,(R Z5572 u112 112),Z506,Z506⟩,⟨Z1395,Z7213,Z1395,Z1395⟩,(R u109 Z2362 109),Z3800⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4753,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z771 u80 80),Z6062,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1753,(R (R Z7481 u16 16) u80 80),Z1753,Z1753⟩,(R Z2731 u125 125)⟩,⟨⟨(R u65 Z233 65),(R Z5005 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1070 93),Z6402,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1867,(R u124 Z3082 124)⟩,⟨⟨Z372,(R Z5293 u112 112),Z372,Z372⟩,⟨(R Z1222 u20 20),Z6947,(R Z1222 u20 20),(R Z1222 u20 20)⟩,Z2189,Z3527⟩,⟨⟨Z541,(R (R Z5662 u96 96) u127 127),Z541,Z541⟩,⟨(R u84 Z1447 84),Z7314,(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u49 Z2505 49),Z3880⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4805 u39 39) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z920 84),Z6134,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1812 u103 103),Z7505,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,⟨⟨Z284,(R Z5072 u127 127),Z284,Z284⟩,⟨Z1119,Z6486,Z1119,Z1119⟩,Z1961,(R u128 (R u126 Z3195 126) 128)⟩,⟨⟨(R Z405 u80 80),(R Z5453 u127 127),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1309,(R (R Z7070 u16 16) u80 80),Z1309,Z1309⟩,(R Z2241 u111 111),Z3595⟩,⟨⟨Z562,(R (R Z5733 u96 96) u112 112),Z562,Z562⟩,⟨(R u93 Z1490 93),(R (R Z7409 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2522,(R (R Z4018 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4386,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z600,(R (R (R Z5823 u39 39) u103 103) u112 112),Z600,Z600⟩,⟨(R u29 Z1555 29),(R (R Z7434 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2576 49)⟩,⟨⟨(R Z162 u20 20),Z4869,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1017 84),Z6258,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1833,Z7536,Z1833,Z1833⟩,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨Z314,(R Z5160 u112 112),Z314,Z314⟩,⟨Z1167,Z6606,Z1167,Z1167⟩,(R (R Z2079 u103 103) u120 120),Z3375⟩,⟨⟨Z491,(R Z5531 u127 127),Z491,Z491⟩,⟨Z1358,(R (R Z7190 u16 16) u80 80),Z1358,Z1358⟩,(R u124 Z2284 124),Z3679⟩⟩,⟨⟨⟨Z35,(R (R (R Z4646 u39 39) u103 103) u127 127),Z35,Z35⟩,⟨(R (R (R Z694 u13 13) u16 16) u46 46),Z6006,(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7457 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2615 113)⟩,⟨⟨(R u84 Z183 84),(R (R Z4971 u39 39) u103 103),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1033 84),(R (R Z6330 u16 16) u80 80),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1855,Z7742,Z1855,Z1855⟩,(R u126 Z2991 126)⟩,⟨⟨(R Z351 u103 103),(R Z5253 u112 112),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1200,(R (R Z6786 u16 16) u80 80),Z1200,Z1200⟩,Z2173,Z3489⟩,⟨⟨Z510,(R (R (R Z5600 u39 39) u96 96) u103 103),Z510,Z510⟩,⟨Z1409,(R (R Z7296 u16 16) u80 80),Z1409,Z1409⟩,(R u47 (R u45 Z2383 45) 47),Z3841⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4767 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z6078,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1760,Z7489,Z1760,Z1760⟩,(R u126 Z2768 126)⟩,⟨⟨Z256,(R (R Z5013 u39 39) u103 103),Z256,Z256⟩,⟨(R u93 Z1083 93),Z6422,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u109 Z1905 109),(R u124 Z3086 124)⟩,⟨⟨Z385,(R (R Z5306 u112 112) u127 127),Z385,Z385⟩,⟨(R u84 Z1239 84),Z6951,(R u84 Z1239 84),(R u84 Z1239 84)⟩,Z2199,Z3536⟩,⟨⟨Z545,(R (R (R Z5686 u39 39) u103 103) u127 127),Z545,Z545⟩,⟨(R u124 (R u84 Z1454 84) 124),Z7356,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,(R u113 Z2509 113),Z3976⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4817,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z924 84),Z6154,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1817 u103 103),Z7510,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u56 Z2846 56)⟩,⟨⟨Z288,Z5093,Z288,Z288⟩,⟨Z1133,Z6506,Z1133,Z1133⟩,Z1966,Z3318⟩,⟨⟨(R u65 Z434 65),Z5464,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1322,(R (R Z7074 u16 16) u80 80),Z1322,Z1322⟩,Z2247,Z3615⟩,⟨⟨Z567,(R (R Z5753 u39 39) u103 103),Z567,Z567⟩,⟨(R u93 Z1496 93),(R (R Z7414 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2526 49),(R Z4104 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4496 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z612 u80 80),(R (R Z5856 u112 112) u127 127),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z7438 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2587 49)⟩,⟨⟨(R Z166 u20 20),(R (R Z4877 u39 39) u103 103),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1021 84),Z6278,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1837,Z7550,Z1837,Z1837⟩,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨(R Z325 u39 39),(R Z5177 u127 127),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1180,Z6638,Z1180,Z1180⟩,(R u109 Z2110 109),Z3385⟩,⟨⟨Z498,(R (R Z5543 u39 39) u103 103),Z498,Z498⟩,⟨Z1365,(R (R Z7196 u16 16) u80 80),Z1365,Z1365⟩,(R u109 Z2315 109),Z3762⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4738,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z718 u80 80),Z6030,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7463 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z2652 u20 20) u60 60)⟩,⟨⟨(R u84 Z187 84),(R Z4986 u112 112),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1037 84),Z6354,(R u84 Z1037 84),(R u84 Z1037 84)⟩,Z1859,(R Z3023 u60 60)⟩,⟨⟨Z356,(R (R Z5269 u39 39) u103 103),Z356,Z356⟩,⟨(R u56 Z1205 56),Z6857,(R u56 Z1205 56),(R u56 Z1205 56)⟩,Z2180,Z3496⟩,⟨⟨Z518,(R Z5616 u127 127),Z518,Z518⟩,⟨Z1413,(R (R Z7304 u16 16) u80 80),Z1413,Z1413⟩,(R u47 (R u45 Z2395 45) 47),Z3848⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4775,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z6102,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1765,Z7494,Z1765,Z1765⟩,(R u126 Z2778 126)⟩,⟨⟨Z267,(R (R Z5030 u39 39) u103 103),Z267,Z267⟩,⟨Z1107,Z6442,Z1107,Z1107⟩,Z1936,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨Z392,(R Z5426 u112 112),Z392,Z392⟩,⟨(R u29 Z1267 29),Z6955,(R u29 Z1267 29),(R u29 Z1267 29)⟩,Z2224,Z3574⟩,⟨⟨Z550,(R Z5710 u96 96),Z550,Z550⟩,⟨(R u29 Z1470 29),(R (R Z7401 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2513 113),Z3992⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4830 u39 39) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z936,Z6182,Z936,Z936⟩,⟨Z1821,Z7516,Z1821,Z1821⟩,(R u56 Z2853 56)⟩,⟨⟨Z292,(R (R Z5107 u39 39) u103 103),Z292,Z292⟩,⟨Z1140,Z6542,Z1140,Z1140⟩,Z1972,Z3325⟩,⟨⟨(R u65 Z447 65),(R (R Z5482 u39 39) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1330,(R (R Z7080 u16 16) u80 80),Z1330,Z1330⟩,Z2255,Z3619⟩,⟨⟨Z575,(R (R (R Z5763 u39 39) u103 103) u112 112),Z575,Z575⟩,⟨(R u29 Z1503 29),(R (R Z7419 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2531 49),Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4553,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z616 u80 80),(R (R Z5970 u16 16) u80 80),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1593 93),(R (R Z7442 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2591 49)⟩,⟨⟨(R u84 Z175 84),Z4911,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1025 84),(R (R Z6298 u16 16) u80 80),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1847,Z7555,Z1847,Z1847⟩,(R u126 Z2978 126)⟩,⟨⟨Z332,Z5208,Z332,Z332⟩,⟨Z1186,Z6666,Z1186,Z1186⟩,(R u109 Z2122 109),Z3427⟩,⟨⟨Z502,(R (R Z5560 u39 39) u103 103),Z502,Z502⟩,⟨Z1375,Z7203,Z1375,Z1375⟩,(R u109 Z2326 109),Z3793⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4743 u39 39) u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z722,Z6046,Z722,Z722⟩,⟨Z1735,(R (R Z7470 u16 16) u80 80),Z1735,Z1735⟩,(R u113 Z2708 113)⟩,⟨⟨(R u65 Z221 65),(R Z4997 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1041 84),Z6374,(R u84 Z1041 84),(R u84 Z1041 84)⟩,Z1863,(R u124 Z3034 124)⟩,⟨⟨Z363,(R Z5284 u127 127),Z363,Z363⟩,⟨Z1215,(R (R Z6934 u16 16) u80 80),Z1215,Z1215⟩,Z2185,Z3503⟩,⟨⟨Z525,(R Z5633 u112 112),Z525,Z525⟩,⟨Z1425,Z7309,Z1425,Z1425⟩,(R u49 Z2492 49),Z3861⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4800,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z905 u20 20),Z6118,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1791 u39 39),Z7499,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u56 Z2796 56)⟩,⟨⟨Z276,(R Z5042 u112 112),Z276,Z276⟩,⟨Z1114,Z6462,Z1114,Z1114⟩,Z1951,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨(R Z401 u80 80),(R (R Z5435 u39 39) u103 103),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1292 93),(R (R Z7053 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R Z2236 u111 111),Z3585⟩,⟨⟨Z557,(R (R (R Z5725 u39 39) u96 96) u103 103),Z557,Z557⟩,⟨(R u93 Z1485 93),(R (R Z7405 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2517 113),Z4010⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4848 u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z960 u20 20),Z6202,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1825,Z7522,Z1825,Z1825⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨Z296,(R (R Z5119 u39 39) u103 103),Z296,Z296⟩,⟨Z1146,Z6562,Z1146,Z1146⟩,(R u56 Z2044 56),Z3335⟩,⟨⟨Z471,(R Z5498 u127 127),Z471,Z471⟩,⟨Z1347,Z7085,Z1347,Z1347⟩,Z2270,Z3639⟩,⟨⟨Z585,(R (R (R Z5795 u39 39) u103 103) u127 127),Z585,Z585⟩,⟨(R u93 Z1531 93),(R (R Z7425 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2551 113),Z4336⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4382,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z593,(R (R Z5810 u112 112) u127 127),Z593,Z593⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z7430 u16 16) u80 80),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R u113 Z2557 113)⟩,⟨⟨Z146,Z4862,Z146,Z146⟩,⟨Z979,Z6242,Z979,Z979⟩,⟨Z1830,Z7532,Z1830,Z1830⟩,(R Z2942 u125 125)⟩,⟨⟨Z302,Z5148,Z302,Z302⟩,⟨Z1158,Z6590,Z1158,Z1158⟩,(R u56 Z2050 56),Z3357⟩,⟨⟨Z486,Z5522,Z486,Z486⟩,⟨Z1355,Z7092,Z1355,Z1355⟩,(R u124 Z2278 124),Z3647⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4590 u39 39) u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z5994,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z7453 u16 16) u80 80),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,(R u113 Z2612 113)⟩,⟨⟨Z180,Z4957,Z180,Z180⟩,⟨(R u84 Z1030 84),(R (R Z6318 u16 16) u80 80),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1852,Z7664,Z1852,Z1852⟩,(R u124 Z2988 124)⟩,⟨⟨(R Z348 u103 103),(R Z5230 u112 112),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1197,(R (R Z6781 u16 16) u80 80),Z1197,Z1197⟩,Z2164,Z3456⟩,⟨⟨Z507,(R (R Z5580 u112 112) u127 127),Z507,Z507⟩,⟨Z1406,(R (R Z7293 u16 16) u80 80),Z1406,Z1406⟩,(R u126 (R u109 Z2363 109) 126),Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4758,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z772 u80 80) u111 111),Z6066,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1755,(R (R Z7483 u16 16) u80 80),Z1755,Z1755⟩,Z2734⟩,⟨⟨Z244,(R Z5006 u96 96),Z244,Z244⟩,⟨(R u93 Z1076 93),Z6410,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z1868,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨Z380,(R Z5297 u127 127),Z380,Z380⟩,⟨(R u84 Z1228 84),Z6948,(R u84 Z1228 84),(R u84 Z1228 84)⟩,(R u47 Z2196 47),Z3528⟩,⟨⟨Z542,(R (R Z5664 u39 39) u103 103),Z542,Z542⟩,⟨(R u124 (R u84 Z1448 84) 124),Z7315,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,(R u113 Z2506 113),Z3881⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4812 u127 127),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z921 84),Z6138,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1813 u103 103),Z7506,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R (R (R Z2838 u103 103) u120 120) u127 127)⟩,⟨⟨Z285,Z5088,Z285,Z285⟩,⟨Z1121,Z6494,Z1121,Z1121⟩,Z1962,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨Z406,(R Z5454 u96 96),Z406,Z406⟩,⟨Z1316,(R (R Z7071 u16 16) u80 80),Z1316,Z1316⟩,Z2242,Z3596⟩,⟨⟨Z563,(R (R Z5737 u96 96) u127 127),Z563,Z563⟩,⟨(R u93 Z1491 93),(R (R Z7411 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2523 49),(R (R Z4020 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4390 u39 39) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z606,(R (R (R Z5827 u39 39) u103 103) u127 127),Z606,Z606⟩,⟨(R u29 Z1556 29),(R (R Z7435 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2577 49)⟩,⟨⟨Z163,(R Z4871 u112 112),Z163,Z163⟩,⟨(R u84 Z1018 84),Z6262,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1834,Z7537,Z1834,Z1834⟩,(R (R Z2969 u60 60) u62 62)⟩,⟨⟨Z321,(R (R (R Z5167 u39 39) u103 103) u112 112),Z321,Z321⟩,⟨Z1170,Z6614,Z1170,Z1170⟩,(R (R (R Z2080 u103 103) u112 112) u120 120),Z3378⟩,⟨⟨Z492,(R Z5532 u96 96),Z492,Z492⟩,⟨Z1359,(R (R Z7191 u16 16) u80 80),Z1359,Z1359⟩,(R u124 Z2288 124),Z3729⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4648 u39 39) u103 103) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z695 u13 13) u16 16) u46 46),Z6014,(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7459 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2617 113)⟩,⟨⟨(R u84 Z184 84),(R Z4974 u112 112),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1034 84),(R (R Z6334 u16 16) u80 80),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1856,Z7770,Z1856,Z1856⟩,Z2999⟩,⟨⟨(R Z352 u103 103),(R (R (R Z5260 u39 39) u96 96) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1201,(R (R Z6791 u16 16) u80 80),Z1201,Z1201⟩,Z2176,Z3491⟩,⟨⟨Z511,(R (R Z5603 u96 96) u112 112),Z511,Z511⟩,⟨Z1410,(R (R Z7298 u16 16) u80 80),Z1410,Z1410⟩,(R u47 (R u45 Z2385 45) 47),Z3842⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4769,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z6086,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1761,Z7490,Z1761,Z1761⟩,(R u126 Z2769 126)⟩,⟨⟨Z261,Z5014,Z261,Z261⟩,⟨Z1091,Z6426,Z1091,Z1091⟩,(R u109 Z1906 109),(R u124 Z3087 124)⟩,⟨⟨Z386,Z5419,Z386,Z386⟩,⟨(R (R Z1251 u96 96) u120 120),Z6952,(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,Z2209,Z3540⟩,⟨⟨Z546,(R Z5693 u112 112),Z546,Z546⟩,⟨(R u124 Z1455 124),(R (R Z7398 u16 16) u80 80),(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u113 Z2510 113),Z3980⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4818 u39 39) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z926,Z6162,Z926,Z926⟩,⟨Z1818,Z7512,Z1818,Z1818⟩,(R u56 Z2847 56)⟩,⟨⟨Z289,(R (R Z5094 u39 39) u103 103),Z289,Z289⟩,⟨Z1134,Z6518,Z1134,Z1134⟩,Z1967,Z3319⟩,⟨⟨(R u65 Z440 65),Z5466,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1323,(R (R Z7076 u16 16) u80 80),Z1323,Z1323⟩,Z2249,Z3616⟩,⟨⟨Z568,(R Z5756 u112 112),Z568,Z568⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z7415 u16 16) u80 80),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u49 Z2528 49),Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4516 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z613 u80 80),Z5954,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1568 29),(R (R Z7439 u16 16) u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2588 49)⟩,⟨⟨(R Z167 u20 20),(R (R (R Z4878 u39 39) u103 103) u112 112),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u84 Z1022 84),Z6282,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1838,Z7552,Z1838,Z1838⟩,(R u126 (R u124 Z2973 124) 126)⟩,⟨⟨Z328,(R Z5178 u112 112),Z328,Z328⟩,⟨Z1181,Z6642,Z1181,Z1181⟩,(R u109 Z2115 109),Z3408⟩,⟨⟨Z499,(R Z5550 u127 127),Z499,Z499⟩,⟨Z1368,(R (R Z7199 u16 16) u80 80),Z1368,Z1368⟩,(R u109 Z2317 109),Z3763⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4739,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z719 u80 80),Z6034,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1712,(R (R Z7464 u16 16) u80 80),Z1712,Z1712⟩,(R u124 (R u84 Z2663 84) 124)⟩,⟨⟨Z189,(R Z4990 u127 127),Z189,Z189⟩,⟨(R u84 Z1038 84),Z6358,(R u84 Z1038 84),(R u84 Z1038 84)⟩,Z1860,(R u124 Z3028 124)⟩,⟨⟨Z357,(R Z5272 u112 112),Z357,Z357⟩,⟨Z1209,Z6887,Z1209,Z1209⟩,Z2182,Z3498⟩,⟨⟨Z519,(R (R Z5625 u39 39) u103 103),Z519,Z519⟩,⟨Z1414,(R (R Z7305 u16 16) u80 80),Z1414,Z1414⟩,(R u47 (R u45 Z2398 45) 47),Z3849⟩⟩,⟨⟨⟨Z87,(R (R Z4776 u39 39) u103 103),Z87,Z87⟩,⟨(R u113 (R u65 Z876 65) 113),Z6106,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1787 u39 39),Z7495,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u126 Z2780 126)⟩,⟨⟨Z269,(R (R (R Z5031 u39 39) u103 103) u112 112),Z269,Z269⟩,⟨Z1108,Z6450,Z1108,Z1108⟩,Z1937,(R u124 Z3092 124)⟩,⟨⟨Z395,(R Z5430 u127 127),Z395,Z395⟩,⟨(R u93 Z1281 93),Z6956,(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2229,Z3575⟩,⟨⟨Z551,(R (R Z5716 u96 96) u127 127),Z551,Z551⟩,⟨(R u29 Z1474 29),(R (R Z7402 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2514 113),Z3994⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4837 u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z957 u20 20),Z6186,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1822,Z7517,Z1822,Z1822⟩,(R u56 Z2856 56)⟩,⟨⟨Z293,(R Z5110 u112 112),Z293,Z293⟩,⟨Z1142,Z6546,Z1142,Z1142⟩,Z1975,Z3326⟩,⟨⟨Z455,(R (R (R Z5483 u39 39) u103 103) u112 112),Z455,Z455⟩,⟨Z1341,Z7082,Z1341,Z1341⟩,Z2260,Z3620⟩,⟨⟨Z579,(R (R (R Z5767 u39 39) u103 103) u127 127),Z579,Z579⟩,⟨(R u29 Z1505 29),(R (R Z7421 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2532 49),Z4330⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4556,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z617 u80 80),Z5974,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1627 u16 16),(R (R Z7444 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u113 Z2602 113)⟩,⟨⟨Z176,(R Z4916 u112 112),Z176,Z176⟩,⟨(R u84 Z1026 84),(R (R Z6302 u16 16) u80 80),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1848,Z7558,Z1848,Z1848⟩,(R u126 Z2979 126)⟩,⟨⟨Z334,(R (R Z5214 u39 39) u103 103),Z334,Z334⟩,⟨Z1192,Z6690,Z1192,Z1192⟩,Z2136,Z3434⟩,⟨⟨Z503,(R (R (R Z5561 u39 39) u103 103) u112 112),Z503,Z503⟩,⟨Z1380,Z7204,Z1380,Z1380⟩,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3794⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4744,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z724,Z6050,Z724,Z724⟩,⟨Z1736,(R (R Z7472 u16 16) u80 80),Z1736,Z1736⟩,(R u113 Z2713 113)⟩,⟨⟨(R u65 Z226 65),(R Z5001 u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1042,Z6378,Z1042,Z1042⟩,Z1864,(R u124 Z3035 124)⟩,⟨⟨Z365,(R (R Z5285 u39 39) u103 103),Z365,Z365⟩,⟨(R u56 Z1216 56),(R (R Z6935 u16 16) u80 80),(R u56 Z1216 56),(R u56 Z1216 56)⟩,Z2186,Z3505⟩,⟨⟨Z533,(R Z5638 u112 112),Z533,Z533⟩,⟨(R (R Z1437 u20 20) u60 60),Z7310,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R u49 Z2494 49),Z3866⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4802 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z906 u20 20),Z6122,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1799,Z7501,Z1799,Z1799⟩,(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,⟨⟨Z277,(R Z5046 u127 127),Z277,Z277⟩,⟨Z1116,Z6466,Z1116,Z1116⟩,Z1954,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨Z402,(R Z5438 u112 112),Z402,Z402⟩,⟨(R u93 Z1293 93),Z7054,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R Z2237 u111 111),Z3589⟩,⟨⟨Z559,(R (R (R (R Z5727 u39 39) u96 96) u103 103) u112 112),Z559,Z559⟩,⟨(R u93 Z1486 93),(R (R Z7406 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2518 113),Z4012⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4849 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z967 84),Z6210,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1826,Z7524,Z1826,Z1826⟩,(R u49 Z2895 49)⟩,⟨⟨Z297,(R Z5122 u112 112),Z297,Z297⟩,⟨Z1147,Z6570,Z1147,Z1147⟩,Z2045,Z3337⟩,⟨⟨Z472,(R (R Z5502 u112 112) u127 127),Z472,Z472⟩,⟨Z1349,Z7086,Z1349,Z1349⟩,(R u124 Z2271 124),Z3641⟩,⟨⟨(R Z586 u16 16),(R Z5797 u112 112),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1532 93),(R (R Z7426 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2553 113),(R (R Z4338 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4383,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z594,(R (R (R Z5818 u39 39) u103 103) u112 112),Z594,Z594⟩,⟨Z1553,(R (R Z7431 u16 16) u80 80),Z1553,Z1553⟩,(R u113 Z2558 113)⟩,⟨⟨Z148,(R Z4867 u127 127),Z148,Z148⟩,⟨Z988,Z6246,Z988,Z988⟩,⟨Z1831,Z7533,Z1831,Z1831⟩,Z2946⟩,⟨⟨Z305,Z5150,Z305,Z305⟩,⟨Z1160,Z6594,Z1160,Z1160⟩,Z2069,Z3359⟩,⟨⟨Z488,(R (R Z5524 u39 39) u103 103),Z488,Z488⟩,⟨Z1356,(R (R Z7188 u16 16) u80 80),Z1356,Z1356⟩,(R u124 Z2282 124),Z3649⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4630 u39 39) u103 103) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z671,Z5998,Z671,Z671⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z7455 u16 16) u80 80),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,(R u113 Z2613 113)⟩,⟨⟨(R u84 Z181 84),(R Z4961 u112 112),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1031 84),(R (R Z6322 u16 16) u80 80),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1853,Z7733,Z1853,Z1853⟩,(R u126 Z2989 126)⟩,⟨⟨(R Z349 u103 103),(R (R Z5239 u39 39) u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1198,(R (R Z6782 u16 16) u80 80),Z1198,Z1198⟩,Z2170,Z3460⟩,⟨⟨Z508,(R Z5593 u112 112),Z508,Z508⟩,⟨Z1407,(R (R Z7294 u16 16) u80 80),Z1407,Z1407⟩,(R u109 Z2364 109),Z3829⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4760 u39 39) u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z773 u80 80) u111 111),Z6070,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1756,(R (R Z7484 u16 16) u80 80),Z1756,Z1756⟩,Z2744⟩,⟨⟨Z247,(R (R Z5007 u96 96) u112 112),Z247,Z247⟩,⟨(R u93 Z1077 93),Z6414,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z1869,(R u128 (R u124 Z3084 124) 128)⟩,⟨⟨Z382,(R Z5298 u112 112),Z382,Z382⟩,⟨Z1230,Z6949,Z1230,Z1230⟩,Z2197,Z3531⟩,⟨⟨Z543,(R Z5679 u127 127),Z543,Z543⟩,⟨(R u124 Z1449 124),Z7317,(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u113 Z2507 113),Z3973⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4815 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z922 84),Z6142,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1814 u103 103),Z7507,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u56 Z2841 56)⟩,⟨⟨Z286,Z5089,Z286,Z286⟩,⟨Z1128,Z6498,Z1128,Z1128⟩,Z1963,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5456 u39 39) u96 96) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1318,(R (R Z7072 u16 16) u80 80),Z1318,Z1318⟩,Z2243,Z3613⟩,⟨⟨Z564,(R (R Z5738 u96 96) u112 112),Z564,Z564⟩,⟨(R u93 Z1493 93),(R (R Z7412 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2524 49),(R Z4030 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4392 u39 39) u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z607,(R (R (R (R Z5831 u39 39) u103 103) u112 112) u127 127),Z607,Z607⟩,⟨(R u29 Z1557 29),(R (R Z7436 u16 16) u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2578 49)⟩,⟨⟨(R Z164 u20 20),(R Z4875 u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1019 84),Z6266,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1835,Z7546,Z1835,Z1835⟩,(R Z2970 u60 60)⟩,⟨⟨(R Z322 u39 39),(R (R (R Z5171 u39 39) u103 103) u127 127),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1172,Z6622,Z1172,Z1172⟩,(R (R (R Z2081 u103 103) u112 112) u120 120),Z3382⟩,⟨⟨Z496,(R (R Z5537 u96 96) u112 112),Z496,Z496⟩,⟨Z1360,(R (R Z7194 u16 16) u80 80),Z1360,Z1360⟩,(R Z2290 u112 112),Z3756⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4736,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z714,Z6018,Z714,Z714⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7461 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2626⟩,⟨⟨Z185,Z4981,Z185,Z185⟩,⟨(R u84 Z1035 84),(R (R Z6342 u16 16) u80 80),(R u84 Z1035 84),(R u84 Z1035 84)⟩,Z1857,Z3015⟩,⟨⟨Z353,(R (R Z5263 u96 96) u112 112),Z353,Z353⟩,⟨Z1203,Z6840,Z1203,Z1203⟩,Z2177,Z3493⟩,⟨⟨Z512,Z5608,Z512,Z512⟩,⟨Z1411,(R (R Z7299 u16 16) u80 80),Z1411,Z1411⟩,(R u47 (R u45 Z2386 45) 47),Z3843⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4770,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z6090,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1762,Z7491,Z1762,Z1762⟩,Z2770⟩,⟨⟨Z262,Z5015,Z262,Z262⟩,⟨Z1095,Z6434,Z1095,Z1095⟩,(R Z1920 u103 103),(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨Z389,Z5421,Z389,Z389⟩,⟨Z1254,Z6953,Z1254,Z1254⟩,Z2217,Z3547⟩,⟨⟨Z547,(R (R Z5701 u112 112) u127 127),Z547,Z547⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R Z7399 u16 16) u80 80),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,(R u113 Z2511 113),Z3990⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4819,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z928,(R (R Z6174 u16 16) u80 80),Z928,Z928⟩,⟨Z1819,Z7513,Z1819,Z1819⟩,(R u56 Z2850 56)⟩,⟨⟨Z290,(R Z5097 u112 112),Z290,Z290⟩,⟨Z1137,Z6534,Z1137,Z1137⟩,Z1969,Z3320⟩,⟨⟨(R u65 Z441 65),Z5474,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1325,(R (R Z7077 u16 16) u80 80),Z1325,Z1325⟩,Z2251,Z3617⟩,⟨⟨Z573,(R Z5760 u127 127),Z573,Z573⟩,⟨(R u29 Z1501 29),(R (R Z7417 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2529 49),Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4534 u96 96) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z614 u80 80),Z5958,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z7440 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2589 49)⟩,⟨⟨Z172,(R (R (R Z4882 u39 39) u103 103) u127 127),Z172,Z172⟩,⟨(R u84 Z1023 84),Z6286,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1845,Z7553,Z1845,Z1845⟩,(R u124 Z2975 124)⟩,⟨⟨Z329,(R Z5182 u127 127),Z329,Z329⟩,⟨Z1183,Z6658,Z1183,Z1183⟩,(R u109 Z2116 109),Z3417⟩,⟨⟨Z500,(R Z5558 u127 127),Z500,Z500⟩,⟨Z1369,(R (R Z7200 u16 16) u80 80),Z1369,Z1369⟩,(R u109 Z2322 109),Z3764⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4741,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z720 u80 80),Z6038,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1723,(R (R Z7465 u16 16) u80 80),Z1723,Z1723⟩,(R u124 (R u84 Z2674 84) 124)⟩,⟨⟨Z194,Z4992,Z194,Z194⟩,⟨(R u84 Z1039 84),Z6362,(R u84 Z1039 84),(R u84 Z1039 84)⟩,Z1861,(R u124 Z3029 124)⟩,⟨⟨Z359,(R Z5276 u127 127),Z359,Z359⟩,⟨(R u56 Z1210 56),Z6903,(R u56 Z1210 56),(R u56 Z1210 56)⟩,Z2183,Z3500⟩,⟨⟨Z522,(R (R (R Z5627 u39 39) u103 103) u112 112),Z522,Z522⟩,⟨Z1416,Z7307,Z1416,Z1416⟩,(R (R (R Z2461 u16 16) u46 46) u64 64),Z3850⟩⟩,⟨⟨⟨Z88,(R Z4783 u127 127),Z88,Z88⟩,⟨Z883,(R (R Z6110 u16 16) u80 80),Z883,Z883⟩,⟨(R Z1788 u39 39),Z7496,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R Z2783 u120 120)⟩,⟨⟨Z270,(R (R (R Z5035 u39 39) u103 103) u127 127),Z270,Z270⟩,⟨Z1111,Z6454,Z1111,Z1111⟩,Z1943,(R u124 Z3094 124)⟩,⟨⟨Z398,Z5433,Z398,Z398⟩,⟨(R u93 Z1286 93),Z6957,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2230,Z3581⟩,⟨⟨Z555,(R (R (R Z5717 u39 39) u96 96) u103 103),Z555,Z555⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z7403 u16 16) u80 80),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u113 Z2515 113),Z3996⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4840,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z958 u20 20),Z6194,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1823,Z7519,Z1823,Z1823⟩,(R u56 Z2859 56)⟩,⟨⟨Z294,(R Z5114 u127 127),Z294,Z294⟩,⟨Z1144,Z6554,Z1144,Z1144⟩,Z2030,Z3327⟩,⟨⟨Z459,(R (R (R Z5487 u39 39) u103 103) u127 127),Z459,Z459⟩,⟨Z1343,Z7083,Z1343,Z1343⟩,(R Z2266 u60 60),Z3632⟩,⟨⟨Z580,Z5768,Z580,Z580⟩,⟨(R u29 Z1506 29),(R (R Z7423 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2549 113),Z4332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4557 u39 39) u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z5978,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1628 u64 64),(R (R Z7445 u16 16) u80 80),(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u113 Z2603 113)⟩,⟨⟨(R u84 Z177 84),(R Z4920 u127 127),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1027 84),(R (R Z6306 u16 16) u80 80),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1849,Z7559,Z1849,Z1849⟩,(R u126 (R u124 Z2983 124) 126)⟩,⟨⟨Z340,(R Z5217 u112 112),Z340,Z340⟩,⟨Z1193,Z6694,Z1193,Z1193⟩,Z2150,Z3451⟩,⟨⟨Z504,(R (R (R Z5565 u39 39) u103 103) u127 127),Z504,Z504⟩,⟨Z1383,Z7206,Z1383,Z1383⟩,(R u109 Z2360 109),Z3797⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4745,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z745 u13 13) u16 16),Z6054,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1749,(R (R Z7475 u16 16) u80 80),Z1749,Z1749⟩,(R u113 Z2714 113)⟩,⟨⟨(R u65 Z227 65),(R Z5002 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1044 29),Z6386,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1865,(R u128 (R u124 Z3079 124) 128)⟩,⟨⟨Z366,(R (R (R Z5287 u39 39) u103 103) u112 112),Z366,Z366⟩,⟨(R u56 Z1217 56),(R (R Z6944 u16 16) u80 80),(R u56 Z1217 56),(R u56 Z1217 56)⟩,Z2187,Z3506⟩,⟨⟨Z536,(R (R Z5646 u112 112) u127 127),Z536,Z536⟩,⟨(R u84 Z1441 84),Z7311,(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u49 Z2496 49),Z3868⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4803,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z907 u20 20),Z6126,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1800,Z7502,Z1800,Z1800⟩,(R (R Z2835 u120 120) u127 127)⟩,⟨⟨Z281,(R (R Z5050 u112 112) u127 127),Z281,Z281⟩,⟨Z1117,Z6470,Z1117,Z1117⟩,Z1956,(R u124 Z3098 124)⟩,⟨⟨(R Z403 u80 80),(R Z5442 u127 127),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1304,(R (R Z7068 u16 16) u80 80),Z1304,Z1304⟩,(R Z2238 u111 111),Z3591⟩,⟨⟨Z560,(R (R (R (R Z5731 u39 39) u96 96) u103 103) u127 127),Z560,Z560⟩,⟨(R u93 Z1487 93),(R (R Z7407 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2519 113),Z4013⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4851 u39 39) u96 96) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z968 84),Z6218,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1827,Z7525,Z1827,Z1827⟩,(R (R Z2916 u41 41) u61 61)⟩,⟨⟨Z298,(R Z5133 u112 112),Z298,Z298⟩,⟨Z1148,Z6574,Z1148,Z1148⟩,(R u56 Z2046 56),Z3339⟩,⟨⟨Z475,(R (R Z5513 u39 39) u103 103),Z475,Z475⟩,⟨Z1350,Z7088,Z1350,Z1350⟩,Z2272,Z3642⟩,⟨⟨(R Z588 u16 16),(R Z5801 u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z7427 u16 16) u80 80),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u113 Z2554 113),(R (R Z4340 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4384,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z595,(R (R (R Z5822 u39 39) u103 103) u127 127),Z595,Z595⟩,⟨(R u29 Z1554 29),(R (R Z7432 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2575⟩,⟨⟨Z159,(R (R Z4868 u39 39) u103 103),Z159,Z159⟩,⟨(R u84 Z1016 84),Z6254,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1832,Z7534,Z1832,Z1832⟩,(R (R Z2967 u60 60) u62 62)⟩,⟨⟨Z308,(R Z5156 u127 127),Z308,Z308⟩,⟨Z1165,Z6602,Z1165,Z1165⟩,(R (R (R Z2077 u103 103) u112 112) u120 120),Z3373⟩,⟨⟨Z489,(R Z5527 u112 112),Z489,Z489⟩,⟨Z1357,(R (R Z7189 u16 16) u80 80),Z1357,Z1357⟩,Z2283,Z3651⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4632 u39 39) u103 103) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z692 u13 13) u16 16),Z6002,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7456 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2614 113)⟩,⟨⟨Z182,(R Z4965 u127 127),Z182,Z182⟩,⟨(R u84 Z1032 84),(R (R Z6326 u16 16) u80 80),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1854,Z7741,Z1854,Z1854⟩,(R u126 Z2990 126)⟩,⟨⟨(R Z350 u103 103),(R Z5242 u112 112),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1199,(R (R Z6785 u16 16) u80 80),Z1199,Z1199⟩,Z2171,Z3488⟩,⟨⟨Z509,(R Z5597 u127 127),Z509,Z509⟩,⟨Z1408,(R (R Z7295 u16 16) u80 80),Z1408,Z1408⟩,(R u126 (R u109 Z2365 109) 126),Z3830⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4763 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z774 u80 80) u111 111),Z6074,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1759,(R (R Z7486 u16 16) u80 80),Z1759,Z1759⟩,(R u56 Z2750 56)⟩,⟨⟨Z255,(R (R Z5011 u96 96) u127 127),Z255,Z255⟩,⟨(R u93 Z1082 93),Z6418,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1870,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨Z383,(R Z5302 u127 127),Z383,Z383⟩,⟨(R u84 Z1233 84),Z6950,(R u84 Z1233 84),(R u84 Z1233 84)⟩,Z2198,Z3534⟩,⟨⟨Z544,(R (R (R Z5682 u39 39) u103 103) u112 112),Z544,Z544⟩,⟨(R u84 Z1453 84),Z7318,(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u113 Z2508 113),Z3975⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4816,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z923 84),Z6146,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1815,Z7509,Z1815,Z1815⟩,(R u56 Z2843 56)⟩,⟨⟨Z287,Z5092,Z287,Z287⟩,⟨Z1131,Z6502,Z1131,Z1131⟩,Z1965,Z3317⟩,⟨⟨(R (R Z429 u13 13) u41 41),(R (R Z5459 u96 96) u112 112),(R (R Z429 u13 13) u41 41),(R (R Z429 u13 13) u41 41)⟩,⟨Z1321,(R (R Z7073 u16 16) u80 80),Z1321,Z1321⟩,Z2246,Z3614⟩,⟨⟨Z565,(R (R (R Z5746 u96 96) u112 112) u127 127),Z565,Z565⟩,⟨(R u93 Z1494 93),(R (R Z7413 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2525 49),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4432,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z611,(R (R Z5846 u112 112) u127 127),Z611,Z611⟩,⟨(R u29 Z1564 29),(R (R Z7437 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2579 49)⟩,⟨⟨(R Z165 u20 20),(R (R Z4876 u39 39) u103 103),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1020 84),Z6270,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1836,Z7547,Z1836,Z1836⟩,(R Z2971 u62 62)⟩,⟨⟨(R Z323 u39 39),(R Z5173 u112 112),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1177,Z6630,Z1177,Z1177⟩,(R (R Z2082 u112 112) u120 120),Z3384⟩,⟨⟨Z497,(R (R Z5541 u96 96) u127 127),Z497,Z497⟩,⟨Z1362,(R (R Z7195 u16 16) u80 80),Z1362,Z1362⟩,(R u109 Z2314 109),Z3759⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4737,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z715,Z6022,Z715,Z715⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7462 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2628⟩,⟨⟨(R u84 Z186 84),(R (R Z4983 u39 39) u103 103),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1036 84),Z6350,(R u84 Z1036 84),(R u84 Z1036 84)⟩,Z1858,Z3019⟩,⟨⟨Z354,(R (R Z5267 u96 96) u127 127),Z354,Z354⟩,⟨Z1204,Z6848,Z1204,Z1204⟩,Z2178,Z3495⟩,⟨⟨Z513,Z5610,Z513,Z513⟩,⟨Z1412,(R (R Z7301 u16 16) u80 80),Z1412,Z1412⟩,(R u47 (R u45 Z2394 45) 47),Z3847⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4774,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z6094,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1763,Z7492,Z1763,Z1763⟩,(R u126 Z2777 126)⟩,⟨⟨Z263,(R (R Z5029 u39 39) u103 103),Z263,Z263⟩,⟨Z1102,Z6438,Z1102,Z1102⟩,Z1924,(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨Z391,(R (R Z5423 u39 39) u103 103),Z391,Z391⟩,⟨(R u29 Z1255 29),Z6954,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2223,Z3564⟩,⟨⟨Z548,(R (R (R Z5709 u39 39) u96 96) u103 103),Z548,Z548⟩,⟨(R u29 Z1468 29),(R (R Z7400 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2512 113),Z3991⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4820,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z934,Z6178,Z934,Z934⟩,⟨Z1820,Z7515,Z1820,Z1820⟩,(R u56 Z2852 56)⟩,⟨⟨Z291,(R Z5101 u127 127),Z291,Z291⟩,⟨Z1139,Z6538,Z1139,Z1139⟩,Z1971,Z3324⟩,⟨⟨(R u65 Z446 65),(R Z5476 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1327,(R (R Z7078 u16 16) u80 80),Z1327,Z1327⟩,Z2253,Z3618⟩,⟨⟨Z574,(R (R Z5762 u39 39) u103 103),Z574,Z574⟩,⟨(R u29 Z1502 29),(R (R Z7418 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2530 49),Z4316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4536 u96 96) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z615,Z5962,Z615,Z615⟩,⟨(R u93 Z1591 93),(R (R Z7441 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2590 49)⟩,⟨⟨(R u84 Z173 84),(R Z4888 u127 127),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1024 84),(R (R Z6294 u16 16) u80 80),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1846,Z7554,Z1846,Z1846⟩,(R u124 Z2976 124)⟩,⟨⟨Z331,(R (R Z5186 u112 112) u127 127),Z331,Z331⟩,⟨Z1184,Z6662,Z1184,Z1184⟩,(R u109 Z2121 109),Z3422⟩,⟨⟨Z501,(R (R Z5559 u39 39) u103 103),Z501,Z501⟩,⟨Z1370,Z7202,Z1370,Z1370⟩,(R u109 Z2324 109),Z3765⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4742,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z721 u80 80),(R (R Z6042 u16 16) u80 80),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1734,(R (R Z7466 u16 16) u80 80),Z1734,Z1734⟩,Z2681⟩,⟨⟨(R u1 Z195 1),Z4996,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1040 84),Z6366,(R u84 Z1040 84),(R u84 Z1040 84)⟩,Z1862,(R u124 Z3033 124)⟩,⟨⟨Z360,(R Z5280 u112 112),Z360,Z360⟩,⟨(R u56 Z1211 56),(R (R Z6932 u16 16) u80 80),(R u56 Z1211 56),(R u56 Z1211 56)⟩,Z2184,Z3501⟩,⟨⟨Z524,(R (R (R Z5631 u39 39) u103 103) u127 127),Z524,Z524⟩,⟨Z1419,Z7308,Z1419,Z1419⟩,(R u49 Z2490 49),Z3854⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4799,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z904 u20 20),Z6114,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1789,Z7498,Z1789,Z1789⟩,Z2787⟩,⟨⟨Z275,(R Z5041 u127 127),Z275,Z275⟩,⟨Z1113,Z6458,Z1113,Z1113⟩,(R (R Z1948 u37 37) u46 46),(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨(R Z400 u80 80),Z5434,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u93 Z1287 93),Z7039,(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2235,Z3582⟩,⟨⟨Z556,(R (R Z5724 u96 96) u127 127),Z556,Z556⟩,⟨(R u93 Z1484 93),(R (R Z7404 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2516 113),(R Z4008 u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4843,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z959 u20 20),Z6198,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1824,Z7520,Z1824,Z1824⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨Z295,Z5117,Z295,Z295⟩,⟨Z1145,Z6558,Z1145,Z1145⟩,(R u56 Z2042 56),Z3328⟩,⟨⟨Z466,(R Z5494 u112 112),Z466,Z466⟩,⟨Z1345,Z7084,Z1345,Z1345⟩,(R Z2268 u60 60),Z3633⟩,⟨⟨Z581,(R (R (R Z5791 u39 39) u103 103) u112 112),Z581,Z581⟩,⟨(R u29 Z1508 29),(R (R Z7424 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2550 113),Z4334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4558 u39 39) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z5986,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7449 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2604 113)⟩,⟨⟨Z178,(R Z4932 u112 112),Z178,Z178⟩,⟨(R u84 Z1028 84),(R (R Z6310 u16 16) u80 80),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1850,Z7635,Z1850,Z1850⟩,(R u126 (R u124 Z2984 124) 126)⟩,⟨⟨Z343,(R Z5221 u127 127),Z343,Z343⟩,⟨Z1195,Z6729,Z1195,Z1195⟩,Z2151,Z3452⟩,⟨⟨Z505,(R Z5571 u127 127),Z505,Z505⟩,⟨Z1394,Z7209,Z1394,Z1394⟩,(R u126 (R u109 Z2361 109) 126),Z3799⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4750 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z767,Z6058,Z767,Z767⟩,⟨Z1751,(R (R Z7477 u16 16) u80 80),Z1751,Z1751⟩,(R u113 Z2719 113)⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5004 u39 39) u96 96) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1065,Z6390,Z1065,Z1065⟩,Z1866,(R u124 Z3081 124)⟩,⟨⟨Z369,(R (R (R Z5291 u39 39) u103 103) u127 127),Z369,Z369⟩,⟨(R u56 Z1221 56),Z6946,(R u56 Z1221 56),(R u56 Z1221 56)⟩,Z2188,Z3517⟩,⟨⟨Z539,(R (R Z5658 u96 96) u112 112),Z539,Z539⟩,⟨(R u124 Z1443 124),Z7313,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u49 Z2497 49),Z3875⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4804,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z908,Z6130,Z908,Z908⟩,⟨Z1811,Z7503,Z1811,Z1811⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z282,(R Z5068 u112 112),Z282,Z282⟩,⟨Z1118,Z6478,Z1118,Z1118⟩,Z1960,(R u124 Z3102 124)⟩,⟨⟨(R Z404 u80 80),(R Z5449 u112 112),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1307,(R (R Z7069 u16 16) u80 80),Z1307,Z1307⟩,(R Z2240 u111 111),Z3594⟩,⟨⟨Z561,(R Z5732 u96 96),Z561,Z561⟩,⟨(R u93 Z1489 93),(R (R Z7408 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2521 113),Z4016⟩⟩,⟨⟨⟨Z139,Z4859,Z139,Z139⟩,⟨(R u84 Z969 84),(R (R Z6234 u16 16) u80 80),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1828,Z7528,Z1828,Z1828⟩,(R u113 Z2921 113)⟩,⟨⟨Z299,(R Z5137 u127 127),Z299,Z299⟩,⟨Z1154,Z6578,Z1154,Z1154⟩,(R u56 Z2047 56),Z3351⟩,⟨⟨Z478,Z5514,Z478,Z478⟩,⟨Z1353,Z7089,Z1353,Z1353⟩,(R u124 Z2276 124),Z3644⟩,⟨⟨(R Z590 u16 16),(R Z5802 u112 112),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1534 93),(R (R Z7428 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2555 113),(R Z4380 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24656 ok24656)
