import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s38606 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277113) (lf 1107993268392067080) (lf 57349)) (node (lf 8707709976289488437388) (lf 13690830915) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323533) (lf 864785691690139692) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727060930637) (lf 90170355646472) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11476770955) (lf 3260777) (lf 7674593210272011567118) (lf 11476770955)) (node (lf 103366241173668) (lf 900814488306286608) (lf 103366241173668) (lf 103366241173668)) (node (lf 64327135043605) (lf 8265096203806836424750) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584161873) (lf 11812429844) (lf 7584161873) (lf 7584161873))) (node (node (lf 10256777044239291965458) (lf 864780749256523806) (lf 1044931881579905060) (lf 10256777044239291965458)) (node (lf 8389140541) (lf 94568603549726) (lf 8389140541) (lf 8389140541)) (node (lf 15101305045) (lf 138550679928886) (lf 15101305045) (lf 15101305045)) (node (lf 1112522164304265398) (lf 114361021718608) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 100617059360903) (lf 107214061289518) (lf 8707800059272789360708) (lf 100617059360903)) (node (lf 7822338331541218279556) (lf 7379508369780556333096) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906709733) (lf 1080976068271784012) (lf 15906709733) (lf 15906709733)) (node (lf 3326217) (lf 1108013062084804712) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204363) (lf 3227973) (lf 7305550241306580729868) (lf 1204363)) (node (lf 131403519221903) (lf 139648916504654) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232104501263) (lf 8265060173910305767468) (lf 52232104501263) (lf 52232104501263)) (node (lf 132507057823949) (lf 130852286480392) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 94567463469188) (lf 3252619) (lf 8560226076996030562318) (lf 94567463469188)) (node (lf 93696104730989123407855638) (lf 105558351282192) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038389123694614) (lf 7527136372163099492404) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1085498367650955440) (lf 16845766678) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12819095695) (lf 810740302842593320) (lf 9076734923155465437220) (lf 12819095695)) (node (lf 4362592303) (lf 100066161770526) (lf 4362592303) (lf 4362592303)) (node (lf 8523603999) (lf 954868679756595264) (lf 8523603999) (lf 8523603999)) (node (lf 1139548161054703836) (lf 114359611818040) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 57727112224777) (lf 878307492667850806) (lf 9076861061328427384936) (lf 57727112224777)) (node (lf 1646665) (lf 9371810772940340330536) (lf 1646665) (lf 1646665)) (node (lf 7986864231) (lf 9372081008709192351820) (lf 7986864231) (lf 7986864231)) (node (lf 3277079) (lf 882782497342062600) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074117765) (lf 3457359) (lf 96766418944012) (lf 11074117765)) (node (lf 132503030833321) (lf 1144037463741677664) (lf 132503030833321) (lf 132503030833321)) (node (lf 53331750412305) (lf 131952938975276) (lf 53331750412305) (lf 53331750412305)) (node (lf 69826572574799) (lf 85221546852364) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 81605370651179753903570950) (lf 3277185) (lf 882796790993436694) (lf 81605370651179753903570950)) (node (lf 1405154423445291048) (lf 131948912164880) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 761931) (lf 8855446060660679245876) (lf 761931) (lf 761931)) (node (lf 13724904574675183108148) (lf 138000521789476) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 29140078370853) (lf 11275624488) (lf 9076861025044543668262) (lf 29140078370853)) (node (lf 12819226783) (lf 8855355976573503766558) (lf 12819226783) (lf 12819226783)) (node (lf 942183) (lf 9371909865326282195008) (lf 942183) (lf 942183)) (node (lf 8523849793) (lf 1130531062973005892) (lf 8523849793) (lf 8523849793))) (node (node (lf 90068884478223274941366282) (lf 954868679756505152) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15638012103) (lf 1008898681950814248) (lf 15638012103) (lf 15638012103)) (node (lf 9076870068535266164902) (lf 123159530176596) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195173) (lf 114354578178056) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13356032135) (lf 3473755) (lf 96766552866830) (lf 13356032135)) (node (lf 12282388627) (lf 774706000279355408) (lf 12282388627) (lf 12282388627)) (node (lf 132505178579145) (lf 7896071250339426730030) (lf 132505178579145) (lf 132505178579145)) (node (lf 1144046262788374758) (lf 738675560569667598) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1225023080250851336) (lf 123156241842192) (lf 936857579513495574) (lf 1225023080250851336)) (node (lf 2056381) (lf 6346436652957855711262) (lf 2056381) (lf 2056381)) (node (lf 2056403) (lf 7896125297933001785398) (lf 2056403) (lf 2056403)) (node (lf 69826975162423) (lf 1044926383417786406) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 8412526037914533249156) (lf 1008900880973979692) (lf 1044949474571255888) (lf 8412526037914533249156)) (node (lf 1663171) (lf 9298167906335885885470) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 13422411848) (lf 1925315) (lf 1925315)) (node (lf 3252619) (lf 1130538759688732742) (lf 3252619) (lf 3252619))) (node (node (lf 97318390292645) (lf 963880284506996808) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928551710789) (lf 139649252048936) (lf 59928551710789) (lf 59928551710789)) (node (lf 1080992019110461640) (lf 138553498501216) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3506477) (lf 107763951239176) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 286727) (lf 3440955) (lf 1107994367903711240) (lf 286727)) (node (lf 11142112669538808283150) (lf 1144026463994478659) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8117504253868195217548) (lf 105564659515436) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 59930162339885) (lf 16845766664) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1155085) (lf 3244397) (lf 96766553161742) (lf 1155085)) (node (lf 1098981675319574692) (lf 1144008871808172048) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14295916741) (lf 9371909855430677545006) (lf 14295916741) (lf 14295916741)) (node (lf 132507192107185) (lf 138001997414420) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1269907) (lf 107212987547678) (lf 1107982276363206692) (lf 1269907)) (node (lf 499757) (lf 7895990176750040891422) (lf 499757) (lf 499757)) (node (lf 16980353237) (lf 8265042170506912530496) (lf 16980353237) (lf 16980353237)) (node (lf 1024123) (lf 129754184507500) (lf 1024123) (lf 1024123))) (node (node (lf 8486285992611741450374) (lf 11677491246) (lf 9076861041537218084932) (lf 8486285992611741450374)) (node (lf 1630279) (lf 7379517376979811090472) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 116561923440716) (lf 16443613413) (lf 16443613413)) (node (lf 3162383) (lf 1099008061853302892) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3162439) (lf 96766418649100) (lf 1597587)) (node (lf 8781505959783715651750) (lf 14362001475) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364644900102929465358) (lf 1008900880974069804) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057627309) (lf 698136016963354636) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 918828891447050372) (lf 3449251) (lf 9076734911060837531662) (lf 918828891447050372)) (node (lf 135802505322663) (lf 1144019866924613648) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568553951430) (lf 9371810779537410097204) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 111830139851395719213236274) (lf 138001997414422) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1843359) (lf 918826688060915747) (lf 1044931881714122790) (lf 1843359)) (node (lf 4228309023) (lf 864777995108745246) (lf 4228309023) (lf 4228309023)) (node (lf 17114587295) (lf 12885540928) (lf 17114587295) (lf 17114587295)) (node (lf 9335178535360133824700) (lf 129752774836280) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 128104984289447) (lf 1008913531129298998) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729796874311) (lf 8265042157312772997160) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798631) (lf 14362001486) (lf 7986798631) (lf 7986798631)) (node (lf 3391773) (lf 96766552817672) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3244369) (lf 1062946278478807052) (lf 1105927)) (node (lf 1080961229026328744) (lf 1135039058432458864) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 62128917192781) (lf 139649520484396) (lf 62128917192781) (lf 62128917192781)) (node (lf 61030076637231) (lf 891797947766325260) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 783713206178758790) (lf 92363473354768) (lf 1062940778772611094) (lf 783713206178758790)) (node (lf 499763) (lf 14227767312) (lf 499763) (lf 499763)) (node (lf 680011) (lf 131953475846196) (lf 680011) (lf 680011)) (node (lf 139104664461493) (lf 1044925283906158628) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 88255274414891845003001860) (lf 783720904101576748) (lf 127555160834104) (lf 88255274414891845003001860)) (node (lf 4362592313) (lf 1008893184392675358) (lf 4362592313) (lf 4362592313)) (node (lf 942147) (lf 9371954901322555981888) (lf 942147) (lf 942147)) (node (lf 8389533793) (lf 1130537660042870852) (lf 8389533793) (lf 8389533793))) (node (node (lf 15772016811) (lf 1080971125838446656) (lf 15772016811) (lf 15772016811)) (node (lf 15638077641) (lf 8855392010868080934952) (lf 15638077641) (lf 15638077641)) (node (lf 13282160193960349040712) (lf 138552693194836) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3326245) (lf 90163711868936) (lf 3326245) (lf 3326245)))) (node (node (node (lf 22541129293829) (lf 3408225) (lf 78069083848718) (lf 22541129293829)) (node (lf 31339638579237) (lf 86866653331472) (lf 31339638579237) (lf 31339638579237)) (node (lf 131955422757064) (lf 109962840309806) (lf 131955422757064) (lf 131955422757064)) (node (lf 1144046262788341934) (lf 96766553710606) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 115460667555987) (lf 1597456) (lf 1107994367903711254) (lf 115460667555987)) (node (lf 2056383) (lf 756691604051656734) (lf 2056383) (lf 2056383)) (node (lf 9224371956932425629850) (lf 12214452278) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 13798732086116386258998) (lf 1071947981182058534) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 25841275035655) (lf 1080971124496269356) (lf 891820483057057848) (lf 25841275035655)) (node (lf 55531042086981) (lf 139648580960286) (lf 55531042086981) (lf 55531042086981)) (node (lf 8929278100447367282850) (lf 8855446071655795523656) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326211) (lf 1130533262801600592) (lf 3326211) (lf 3326211))) (node (node (lf 97318390243469) (lf 13423370312) (lf 97318390243469) (lf 97318390243469)) (node (lf 59929625501773) (lf 9297942734051098345516) (lf 59929625501773) (lf 59929625501773)) (node (lf 1080992019110232232) (lf 139654083887216) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3506479) (lf 130853695766536) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 1107999865461932040) (lf 1138821)) (node (lf 11142328850567594819598) (lf 123158389325902) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8707854109071898083468) (lf 900814488709169196) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 110016382146554406048989228) (lf 138001863180296) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1140957189) (lf 3342703) (lf 1044931880103510030) (lf 1140957189)) (node (lf 31339772698647) (lf 1135002771930857488) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443416773) (lf 9371954891426951331886) (lf 16443416773) (lf 16443416773)) (node (lf 132507057856721) (lf 129752774836244) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 156136825651220) (lf 10603749406) (lf 1107975676205924388) (lf 156136825651220)) (node (lf 12953559213) (lf 9371729702649489375262) (lf 12953559213) (lf 12953559213)) (node (lf 6510338135) (lf 9371846814931498893376) (lf 6510338135) (lf 6510338135)) (node (lf 2089211) (lf 134152231018612) (lf 2089211) (lf 2089211))) (node (node (lf 31338833174565) (lf 98966985883700) (lf 9076734941847163109446) (lf 31338833174565)) (node (lf 98531217785703672605851654) (lf 100066832859176) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547813) (lf 9371909871923351961676) (lf 16443547813) (lf 16443547813)) (node (lf 3408145) (lf 1130538762238869612) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1409359877) (lf 3293511) (lf 6125057699778824273932) (lf 1409359877)) (node (lf 8781505959233624260750) (lf 15033720928) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523156041) (lf 8265096202707324796972) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127393965) (lf 137998104690700) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 25839664226315) (lf 3391869) (lf 936857579513495572) (lf 25839664226315)) (node (lf 135252212596902) (lf 13422362640) (lf 135252212596902) (lf 135252212596902)) (node (lf 1761481) (lf 8265060178308352278580) (lf 1761481) (lf 1761481)) (node (lf 16577880275) (lf 138004547862550) (lf 16577880275) (lf 16577880275))) (node (node (lf 319523) (lf 107213658636328) (lf 936839987327336486) (lf 319523)) (node (lf 8523341855) (lf 105563719991326) (lf 8523341855) (lf 8523341855)) (node (lf 15101321425) (lf 8265096213702441074752) (lf 15101321425) (lf 15101321425)) (node (lf 140204310388959) (lf 138005084799032) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1044931881915957412) (lf 1144014371850010678) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 44535120437257) (lf 9371846801737359360040) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 1135030259721961550) (lf 15638257863) (lf 15638257863)) (node (lf 3522845) (lf 1062927584632881160) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764803079) (lf 3539285) (lf 1062926485121597452) (lf 4764803079)) (node (lf 1466419) (lf 16912449603) (lf 1466419) (lf 1466419)) (node (lf 53331750363153) (lf 98967723868206) (lf 53331750363153) (lf 53331750363153)) (node (lf 110620845065368920025317422) (lf 1044920335097200652) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 95668115988614) (lf 105564055535632) (lf 107763951239190) (lf 95668115988614)) (node (lf 516139) (lf 15033171984) (lf 516139) (lf 516139)) (node (lf 1810635) (lf 8265006136212335362102) (lf 1810635) (lf 1810635)) (node (lf 1135041812513980596) (lf 138000521805862) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 99517145063557) (lf 878307491996762156) (lf 135251742343224) (lf 99517145063557)) (node (lf 12953559217) (lf 8265096195010743402526) (lf 12953559217) (lf 12953559217)) (node (lf 1990885) (lf 9372081002112122585152) (lf 1990885) (lf 1990885)) (node (lf 1729451534465237088) (lf 1130517868967493702) (lf 1729451534465237088) (lf 1729451534465237088))) (node (node (lf 59926403964965) (lf 13087801408) (lf 59926403964965) (lf 59926403964965)) (node (lf 7181279307) (lf 8855446054063609479208) (lf 7181279307) (lf 7181279307)) (node (lf 13282160193960348811304) (lf 9298167937122211463254) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3260711) (lf 1062939679260966920) (lf 3260711) (lf 3260711)))) (node (node (node (lf 79791760605864921497911300) (lf 3539297) (lf 1107963581577740302) (lf 79791760605864921497911300)) (node (lf 64325255864357) (lf 900812289282998288) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839167571) (lf 8265060175009817395246) (lf 5839167571) (lf 5839167571)) (node (lf 7584211053) (lf 936833944174329870) (lf 7584211053) (lf 7584211053))) (node (node (lf 5704687637) (lf 756694358199435294) (lf 747687701855387684) (lf 5704687637)) (node (lf 1400987) (lf 6420241643651337650206) (lf 1400987) (lf 1400987)) (node (lf 8389402717) (lf 117659958689846) (lf 8389402717) (lf 8389402717)) (node (lf 140204310421687) (lf 1130538757541249062) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 88858040197222780681601030) (lf 1135001675037114412) (lf 1044943972181000248) (lf 88858040197222780681601030)) (node (lf 97926681115941660810297348) (lf 774711500119310376) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 131954818023496) (lf 7047258181) (lf 7047258181)) (node (lf 3482023) (lf 1130537660848177232) (lf 3482023) (lf 3482023))) (node (node (lf 130304007577741) (lf 112161125417036) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114947084) (lf 8264952087519248678956) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960235) (lf 129752774959212) (lf 16040960235) (lf 16040960235)) (node (lf 3473717) (lf 114354578456584) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1138823) (lf 3506497) (lf 6051171644292049518604) (lf 1138823)) (node (lf 105015240155303) (lf 1335374) (lf 105015240155303) (lf 105015240155303)) (node (lf 61028331806735) (lf 9371846803936382615596) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127639757) (lf 127553751547912) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5167751181) (lf 3178869) (lf 936826793187803150) (lf 5167751181)) (node (lf 65424633258023) (lf 12080021520) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426780905495) (lf 9372080992216517935150) (lf 65426780905495) (lf 65426780905495)) (node (lf 1085498367919587536) (lf 138005219033108) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1288063580368977934) (lf 774711505823563816) (lf 8560226089090658467876) (lf 1288063580368977934)) (node (lf 16980091053) (lf 8264952079822667284510) (lf 16980091053) (lf 16980091053)) (node (lf 6376054863) (lf 8265060184905422045248) (lf 6376054863) (lf 6376054863)) (node (lf 8389566573) (lf 107762541953080) (lf 8389566573) (lf 8389566573))) (node (node (lf 57728185999399) (lf 1008913530995081268) (lf 8707908152260916215888) (lf 57728185999399)) (node (lf 963880284776317062) (lf 7896071247040891846696) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449944167) (lf 9371954907919625748556) (lf 7449944167) (lf 7449944167)) (node (lf 3178773) (lf 1130538762775740532) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630618117) (lf 3457357) (lf 8560027917512914272268) (lf 4630618117)) (node (lf 106114751783081) (lf 1135030262339436640) (lf 106114751783081) (lf 106114751783081)) (node (lf 53331750412361) (lf 8855446056262632734764) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298240007368015970476) (lf 1130494775330652172) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 43433863553039) (lf 3359103) (lf 96768029392918) (lf 43433863553039)) (node (lf 31339772813353) (lf 1080976068271767568) (lf 31339772813353) (lf 31339772813353)) (node (lf 1843401) (lf 12080234548) (lf 1843401) (lf 1843401)) (node (lf 68727329415253) (lf 138005219033110) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1368227) (lf 1008898681950724136) (lf 1098969576328593446) (lf 1368227)) (node (lf 17114341567) (lf 918821190637289502) (lf 17114341567) (lf 17114341567)) (node (lf 843877) (lf 8265105220901695832128) (lf 843877) (lf 843877)) (node (lf 1148555359906676926) (lf 1130512371275055172) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1400875) (lf 918841539252813888) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 8855355982071061905448) (lf 13490512069) (lf 13490512069)) (node (lf 16040911015) (lf 17046683726) (lf 16040911015) (lf 16040911015)) (node (lf 3473695) (lf 127550328307720) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764917767) (lf 3539287) (lf 8560181039900245147660) (lf 4764917767)) (node (lf 7717969971) (lf 17047249022) (lf 7717969971) (lf 7717969971)) (node (lf 101553901283135817486237712) (lf 7379562416274619760686) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507192058031) (lf 1071941932861472780) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 44531361898505) (lf 109962102112272) (lf 108856349229078) (lf 44531361898505)) (node (lf 1564861) (lf 1144046255204073488) (lf 1564861) (lf 1564861)) (node (lf 1827019) (lf 8265042165009354391606) (lf 1827019) (lf 1827019)) (node (lf 2023543) (lf 1130511269750145062) (lf 2023543) (lf 2023543))) (node (node (lf 125905692565637) (lf 94568939372588) (lf 936857585956028486) (lf 125905692565637)) (node (lf 614467) (lf 9298122870339612098590) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 112163608428616) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 1130533262130511942) (lf 3187075) (lf 3187075))) (node (node (lf 11068532865973856059428) (lf 918844286085726280) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15772262603) (lf 131952670539816) (lf 15772262603) (lf 15772262603)) (node (lf 132506789388489) (lf 139652339056726) (lf 132506789388489) (lf 132506789388489)) (node (lf 3326251) (lf 936839987327189000) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1138699) (lf 3342691) (lf 7674584203072756809742) (lf 1138699)) (node (lf 93091568025198314593337380) (lf 1008898681950502928) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309182611) (lf 1080959575597367342) (lf 16309182611) (lf 16309182611)) (node (lf 7584211025) (lf 1130533258372415502) (lf 7584211025) (lf 7584211025))) (node (node (lf 47832446984211) (lf 783715955963707422) (lf 96768029556772) (lf 47832446984211)) (node (lf 1548349) (lf 7527046288075924013086) (lf 1548349) (lf 1548349)) (node (lf 761941) (lf 123157516910646) (lf 761941) (lf 761941)) (node (lf 135805189939383) (lf 107763951951940) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 100617059377319) (lf 864786796906020910) (lf 8560181070686570725444) (lf 100617059377319)) (node (lf 112713432342661) (lf 7527055300772736909352) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693605) (lf 139651399532616) (lf 7315693605) (lf 7315693605)) (node (lf 3178761) (lf 1130533264412213352) (lf 3178761) (lf 3178761))) (node (node (lf 8707709976289488486564) (lf 1080976071694614604) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886871693) (lf 819749695416352812) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224444023324234301610) (lf 85221680726024) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3473719) (lf 891820483057057800) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 155653) (lf 3309881) (lf 936857579513495560) (lf 155653)) (node (lf 1433647) (lf 13691805772) (lf 1433647) (lf 1433647)) (node (lf 130306960629957) (lf 7822284272944942678060) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930605) (lf 91269867290632) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624254603) (lf 3309929) (lf 8560036925811680657422) (lf 13624254603)) (node (lf 1098981675319574692) (lf 94563234840592) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12544308438262509879364) (lf 116559910174766) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13577312605488510992464) (lf 16844783636) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10256777044238822162438) (lf 864777994370547742) (lf 1062946280089419812) (lf 10256777044238822162438)) (node (lf 4094074925) (lf 9371720695450234617886) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 139650191573046) (lf 15101305037) (lf 15101305037)) (node (lf 1144050110474928310) (lf 138002669371472) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 127005875364007) (lf 1008901984982138926) (lf 9002947964452679057476) (lf 127005875364007)) (node (lf 8412634141899923931268) (lf 7527082322370501181480) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 13690847308) (lf 16443580645) (lf 16443580645)) (node (lf 3358987) (lf 1130538761970434152) (lf 3358987) (lf 3358987)))) (node (node (node (lf 1335435) (lf 3260741) (lf 7674485122781442850828) (lf 1335435)) (node (lf 96218744414351) (lf 14227767363) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028197523471) (lf 112161729380396) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057823917) (lf 138004682096648) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 112159649513604) (lf 3277175) (lf 8707800029585975410702) (lf 112159649513604)) (node (lf 93696104703966975552176150) (lf 1008911876090232848) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14430134471) (lf 8265006135112823734324) (lf 14430134471) (lf 14430134471)) (node (lf 1085497268139327664) (lf 16844783638) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14966579343) (lf 864783498371137576) (lf 9076861023945032040484) (lf 14966579343)) (node (lf 4362592287) (lf 9371765731446508404766) (lf 4362592287) (lf 4362592287)) (node (lf 17114603743) (lf 963875879145553984) (lf 17114603743) (lf 17114603743)) (node (lf 1139548161054703804) (lf 138002668585016) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 57728185999369) (lf 900827140072210486) (lf 9076870070726705397868) (lf 57728185999369)) (node (lf 44535120453701) (lf 7527172394363048755240) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927751) (lf 14227767374) (lf 7449927751) (lf 7449927751)) (node (lf 3293463) (lf 936825693675814920) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221601413) (lf 3539279) (lf 891809492638416908) (lf 13221601413)) (node (lf 132504104607917) (lf 16107462768) (lf 132504104607917) (lf 132504104607917)) (node (lf 62127843434513) (lf 9298239971626505338924) (lf 62127843434513) (lf 62127843434513)) (node (lf 69826572574767) (lf 137998104985612) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 81605370723237347941498886) (lf 89620801110032) (lf 891803990382395414) (lf 81605370723237347941498886)) (node (lf 1405158271937331240) (lf 638992) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1007709) (lf 123157382692916) (lf 1007709) (lf 1007709)) (node (lf 139104664576213) (lf 90170355810340) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 55528894308389) (lf 13087604776) (lf 107763951239224) (lf 55528894308389)) (node (lf 17114325167) (lf 112160789856286) (lf 17114325167) (lf 17114325167)) (node (lf 843843) (lf 8855446067257749012544) (lf 843843) (lf 843843)) (node (lf 8523751521) (lf 1062957274601717828) (lf 8523751521) (lf 8523751521))) (node (node (lf 11745468587) (lf 1008911880586788928) (lf 11745468587) (lf 11745468587)) (node (lf 14027399365) (lf 1080956277062484008) (lf 14027399365) (lf 14027399365)) (node (lf 1908841) (lf 9298167936022699835476) (lf 1908841) (lf 1908841)) (node (lf 3227941) (lf 127550328324104) (lf 3227941) (lf 3227941)))) (node (node (node (lf 108862792384647) (lf 3539291) (lf 936826793187508238) (lf 108862792384647)) (node (lf 16308953267) (lf 864777994168942608) (lf 16308953267) (lf 16308953267)) (node (lf 132506252353741) (lf 8265006131814288850990) (lf 132506252353741) (lf 132506252353741)) (node (lf 9372026984762366017710) (lf 747682759824424974) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1225023080250834952) (lf 131954482479120) (lf 1044943972181000214) (lf 1225023080250834952)) (node (lf 1564851) (lf 6420223629252828135454) (lf 1564851) (lf 1564851)) (node (lf 1728667) (lf 8265060179407863906358) (lf 1728667) (lf 1728667)) (node (lf 69826975031351) (lf 1130531060959739942) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8412526040113556504708) (lf 1008913530458210348) (lf 1098992670099800144) (lf 8412526040113556504708)) (node (lf 1728707) (lf 9371954882630858309662) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 1144024264971239496) (lf 1925283) (lf 1925283)) (node (lf 3260675) (lf 1044949473161969744) (lf 3260675) (lf 3260675))) (node (node (lf 97318390292621) (lf 1080973874818842696) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 9372080988917983051816) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080992019110461608) (lf 139653010145376) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3359023) (lf 108863462883336) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 548871) (lf 3473723) (lf 1044949469739221000) (lf 548871)) (node (lf 11142328850567594852390) (lf 1144026468625399884) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8707800064226900869260) (lf 9298023798844391161900) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68726792233005) (lf 10402332680) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1140957195) (lf 3162479) (lf 882802293517877262) (lf 1140957195)) (node (lf 134153036538020) (lf 900815587817930768) (lf 134153036538020) (lf 134153036538020)) (node (lf 16443416787) (lf 8855446057362144362542) (lf 16443416787) (lf 16443416787)) (node (lf 132507192074449) (lf 138002668584980) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1269899) (lf 1008895937332641822) (lf 936838887815708708) (lf 1269899)) (node (lf 8389107757) (lf 8264925058224903012382) (lf 8389107757) (lf 8389107757)) (node (lf 16980353229) (lf 8855337980866691924032) (lf 16980353229) (lf 16980353229)) (node (lf 1040507) (lf 138004548419692) (lf 1040507) (lf 1040507))) (node (node (lf 8486322021408760414342) (lf 13087653934) (lf 8560226107782356140102) (lf 8486322021408760414342)) (node (lf 47834058006599) (lf 7527091329569755938856) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676933) (lf 8265105227498765598796) (lf 15906676933) (lf 15906676933)) (node (lf 3211535) (lf 1130537662727225452) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 936825693675880460) (lf 7158066364012550996100)) (node (lf 8781442908838841073806) (lf 1080987066810892384) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644900102929432590) (lf 1080958476085739564) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127590605) (lf 639588121155059724) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112161729912964) (lf 3187075) (lf 9076861011850404134926) (lf 112161729912964)) (node (lf 104465887019174) (lf 918844280247222288) (lf 104465887019174) (lf 104465887019174)) (node (lf 14430150857) (lf 8265042163909842763828) (lf 14430150857) (lf 14430150857)) (node (lf 16577896691) (lf 127553751547926) (lf 16577896691) (lf 16577896691))) (node (node (lf 1843393) (lf 918826693899681832) (lf 1062946280223637542) (lf 1843393)) (node (lf 8523341879) (lf 7822284265248361283614) (lf 8523341879) (lf 8523341879)) (node (lf 1843297) (lf 1135012667535769664) (lf 1843297) (lf 1843297)) (node (lf 2089087) (lf 138004547862584) (lf 2089087) (lf 2089087))) (node (node (lf 128104984289445) (lf 12215148598) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535120453641) (lf 8855337967672552390696) (lf 44535120453641) (lf 44535120453641)) (node (lf 6912794663) (lf 1144031961552699470) (lf 6912794663) (lf 6912794663)) (node (lf 3440925) (lf 78069083783176) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1006706695) (lf 3375445) (lf 1098975075497836556) (lf 1006706695)) (node (lf 1080969475564880044) (lf 1135039060579942512) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 53331750395921) (lf 9372080991117006307372) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826438291503) (lf 1130512367516958732) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 86871016292486) (lf 107213926793232) (lf 1071947978161569814) (lf 86871016292486)) (node (lf 499755) (lf 1135023662652096528) (lf 499755) (lf 499755)) (node (lf 12765696389844770111562) (lf 138550545711156) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 139104664330421) (lf 1062939682415673380) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 99517413531813) (lf 878297596391964716) (lf 129754184122424) (lf 99517413531813)) (node (lf 4362575929) (lf 1080950779504345118) (lf 4362575929) (lf 4362575929)) (node (lf 106994141370981130044981282) (lf 131954281152576) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8389533761) (lf 1107993270875504708) (lf 8389533761) (lf 8389533761))) (node (node (lf 8633859947400709554314) (lf 12885426211) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044949476249747652) (lf 9298113868637915480104) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13282160193960349040680) (lf 139652204838996) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3162407) (lf 891802890870751240) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40134926016521) (lf 3473761) (lf 882783596853772302) (lf 40134926016521)) (node (lf 31339638579221) (lf 1080950779503951888) (lf 31339638579221) (lf 31339638579221)) (node (lf 131956429430988) (lf 9371846805035894243374) (lf 131956429430988) (lf 131956429430988)) (node (lf 1144045712696983726) (lf 85221681070094) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3556941843) (lf 138549404860432) (lf 1044949469739221014) (lf 3556941843)) (node (lf 1466539) (lf 7895963155152276619294) (lf 1466539) (lf 1466539)) (node (lf 1810525) (lf 8265096208204882935862) (lf 1810525) (lf 1810525)) (node (lf 13798700558169410289718) (lf 1130534359494672422) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 56628540153895) (lf 11544059948) (lf 936856480001851448) (lf 56628540153895)) (node (lf 46734412128261) (lf 9372080983420424912926) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876069) (lf 123158724870216) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 1071971070926241872) (lf 3350935) (lf 3350935))) (node (node (lf 130304007577765) (lf 1135017070347386952) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928820162573) (lf 7084360466799689891884) (lf 59928820162573) (lf 59928820162573)) (node (lf 1080992018976014504) (lf 139654889193596) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3522863) (lf 134152230699016) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 1099005860212703240) (lf 1204357)) (node (lf 91277957943849737030778894) (lf 131952334995534) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 61028331806795) (lf 8265042159511796252716) (lf 61028331806795) (lf 61028331806795)) (node (lf 139104396091627) (lf 138001997414408) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3020038157) (lf 3375473) (lf 1062946278613024782) (lf 3020038157)) (node (lf 65424767508519) (lf 1144009971319816208) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269653364932) (lf 131953073193006) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507057856689) (lf 138004547862548) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 156136825651212) (lf 13087522846) (lf 7674728330355460833316) (lf 156136825651212)) (node (lf 16980123837) (lf 7084360459103108497438) (lf 16980123837) (lf 16980123837)) (node (lf 6510338127) (lf 918839882334961728) (lf 6510338127) (lf 6510338127)) (node (lf 2056435) (lf 138005085290612) (lf 2056435) (lf 2056435))) (node (node (lf 22542605918217) (lf 1008905279020367907) (lf 9003056051943247773766) (lf 22542605918217)) (node (lf 98531217821732469624815622) (lf 9371765736944066543656) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369543845) (lf 8855446073854818779212) (lf 15369543845) (lf 15369543845)) (node (lf 3457297) (lf 1130537662861443182) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483101701) (lf 3342663) (lf 792723703766220812) (lf 2483101701)) (node (lf 97318524526761) (lf 15033172035) (lf 97318524526761) (lf 97318524526761)) (node (lf 53331750412365) (lf 116559775957036) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298240007368016167116) (lf 85221546573836) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 25839664226311) (lf 3416479) (lf 1044943972181000212) (lf 25839664226311)) (node (lf 135252682399910) (lf 1135017065582231568) (lf 135252682399910) (lf 135252682399910)) (node (lf 15101239497) (lf 112162266251316) (lf 15101239497) (lf 15101239497)) (node (lf 16577880243) (lf 130852286480406) (lf 16577880243) (lf 16577880243))) (node (node (lf 352291) (lf 954870334661230632) (lf 1044926379994841126) (lf 352291)) (node (lf 12953575607) (lf 9298023791147809767454) (lf 12953575607) (lf 12953575607)) (node (lf 1843421) (lf 116561118134336) (lf 1843421) (lf 1843421)) (node (lf 1148555360443678942) (lf 135248185573432) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 127554691580068) (lf 900825483422752832) (lf 127554691580068) (lf 127554691580068)) (node (lf 57729259970569) (lf 918826688195428392) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 1144037459110920270) (lf 15638257831) (lf 15638257831)) (node (lf 3359007) (lf 1098956382188716040) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617368583) (lf 3359063) (lf 1071933684510556172) (lf 2617368583)) (node (lf 3691421747) (lf 16913031292) (lf 3691421747) (lf 3691421747)) (node (lf 62127843385361) (lf 7896026214343152943150) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203907735787) (lf 1130531059214909452) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 783713206178758790) (lf 105557613084688) (lf 108863462883350) (lf 783713206178758790)) (node (lf 1007679) (lf 1135030259721961488) (lf 1007679) (lf 1007679)) (node (lf 2056413) (lf 105565330604086) (lf 2056413) (lf 2056413)) (node (lf 1135041812513849524) (lf 91269867438118) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 125906229469349) (lf 900827139401121836) (lf 891820490170613828) (lf 125906229469349)) (node (lf 106115624304816) (lf 116558836432926) (lf 106115624304816) (lf 106115624304816)) (node (lf 1876163) (lf 918844280381472840) (lf 1876163) (lf 1876163)) (node (lf 1729451534465105984) (lf 1044943975603830854) (lf 1729451534465105984) (lf 1729451534465105984))) (node (node (lf 33538124849165) (lf 1135012670153392192) (lf 33538124849165) (lf 33538124849165)) (node (lf 5167996939) (lf 123156577386536) (lf 5167996939) (lf 5167996939)) (node (lf 13282160193960214593576) (lf 9371954913417183887446) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3309863) (lf 96768163627016) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740205152082650513412) (lf 3162467) (lf 6125057700878335901710) (lf 9740205152082650513412)) (node (lf 64325255864341) (lf 918826688060915728) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430150867) (lf 112161863598126) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946257) (lf 1044920335231418382) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10182981059645083369476) (lf 878294296917508126) (lf 7674593222366639472676) (lf 10182981059645083369476)) (node (lf 2056363) (lf 6641602572536254922782) (lf 2056363) (lf 2056363)) (node (lf 794717) (lf 9298122883533751631926) (lf 794717) (lf 794717)) (node (lf 140204310323415) (lf 11812429880) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 88859811084653856798556166) (lf 1135014320024813612) (lf 1044949469739221048) (lf 88859811084653856798556166)) (node (lf 97926681115943859833552900) (lf 8264916056523206393896) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258149) (lf 9298239987019668127816) (lf 7047258149) (lf 7047258149)) (node (lf 3514795) (lf 1107999867945271376) (lf 3514795) (lf 3514795))) (node (node (lf 103915460010125) (lf 112163272900684) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082885) (lf 98967589650476) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726091) (lf 135250333098102) (lf 15906726091) (lf 15906726091)) (node (lf 3506485) (lf 127550328602632) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 6124958620587021942796) (lf 1204359)) (node (lf 97318524477583) (lf 639043) (lf 97318524477583) (lf 97318524477583)) (node (lf 61028197556295) (lf 918828887218683948) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127639725) (lf 138004279394312) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 81000834017446539126980612) (lf 3228021) (lf 1044913185855307790) (lf 81000834017446539126980612)) (node (lf 65424633159703) (lf 900819985864507408) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104422856248672326) (lf 7896026217641687826484) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1085498367919587504) (lf 91269867290646) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1288081172555022350) (lf 878296496611885096) (lf 8707800041680603316260) (lf 1288081172555022350)) (node (lf 1135012671898681516) (lf 98966650126366) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6376054815) (lf 112163071557696) (lf 6376054815) (lf 6376054815)) (node (lf 8389566525) (lf 138001863180344) (lf 8389566525) (lf 8389566525))) (node (node (lf 57727112241161) (lf 12080930868) (lf 9003056057440805912656) (lf 57727112241161)) (node (lf 1035937878814244998) (lf 8265006128515753967656) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986815079) (lf 131955086458956) (lf 7986815079) (lf 7986815079)) (node (lf 3195157) (lf 639588113840177160) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483200005) (lf 3490125) (lf 792724803277864972) (lf 2483200005)) (node (lf 132503030849705) (lf 1135030259721961539) (lf 132503030849705) (lf 132503030849705)) (node (lf 62127843434569) (lf 123156845821996) (lf 62127843434569) (lf 62127843434569)) (node (lf 9298226494919463764140) (lf 96767426265100) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 25840603750411) (lf 3383707) (lf 891802890870751254) (lf 25840603750411)) (node (lf 35737953558569) (lf 13690830864) (lf 35737953558569) (lf 35737953558569)) (node (lf 123159665344712) (lf 8265096207105371308084) (lf 123159665344712) (lf 123159665344712)) (node (lf 68727329415221) (lf 747687708499165220) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1400995) (lf 1008913530189774888) (lf 7674728331454972461094) (lf 1400995)) (node (lf 12819292335) (lf 7822338308443889827870) (lf 12819292335) (lf 12819292335)) (node (lf 942181) (lf 8855401031261475225664) (lf 942181) (lf 942181)) (node (lf 9408965512754617893054) (lf 936856485035114564) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3154485291) (lf 105564055650368) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147973) (lf 112161460944936) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781959) (lf 1144052852273938510) (lf 16577781959) (lf 16577781959)) (node (lf 3490079) (lf 91262015422472) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4765048839) (lf 3359067) (lf 8560226075896518934540) (lf 4765048839)) (node (lf 12282405043) (lf 1144052854756982908) (lf 12282405043) (lf 12282405043)) (node (lf 101553901350691461298454544) (lf 7527136368864564609070) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 140203907735727) (lf 1130534357749841932) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 44531361882121) (lf 109964249595920) (lf 891820483057057814) (lf 44531361882121)) (node (lf 1548467) (lf 16912449552) (lf 1548467) (lf 1548467)) (node (lf 2056415) (lf 109963377180726) (lf 2056415) (lf 2056415)) (node (lf 69826975260759) (lf 891803996086911014) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 6641602578041397330052) (lf 107213927071788) (lf 1044943977013116998) (lf 6641602578041397330052)) (node (lf 680003) (lf 9371909846634584522782) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 9371864833728054919240) (lf 1892547) (lf 1892547)) (node (lf 3195139) (lf 1130534361642156102) (lf 3195139) (lf 3195139))) (node (node (lf 11068532857727317475340) (lf 918844288233209928) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13758980235) (lf 9298239969427482083368) (lf 13758980235) (lf 13758980235)) (node (lf 132506789388457) (lf 131956428636256) (lf 132506789388457) (lf 132506789388457)) (node (lf 3375405) (lf 1044926379994693640) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1006739467) (lf 3178857) (lf 8560027918612425900046) (lf 1006739467)) (node (lf 93091568025198314593337364) (lf 1080956277062172688) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8929188018558074372242) (lf 11677581358) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584194665) (lf 1130534357884059662) (lf 7584194665) (lf 7584194665))) (node (node (lf 47832447049751) (lf 878297595452440606) (lf 882802294994272292) (lf 47832447049751)) (node (lf 4362575925) (lf 774706002561171486) (lf 4362575925) (lf 4362575925)) (node (lf 8389369933) (lf 9298167919530025418806) (lf 8389369933) (lf 8389369933)) (node (lf 1144050111280365782) (lf 138001864065092) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 127005338443943) (lf 878307492130979886) (lf 9002902928456405270596) (lf 127005338443943)) (node (lf 125908377215173) (lf 783718699374067752) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564549) (lf 9372081006510169096264) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 1071984265065775208) (lf 3211529) (lf 3211529))) (node (node (lf 8707655931444491223180) (lf 1080976068271767619) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510062301381) (lf 8264961094718503436332) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941613) (lf 137998238859272) (lf 1941613) (lf 1941613)) (node (lf 3178809) (lf 936856480001851400) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 90119) (lf 3359035) (lf 1044943972181000200) (lf 90119)) (node (lf 61026049810447) (lf 1135019269370642508) (lf 61026049810447) (lf 61026049810447)) (node (lf 130305886822541) (lf 7896071249239915102252) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722466349) (lf 137999849668616) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11476787339) (lf 3342697) (lf 8707610878401625505806) (lf 11476787339)) (node (lf 134153036538034) (lf 11543085072) (lf 134153036538034) (lf 134153036538034)) (node (lf 12544200348022960848916) (lf 8855401021365870575662) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 132507192107241) (lf 107762541953044) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10256777044239291965446) (lf 878307491057238046) (lf 1071953479344177188) (lf 10256777044239291965446)) (node (lf 499765) (lf 7084333437505344225310) (lf 499765) (lf 499765)) (node (lf 16980386013) (lf 900825483825446976) (lf 16980386013) (lf 16980386013)) (node (lf 9372058511608756486326) (lf 127555161251944) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 6715398561535624495238) (lf 1008913530592428078) (lf 9076734940747651481668) (lf 6715398561535624495238)) (node (lf 8412670170696942895236) (lf 7822230227550390878248) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 1135019264605536332) (lf 15638241477) (lf 15638241477)) (node (lf 3195149) (lf 1071986464089030764) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597579) (lf 3293509) (lf 8707502790911056789516) (lf 1597579)) (node (lf 131403384938639) (lf 1144030862041055299) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929465414) (lf 9298077842039919706156) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104396091597) (lf 138005084798984) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 918828891447050372) (lf 3309943) (lf 8781587005880947834894) (lf 918828891447050372)) (node (lf 93696104730988573316399126) (lf 12885426192) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14967038151) (lf 105565196386356) (lf 14967038151) (lf 14967038151)) (node (lf 1990771) (lf 138001863180310) (lf 1990771) (lf 1990771))) (node (node (lf 999903581552459918) (lf 900812295390167080) (lf 96768163774502) (lf 999903581552459918)) (node (lf 8523358271) (lf 7379562407478526738462) (lf 8523358271) (lf 8523358271)) (node (lf 17114587351) (lf 1008911876090347584) (lf 17114587351) (lf 17114587351)) (node (lf 1139548161054572732) (lf 127553751547960) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 97318121824421) (lf 100066497511478) (lf 9076897092324469669996) (lf 97318121824421)) (node (lf 57729259987013) (lf 900812289685913640) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927719) (lf 1008923970718318670) (lf 7449927719) (lf 7449927719)) (node (lf 3326231) (lf 738668406630367240) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221798021) (lf 3178833) (lf 936845488912203788) (lf 13221798021)) (node (lf 132504104607913) (lf 16107044931) (lf 132504104607913) (lf 132504104607913)) (node (lf 53331750395977) (lf 9372026947921477763116) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856700463) (lf 882790748511567884) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 96217938911371) (lf 107212987154448) (lf 936839987327189014) (lf 96217938911371)) (node (lf 1405158271937314856) (lf 138546787237904) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 778315) (lf 9298167918430513791028) (lf 778315) (lf 778315)) (node (lf 139104664576181) (lf 137999715598372) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 88253503491431971867082756) (lf 1134999476013858856) (lf 108863462883384) (lf 88253503491431971867082756)) (node (lf 17114325151) (lf 9371864810638310735902) (lf 17114325151) (lf 17114325151)) (node (lf 843811) (lf 123158187999296) (lf 843811) (lf 843811)) (node (lf 8523751489) (lf 1130533261996294212) (lf 8523751489) (lf 8523751489))) (node (node (lf 11611234443) (lf 1008913531800387648) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035269) (lf 11274928168) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129454227529) (lf 9371954912317672259668) (lf 62129454227529) (lf 62129454227529)) (node (lf 3260709) (lf 747687700647411720) (lf 3260709) (lf 3260709)))) (node (node (node (lf 22541129293831) (lf 3318163) (lf 747675606019391502) (lf 22541129293831)) (node (lf 8929043885775664726162) (lf 900806791724777488) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 132506252353737) (lf 105564793733166) (lf 132506252353737) (lf 132506252353737)) (node (lf 1080995317913796782) (lf 1130494775464869902) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1204243) (lf 1335312) (lf 1062958370958917654) (lf 1204243)) (node (lf 1564843) (lf 7084306415907579953182) (lf 1564843) (lf 1564843)) (node (lf 2056395) (lf 112162400469046) (lf 2056395) (lf 2056395)) (node (lf 13798732086116386390102) (lf 1062940781927301158) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1368103) (lf 1080958479508570156) (lf 1071984266475061352) (lf 1368103)) (node (lf 1613893) (lf 131951999451166) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 116561655005256) (lf 1990851) (lf 1990851)) (node (lf 3285391) (lf 1130531063778312272) (lf 3285391) (lf 3285391))) (node (node (lf 130304007577771) (lf 13422362659) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928820162629) (lf 8264925065921484406828) (lf 59928820162629) (lf 59928820162629)) (node (lf 8855486620552901755048) (lf 9372081019704308629600) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3408175) (lf 114361021104136) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 1062963868517138440) (lf 77978150488493595035746308)) (node (lf 11142328842320922066958) (lf 116559171977294) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8707854109071898132620) (lf 9371810775139363586092) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110016824881924623630630988) (lf 16844783624) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 3020005387) (lf 3285391) (lf 891809492772634638) (lf 3020005387)) (node (lf 1499191) (lf 1080959575597105168) (lf 1499191) (lf 1499191)) (node (lf 14832804037) (lf 123156980039726) (lf 14832804037) (lf 14832804037)) (node (lf 132507192074417) (lf 127553751547924) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 156134677839884) (lf 1008913529518686238) (lf 1044925280483213348) (lf 156134677839884)) (node (lf 1024061) (lf 8855220868584682405918) (lf 1024061) (lf 1024061)) (node (lf 1135030266232471756) (lf 109964048269376) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 1007731) (lf 130853696135278) (lf 1007731) (lf 1007731))) (node (node (lf 8486322024707295297670) (lf 1135002774548742190) (lf 8707800060372300988486) (lf 8486322024707295297670)) (node (lf 56630687899719) (lf 8264961092519480180776) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906676901) (lf 8855401037858544992332) (lf 15906676901) (lf 15906676901)) (node (lf 3244303) (lf 1108015261108060268) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1089541) (lf 3227975) (lf 76969572220940) (lf 1089541)) (node (lf 8781505959783715651726) (lf 1080987068958376032) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644899552838074382) (lf 11543363628) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127590573) (lf 1130481581190922252) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1171471) (lf 3219847) (lf 96768029392916) (lf 1171471)) (node (lf 1107989974220161190) (lf 109956397858832) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1761493) (lf 109963242962996) (lf 1761493) (lf 1761493)) (node (lf 16443662547) (lf 138004279394326) (lf 16443662547) (lf 16443662547))) (node (node (lf 15033958558) (lf 918841537642201128) (lf 1107982276497424422) (lf 15033958558)) (node (lf 4228243487) (lf 7896071241543333707806) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401457348688) (lf 1144019866924728384) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 8523800687) (lf 130852286480440) (lf 8523800687) (lf 8523800687))) (node (node (lf 96768366002340) (lf 12214362166) (lf 96768366002340) (lf 96768366002340)) (node (lf 57729259986953) (lf 109962437656616) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 1080987063388209230) (lf 16040927463) (lf 16040927463)) (node (lf 3473693) (lf 936826793187459080) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1543577607) (lf 3391829) (lf 936825693676175372) (lf 1543577607)) (node (lf 1080969475564880040) (lf 1144046257687216240) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 62127843418129) (lf 810743595673223214) (lf 62127843418129) (lf 62127843418129)) (node (lf 69826438094895) (lf 936833944040112140) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 95667109314694) (lf 107214061027344) (lf 1107976775717404694) (lf 95667109314694)) (node (lf 1007677) (lf 1080981565829988368) (lf 1007677) (lf 1007677)) (node (lf 1827037) (lf 139650057355316) (lf 1827037) (lf 1827037)) (node (lf 134705544077493) (lf 1130534359360454692) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 95119098552453) (lf 810742501865848876) (lf 130853695766584) (lf 95119098552453)) (node (lf 1441187619047702584) (lf 10603839518) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892581) (lf 138551351017536) (lf 1892581) (lf 1892581)) (node (lf 8389402689) (lf 1130538759554515012) (lf 8389402689) (lf 8389402689))) (node (node (lf 1417261) (lf 12886237248) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 8265105207707556298792) (lf 1663051) (lf 1663051)) (node (lf 108807456308923179341512744) (lf 8855446079352376918102) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3211559) (lf 936838887815544840) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9740061023700435124228) (lf 3490145) (lf 891790796242731022) (lf 9740061023700435124228)) (node (lf 29140480991253) (lf 10603446288) (lf 29140480991253) (lf 29140480991253)) (node (lf 131956429430984) (lf 7822338317239982850094) (lf 131956429430984) (lf 131956429430984)) (node (lf 1974385) (lf 137998239203342) (lf 1974385) (lf 1974385))) (node (node (lf 5704425491) (lf 138551552344080) (lf 1108015258624950294) (lf 5704425491)) (node (lf 1466523) (lf 8264898036627138740254) (lf 1466523) (lf 1466523)) (node (lf 6510321749) (lf 116560447045686) (lf 6510321749) (lf 6510321749)) (node (lf 13798732086115580952630) (lf 1130537658029604902) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 30239724199943) (lf 11543273516) (lf 1044942872669356088) (lf 30239724199943)) (node (lf 97926090784102505085681668) (lf 7379472340983537303592) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315726437) (lf 9298167929425630068808) (lf 7315726437) (lf 7315726437)) (node (lf 3416479) (lf 1130534362313244752) (lf 3416479) (lf 3416479))) (node (node (lf 103915728511117) (lf 1144024269602144328) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928551661581) (lf 7527082324569524437036) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 85221547401228) (lf 7449976939) (lf 7449976939)) (node (lf 3391797) (lf 107756703383560) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 1108013059601661960) (lf 1335429)) (node (lf 97318524510375) (lf 131948912164931) (lf 97318524510375) (lf 97318524510375)) (node (lf 61028331806791) (lf 8855337969871575646252) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507057873101) (lf 114359611817992) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5167521805) (lf 3482023) (lf 1098975075632054286) (lf 5167521805)) (node (lf 65424767508503) (lf 900818886352863248) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 138550143057966) (lf 1761367) (lf 1761367)) (node (lf 132507057660081) (lf 138004682096660) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1279072875734794252) (lf 1134996726899245086) (lf 7674737337554715590692) (lf 1279072875734794252)) (node (lf 12685058221) (lf 7527082316872943042590) (lf 12685058221) (lf 12685058221)) (node (lf 8523620447) (lf 7822338327135587500096) (lf 8523620447) (lf 8523620447)) (node (lf 2056427) (lf 135251742646390) (lf 2056427) (lf 2056427))) (node (node (lf 57727112241189) (lf 1008905283517022260) (lf 9076843028238220197958) (lf 57727112241189)) (node (lf 98531217821735768159698950) (lf 7379562412976084877352) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9003074085041038983332) (lf 123158993305676) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3490065) (lf 1108016360619688046) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630585349) (lf 3391821) (lf 738667308461096972) (lf 4630585349)) (node (lf 106114751783085) (lf 15033983072) (lf 106114751783085) (lf 106114751783085)) (node (lf 62127843434573) (lf 8855401020266358947884) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298240007368016167084) (lf 1130493675819008012) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 25840603766799) (lf 3506557) (lf 1044949469739221012) (lf 25840603766799)) (node (lf 1107989974220161190) (lf 112155421147152) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1843413) (lf 1008905279020580916) (lf 1843413) (lf 1843413)) (node (lf 9224480056519836713138) (lf 138004682096662) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 417827) (lf 1008898681950502947) (lf 1062940778772758566) (lf 417827)) (node (lf 12953575599) (lf 9371810767442782191646) (lf 12953575599) (lf 12953575599)) (node (lf 15101305041) (lf 9298113881832055013440) (lf 15101305041) (lf 15101305041)) (node (lf 1148555360443678910) (lf 138005219033144) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 127555161366694) (lf 900827140743299136) (lf 127555161366694) (lf 127555161366694)) (node (lf 57729796874249) (lf 7822338313941447966760) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577847527) (lf 16107044942) (lf 16577847527) (lf 16577847527)) (node (lf 3408159) (lf 108856348934152) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764852231) (lf 3408215) (lf 7674728317161321299980) (lf 4764852231)) (node (lf 7717953587) (lf 17046986878) (lf 7717953587) (lf 7717953587)) (node (lf 62128917192721) (lf 8264961095818015064110) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192090799) (lf 1062934733606715404) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9346855575561) (lf 107215269134352) (lf 114361021104150) (lf 9346855575561)) (node (lf 417835) (lf 16107044880) (lf 417835) (lf 417835)) (node (lf 1810587) (lf 9298023804341949300790) (lf 1810587) (lf 1810587)) (node (lf 1103514964915290292) (lf 91267719954470) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 99517413499013) (lf 918828892922937388) (lf 936856486444400708) (lf 99517413499013)) (node (lf 565315) (lf 8855401012569777553438) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 7896125307828606435400) (lf 1876131) (lf 1876131)) (node (lf 1729451533659799616) (lf 1130531063107223622) (lf 1729451533659799616) (lf 1729451533659799616))) (node (node (lf 59926403915789) (lf 1135014321366990912) (lf 59926403915789) (lf 59926403915789)) (node (lf 7181295691) (lf 9298167911833444024360) (lf 7181295691) (lf 7181295691)) (node (lf 132506789404873) (lf 131955757547606) (lf 132506789404873) (lf 132506789404873)) (node (lf 3326247) (lf 91263223513096) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740205152083120300038) (lf 3195235) (lf 792723703900438542) (lf 9740205152083120300038)) (node (lf 64324987297813) (lf 92364211552272) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309199059) (lf 963865983540903982) (lf 16309199059) (lf 16309199059)) (node (lf 7584211049) (lf 1130531059349127182) (lf 7584211049) (lf 7584211049))) (node (node (lf 30238650327059) (lf 774708756708950046) (lf 8560036937906308562980) (lf 30238650327059)) (node (lf 2056347) (lf 7084324430306089467934) (lf 2056347) (lf 2056347)) (node (lf 6241820749) (lf 9371909859828724056118) (lf 6241820749) (lf 6241820749)) (node (lf 140204310323383) (lf 11812167736) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 88859811120682653817520134) (lf 1144008874291871788) (lf 1108015258624950328) (lf 88859811120682653817520134)) (node (lf 117111747322053) (lf 94569274638376) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852630117) (lf 9372026963314640552008) (lf 7852630117) (lf 7852630117)) (node (lf 3547567) (lf 1130538760359821392) (lf 3547567) (lf 3547567))) (node (node (lf 130303739076749) (lf 1008918477656555596) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082829) (lf 9297969755648862617644) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943819) (lf 85221546491912) (lf 16040943819) (lf 16040943819)) (node (lf 3359031) (lf 129749620293640) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 792711609138135052) (lf 1335431)) (node (lf 131403519221927) (lf 1597518) (lf 131403519221927) (lf 131403519221927)) (node (lf 43435743043599) (lf 7822338316140471222316) (lf 43435743043599) (lf 43435743043599)) (node (lf 130307900154029) (lf 129752774836232) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112711552835723) (lf 3342709) (lf 1107963581578018830) (lf 112711552835723)) (node (lf 93694038668630720082395158) (lf 12214255632) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12617996332616565440534) (lf 8264961099116549947444) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8892402629997261095088) (lf 137999849668630) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1288081174635470870) (lf 783718705078321192) (lf 8781587017975575740452) (lf 1288081174635470870)) (node (lf 1564735) (lf 7896026205547059920926) (lf 1564735) (lf 1564735)) (node (lf 8523604047) (lf 9298077853035035983936) (lf 8523604047) (lf 8523604047)) (node (lf 114852565098911132447113276) (lf 108862053597240) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 31338833158153) (lf 12080144436) (lf 9076843033735778336848) (lf 31338833158153)) (node (lf 8486466154191170060422) (lf 105564391079976) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274567) (lf 138552156323916) (lf 7047274567) (lf 7047274567)) (node (lf 3277077) (lf 747674506507681800) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630683653) (lf 3359055) (lf 747674507715854348) (lf 4630683653)) (node (lf 132504104607919) (lf 1135030264486920288) (lf 132504104607919) (lf 132504104607919)) (node (lf 44535523123217) (lf 9298167914032467279916) (lf 44535523123217) (lf 44535523123217)) (node (lf 9298240007367613317292) (lf 96766419492876) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 43433863667727) (lf 3211649) (lf 936838887815544854) (lf 43433863667727)) (node (lf 35737953542185) (lf 1135019264605519888) (lf 35737953542185) (lf 35737953542185)) (node (lf 778333) (lf 116560312827956) (lf 778333) (lf 778333)) (node (lf 68727329300533) (lf 1130494776941264932) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1466531) (lf 1080956277062172707) (lf 7674737338654227218470) (lf 1466531)) (node (lf 12819292319) (lf 7896125284738862252062) (lf 12819292319) (lf 12819292319)) (node (lf 827459) (lf 117660629778496) (lf 827459) (lf 827459)) (node (lf 8523849841) (lf 1130517868833275972) (lf 8523849841) (lf 8523849841))) (node (node (lf 3154468875) (lf 105558351306816) (lf 3154468875) (lf 3154468875)) (node (lf 14027399367) (lf 9298077839840896450600) (lf 14027399367) (lf 14027399367)) (node (lf 16577781927) (lf 117661971955796) (lf 16577781927) (lf 16577781927)) (node (lf 3522847) (lf 107756703105032) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208351879) (lf 3391835) (lf 8707800028486463782924) (lf 11208351879)) (node (lf 12148170899) (lf 1144052856904466556) (lf 12148170899) (lf 12148170899)) (node (lf 101553901350691461164236816) (lf 864786791201767470) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 140203773485231) (lf 1130537656284774412) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1224988445433233416) (lf 112163272884240) (lf 936856480001851414) (lf 1224988445433233416)) (node (lf 1548459) (lf 17046683664) (lf 1548459) (lf 1548459)) (node (lf 1826971) (lf 9298059833138968330294) (lf 1826971) (lf 1826971)) (node (lf 69826975260727) (lf 1130512369261789222) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 8412526040113757855906) (lf 1008900880973791267) (lf 1062958375522631750) (lf 8412526040113757855906)) (node (lf 1614019) (lf 8855446048566051340318) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 963880277192065096) (lf 1892515) (lf 1892515)) (node (lf 3219847) (lf 1130537660177088582) (lf 3219847) (lf 3219847))) (node (node (lf 11068532865973856059404) (lf 109962102161480) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1053954476615417994) (lf 9372026945722454507560) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 128108474212521) (lf 9298240000213807661152) (lf 128108474212521) (lf 128108474212521)) (node (lf 3391789) (lf 1062940778772611080) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9814001136676590682123) (lf 3211625) (lf 792724803412082702) (lf 9814001136676590682123)) (node (lf 93091568025196665124454420) (lf 11274616848) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1744981) (lf 1135002771931119662) (lf 1744981) (lf 1744981)) (node (lf 62129722695761) (lf 16844505108) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10256632915856606773254) (lf 810737553727979550) (lf 891809494249029668) (lf 10256632915856606773254)) (node (lf 4362575917) (lf 7895981169550786134046) (lf 4362575917) (lf 4362575917)) (node (lf 761933) (lf 9371954895824997842998) (lf 761933) (lf 761933)) (node (lf 1144050111280365750) (lf 108863463579718) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 100616656707719) (lf 918829992434565166) (lf 9076689904751377694788) (lf 100616656707719)) (node (lf 125908377247941) (lf 8264925063722461151272) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564517) (lf 963882476215320652) (lf 7852564517) (lf 7852564517)) (node (lf 3260681) (lf 1130534363923857512) (lf 3260681) (lf 3260681))) (node (node (lf 8707709976289488486540) (lf 1080976073842098252) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323589) (lf 100067101294636) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727060930667) (lf 16844488712) (lf 68727060930667) (lf 68727060930667)) (node (lf 3211577) (lf 1044942872669356040) (lf 3211577) (lf 3211577)))))) (node (node (node (node (node (lf 155655) (lf 3391803) (lf 1098987168514752520) (lf 155655)) (node (lf 61026049777679) (lf 1144026466477916236) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132676) (lf 8265006130714777223212) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792429613) (lf 11812429832) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 13624270987) (lf 3195245) (lf 9076545759876487626766) (lf 13624270987)) (node (lf 134152566751396) (lf 1135001672419213328) (lf 134152566751396) (lf 134152566751396)) (node (lf 12544308438262509879316) (lf 117659421818926) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507192107217) (lf 138001863180308) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1302683) (lf 89620801503262) (lf 1098975077108449316) (lf 1302683)) (node (lf 8389107765) (lf 783713201815928862) (lf 8389107765) (lf 8389107765)) (node (lf 14832804045) (lf 7896107289032050409536) (lf 14832804045) (lf 14832804045)) (node (lf 2056315) (lf 138004279984232) (lf 2056315) (lf 2056315))) (node (node (lf 8486322024707362447522) (lf 11678277678) (lf 9076843027138708570180) (lf 8486322024707362447522)) (node (lf 8412670172895966150788) (lf 8264952085320225423400) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241445) (lf 8265096220299510841420) (lf 15638241445) (lf 15638241445)) (node (lf 3244301) (lf 1130534364192292972) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3342661) (lf 9002650696090946486284) (lf 1335443)) (node (lf 7010555477762724118670) (lf 14362632278) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100948774286038799349235726) (lf 9371864818334892130348) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091565) (lf 138005219033096) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 112161729912970) (lf 3342711) (lf 9002947934765865107470) (lf 112161729912970)) (node (lf 135801968418983) (lf 1135012667535654928) (lf 135801968418983) (lf 135801968418983)) (node (lf 16577650887) (lf 9298023803242437673012) (lf 16577650887) (lf 16577650887)) (node (lf 7986913395) (lf 108862053597206) (lf 7986913395) (lf 7986913395))) (node (node (lf 1581215) (lf 900827139132686376) (lf 936845490657034278) (lf 1581215)) (node (lf 4228309039) (lf 7527136360068471586846) (lf 4228309039) (lf 4228309039)) (node (lf 14967038111) (lf 1080969471202017344) (lf 14967038111) (lf 14967038111)) (node (lf 1139548160517701820) (lf 138004279394360) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 128104447402149) (lf 1008906383028650038) (lf 128104447402149) (lf 128104447402149)) (node (lf 40136939708425) (lf 7822320299542938452008) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798663) (lf 1080981565829988430) (lf 7986798663) (lf 7986798663)) (node (lf 3375389) (lf 747675606019325960) (lf 3375389) (lf 3375389)))) (node (node (node (lf 107763146522757) (lf 3211601) (lf 1044931879969292300) (lf 107763146522757)) (node (lf 864788446912544936) (lf 16107724912) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 44535388905489) (lf 138550008840236) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826438324303) (lf 1130511268005314572) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 96217938911367) (lf 92369915805712) (lf 1044926379994693654) (lf 96217938911367)) (node (lf 516157) (lf 139646433083408) (lf 516157) (lf 516157)) (node (lf 1007711) (lf 9371954894725486215220) (lf 1007711) (lf 1007711)) (node (lf 139104664461525) (lf 1130517866685792292) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 88255274378863047984037892) (lf 1144006675268616232) (lf 114361021104184) (lf 88255274378863047984037892)) (node (lf 1581121) (lf 963857187447881758) (lf 1581121) (lf 1581121)) (node (lf 876611) (lf 9298167925027583557696) (lf 876611) (lf 876611)) (node (lf 8523620417) (lf 1130534361507938372) (lf 8523620417) (lf 8523620417))) (node (node (lf 15772000427) (lf 1080969474624847936) (lf 15772000427) (lf 15772000427)) (node (lf 15638012101) (lf 8265096200508301541416) (lf 15638012101) (lf 15638012101)) (node (lf 57731139051561) (lf 131955623329876) (lf 57731139051561) (lf 57731139051561)) (node (lf 3309861) (lf 96768029392904) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40133315338247) (lf 3375457) (lf 96766552883214) (lf 40133315338247)) (node (lf 1482805) (lf 918821190502694928) (lf 1482805) (lf 1482805)) (node (lf 123159329734856) (lf 9371810776238875213870) (lf 123159329734856) (lf 123159329734856)) (node (lf 1144046262788374702) (lf 96767426281486) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1543675923) (lf 548880) (lf 1071965570347876374) (lf 1543675923)) (node (lf 1564827) (lf 7379454321087469649950) (lf 1564827) (lf 1564827)) (node (lf 1663131) (lf 1008906378532208694) (lf 1663131) (lf 1663131)) (node (lf 13798732086116386390070) (lf 1130533259983028262) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 30239724216359) (lf 1080958476085649452) (lf 1108015262517346412) (lf 30239724216359)) (node (lf 46734412161093) (lf 138549069316126) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990819) (lf 117661166649416) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 1062963871671484496) (lf 3293443) (lf 3293443))) (node (node (lf 103915728511141) (lf 13422362691) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388872717) (lf 95669054717996) (lf 44535388872717) (lf 44535388872717)) (node (lf 1049465172316979368) (lf 138554572243056) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3457327) (lf 127555160834056) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1098992666072973320) (lf 1106053)) (node (lf 11142328850567594852366) (lf 123156241842254) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8707854107422429315212) (lf 7527172396562072010796) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110016824881924623630630956) (lf 107762541953032) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5167489035) (lf 3309935) (lf 936845489046421518) (lf 5167489035)) (node (lf 31339772796967) (lf 11677319184) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443482325) (lf 9298167915131978907694) (lf 16443482325) (lf 16443482325)) (node (lf 132507191877809) (lf 138004279394324) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 156136825323532) (lf 10940039198) (lf 1062939679261130788) (lf 156136825323532)) (node (lf 12953559221) (lf 95668115193886) (lf 12953559221) (lf 12953559221)) (node (lf 1826911) (lf 9298059838636526469184) (lf 1826911) (lf 1826911)) (node (lf 2072827) (lf 138004682637422) (lf 2072827) (lf 2072827))) (node (node (lf 1384489) (lf 1144009973803499566) (lf 9002947965552190685254) (lf 1384489)) (node (lf 98530627489893313900199942) (lf 8855256902879259574312) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443547845) (lf 117661435084876) (lf 16443547845) (lf 16443547845)) (node (lf 3375377) (lf 1108015258960576620) (lf 3375377) (lf 3375377)))) (node (node (node (lf 872488965) (lf 3260743) (lf 936825693675896844) (lf 872488965)) (node (lf 8781505959783715618958) (lf 15033172003) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1712209) (lf 1135001672419491884) (lf 1712209) (lf 1712209)) (node (lf 130307497500845) (lf 85221546557452) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 17043571204107) (lf 3375485) (lf 936838887815544852) (lf 17043571204107)) (node (lf 135252682399922) (lf 1080973869248479248) (lf 135252682399922) (lf 135252682399922)) (node (lf 1843415) (lf 918833285265195060) (lf 1843415) (lf 1843415)) (node (lf 16443662515) (lf 129752774836246) (lf 16443662515) (lf 16443662515))) (node (node (lf 303139) (lf 92369916117032) (lf 882796790993584166) (lf 303139)) (node (lf 8523341871) (lf 8265006123018195828766) (lf 8523341871) (lf 8523341871)) (node (lf 1843423) (lf 7896161332227578953792) (lf 1843423) (lf 1843423)) (node (lf 115457101795695841518534718) (lf 138004682096696) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1044931881915957412) (lf 13087719478) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 57729796874309) (lf 9298059825442386935848) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 15033172046) (lf 16577798375) (lf 16577798375)) (node (lf 3490077) (lf 1044913185854963720) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617319431) (lf 3424597) (lf 1044912086343680012) (lf 2617319431)) (node (lf 1080969475564863656) (lf 16912769148) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 62128917192777) (lf 8264952088618760306734) (lf 62128917192777) (lf 62128917192777)) (node (lf 110621361578709332567834670) (lf 1130517865075179532) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 95668115988618) (lf 98966985670672) (lf 11811618838) (lf 95668115988618)) (node (lf 516147) (lf 14362001424) (lf 516147) (lf 516147)) (node (lf 1810643) (lf 9372080995515052818484) (lf 1810643) (lf 1810643)) (node (lf 1135041812513980628) (lf 96768164585510) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 125905692598437) (lf 864785697394393132) (lf 134152230699064) (lf 125905692598437)) (node (lf 12953575601) (lf 1144001175227056158) (lf 12953575601) (lf 12953575601)) (node (lf 1925349) (lf 139650862661696) (lf 1925349) (lf 1925349)) (node (lf 7584096321) (lf 936857584546742342) (lf 7584096321) (lf 7584096321))) (node (node (lf 24741897609229) (lf 12885450816) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302231115) (lf 117659019165736) (lf 5302231115) (lf 5302231115)) (node (lf 13282128667113555558440) (lf 123159664394326) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3227943) (lf 1044925280483049480) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9740205138888510980100) (lf 3514795) (lf 936826793187524622) (lf 9740205138888510980100)) (node (lf 31339638464533) (lf 1144001175226662928) (lf 31339638464533) (lf 31339638464533)) (node (lf 1080987069898653896) (lf 7896125293534955274286) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856946281) (lf 1130511268139532302) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3556941829) (lf 139651063988240) (lf 792724804888477732) (lf 3556941829)) (node (lf 2056371) (lf 92369580261406) (lf 2056371) (lf 2056371)) (node (lf 6510321741) (lf 8855401025763917086774) (lf 6510321741) (lf 6510321741)) (node (lf 140204310421719) (lf 1107976778201088038) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 56628540203047) (lf 13087637548) (lf 936857579513495608) (lf 56628540203047)) (node (lf 97926681079912863791333380) (lf 7527046293573482151976) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 9371954905720602493000) (lf 7852597349) (lf 7852597349)) (node (lf 3449251) (lf 1098992668690514000) (lf 3449251) (lf 3449251))) (node (node (lf 130304812916909) (lf 112155421147171) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344237589254090412032012) (lf 810742496161595436) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449960491) (lf 11812429947) (lf 7449960491) (lf 7449960491)) (node (lf 3424565) (lf 108856349229064) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597573) (lf 3473729) (lf 1108015258624950280) (lf 1597573)) (node (lf 131403519221931) (lf 131954482479182) (lf 131403519221931) (lf 131403519221931)) (node (lf 44535523106831) (lf 109962706092076) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057873069) (lf 138002668584968) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 42334217707533) (lf 3359091) (lf 882783596854050830) (lf 42334217707533)) (node (lf 30239992635415) (lf 98961281417232) (lf 30239992635415) (lf 30239992635415)) (node (lf 47834326425623) (lf 139649654702126) (lf 47834326425623) (lf 47834326425623)) (node (lf 132506789224625) (lf 138005084798996) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1302559) (lf 1144003926154002462) (lf 8560181053094384680996) (lf 1302559)) (node (lf 16980091061) (lf 810734799580200990) (lf 16980091061) (lf 16980091061)) (node (lf 6510338079) (lf 7896125303430559924288) (lf 6510338079) (lf 6510338079)) (node (lf 2072701) (lf 138005219508342) (lf 2072701) (lf 2072701))) (node (node (lf 31338833174537) (lf 1008905279020490804) (lf 9076861042636729712710) (lf 31338833174537)) (node (lf 1035945575462789314) (lf 864783492666884136) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892455) (lf 9298167931624653324364) (lf 1892455) (lf 1892455)) (node (lf 3522833) (lf 1130538762373087342) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483134469) (lf 3440973) (lf 7674584201973245181964) (lf 2483134469)) (node (lf 132503030849709) (lf 1135030259721961507) (lf 132503030849709) (lf 132503030849709)) (node (lf 44535523155985) (lf 117659287601196) (lf 44535523155985) (lf 44535523155985)) (node (lf 8855504637150434525356) (lf 747682759690207244) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 43432789811215) (lf 3539325) (lf 1108015258624950292) (lf 43432789811215)) (node (lf 35737953558581) (lf 1008918473160097808) (lf 35737953558581) (lf 35737953558581)) (node (lf 1745097) (lf 1080962874132250676) (lf 1745097) (lf 1745097)) (node (lf 2007157) (lf 138005084798998) (lf 2007157) (lf 2007157))) (node (node (lf 1351843) (lf 1008898686447255592) (lf 1071947978161717286) (lf 1351843)) (node (lf 12953575583) (lf 109961766567966) (lf 12953575583) (lf 12953575583)) (node (lf 1843409) (lf 9371900858127027437632) (lf 1843409) (lf 1843409)) (node (lf 1148555360443547838) (lf 891820488761327684) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 127555161366692) (lf 918839888039215168) (lf 127555161366692) (lf 127555161366692)) (node (lf 114912455614661) (lf 8265060171711282511912) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911047) (lf 16912449614) (lf 16040911047) (lf 16040911047)) (node (lf 3440927) (lf 114354578161672) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617434119) (lf 3424599) (lf 7674737324360576057356) (lf 2617434119)) (node (lf 3691405331) (lf 17046683715) (lf 3691405331) (lf 3691405331)) (node (lf 101553901350691461298487368) (lf 100067235512366) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 140203907735783) (lf 1130533258238197772) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 44531361898509) (lf 109955994902544) (lf 135251742343190) (lf 44531361898509)) (node (lf 11585104751533025017898) (lf 1135039055815114768) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1827027) (lf 7896107283534492270646) (lf 1827027) (lf 1827027)) (node (lf 1135041811574325428) (lf 137999849816102) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 125906229502117) (lf 918841537910636588) (lf 1044942877501489220) (lf 125906229502117)) (node (lf 581699) (lf 117658348077086) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 8855355999663247949896) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 1062958374113345606) (lf 3162371) (lf 3162371))) (node (node (lf 11068316684945203691532) (lf 1144019869408149568) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 5302214667) (lf 9371954888128416448552) (lf 5302214667) (lf 5302214667)) (node (lf 132506789404841) (lf 138552827412566) (lf 132506789404841) (lf 132506789404841)) (node (lf 3244331) (lf 891803990382395400) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9740205152083120300036) (lf 3309923) (lf 738668407972724750) (lf 9740205152083120300036)) (node (lf 93089501971846011145191444) (lf 954855485616750608) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14295916691) (lf 1008901980485697582) (lf 14295916691) (lf 14295916691)) (node (lf 62129856913489) (lf 1062934733740933134) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 47830836371475) (lf 878296495940796446) (lf 8707610890496253411364) (lf 47830836371475)) (node (lf 9224227824150015983770) (lf 7379472335485979164702) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369941) (lf 8855446061760190873654) (lf 8389369941) (lf 8389369941)) (node (lf 140204310192311) (lf 16845766712) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 88859811120685952352403462) (lf 1144008871808360492) (lf 7674737355146901635140) (lf 88859811120685952352403462)) (node (lf 125907840344261) (lf 7379481348182792060968) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693637) (lf 138551887888456) (lf 7315693637) (lf 7315693637)) (node (lf 3383707) (lf 1062977065811017832) (lf 3383707) (lf 3383707))) (node (node (lf 6936768500368374268044) (lf 1008918479804039244) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886871749) (lf 7527091331768779194412) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943787) (lf 137998104625160) (lf 16040943787) (lf 16040943787)) (node (lf 3424567) (lf 135247849521160) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597575) (lf 3195205) (lf 639588116658765836) (lf 1597575)) (node (lf 105015240155279) (lf 138549404860494) (lf 105015240155279) (lf 105015240155279)) (node (lf 61029271330887) (lf 7896125292435443646508) (lf 61029271330887) (lf 61029271330887)) (node (lf 139104396091621) (lf 138004547862536) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 112711552835717) (lf 3211639) (lf 7674737325460087685134) (lf 112711552835717)) (node (lf 93696104730989123407855654) (lf 918839882200645648) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104422856248672278) (lf 100067638165556) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1085498367919390896) (lf 11812429846) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1288081174635470862) (lf 878297596123529256) (lf 9002947946860493013028) (lf 1288081174635470862)) (node (lf 4362592311) (lf 8264961087021922041886) (lf 4362592311) (lf 4362592311)) (node (lf 6375989279) (lf 9371864829330008408128) (lf 6375989279) (lf 6375989279)) (node (lf 139104664527037) (lf 138001997414456) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 57728185999397) (lf 1144013272338382900) (lf 9076861048134287851600) (lf 57728185999397)) (node (lf 1035945575395639430) (lf 9298023796645367906344) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274535) (lf 139651667968076) (lf 7047274535) (lf 7047274535)) (node (lf 3162391) (lf 96766418583560) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630814725) (lf 3440975) (lf 7674593209172499939340) (lf 4630814725)) (node (lf 106114751766697) (lf 1144037461594194016) (lf 106114751766697) (lf 106114751766697)) (node (lf 62128917192783) (lf 9371954890327439704108) (lf 62128917192783) (lf 62128917192783)) (node (lf 1957999) (lf 138000521592844) (lf 1957999) (lf 1957999))) (node (node (lf 81604190059559036492267526) (lf 3244417) (lf 96768163627030) (lf 81604190059559036492267526)) (node (lf 11511056563710617616424) (lf 1144026463994478608) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 761939) (lf 117659824472116) (lf 761939) (lf 761939)) (node (lf 68727329169461) (lf 96768030367780) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1351717) (lf 1080956280485314600) (lf 8560226090190170095654) (lf 1351717)) (node (lf 17114325175) (lf 8265060166213724373022) (lf 17114325175) (lf 17114325175)) (node (lf 827427) (lf 9298122889031309770816) (lf 827427) (lf 827427)) (node (lf 8523849825) (lf 1044942876092203076) (lf 8523849825) (lf 8523849825))) (node (node (lf 7181033515) (lf 107215269249088) (lf 7181033515) (lf 7181033515)) (node (lf 128107132035271) (lf 9371864816135868874792) (lf 128107132035271) (lf 128107132035271)) (node (lf 15503777959) (lf 8855446078252865290324) (lf 15503777959) (lf 15503777959)) (node (lf 3178789) (lf 108856348950536) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355835527) (lf 3440987) (lf 9076861010750892507148) (lf 13355835527)) (node (lf 16308936883) (lf 756691601501437968) (lf 16308936883) (lf 16308936883)) (node (lf 123709085556937) (lf 7822284274044454305838) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203773452463) (lf 1107970729880502284) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1225023080250851340) (lf 13086867472) (lf 1044942872669356054) (lf 1225023080250851340)) (node (lf 1548443) (lf 1144052852273938448) (lf 1548443) (lf 1548443)) (node (lf 1728715) (lf 918834384776822838) (lf 1728715) (lf 1728715)) (node (lf 65428660084791) (lf 1130517866820010022) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 8412490009117514285188) (lf 1008900885470511148) (lf 1098987172541661254) (lf 8412490009117514285188)) (node (lf 1630403) (lf 123155906297886) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 1080973869248528456) (lf 1990891) (lf 1990891)) (node (lf 3227907) (lf 1107994370387132486) (lf 3227907) (lf 3227907))) (node (node (lf 11068532865973856010252) (lf 109964249645128) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1679437) (lf 138549740404776) (lf 1679437) (lf 1679437)) (node (lf 132506789159081) (lf 9372026976508780085344) (lf 132506789159081) (lf 132506789159081)) (node (lf 3457325) (lf 11811618824) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9597722763) (lf 3228009) (lf 747675607227482126) (lf 9597722763)) (node (lf 134702322573477) (lf 783720896249823248) (lf 134702322573477) (lf 134702322573477)) (node (lf 46734814781461) (lf 1144009971320078382) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584194641) (lf 137999849668628) (lf 7584194641) (lf 7584194641))) (node (node (lf 10256777031044682629126) (lf 819744752982736926) (lf 936845490522816548) (lf 10256777031044682629126)) (node (lf 532541) (lf 8264916051025648255006) (lf 532541) (lf 532541)) (node (lf 1024093) (lf 131953610063926) (lf 1024093) (lf 1024093)) (node (lf 1144050111280234678) (lf 138001998282822) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 127005875314855) (lf 95668451000366) (lf 8560226106682844512324) (lf 127005875314855)) (node (lf 8412670172896167502018) (lf 95668786282536) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778560549) (lf 1008918473160114252) (lf 6778560549) (lf 6778560549)) (node (lf 3293449) (lf 1130537662458789992) (lf 3293449) (lf 3293449))) (node (node (lf 8707709974640019669132) (lf 13691543628) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724033677) (lf 7379562415175108132908) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792478797) (lf 16844505096) (lf 68726792478797) (lf 68726792478797)) (node (lf 3227961) (lf 1098986069003108360) (lf 3227961) (lf 3227961)))))))
set_option maxRecDepth 524288 in
private def p38606 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13402887768eeb14941eac7110e710a8e06d806500ce0134027805100920a8c3ba8329064e0c7c195831d051a0f545928ae5160a024c57a8233164d224e10d906a87ab024c4498c6718b225e429483d51802317e388818d0b7216f439d43d5a1820f5486d489391264344593835d18bb434c85f8c5b8b7e0e6a600d0c5076e430a578c13903191dd60498329064e0c74093877515e22b8c581c311047e0d4a3bac093024e0ca43ba831d21a21d4c194877516062bda593d0d1160743541db90d28f3b10ac31f873885470ca4193831f01b60194033804b00920d943ce82a30126022404a8129164a2b945828af5164e117c11987a915c3423c1ed80ca85470c7c193879d05463174033879d0546024c06d8065063e2e5c6828c010466013402890d50eef0ef486942a38f3a04b43ce82a3064e0c7c06d806700a2012c5708c6318b21ddc25b8c5e95c3024c3ce82a306520c7c195831d01b60194033804d009e0144025889315c2419c2948711217e089439c4ae1a43e34443bb84b71a6d224e4588892907b20f445fc8bb10cd22c62948711020e1ce41108124912730341198ba08f3b04ac3ce806501260ca41938127160e0ca43ba831d0ea62bea429c1c304591e76025805100ca036c151879c8eef144c27687768f3b024c1948327063a214c28984f30eef109c3b0c83d0eee219c29643e386be0e7a151c365063e019c04483cd07c60a8c3b0812b1a261ea4682476185460c7c3b08d250652049c5a4476180ce0f8c1518329064e0c7c032808901261d841e683651a26341460088bf1a4e1d243ce8d2a8eeb08d411c8ae08edb0d7c2df839e8ec31d840938b068ec30c740938ae90ec22bea341c13907ab16fc0c642a387c6131426083cd06ca0ca4193831f06560c7416380db00ca019c044805100960a8c1ea87750eda22c4291871106ca0ca4193831f063a0b4c163804d009e0144025873923fe18fc215883d0eee1e9c44988af022204ac581865b0d0604a4593468386ca140c3d4840f1a1617ec3414b0398b61ea462c48bf8c524812458c31f1a8a0ca4193831d10a71ffc1888353046a08fc5be47ff824e2bfa341c00b00021a0c38e857104e60dbc162881f115a1ff23b6d21f0eda48543d4c50308be10223b6cbb11a2231ac60c876184721d4e188835287ab0a8c1f182c701b60194033808900a2012c3ba84c509820f341b2831f06561db43d48329063e0cac026804f00a2012c429852323fe1d4c45e88bf0eba1d8440f87ff07a9214e68c8127167d1ea61e684c509820cac18f83650eda0134027805100961d4c45e88bf0f521d743b08523103e1ffc8ff83d587aa0b123d4c36506520c9c18f804d009e014402588bd117e1d743b0881f0ffe0f5416291ff099a14a42048b0b15da2c648eb8afe8edb485c3b68de5187e1e763188d508edb140c207840908be35ec3188c1887ab002c000836f06da15ec2bf80f123ed0a8e1ea83e3098a1304193832b05a60b3c16380db00ce013402780510096002c00380010a5a219c43487770eda1fd441e87a9116210ac429877502221d24905871d0af612041b7881d10461d643b2888b0f3a193c07985a104e60a8a3c3c8a10f0d214e262804b01b60144260852d10ce1ddc41e842b10a60f8c0448b0296b316648f84b038c7e0b1c028804b0eea2c0a5a2c79d01e52c0e1e68329063e0cac032804d00a22d645a28365064e0c7c195806519320ca418f832b23e62c0a90fcb63024e352290ec8bb1079486e446879c9113228444452198d561b3a90bcd99242b04ac68f4c999aa23262909c505062e48463878726a41f22b440f520d8b7e062a905c00b000215dc308836f11122284410520990ce481e45d8852a40b11842055203a3b221a2900c77110811f7645987dc8edf1dbc42b51ff8e220c7416787370e721b6431f82a308561fdc454883ea3fb18ac2b451f3824e47ca5acc4c9098a0ca4193831f063a1c4439a87390db2149429484a1165a2d645758b09062647ee11c8352a3f3209443287c6968b347c0938b449aa3142c2074c999aa232645f18c4b04720c448f151f7859e0b1c13e811123eb1fbc45487aaa3e735443188c0c8e6b1c4439a4b0396d618c458151f1801600042b8836f0b9e47be40f88ad10f947b6083810b01951dd604991b101be12f426087970eea109a8f5c1c3045118be2d785e08bd7070c317814f03f117a62f4854d0bd547a62a6854f0cc1479e2da86fca3cb04ec09e82f68eeb1dd442151e3838607f28f0c2dd0451477e38783190c621ca28e2c31f238947763b8879301bd476e40991d991661ea23cac81901be1dce3b98794a3af0c540e182330296475c20081f8a3af052c18a81f6a3ab204c3f6c8b30fd9474e1b0836309d1236646d88d90055474618584ff2361473e238849ea39b180c0ee51cb84b647260e1831505ed471e27f8110a36f12f48db51c584a60a828e1c58f070947063df866991561f2a333c6670aae19a2067c0cf003203423f5c7750fd546fe3ac88730a951f9e44a87e68fc722ec3f151bd916622c28ddc811237322ec3d947bb90de1eea45cc8bb117146de2608428a36b0c540fc51b38ee61eba8d8c093022646be06f91ad8f5222cc3c851aba356308c04a8a84a357024c04c8abaa35346a46cd84331b6946a621f84491b05469e2fc82f109d1) (ReplayFast.packedGroup 6 0x496e26984cd067e1cda36bc1370082056a369c0b701722b8a31ec6d70aa21b4a31cc63d0a9e18e239cc2e105b21ce23efc8950fbd49662ce85cea4af06ec10752558b26058a929c07f0141494635586d0a49f1aac2c786d0a0bb025c82e524d86760aaa925c5670055492622180b90c8a4292923c44308aa11346bf5245901e22120a3c12f006e07540a3524380fe0322920c07f01491c0e35586d48dff1bfc2ac8702a0db0cd4836523f819a071403f81fe8fef22a43fb523d83f208040e280a2a47701fc05152398216028a91bc4750d6948d603f80caa46704ec0e2802aa41701449055231852605d2917c01d0ad148b62d5922b86ae0e42914c35700b60e4a913c25b05ed489609c85b90ad1488e3348778a44301c43e0c7c1243f22b43bd52178cd221ea90ad1d71089482e1ab839100e2481641488ab0ef147fe21f845514e9213e454884ea3ef15a438986b109d147ce1e385e0a3e316b42f14acd9b9a2b342208da686df0d541b751d7915620a2874c4d509ce1022873c12f028d436638990d8a1cb0d542b883af06dd436635684e8a1ab09bc2b9803b0291434e0988057052205cc3fdc2c10f9622ac3fd50d18d961c92866c3cf09de0fba293c527024902ae29483450e71029e05380110155432e22580dea193141c1ba8408a18f1c4429286f70e6d431619680bd023d430636386c30ad11c9e38883390a461cdc2da83130a0a1c9c2f88c5ca177148c835506d838608d4116506b8e220ce439c4d27893e34463b787b69a17376c39e8de29a0b2d8c39e8b5c99b7336c6a48d430e7a351a66dccdb1bbe1d046ee4cdb8e8a1d2c6f24c998a161c9a62ec70f0e4a1c9c35585890ad12c9e11e869a8ebb00343ae875a900316141bf40d18b0e069c2f240678e5a2ec2005c573028d0026032804d01a20144024804f2186434c025906d0436224c87181390016439c2dc8189034a42ec2b980010012036c870868f0cca17c487281d5028e1f043ae887d00ce19ec2e9400b809a03440288049009e430c869804b20da086c44990e30b3218fc09c8065001606240c285bd21d21cb45f08765867e1cd2005c04d01a20144024804f2186434c025906d0436224c87180db21c2002c0328067001200040d290bb21b215cc2e7887d11021d743b287c11002051c16181cd03aa0d1c125869521c9034606d804d009e01241af80d1218a16fc1cf84b107b5087e2db8c5c81a3013c593804d0092012c832821f01a2048464c421f809e2c9c026804b20ca42fc10f8c99993201241af82b30b76129c1cf4c998016019c1de8cda98d71a3c3334b2780922c9a62ec3bd07b5304634b83bf0bd12ffe253839c96b314ac0964893827216cc0d481889117021411180c890e71bac29d85ce904b098c17b477184b60ab23acc8410ff91cee0e6824a8d071c4439d42a3858622040c6c88d1001002e14680db00ca019c026804f00a2012c024800900020a8c00590e120da436c86990c3043604e40c681850a9a155c2cb85b3034a438c85d85730b9e21f43ae87c1028e07340ea887321c9002e146804d009e012c024800b21aa43143b8868280170d7c146804d009e012c024875921823a6c85f90651d3a0edc1cc853507b615342db85bb2196433441290c90016034406681230022021c445400b809e013402487a9218e0194033820300151d66026804b009216fc341875911264342592c35d026e0114015488b870a11cc274487387fa1a5431b45358a6a0fec233482587fa1a542344759876e0f6a327c593008a0e0a005c5a1001600242b6866f0bda173c43d875910e6222c2a586dd0c9d1dae432882485470a8c14680db009a013c02880490ed6438434190c48ed70a8c146806500ce0134027805100922c9486990c3027206340c285b90b66069487390e30ed642ea592c28d05460194033804d009e012c024868320ca1ea406790c702520ef41ed84670b2e0f7c8f84841915a1f023e4c6ab0e011ea61df879d8b620f6a3b5c5990ae200240008b590b9e025c442814708bf1dac3e442158432085417b42a38546036c026804f00961dc463542a385460194033804d009e014402580490f3a1ea422f846907b61a5411d85bf21920fb45d1445f80960144027804d08bd1ea6836821b21851e76026804f00a2012464c4531810e032a151c0db009a013c02582a30a621dc486a477786be0e623b8d06f04364312298c12900ca019c026804f00a20124298846d17fe08ec11b809316d914c6026804f00a2012c3bb845f88be086c1de906c8547024c151445f877a430a1edc35f07350a8e59282a301b60224682850306ca0194033804d00a2012c02487a908be10241ed80cb20dd117e231845f0a6221041198b95174a2b9c5d5851f02321ee43a287710f3a2ec23d4c04900a2013c026804b06ca1ea45ffd0d306be317257bc5bf045121065ff8c1115ee305428f81190f721d143b88c190f3b210438883430f393416592812c9933434c85f877718b70d7c62d4b2580ca036c0498b2498d7013486a4c438e861cfc6214c67a3da399a600c14d00552c960268b251802435262cc5170a3e30a2600c04900a2013c0268b2521a642fc593c35f0b7e0ef41cd48bf866a0d4a3d9c8bf0f652c9611a823916e92c162138af5a4021ee2570c3350ea51ea63d4845f15c12b96260852c8eef)) (q (ReplayFast.packedGroup 6 0x45c067478d88461e345a2520d8b0217c43428636968b168c211922a905f157c33248239f9a445485e920d2216012494a83c7096212dc88992a3252a442c1ab80490b6642bc07388232242126414a882e904742bc88592bb256e208c88f888d04e612045a252bba15e4adc88f857b09020dc295bc5830d561b54367870104b64abe18b8280a4d71b944f2520da17a3f3488a920d2216012494a926b254743cc0cb807324462792935d10b0b6649cc88f90af050e09cc656520d831e42f47e6910b00924a54039877f10ca1f4c4f292af21e5279614892b280cb01947e648a582724832447c0770d4e1bac96687d4903f0d741c2478d81861e34416479f8a9e19921c8c8ab0f3d019688c8391256e01922bac29102e914fe1ae8043257d14f629e853b0a72126493d829510622294375406580ca4b2c88a806521fe01444474065a22a43fc885929500a2019429f853900e6207c3c090f3101e224c4198574903f0144039877f10ca1f4c95d817480ef04c403b46e5a52a49aa2d0c5ed0c21019640f92cb103e01940c785b321fe4a8c88e888f259e444c1aa835f07822ffc939839d0bce448488f84950b021684353911b0bda1cb44f286e4911f4a8c88e85b30272063c0c48203222a4b4c95e85750b46223c88d52d9809a42f240fc81f256e445296bc21b11254b262ad855d00554aae1ab829b24f64acc948d2911061207e40f912100a24aac414c82911561de494a92c580a201ca955c35725554b061af858100860eec95fc40507054ab62c292c4903f4ab440f90f3252a013c885926b25664aee14890bc903f207c956d11517ff0d7c2d783c117fd207e09c85af00a24abc0c4881f254b4a54039481f80a21e04407883321fe15d695192bd223a168c9154391a232207c2ba92cb0aea063c2b585b30bc6179c88590ff0d260f041c8911aa3e71f2c4558779000115d695b857485530a9c15482f68aeb445402885750b6616bc8799121252a4b040384575a22a15d489080510a7a4a922bac57522291bb634292c28aeb01442ba856b252a01c43c0877f101e219441987d30dda43cc95486ab223e15ec88992bb23e51bb62b592be8aeb446c2bb911306ba15d42d886ec8aeb14f488a80510aea16bc89092a5a52a4a940384575a23615dc8898575223e15ac29e853900a20d7494a83c7092201c41c288010f020054021880f10660e4c24a84bb0a0610341ec92852559207e88c92c9103d4b561dd85e4a59b203c45352c9a5924b349694875915a21d42a548a590ca2292969c581031e4aec2f1418b8272062a968c77b00dd4b3e2d883bb0b0a179a374c6e900dd4b2695b92c8a59b16cc965d0f3032e442a447c5ed111d4b2688d839122154b1e03f80cc872344540288357031e065c87990ff027216cc0c492a3257a080c88e85ed0b460e44447c83110ca223c3388650903f446495b881ea46304c402780778b5248c203ac5f10c6d000603a800100ed4b161dd85e0a5630d5401a8370903f207c95890f2a58717c433252c1a2161dfc14988650fa64aca958d2b122154ae634285ad0cc94ac688a85ab00a24a9c85e52a58f02203c41992aa903f442c88c85b302724a94958911500a24a54038877f10ca200c3c0880f10661dec456881f06ae4ab494a85810582099c95c911f04e642ba95cc6ab25714ac614692b0a57f4aec95785e2a5771a4c87f52a5a2324adc952521fa3b21ed2376c3bb07351ba690f881e8a831bb42a086e8a56f16c41af83c107354a9688d91152232014494a80710efe21943e992a5051a4acc87992b700a2446494a80710efe21943e992a5051a4acc87985b30272482c95d818921fe4af6951821b223a108c83c52bba55e446295cc6d508fa124495c52b3826216ac0ba52a580a24a540388781101e20cc1ab90bd24f6448495992a521e54ae61b89112a56f168c88e92a321fd4ad6265885d116621a429652b38b6604e4958c18b255f06a487f52ada2424aae93d90bca54b4a9487f52a782620a440ba92a70f954a962d785ab02620d5c3bd87810efe4a94456880f10ca1a3443a88330fa6447495485ed0d4a152a954c357026216ac0ba8393051a125438052a58b5604c41ab877b0f021dfc456880f10ca21d441987d3072605cc24a8203254a1c02953c8ab0ef201d2952c55f0d4a19942a585ed22394a8e10e8892a543099c160529f8346442a93fd27f0fa94a7614882730ff649a294dc00f003e163c2488384a53320a445592978ef201ca94ac031215d078e0f681e305ed4a4e907882aa52321943e9528f8ada173a946c55f0cd54a2e8eb887aa51309cc079528784ce1b5262dc06118b54a16355858f0ad120be93d882f0205470e1ae91c2a5070134081800300e54a0614d9268a4ff203c44285caa4fb0e841dc85cf0ae2444a417d261105d49ee2d38499072549e692c805124ef220c93ac073056721943bf42b185620b8c15952738b06179a86ac12f21a949c6367825f0c7949a60989268a4df04c4149819902ea485c2e847cf8f9e1e36450878ca4db04c40cb817324d7488c03952698b3e015c0ba526786be0e5a932c13101ce0a440ba926382061f44930c88d0f410a2e02f839a850f0a2c16d8286a41b0184906489f894e0e5a372c54b0dca21d4456889ea4bf0f142c285e0a4bb49743a6874717c549765ea874117ad) (q (ReplayFast.packedGroup 6 0x1f540b94c5f843a27962dc8188918316fc1ce48bb8b620e72459c0bb0eb922b602d92a89157167c93748a9809e49b2451c3ad24f122860cb92a6912f0c248d847a58b3e1e923c4c04f0f1114f602c853c912b04e462f488d8e2a469a443c30b23991e8e1ae87a290f30a4c443487786ba4a12437c05b255521b61ab927a90cb016c4f2400b825e002a431c70f21a11c9e39390ba90c310cc866471d8e121c720a2c12f02890526097814886db0d541b6437386aa0dca40dc2b7238905de098817682e304c40b8439386ae0e4a0b9c13102e51cbe385872e8bd708cc2f5438f86ae0e3a1cac35707291ef640d87bc8f63206c3d8479790361e5a41dc86f10d9203e437883a8ec7203c3b14769901e1da23c0c80f0f011d9e4328766906321944184839912a20e23c9c8950f251fbe45487ee900f22cc403478391661e0a41ac8b310691aa645d86a8901322ec404407d917601f23fac8bb0fe9217644688c090b7223445141c191420702424c8a110911e1645687848eaf22ac3ab46a9912e1aa22a5c8790a95203643b854a8997218c265480b90c2132a404c85b0995201e42e84ca85af203416b47d990120b5a3ebc80b05ad1e0e40382d683831f5c0e047638fb2070203ec78300f900363b1800c8ebf1d7c00647578eae00323b3c76700191da63b4800ca22b16ac02d84172455444e2db9266968b01545a2510b80b64aca145c35f051543fe09b9254a1e71c4c91b41478af2051a86ac05b24591ce629187388a4f041c2934c998e1e3262862c51f2189431e0cf90d490030d7440040d18b660342445c05d111503a608480e88d6b1c4c35a41cb8276072a399c7110e651cde3888736831304e40c441878272061a1eec36107b9058e09b816282c304dc0b0415d826e05720afc13702bd061609c818487030d741c0438786ba0e1a2fcc7150bf11c9638787248e471c3c39147218e1e1c821cec35f0739099609e826488f70d8c23d415b826e056a092c10702491ca6387872887070d741c1437f86ba0dfa85ec05d25ad42be19f90c681571c44055464f86ba193a7e6c50b23bd1e8e1ff8382840300ac2ad818882eb167c09887a302e907ee0fd82dd0401229e33785c887330d7c24a8398913f16dc1ed48578be218ca29fc58b0a7d200e19d91ca8f5f1ebc16b886f10191f5640787d48aeb06642ba47fba42e17323e6c1992539127e26587cd093d1e960cc80770f47485c2e742c3a5161732001c0031f9a4a7c7e692d905851e8633a85ca8a8316ec44f439f80c20f6a161d10b1f9a42bc1cf8003075a445485e80e70ff6125425391210b360a5408187a10f4a1e8c446880f10ca220445388030a821bac161853b0e8a172a3fdc39f0742000c7e683ad222a442c85783b3222642f43fd835d0b860e742df81b310ad41e6434884d91662132447c03500e521ce08b812c9053476c1a6439f9f9a000c414839f092a129c89090bd22160a54447859b10e540de240837186aa0dc2442c6750b990e7e1cf92d91f990e7e885839f254a3f321cfcfcd25b20e7a3bfc13102e90e7e3bf88650fa61e04407888510520d7c00190bd0aea43cc03085bf073e0e74890859b24f915d6098859f0ae90e7e1cf88289d8f0c5c17b4829a22a442c41490f3217a3f34028926a90533f3402880030b3a0d5c41490bd1d8e40dc8908499179d40de7638fcd00a243fc81b880f0f024a9281bc5bd0272000c2ce8833110a40dc0c4805d20f22d1488e928f0ba2446c33692c29d8f3f3402880030b3a0d5c7638829892a20a41c9511981aa01c2763cfcd00a23b1c95250378436087483c8b4522393b1e7e6910b217a000c2e181b300a20d5c3c0877f101e21944198885100649ec89085bd24b215ac2b78571223e444c35584910e021b5414692a090e722144538872911f203c3c087a52505217e0188072873f16ec1af839e90af442c1af90bd0ff60e742dd85bf22420ac414a8b908ff7000c030929b21e64a7488f439f80c20e7a3e6c8571152217a3e5c56f24b11db6030876c87371cb46f443978f0249142e64385a44601b2032c05724c9000e1cd90f322163f3402791190006160c88f806522421f34857406580ca44641c285b106be0e8444f4003a2163f341c287fb217a0e6c879829100be41e40cb804f026244642d8835f00ca0e842f385e1035a19b43468693223a446c2d282070bda05d43ea87cb0fa2203c455888d11221de43d08651072e12540828103016e000c0364887832e013c2d4888e8ff70e1403283a10f3a44621cdd119070a16c41af8065074201841cd47cd84e61e223cdc8ad110d1e260cb82930ff601da3adc8ab0f111b9602880e70536126493192b2870b3f3488a8ec721e642f488c8065074e444c2c2835d2216065c94a805b02620d5c1d089e50f9a1f2c45688ab0eb61e6c3bc86e500da0e1402190af206e039c045800c913b1f54360880f11393b1e88c85b300ca0e8487f81a90bce161488983a71f99201645d880505ad208e3d0888d0ef91b9623e8491215e447c073928880cb4464032882300c23f3402490f3221642f487f86e50b521694890911d0d1a3b1a956c5b125593b1e2d88ec70782129c2f085510b06160437d8701223e446c19f82ab05b61c643918d768dcb065c14881310dca05d2411c0651046446295dc5570bc54ade35586faa547) (ReplayFast.packedGroup 6 0x354103838502e54af61d09309232e017c45d8495257a42da984c3a1202e0eac984919ea60f468c9838218a5f715fc1b752f58b624bd2978c5a5005e035497842199126304497d931920be405c8cf80db0432448c0179313216e4c6c1d59175232e09bc2d8806d24e61dec8d28841263b15f40a4531b9126304497d9319233e417c80b80db14e14c6697d93098d2e4c32982c78100e54bee10c912326120e8480b8c1120be00bc98988932346036c038877b241e477c98c9188a3bf15fc8ef4219a02e304482f88932346086497d85970b62465c966919f07924c1297dc58725f6467c34b85e525f64c261e4919ea5f74c248c490171822417c449842f25f54c2610c85871822417c44991a3202e4c2498a919f01b629c498cc3bb232e4c5e2d192cca62b1a5c988c3c50bc94c2610c8c1120be224c8d190170b2e16c42d9919722824b348cf83c525fd4b3601780db082a482a10cc21903c2079c2c38137202e0e84966918906ba01143278161103e1244142825f25b615a42d891970756467c982c6970bd14b6e1ec85f8a59b0e8480b83b1074e4b3210cc58702be057400792db228216cc0c4818b04324bb612d82aea5b7161c0af8045234616948c48c1120be4c4c449901725b61de4334817304064bb48cf92fb8816036c53952ed8d2e092296dd017005e01cc03683a1074e03548cb93052155304680b9309182200b401992ed2245304697d93090d2e4c4c44991a3202e30448a085a5262a1de403983a125b6465c2d8828b0bca42ac2c3820722464c440b95315a34616948ba88932615304697d93090d2e4c4c44991a3202e42f4855931500e61de48eb8b451822465a98ac3a10bd11d663ac82c0a627405c027804b228242f485547c58f8a03ca984d1a3035245042d29017009e06ac891917525f61a5c44993092623405c01987d305664c3e03983a126194b6e80b92db074e010c8c4530d8a6e11b297dc8932346405c8cf92fb035606a48919175228200cc2d2930d07420ec48c480430b0a207c85b847d21da039c13792e701e6486c3e8530da3464bec983c1a92282169480b804f0356448c019917511264c3239dc73b02894bee8cf901725f6450485e90ab01b24c1c80b90bd2156012c2d9889323464c3c8c4803500e21de48eb8b45232e0f04538530f8b0a0f1c2f35307a02e0ec41d59189259e465a97dd1a30b4a405c027917511264bec97f9307232e0eec8c48035261b01cc3bc930b8cd24c2697390eca60f468c4498415223a43b2866c20321994c1602f879ca5ff05948ba90ed05620a445c452fba02e0eac97d9196a5f316148c452f38b4a013c06c92f1840e4bbe038922302e5224e8d1901725de4bc48d092f91126417c02092f2a5f3003c0098011202e459c97f918907624be434b919ea5ff405c59292f2a5f30e840c79017074e465c2d885e522ea161c0ce91229127459c97891a1005a003c80b889325f14bd61df828a9127405c85e88932156080c025807b01aa1e348cb806f0ef21d6c98352f1a5fe405a81bd03723494bbe8d1901725de417c97a930125e2448c1d0818f202e3e447c69175032e459c8a092d901a2018434b91970756467a966d197233e16c496652f1a5e2405a97dd017259e30448c483b1233d4bd680b802f25ea465c97d90ab00960354037877b0ef21e143ad9301202e035403d804b260a448c0c9914122ce01844498203260f030c20c87a9233d4c162d89017005e063c2c3815f039a026c1ef930323120f9c8cf83bf0bca1a5c8b3530387760e0a97dd01726064bec8d0530380be063c80b819b2282459c10d92fd8b7e062297ad01725ea42ac97e9301a3424bfe0d19174a5fb405c97dd167217a4be68a092f7832e45d297ac02f01aa4baa902d20524554bbe80b92ef25e7448c978c19d22e94b6e80b83a107560e9c96d52eb80964baa977d175031e405c0d1916723424bb60f492dca5d72d14902d20500dd0b0e161922aa5d300f41378148a5cf015c148877ea5cb16440b052e384b60cec15752e18a9a0f6a96fc31523c54b762c3815ea5b7467c8c485850f454b662d98587031606240b0880302bd4b5e2c98160a5a70b940fe52cd8d2e1792965c59302bd4afe0f4815ea57b019487647c5a4361f12959c3ff08dd4aae8b38221258d29ce1f38a72a5530e841dc83bd2312467c33b91208823167c0cd81728817102c2688410a54f08942dc8af093cb08944f251c5a38a446a23cc4790d6603a2952c59d10fa21ec90791d721ca10dc91540fd81ce03f2950c33306a5211e01c83e7108d47363ef87d6908f11644238845241e475c8e6529f84b60a0294ec6eb10b6220294ac26321e54a460e48568810317dc04081caa51716b42c086850bc52b36295845515991f262d787c8a5130f948725285a1ca174c22c527d8d1a47c293dc33f05ed49e62828720a4df15b433e85c8a4db015c2ba526b81ee1d72932c503080d498e2b785cea23700e488d525586a60b6c15552458af60dc288ec291223948de2d792b6a45b137c20445d3909220822e8c5d30a72174290bc5290249477e1f3836ea39b0dbc29c922aa3971d5c40e51c5a3de44828d8d1210ae200f443e920f06e1469e2ce922aa24315c42e6511f8b6e0e7288ed0d52522442a88dc3e721c9433686690d4a1a31ad42b447cf81861f3c0b950cd9066)))) (q (q (ReplayFast.packedGroup 6 0x51489181e920be01ec3ab80eb05891cee0e690170062035482f81e9224605143e382b325f115d68b390b7202e00c48ba839f2282065c0e690ab00960364036877b10821cea2a2d0b7202e45d41cf9141032e00c4855804b0aea14e42a2919f01b201b43bd877905662104334888302e6459c10187850496073439dc73b028a448a3c2c0e5202e19b434691a1076a174239dd017216e00c41cf914122ea065c855804b01b201b43bc91d70ef61e140e681e920be01ec04d83df07ce462432783a1222a0ee48cb45458aea14e485b901722ea0e7c8a08197006242ac02592b322ce151403988a90ef6080c3c28841049a092c0e68145224606ac0f491a120be15c403d80d52312026c1ef83c30c9d051613781448a8b459c85b92b30aea15ac80b9175073e45040cb8031215603941d08545234216b497c85e50ef61de40d588410cd2448c954826f04061cea2a2c3a10ad615c42b9856f0a8a46222bad0b7202e45d41cf9141032e00c4855804b2526467c9599299234215d4036807301aa0ecc82f91890a6e49aa2bac39f22824a648d0901722ea42ac02587790cd215d48765299a526467c8b390b72566405c8ba839f2282065c01890ab25f21dec3bc88410cd24a6410192a8a5f3405c025930ea5530e7c8a09017032e42ac02592a8a56703943479166a52742dc80b9175073e45040cb80312156012c07280d900da0acc44192930cda459c34691a10b3e0ed42e65293a2ce4a4c8d09017216e00c41cf914122ea065c855804b01b201b43bc86690ef6210494c8203255305c414890eca533093412581ab039a439c8915293a02e42dc018839f228245d40cb90ab0096036403682b31106167c1da85cea4ef4a4c86a526b87864aca913c59324ed468e345919ea06f003c0b04f91834e0582635c6af04c9224e44992e92245224e2b585930b2240dc8c4485590aa126a442c04307011516891929923490e7e1cf91668a6b164c0228386873f039480b839f0a6a1a34980453581ca08742dc879f01ca08742dc818f0312003c0c3818f202e03947c88f8d22ea0674891815f02c2079c0f0825b05ee0cfc33340c1a4560e3c060854524d50e7e072821d0b720e7c8d081a90d1a47c4072868d0f3d129680b83a1074e4be42f2439f81ca16e48559017094a14d41d083ad073e465a29ad0170096446482f8535224600cc0394535a02e06940f4804102be164c4479188894b039410e85b9202e42ac0258f911f1a1de48eb84a5224606940c48187001e01848cb83ad0b3a48ac20b919f0d1e31ac332833f0a9e17dc0af816103ce489a252c77b108245d486390b68433157c2a786d481cb086425280e520be224c80b888305664cac80b889301ca417c25285348433468c44984a50432468495491230ae6166444252cd8436092288cc02f00964462954d1a30432468433a93290566220c25280e520be468c10c91a10b32224c80b91210b9a4c9c8c4856b0ade467c02291a5259a12448cb92a9103d4ca625280e520be224c80b9329265700240005329894a405c072905f005e224c0395327894a468c10c91a10b32224c2e691210ad615bc8c491a507864a662489277808a207a29ac02f24ed0e5e017859901b619dc1cb8070894b08648d090ed094a448c2b99298894b405c876804d01ca417c1d0821923420ed48cf83ad232e0ecc8c48535005e224c7c88f8d0c9e0fcc1fd84a300da1ddc3bc866909494a66072905f074208648d09017076a467c1d691970766462429a802f112601340369017043246841d99189075a465c1da919f0742039482f802f11263e447c6877b0ef221043348149094a4a6499384a307e60f6c2a68557070600441ee532787f612341bf858f216e09d48d244a5843246848d1901700c2017c2525299a02e08648d083ad232e0e843bb44a5a2824cb485544a3894a128c2744535a02e3e447c680d52156017c29b87770a6a119c25284a307e613a2072c2192342224c80b80e507420ed41d683b3233e465c8c4804307fe4cac32783810ad6163c891847d234a00cc85b90ed04ea039c3e2c7c50291039680b930901c903fe10d92c681cb08648d080e5224615cc99191a30b32224c80b80730566220c44240e5a646224c80b80e52156012c03980e521564c9c8b340e5808204dc9919299232e0d7c10c91a11126405c03f805f0056039491a8117265e01cc3bc866907224ca424a80ff21d94cbe9849016a653017c80b80cd07c6080c2df9328a64f405c0258041043246848d18779056619a4441932722824cb61038410a6570edc98c532988224502993d1a3043246842cc889303d206940af856b0b9d4c4e2b89312a647304480b5299a02e3044991918925324c9c8cf5299a02e01448d18219234216644498415253248aa993c3c30a6e0ffc23342c38b3219dc20a82c2a647468c10c91a10b32224c2b89323264b483c43e8884a64708648d08571202e014404491a30b32224c7c780730ef2475c91583930836107c20a9312843308648b353218a6e119a98fc57f06de439c1ef81cd24814c762c283c526314c6e017806ca633010c3d1531386e20dbc27a847107e220e44055309809a43b2983d1df23114b660d392d8a57b1de40364c11806242da1c2c2712639086644991a3202e4c4c608905f005e08640d491752282169498392bd2156) (q (ReplayFast.packedGroup 6 0x13bc04c8113202e4da29b9c7f710294dc638a936f8bea13a29b6c13b0272089a9b5c35d06c2101a9b4c4ef07e14d9e30f86130ad14d9636286c90ad14d8e28885151a814d862ac854d0da94d7e312840e90e313cc9ae47978f2e21c20efc06b01c5076e0ef82cb03b54d76184809302254d6e236840aa2ff45fc80583a7231501d63438074a6b30e8c1d88feea6af05e4115535585fa4c029a9c59102c54d460be81ac845f149439b422b845e0b94115534f82f20ac29a6c65b268d4d2e37b82aea693148c9a3c34307a94d16326820ea68714149084a8b955e08f45455341827e075a99fc5bd030d4cf635f827aa6770c4c908533980ba061299bc26910094cd63f78278a667149483553318b1a057a997c20f0fd610a2995c6b108f54c8e991820ea65316340ae53278c8a083a991c7bb0fd14c3e0b38208a6170b5413c530982f208a2983c7e3041d4c060dd81dc87e30f3c1f852ff8302493297cc76710194bde37886f525cf188c30b8568a50f0c6494352d582960a02963c25b05094ace9008428a557136420652a78b16207a951c17d05554a4e3fb87b6a50f14148ba526b8b72061a8d2c65b068608a402e822ca343064c89448518f6221428cfc167053d465e1e78428a31308443f387f8a2eb189c908516795ea10a28a0c25302ce1f5c3f3820aa1db16ec93350cb8dc63752861c2eb03f142de17281f8898b13141f8448b891613a2421c0f102291fae3f58842a02f20e43d64fd78b2205727ddc179044d3b1e90084269127161c0ae478582ba056c2a6800f03111df604b80b5023e432c1dfc7930f710b1616283bf00b601647dd43bf858a3f5c02b8fbe858b0134027805121850afe2c292d484270e14138875881cb4ba43e0800080f342dc8ba914121da04fc99180e5058a084c4599197265e01e41df8785202e09bc039877b0ef21df44208669031a05140a48ec7039a15ac15f83471126092c8b3489380f2224c07242bf8b5a0afc14680f70bc21a340d6514181ca0b1410988b3232e01e480b83ab233e448e345930ca1db01e41df91230356459a109c079078e084a763d32f0f0a0b140728203044a4504608c5ab02e50e4636a86cf04b63b1a109c079077e177c2ee83a101ca16b43c282c5202e462401a9167044206ac8ba91230afe19942af82130ef6483c4208371070a052423e92872349084e997926a80f3405c9848079232e03942db82c500be0f8c25888b280f3405c608901723420eb416280e524d61de4334839121da01e42089141044a03dc14682c5216e4a8c07e4079a02e46841d6926b0ef243b43348785058a039403c828d01ee4504432917481ef01749534079a02e46841d6926b0ef2475c2ce90ed0cd20e4c91583910ef60d5c3c282c501ca18fc885914100ba01e407e90b680f3080c0568117218a03dc19680d30f7201e43f3875d0266084a935c78500e6405a922c57300661dec3bc88410cd2002c0a48411060606ec454505f8f8e0acc7c7d32b00e522a62cf804f08224aac3bf44a58fca083a1dfc785058a02b4072863f202e3e3c4179141009e22a48918033094a491402f926b00e21dec3bc88410cd24a4c963905f077e46842cf8573001610443bf814903a6073c955c253064e4aa610792998fce1f5a1dfc0e5058a4914949805f258e417c2529017105e450402787851152448c019926b00e21dec90788b3077e0eec983919ea527129480b80e5058a20bc8a0804f0f0a22a4891803324d601c43bc8669248a22cc101841107824682935c0e5058a4914459926b077a467a935c2c500be039480b80db2556417a922c4a5202e22a4891803301ca0b144179141009e1e149229296a4bf0d142948736a48b465c07282c5105e45042d58785261645d28d1c5230e6d129616280e5202e0e844599197075a12948d048b380be227a252c0e50b5a405c1d591a3094922a60729017115222cc1d0889f232e0eb41d591a1233e16b42c3911d8d161792459c8a901ca22cc8cb85b7113e42ae25883e293cb120492248a9858a017c8cb9017115246841d688b287af483c0278131006a15c43ae837106de0f5c27a84292402202a464c59307864c62459c0e5058a20bc8a085ab21da405c027878522ea0ac497f88650522447445087d3056612e40398b8d006a11048c483c3233d22a6072858723e2224e34691668f0b0b14072818f105e1e148a0482f80ba27923c2d2f7202d1cee40287db03b915d62ac882e873f01040af42c5a156405c025839f228242dc0189175032e0b148cf80d900da43b42a2c779072219a43bd813125ce0a44073854302e222cc07e42c58aea151485b901722ea0e7c8a08197006242ac95982c501aa417c3c292f8858b459c85b92b30aea15141a3901722ea0e7c8a08197006242ac025806d0efa0acc0c688831126448c39d9189058a099c13991a50b2205740d591a10b3e0ecc2b885ce8e77011439d90fe91271dec42090170062039413790c7029246842bf85ad24be46223c2c77b1082405c0188785224609bc8638149234215fc98e91888f0b1e148c483ff014d1e163bd8841241e405c01887850ad6161c44983b323411e16020877d031a0d1c0b1873b84ce0b122bac545068e42dc80b9175073e45040cb8031026242ac02581cd0aea467c9599167047e1cec03688c90ef61de43be8841031a) (ReplayFast.packedGroup 6 0x41c29b83530259303e0178f8e97db2fb42dc85b51ddd2fb67ca85bd1dd12e0e0288392914717c4912473b9df23c040e9c58b03a5073e2f883d48207040c78281cf12fa381a0e7c1031e0a073c4f8873b005a38ec00282f105be135445183a11c0e0ecc1da83ad1df23c0477e804507fa07dc75f837f0922303c0a487c705662fb42ab87250c75228e0818f05039e00b471d8e071f1e228c77949f18ae215cc77c80451d7d228e15988830ef6210490788a31df215c488d8f010b9e16642ce8f0d043e3bf2451c0451d7e431c740473b839e00142c5858d008d073e0e78103000a042c084873b114600aa4bec1a31de51cee0818e3b05e20b7c09b81f71e0a04dc75f81391d9e06540d8873a91473c143e18ef906be3bf42b88e3b0072381c77981a3114522a6084810b0aca492a3e1c58b0786074e1fe8382839f040c7828def1c760014178810905be042c78087c3005604dc09c85550ac607dc75f8ecf006e15cc2cf819512fa27c45c185cd10fa21ec44188410cd20acc873814903a6073c60792a70772381c77e9317223222a2607c4911d0209d47884b83876a381a4f8c1031e0a1a04780497d9e0238ec27384d51df210241d791c50cda18da3e1cf0102063c1471d84e709aa0d741af8ef908120ebc1f383cb13b5040e273810909aa042c08187c300560d744be8f01081238ec1ae8ef907ce280a4bec103028e1e1c00247c38206051c002858105e20b7c26a81370ac607dc3e18691079218d4411d38d0e491f0e16f82f1026e07dc2b18139020600142c08e3b09ce137417384d51e021f0c77c840907ce18dc3428f0d04520f544be8a070c9a27c23e1c1371d7e0b7c17683c71d02207c2488f11051209d44a68093119d1cee48c8093118d051e084810b2591040e7038103031e051c77c8e3b000a1cec78080db07621f0c1e08efd00a219e633c928b1e1919e620a8679108d1f0e70381471df20014081873b1e020ec471d83e701b643a4555479d8e5a356a39dc18f0b021a441e485e51de616cc0cb8ece8207051c77c8e3b05e20b9c08185ad0b6616c47868ecf04523bf4703805b0216041c1d392f126211a961d083c107923bf498b8f008207051c77c802d000a160471d8e8102061a142f886a507420f041e48efd1e0243a4703804700a2036c1f3863700e205540a6877b1706483c078836c82073a040a38ef9005a00142c08e3b1e1a1cec70387871e02036c1d893171dfa0f042f38103034e3b3a3c3c5810d224e1a39dc047028f00142c082df09ba0b9c17680451d7e381c740809b078e051c35285e107aa3bcc140835304de1cec248863d0c4a200239dc2df09aa1c946528ccb0dcb1d0466646a58b0215e634285e08207013c45d8bff1d3e125478a80e7271e0a6c4118102828f3a0470385b30b6216bc76786e51df9001639d879d1df2011475f8e07000a026e0ce8ef2800b1cec7848e3b0f3a3be40228ebf03aa381c01681470f861f1c3c382b30d4a3c142bc8f0107d6036c1da809b000a01c22bccf051d7e051c3e382b31c0e0f0c2bc8bed1dfa0eb46074bed8516417a2bccf051d7e051c420887d0af2381c2cb8bed075a3bf410f8f0d17eb19bc2e54bed9d7e303c70346a5808a3afc7848e3b028e1f1c1598e811c0e00b400a801705be0bc40fe8bed270a1a9477e85b30b5e3b3c372cf150dca3a7a5f6c3c71c763c2475f81d51d020b7c17881fd09ce1354176840d1e0220041f584911e220a2413a8bec8d4b0f1c2c28ebf1e12051c3e382b30f7e07542bc812f1d020b7c26a82ed270a3bf4352868b271a1ca4788828904ea1c645fa46a586ae3c2427384dd09aa138c4468f0d0ad217b42d186a4a70b4bd482fce9f1cce03549c74c0fa0be051a3cece3b1e121cec2bb83ed181e381c016938507420ecc1d3879d1e094e161b788270f02024c0379383809a3a7a607c4d509ce0d942078e3b1e120fb42bb873b005a0b7c17881fd2726381c9c18ef3270a2fb40a88b6f0346065c7828ecf0b664e54607836f104e1e041e083c91dfa3c049cbc05101b601ba9cac3a124e54e16740938501e2303c60e83b3074e12b478288bb1df94e0e740836509aa138c788849327054e4e1b280470e751e763ce8efca72347b473b538f809a01b29c6c5830bc14e2e1f683b306dd4e261d083b511663d4a9c3c3c90bc14e1607884b718394e0e2408c1c8d4b1a948df537d9c1e01147004959894e0aba39dd38512b20b7c17881fd09ce042417384d50216041c7848e3b1e1a3afc9c181d5081e0d74015813904523b3c39d82072623034c733495985be0bc40fe84e70212135408581071e1238ec9c28ebf03aa4e0c206840f06ba00ac09c855d11ea3b3c988818f26fa051c77e87bf0b56016c33481730406034c4ac80bd1ccd4c4609c8ecf0aba155448c81951e0a1a2c98853839d7e0754084810b27060fac1f68f011df20d7401581390aaa3b3c1c183c51c0e06c40c98918a70b38ec78482df05e207f4273810909aa042c09b8b250056103c77c83ed12ae024c46e53838212042c4aa895700554e069c083eb07ca39129c0ce4d07da3cea9bfd1ed044d4df61ed83bb03614dee04a88ca8e770424085894b129200aa14cc1bb0e16077439d87db11721f8c39782990415218e284831710c54de604c8112a6ef05e40da46218c2a18842b453758866))) (q (ReplayFast.packedGroup 6 0x1f3e1d98e1c8f83014c72a8109021623643d4c0d51c391d6e0498948806f014c72a810b02122c94765803700de3ddc70e8e9123da39dc06a804b03423ca403687c1218d15ce2c78f8e80a701bc7bb80051ece041c2a18f430ae215cc7ab889f1f0a014c01680411c3a3b2c1d981a10eb60dbc1ef80a7077614dc237824302591d6e2cc80051ece150c7a185712649014e0378f77000a3d9c2b98f57113e3e142cc835f0a863d0c2b881090216051c050878b00560a2c0e68ee5026e39dc7658053040e00fc0ca875a8ae701bc7bb80051ece150c7a1857102163c242b987a907be1f3c05081cd03d23b2c01f92fb104e117c87381a11c391f3e2b980051ece150c7a18571005a01041b78e1d1d96209c02881a126091ea600293211ecd150e02185428ae70eb470e454387fe48e21ddc2f105be042c05180a7008207e2037c0051ece01bc3d48f5723da39dc21191231f090e0e1d3922a817715fc9748e9080df00147b382f105be0bb43d48f571c3a01bc78481a903563b947658f29017639540ff8e91050209bc5f78093152d02ee01980051ece1a5c98e84691e860f7c1d3927725f501be78480051ece1a5c70e87a91eae042408591ed08d211b4037931d1e860e9c4ee89df0056027c095824e80df1a5c27382f102120b7c17384d50216103c5928585262a07fc2d685b304620922002cf2907760d740028e55008601bc3c58ee51c3a15cc2a18e77009603641c18ecb00663abc748854500d901be7948e1d1eae0eac2a18e77082e3c2406c83831d9600cc083819d241616742d185ab1eee3e1477281a9043a2ba45bd80bb00dd1e2e084810b02720184015457387061e2c76543bb885e3d0c2a18e7707063b2c0028e550776073470e80d90762012c2b9878b833a3ca22b9c57f007e4884873454387063b2c0028e55085e042c0838f09077607342b9805f0a8603247a182030442086c01f857f1f0a3b942d28e1d0326013c3add05f21cd15ce1c18ecb23da387402e8ee503263c2408385730442033a2b9cf570b56016c70e83ab020e3e1420a90cd019d150e0028e5500860d742178f0907760e0c76581090216041c02f80c90056051c110821b046e08cc7c28ee5057e3ddc0ca8677127d0eee27384d50216029c0508043080d0e0e0028e550082030e0858f0903d20282060c28502c100060d18000800b02240608e77018600141c18ee48187030c70e842f09ce1354044840d07420ec43278f42800b38743e780c31c3a036c0608e77085e139c26a8089081a042408583bb1eee150c0028b25035629cc7a14543809e059402f93948777387406d802f009e01c43bd920f018610bc27384d50112103488d8f430c9e0e5e25b85348187387401780db018237c476580c31eee0ed40d0857307763b940278397248a01c21ddc0c11cee02241c1c10b020e0174002821b0191034e10d80d281873b2c0618f4307060bc404482df03fe0eea1c1c58506ba387421784e709aa022420684dd05da138c1d083ab255a0e0c4008f57111a003c00a85b117fe124486843bb9c3a036c21784e709aa022420683c71501030e70e802f01b6030473b83b123be3c2441390bd0f023b94027819300e1030670e80d7085e139c26a8089081a0bc416f85430182040c0fe8061277e3d5a060c543005e012c06b807b085e139c26a8089081a3ca40608f8508321d6c061878b1766068c7bb83bb1e860d541f383b113de4b2474843bb8c9e0e841dd92eb1ead2ece21784e709aa0224206810902162ecc1f38f430c9e2c941d08061262e3d5a3c5c08905e20b7c0ff8ecb033a2ecc04c8b708eb706940d48ecb273e3dda060cf290a8600bc06b807b01124ab4037818f034a06a488c8ecb1eee1dec42090c71d2101be10e804b25fa3d5c7578357082e01bc3bd877923ae1d6c06040c390561e2c02584190186080c97e8f5707562d122a1cee50a861f3e0cb8f288a873b9402580d700f602243e78f85255a44649118542a55b10bc27384d5081a0eac1da83b11eae3ddc7a185852606003c002868d2559150e03d804b1dca3abc098802f22321dec9e2877f0a861d740738e90a78b0a4479447cf840e169420c87cea7870e8403740bf82621d6c334817302e202fc2a180f50ead4f0625c84af24cd4efe20b8a82a77b148408f53bb9dca066c7bb538987564e229dcc5d306dd4ede2dd839ca76b15b40cd85cc81a7042c083805d01a54ece2e491ef22354ec692e8b9aa75f2b449d6cadd0e8e2a929d5c229019d4ea626e93a785ce0f529d2cf01082a3bf29d1cf05075a3bf297ec06125f94e86409834ca73f0ed42b981a1072d2a0e5418099156939c6738939f01aa035c70a539f9bea03647264e719bf238a406d8e70a73b041c096539ba62229f29ccc34702594e567728eaf1eae3ca47b385ab075622822bcc5810b5a15e29c9c06302054e3e2c085e4a70f080c0675311a62238ea9c2cb0901722d1a988ce0701b63ba47804f3787520ebc79b52b98be24ae2555c3a31e7d2a06555809915014b4696892c9a41e1d74076836ca497102431b4f8f87863e3a8e0c02f006a3912874c5b3034e178a82fd1c102e5208e16f84d510453e562d686609c1f383c1d983b51e75383e70a83af1c1d29fe04c8a7e95ef0bc4173810b020e034c57b828a9f1f12441bf4eef8abe18ea774c2df05ce) (q (ReplayFast.packedGroup 6 0x252662e863291b323641d58f6291b30eb41d387c31e7d235e78283b31df11f062d281730f1b081c733409b820601840da809a8afb0edc2be46398be216dc34386648afb0ff4327409ba736018e002857d00c6381c4be8f0480c7063c9458f0d031e026c15f8e0702061e340308efd00c61f0402e8e67084618e23e0c5af0b020e842f346398b46063c04d82bf1c0e38ec017810300924c4490240639e2a063c04d82bf02060bc417381070c7216c42d985ad2756018a3c6cecf032e3bca31cc18f0b021374173928b0bce1e1c1ea8f0d07821cb49d28db8857f010415f409b9c0e026c75f457d809600122a2d3650509150e022803681a71a243c6404b831e139c26a85430a8a163401b81eb0082011420486390afa034c02546398d264aec061457d8c72386470181991c15012e2a18545031e00dc0228041005a003c0f5813f18be15f43e088d700963c840d18f6291af3cb40d18f7a8097223420c804a911b39cc0d18e6a809739c427384d50812012c4468e511e7e3a3403d83e706aa0ec44f792d0911b39c427384d50812068c5418e408f8339c40168e1526fa37e46fa8e2107ce106470c86771c1e4a122bec58d0d2643a22a2c18f0f521514705857d111a38622a2c18f0f52151444687c08a8b063c3d48545111b160434987cf8b66178a3d4c7cf1c02380c0c88e0a89c7042c27147a38cee357a374c7a90dd238623c6c5b9043a4b0a2a1c695031e150c3c687c51c311e362a18e0b0d2a063c2be8199006e07ac0208e03001e37d462f8e210cea31040498ad48a871a540c78543006e07ac020800f008a063c1248203049e1f1431c92cd18be1e8c7928f191c823cb473583b301aa01ec025878d1e3a19d41de8a8a8f47068c7288e731ef614dc06a807b009611b41d083bd0f1a3d4a31cc6390f451f161e485e88a87063c3e283c90a861f3e3e7819d032e3aea3e7ced303263b0a3e2c5450f833c940d08ec28a8b068c2a247a98f523b840c98ec88f53066c0d08eba8f473c940cd8ed28dd3380c0ca8e008c73068c0cb8ee08afb067c0d18e008a8b38640ce8ec881eb03d47b145438d2616cc9c744e383e2028215fc58d03ea057a13ac401247103d65558f5281871a4c2c0863681830b7c26a86390c6e162439240bb8212042c2b08563005501be2da8664806f07ac99840059c3a03047ab805100de3d0c05d8ecb007e00dc1d080051ece0f247bb81a100e602ec7658037000a3d9c1e48f77034203047ab806f1e8615fc1d082b311064962060c0051ece0ef401b40bb806e00147b380c101763a4470e802d00de3d0c01b83a1000a3d9c16f84d500a20f247bb857104ea27941b88f8908fa164407a877923ae3abc4368f8d0d56030a07ac03701ea02ec70e8051005a4f0a13ac03701ea02ec70e8051005a0e8437440f58176387400780411caa03549c840bb806e00147b380bb07923dda061d2110d9d02ee70e8037000a3d9c05d80c1877a3d5a05dc7c10b3a01bc7a18571006e0e8405d80c122320acc44185ce8183167473b805100de3d0c01a803707424a5c02881070cd247b4067805d040605cc77240bf84061f3a05dc0c31ca901be0028f67078600de0028f67006e003c0378f43017603d477280bf1cee017c7ab8e1d1d5e0eb47bb931d0b0a4a6c72a881f1d223e24060802f08fa039c76581930afa09d43e240bf817e3aba060c585263a0b7c17680c105e20b7c17681ab03fa0a1487f40bf80de3d0c01b800f000a3d9c05f8e1d006600bc7658e550b261e8a05fc06f1e8600147b380bf0a861ea472a40bf800a3d9c0378f430a86395403d82bf031e03d477280370092387478484e30ef202fc1038f850d1e4c32271c037009201b215fce1d00de3d0c0028f67057e03542a18e54857f03d401b80ad00c601bc7a180051ece3c2427193bb0b621a5c15f44e381ea00dc772806f1e8601240028f670a86395403d84e3017e4af2271c10714be02f453a40f5817601bc7a18037000a3d9c0308f571c3a0eb47bb85850b6603d498a8f0881eb06a478440bb806e02ec0308f5706ae3abc02e8e771c3a138c0378f43009200147b381070a86395401780d5223201ec53288d714e21dec0be875d01ea2a6a05dce1d00de3d0c0028f671dca150c72a802f0a8a02ea3e7c66902e5138e70e818f00de3d0c0028f6709ba0b9c17684e30f823ddc2c28f09262a16cc2d885af1dca3d5c03c82b509523abc24c829b19ad1f060d18f2880df01bc05dc0051dd23d9a037ce1d1e521f0477280051ece01bc0d1819d1eee3b2c34b80d080df00dc3e08ee500c23d5c02e8e77006a00147b3806f06ca0124007810b00e61dec3bc884123ae2d147c2868f0a6e11bc9ad80a1017607a476547c1806a01bc2a2c165000a3d9c083803700920b7c17384d505da14dc0968f2905563abc90881970522337466c854517122a6c8e88749047e091460a454580e63ca42a28e9080df00dc007801f000a3d9c70e83b3074e00d47bb8f570b621e2c7728eaf00de3b2c0c98f090d2e4e347948f890522084a037c5b1000a3d9c78480538b0e1a5c0d585e4806f01bc7bb80371e861f3c0298e5500de3ddc01b8f430f8247b473b807b0ae200e41aa84d509ce103c17882df1c3a035454088d703fe05547488a9501e203ac1b8804b23951f068f680371e8601bc7bb8e770f82) (ReplayFast.packedGroup 6 0x1084028806305e20424173810b115202ec20e80710ef219a48eb88ad1d9e04e401580bf1cce2d1420b8f0d12620e3c3428665092a3eec380441d883a3c021ebc001078e3be401a80d11e02001420f80f91dfa10840318f150b4e0f142118f0d274a0f5c905442380c603e477e8005083e10840688f0100020f1c77c8035078a108c78a85a703a617c4342846f2416105c33282251ccd11be08380d91cce0894921442388463c521e2cf15078a0364733805d08473b3c4378e9e878b014452f41d380020f1c77c803501a23c04002841f01f23bf421080510b02018c27382f105be135408193111c76102400f801d00e21a941f3877b0ef23c3490786690be216b4906836f0ad219e40fb857b034e3c447798ecf0d5601dc78a40d180020f240028001083e074c77c80350d2203e477e842100a2018c17882e7020e0f141ef8401262201c43bd8779241e475c2bc92fb1e1a3afc5a280d12756399a1e2c00500021a4410f41d3878a074a210c3a1074e0eac39d40f988420e8407c805f06be107c3c58ecf009e000403180050af23c343e087d30566108c988931b1c75108e1d0835f0f16042c9608ef907623c0434884010bd202a40fa81ac884303e402f8e6705ce0d7c20f878b05e2089c767804f000216c40318005084638ec9788420884703e4173835f083e1e2c178805f044e3b3c02780010b620014031809b00e61de433487c108431bb478640f986be107c3c58ecf009e00042d88063000a04240858103005602ec04d92c1026e3be475f857f084201cc3bd920f10824bec87383df01f110862c083a107623c043488401104618ca20fc001000a003c08180431df2107c1d383b11dfa3c042d88786883f003c0818e8100823afc0218ef9005a018c779938304eb002c93a87c6843f14dc23740e585021b52005c57f25d10006002800100160e8429f88d68017002c78240c1826e0104015400b8016000400280c1001e09d478040c181ca002c060821f000a0bc41738f0126fe18e210fc0e500160304000806305e20b9c1148ecf1e023c3410f804103620ef457b878d16ed087e13a800481cb030400080610016039410f8f0081cb01841af878b00820bc417391ed045a06dc97e400b8002002c0078043083a01040318ebf1df227c474080e51de5107608380d9246a399a1ebc0d918cd002e00083d7083a001408580a1001647e420f441da47200021ebc0c10002001401a80311d0a0ee429f40c1800200141eb85f100c600140858efd00a2167420e809b00e21dec159920f1082220c005841f015227c42e6866d0181107e1ef8401080a3c048728ef88017018c00281cd03ea002c75f409b8216026a20ec051000a042c04d8063000a042c20e80a304ea02841ef84051e0207340fa8ef921ca3afc413845f001510762ce8def0112018c021804113e23be475f841d014e073400587bf0f8e475c3b5922b07260dbc1e78519086e4c4a20ec0431df227c42ce8063000a0f7c200836f1e02207495291d72242110c91543d78002001477e8f0d00a2107401683d6883b3c3408580a304ea028420293a51e020f2c31487a287af16746f7808900c60014021804113e23be475f82c31e02100405381cd00161efc3e391d70ed648ac1c9841f08364c4a07cc1cd0151026e016809a817f01748f6409b806a00cc77c8ebf080a07d405440018206000402e8ecf017e026c9d18f0501f200bc0188e2e81f3167c0818049001e4c44031800500e21de415986691106104407c8efd24164e9432287c322423be207cc1030092167c9888eb311423cb205fc09b2746000420e80050be2040c02e809b00924c4403180bf01f2392476d8ea7005e01c43bc866908224a04101806f1ebd03e603193110206012404d800100ba00142f8841d084202fc007859d01f238cc2118e3681f316740568063020e00bc038920b0ef61de433491d701f23a6c9c3841081f316741c9851906ae10bc00285f10c7e018c43684971d9e1044885820301f201bc6f983d70f863d2a05fcf531ca23b84755802f0b5621bc0388f810ef202fc0374421883a00142f881030002017404d806313de23642108f531dc23aac437806f1f01108604d800113de4c4403191f300c6026c000841d13de236400285f10206017403784211db63a9c9408f5e8843040c000805d00924c440318421005e297e038877923ae3a7c4368f1491b3040c02e8049040623647a98edb14be104246cc10300924c4446c8e511dc200bc2d592ee91b3040c02488d914bf4c448f949efa7123d8c1d68f4e91b3104476744219ca238cc71b8e5f075a21ba20ec0050d0e19b4081800100ba026c024931100c6108420e802f1ca238cc71b83ad0b3a108e4508e40883b018c98881030092026c000805d0cda00143438421001e107446c8ee11d5616ac4508f24883b19b408180492622018c1d6841c88433d4c7248f4f005e0ed420ec0710566220c2e8400181363bf404d81030092003c98880631e0a0eb42ce9393000200bc038920b0ef20acc8eb88831cce040c20b84231d3e012400e886d083a10840b28bed00c6001479d8f6b1ee617c443b87cb1edd108600780050f863be220ec0630ae24962000c59d075a00146f68e2900021dec3bc920f23ae48ac1c9841d0842105c72687c323824c4c7224001800239024bec57106dd))))) (q (q (q (ReplayFast.packedGroup 6 0x20442115119a3723dea76dcc6721d23b6a87fc0ad08dd16562ca80ab191a36bc31f80b9101d43a65e990e7857633e2868d19f05aa082282fc57919c53d2e2bc8c709e7f055491d4595868a041c38883150156497c32b85951e7e097c35582f703c20a0a79fc4b10e01165605583450a523d4c32b865324be319c0838711062a47942ca8f3f1e9602e482f85d91f7643363808ebb0a4d417e05586570ca6497c1a281070e220c548f28c6721a24334351862320be3aea866c0ab0cae194c92f84610d0e4332868d07d212206645e950cd868a041c388831523ca417c75d8157247a003c91f505f862a3eee12f86ab050916562ca91249ecf3d9c2b44ecfa2961c648a74df39d9e339c671850d886e037a1bdc3150c46055c0ff4153825a096c3c6833f055e1bd4237805d03121bc4294810715ee03341f18021004a021c05585df0e22194c9128df302a61a24347837b079611ec1bb850d09d13c1674d8c3b1e0a1ed27c8c6cf05093e3e066846e901f323461d83210376203c6f84f8d8fc61e9a7c4ce551f0b378c7c0c82302593dee58f8ce70a3e2c7c774811e9eef17ec2034c678bbe319a7b9c5df1edf08ec9bb4f6b86ea102a7b3c5d90d393d8e19083231615225644a8f5f80ba11ba7abc64516911e7e2a6879e9ea703dc0924f4f99c631c479b8bb69e972df415d8c549e8702243b54f3f99ce0aec5e04f3b991633dc5e88f3782ce0aec8924ef385d60b741788ef2818b03140154f2d985202dc57f4f2984be1ad2516c95f12c615a2515ca2b145a15a2792c74b17a13c862c182869e3b0c548e491e504be15a2786d0c5065a4c8a407d3070f4d13ee0dd830b09f6182c04b8d270fc2203c7864f1984120a5c08c4f159e121e9a788c8391e1b38ec6924f09a372047a782d1d91be1390637a8e409e0302ac0964efd84523b2c1164ef986861c4437a86f11de7479494882f69dd3339c05b8b1e9dcb0c8c18f8b1e9dc3010496e4edb86023a9a767cce701723152764c3211d913b2e02e818a8b2b32342ca8bd29d930c7c62a4ebb813615a401280cc90a70d0c4294eb384be0bda366c0b5023d16560b38cf886f70dec36685949d5f15e46c34eab8aa21534380428990ea0a22753cc8d1d360c847424e9f96fa2f048628aec9d1b3a3463b80b716153a6e6468daf218a2d7a748c579176d3a3605a80b916911b4e3698bc09d0b46ec1a646b18d6215a2740c089027e07fa73bc375080d39ce04281ca9cbf02dc28f811e9cab1d2c6ed4e518c7e392629483450d05391632f85689c831bc42b44e3b886e0fc2693c60b1a4d38de04b80de9c67071c96d4e2f8a36047a710c65d25b5386670c80aa9c3b18fc0554e198c7e380c65a4e158482052c707c78b05011e8e3de87a29c170c8418f8c91100633f2703c041257d380e05c820e9c0303ec28d811c9beb15e46cc4df382a606da6f8c4ff26b937be11d8bef0d3521d617581fe8d731ae443a4ded827e076a693c09703b933761078cd78fc62042633c241029606da60ac315046e055c608c1c303f12fbe32a86590ad11df6196877c908f0e8c42347c7866a1f1a161c3a905852fb62cf93b497670c249ba4b25875e4712450c2371141107e28891ce81f3166420f40f581f203d21c1c05107052bde19f934a955710cc9b44a9b8a164d7a0a2c03b02891c36027932c8d531c34354476382661d8a0e0c133038129961198a64952b0c244f8476b861a1daa07fc05d01fd2a2e02d8c1093cb00f44f24a838b0e3e42436c05910d907d62c681f4950301149654a7386264d0a460c061118129c602290fe94cb0d0c32f817b23d5297e98581d693e313f49bc49ef89fa20a49bc4949862e1b2c14248d982f2493246bc523067e1cda456c2fd0699229e27c935c8af313f42bc48a182f619648f548238cb602aa3fdcd2702390efe08f83bf01c11f1e11e91e106a51f0619d8fba8f470f3c27a84ca8f1b0cf4155478b85d60b6c0a581f88ed713fc089473b85ca0b6412086ed8c5207f2352c44d01bd19e627e8095098b037c3c78791237220d4262811e8c7318c464c4579812a044a2a0c3430cb61cd2237c345242d108e18f81bb069a0b5c210c28f041107d602081f502c5100e1fb840309d110460278410883f15b4453441d8b5e179a1ebd07520fa064c7d4410b865e083a060c109021603021e2c5b70cc10e3e0858107019239c2161c05b058505ce3fd817283a70d7c2a04175852205d20a3c3fd0c6503e679b8f4f074a3cea068c1090216247448f802a817f18a405140018002381a05dc05d2469026e00f922e8003000400280bb013615e4786409b800a026c05d80d11e02107c07c8efd08420144031810b0b464e9498b920b245638ec06c882b0a7e0284733920f10823be40fa931f1d7d026e017809b1c7502ee0688f01000a107c07c8efd0842000403183c71df200d405d85af078a051a05dc1d300020f1c77c8035000a107c07c8efd08420bc4173810707ae02ec05f8e6700ba4eac00e801f000a160403182df09aa17c4342856918ba1aac31986351e220f7c0e681f50af63afc1b791f921cd02fe00e801f006a03447808005083e03e477e842100a200042c0806305be135406c841700e2482c3bd85390b46483c1b78f0d07be17c43428948817700041eb81d3078e3be401a80d11e02001420f80f91dfa) (ReplayFast.packedGroup 6 0x54e8dc80b51e32131c08f414982a607140a4817b04b617dc19d8de1062e25244018ee5187e377c6e282ff0126229c9ce87ad05ee1f7c0dc81dd0bf6181464c8d989dcb096c18b8ee4a57f02dc44b4ee5825a088e19d81070f1a0bdc111846e8bef05ec0a48153038a22f46f1825b062e04b419f81070156497c17b85f700dd382e6458dcd16ba364c7178bcda43e15e2532cc8d241a2d7a318cbcd16f915168e98c5c82f718c40a48153038a29946f08e0b1bc60d0c43183171dca02ac92f865f0cba05ec08391e5146a15120bdc65f0686376c874825f0e02149c110817b014e11ac92391ab208905ee176850b02f53b967728c3b1b822d7c6d788a71e77487c72f4e0b82a605243188a651bc2218c7058cfd187e371418f82ff1e754a1632f865d18b9382e1a18863062e0bfc705812d0156497c32f92850a4e1c0412f86c505094a160568c3b1b8236bc27c91fd8886225a79dc34d23b6229a705ccf71c160c7c9d0415182a20a020bdc52923a60c5c1a191e505d6097c707817b0c3247f20bdc2eb062e1ca4710827f02f5383e1a1865f045216f47244deda3b2383c17f85790fba0c5c9608c210d96024c6f6417b862e0d0c8f2852923a64d9432f817b1c9216bc0d94e0b8fba476418b8c391e76024c70786cb1bd929960a981c50c6222f47058315038643a4119814b03f2186c3168de30466070c18a814b03f217ec000834314ca28d478e4e0b862a054c0e281490c6222f431c939d21ce382c942846b248e451a705c2ff1b32382c7c25285a73a0d0c8e4825f025a4a1405550e785fe33dc6c98fa1863e3e1641485789ea702240ff46318292054c3188de1191a0c5c7a987ad0fbe376c61d809326aa17ec3028c991b293d4e4318c3b1e9f229c6e04f3b9872229c6df4e0f8a1614249604ded8e520a1c2fd8dec912b0d1429488948c6305246f186310259203e04a91ae8c6318c40a582ff062a054c055925f068a16d46f086391bb6365495e844d012a1eb43c980df015a149c407463185fe3b240a990e9049a0d340968811102602ac294834523b23d4c2bc8f4f224a18c46fad2bf19f137ce22180de8c6343a417f8fcd0d9618c4044811309f23702318c631049a3bd43f183151d9207f40dc880508de02b499c8df31e7631549938ce69be74ce48928297219d05267c28148838b1c443878de48293052412d81c5117a1c3c18b8949219a37cc6488c3f05fe4b0404981bb0f5a1f7c12b81d69be704b466bc33f020e02ac17b846f0ca639ca45ec1531bc107160a4825b062a071438786270e4637d436286c90c11071618a81530292096c0e28de48ea305e43c64609825a041c3c6833d05ee0abc2de81c7013606220a4cf8502910d2e17f89ee8293054c0a48cfb062e433417f905f19c61eb404a87931be50526336815304ce335c1a590e921ce32343a88de1117a0c5c43190cd1082370495e8d950f5a02543ef8df51876029c0dd935503ae17ec30481490e4600b41b580330d920e1c7d04df5862e09040a586271c1d335e76481531bea4b3440991d919ae379418b8863219a4b0266bc12d259a02ac31f8cd7062e218c86692caa59b0bfc1a652cb90264764960c2ff1d5e15e44538c20a19b189464c4cd7987a4b0466b88ac9beb3b240a98315219a37d417f8828a19b054c0968711062a3b2408383450156497c8f2863f0ca6195c36c92cb0c4e1c8c36286c921994b2e18a8c8f1b620bfc05c834d1022204c3f190d123b2083c5ea8579037209040a58d970c5207e2964c2ff0af14b066478c3d1b6206ec7014df59bca189c64c82ff1be94afe5ea8167191d4af62bc8d9482a7054c72a52bba3724ab61918e5e82a7054c3a08f84a557075c952c13f050d0dee5b98ba906f62f0294bc23703860d0c32d85411dfa16f48f55291899a4aaa942d25f0cbe0884293870090074e7440152778e82324293ac715038e0bda78cd1b90fc63c6440252459d1a4ef2366c5210d9948be6f88c3e82a7054c3a08de2a4472d744438afe9f7737c461c4ea78fce08420a9c1531ca9203e380825f0501054e780863f02a604b423780ad101d0dee21e91d082a70c540a9825b0389054e780871704ce1cac0a9837b191a033c74683150c7e0c045af8ea71ad636bc78690e9087a06e4120814b211e1a1c0fc437b9e0243fc64683450e22041c2948f531d92195c329863f06023eec293837b069a43a41209221829606b21bdc31523ca204440987e323b2083c0dc82f704be3aec7a1837a9f770c5432b925f1f761c0290bc11f087a47768ee87b8a41b38bc8628da4a41737c457f52059be22f928fccdf117f547ce8b783ad22e5478621e838b084d477e233869ea1a31fd43f18167057643425e6caed1c5e2f328e7c4471b291e2e120878aa3970cb408f51c5817234927c4c10904ba4722324c20905aa0a92062c0c70189104e84493392249096610481650555095e09f828080fb02e419381bb06161c2427f8093112e37c43d387ad0fc620143c987df0412083c12b825901ba07740eb85a502da19242098607006601f497c4e2f816a0cb47174f5f8f1a3d7c0c441c5825a0cfc38881070f1a0bdc23781c51db7017406645959a8a054e6618de31caa3e240a985951db547060498df126aa448e3ef87ac9db73b6c74683010e1230ec6468cf91d361ee48dc87bb0fce)) (q (ReplayFast.packedGroup 6 0x2992263d0af1b7e364c7058dcd059a38bc28d84710f4636b20e2c0af062a18e467b8ce3089a0254263411982160c5419c835304862d7c05783150c7232346ed8167016a0ca46ca8119089a025407d80df1b9e1e3c29287e3038a0f5233cd03d1da6078a304c3150d9218b4391410b96be02bc18a863911221824121834f191a0cb405a810b147e33f45208ddf1b32096c22680950cf2037c2fd878f0e464cec8dc84d51c5e49d46e993650df20aba085c0b5065a02bc18a86390d9a1ed43dc91d90fce376c95e86430596042a448cb5f17a6378c3048243112118263048b5e8c63061c93585b31fd245340d191648c1318c430480af062a18e41a9831d0666315467e8ce319ee02d4366907d812a419622691dc8c1302bc18a862710c643341a982e5063a0ccc0fc81fd18aa33f40aa8535016a1b3491d90610f7a424c304908a8c632f4c146863102ca061c99c85b3271d18c605786311bc622461948ddb191a059c990410f812a043a3b1ce8d266118c618a862719320d4c17281f903fa055491d8c8d02ce4e8a057c631015e0cd49a5475f861a15e2376c0b71a4902be31880af06720d140964651862a0b8c96a40afa62a02bc6a245ef861a471a14bd07f052a4192057c63105c60c5496a82970c620ccc057816527560cdc6f09355030e4ce42d98d050bde4d7a14bc63105c60c5496a8631066602bc0b293ab1bc20c540c393390b660ccc19b831d05ca0a5a2f7c0b5270d0a5e14b8e8d270e4f0a057d3ab244241f49d58631066e0ccc18e82e51bc20c540578c55163e33f436687b523b20c343b586ed20bd02be83e8631066e4eac9e280af276a4e8a14bcc9116164f1c0e0c7a7237249120b5c1c10ebd02be9d58631066e0c741728de1062a059c0b58c91161614843368709039a4f1c18687a7236646e445c93bd1cbe0474057829b052e1cbc16b85ef0ca21d8c44853c7861a1dac3768f4aa78b18c419b93ab20fa0c741728de1062a2df49e1caed277f2f5c36687b523b24eee186876b1d221bb604486eca0fb4eac9108de10c620ccc19b935b27564d549da8d0526be059c05a907ca76b18c419b80cea7570d3c318d3150c6235129d2ce5f1a493b2e765846ea72b0e9480146318c6208d49ca53a39d1a41f27d7c0b51f5d4e7e0b38fd2916f22dc38e40bf817e07da9cdc1890b7a0aba318d3150c623512894d1252252068c7e946318c624e5618a8352a7273ea480e80db211d4e467048ef703463c1a9c7ce8d270d4e267d48f9f01ae3f929c3cfa90826068c848537f8bae15a29bccfd320fa035481d53699dee3b440cb8e08a66341f47d4819721113ebe067907c9bf3222430846319bc20c54998934b04864dfc9bc825b0c624da415785bd031201746858df9270e47c26fccfaf1d1a37e27d7c71104b60c5417b81e105013e967d28fab033e3eba9c3c1570b060a0a6fcc88d1bf14c6e2de805d031118c612d816504860c545be8bd1270e1b4c576832d0e7a2f5c38890af0c621ee43f38211041218fc0dc931b20d54e1e1218bd10e7a2f5c0559383905e11ba9bfd32526f34dfc9b4934b0486378467c8d0b26f232328f8c5e323e216bc39a537982ce2d7c05a83271bb6046407d8dcf0a4a0f5431f82110fd21eec74d4119864e04643dc93791b5d4dfe9988bd2a6fb11ec27453798c8a3a9a9bbc76b235a03729afd35f19154dd67328e6305ed4d6e9ad8cf6a6ab4d545e85369824e4d2a9afc73d19213ec67d987191f614d6e39e8cfca6ab1cf45eb534ba62a35129a1c68d01554cc698a823f1a894cb631f83d4a64f110c692532584b60aaa990c0b50d9a190c75387b8a63f033c83f531b89ba0bda98bd26b267e1cd2152d29305494c561a381489e3b0d0c78e5313a54a339a60ac62318293bf61a0865b1c1e3bf272ac64d1ca94b0605c8db0a39f473c6b552a5817210f40704e55817208426f7c6cd16c137b672a8de0917b190c991480395fe1b345f246098e1633ac6718b1f09ea11fc1f085210995108e64686cd16bd05260a493070c120bfc45e84230f16200c95e87ad0fbe20e46ca8c3b235613f46f7833b04b60c5c387921109aa3b92401c8bd02921824211878b064a37b44098803259943a695281da9007218c96087ad107243a451a8a311b2a46ac27e88031bdf17ec71d8dae900708ec18b87230d8a1b245f78def0d3e177c233478b862e4332211c60905fe22f418b814910c643349608ded08461eb43da87df04b60c5c3878325191a30ec8d586cd16be041c3c54423862e433443182ff258237b48d987e510261c2c6468c3b19f2108c05c8dae8f170cf47724609917a1c3c3c58803117a0c5c3c5825b0502052c14286c90d8a1c3c304530ba43e1b32982c2ff20bd1e2e45e831702924c140a582810f164c1e3a28dda8f17189c3c55305917a0c5c0a4832521d218e496dcd9505fe3e1230ac61525b5082e8dc87e30d9a2d843c68165041619346d84875862a21d41405303829609040fd52fb8bf61c8a78ec65f0cba3c72978c7db01be19fc98052ef8bf607720e7c287050a163417181cf0c6d4bae2218db09eaf2c2c7ab8b5ca5d336bc4a4c44312914b468dc92cb9cbe36ba88cc4371b59362e2268d8a9dcb0a0417b813f0372075a4a4ce5f0bef02dc8ee44c5889a13d426244c781be44643c741c58c7e08420bdce5f18ed) (q (ReplayFast.packedGroup 6 0x2bc61f832f25e21ed40938802a5e302bc6108095106a38ec61452eb82a637bc18b872509d61c8c2fd90cd10c602bc5f28c71012637443d688391c7631da963c5df036937be98a8dee82db05bc0b692f8a557024c8fec1bb03ad37be0a980af1bde351c6318c07061637c404981bb0f5a1f7c9554f19816a0a3a6f7c30f02a6049c78c93cd037637bc8dc8e9a9e33054c05792c71e7537be04983090fb64aaa684c1bb06121c2c40287830f4e1ed46f88dee82a7054c6848f1923fa3d3a93bd1651a8947f60a48d430292318c3658d3109f2471499388969e333424365831702a6433478c8f4f0612024c0dd8dd10f5a1f7c0ee85fb02920c5c90884eb219a34648e28897086e34927a7c0af0292301a78cc14918c534260a98d089c57003c9294dc598c649dc6474d09815e099c0a48d4718c6301c27f8df10f4e1f8c6e285951a12471444b843d1a4937166038c6303762d466928299865e02e49a242518e164f4a0a9c12702a50706193832f19f9054e0e086cb061e02bc9e6829902a609446e28b5116ba13e474691fd1691371619c81bb0d960c3c05a828f1b89377e3228f0c9b8b1f6c3d38309012637440ee8af78bf63262147c32d23721f8c08f820f0a1e4cb2128d0cd1d1a033c053825116a22d2459f84f9086e225a128c32d03760c240498dd11c561e9c78c880523723dec1288af72419054e9e682990d960c3c057908302a62d7c05a81bb0612024c1478ddf1b8a13e445388970f4e1eb43f187df041e19cc0ee428f8d9a1ed48ec8f4e82a743340a98353048a433484181bb0612024c6e887a70f5a46e43f187930fbe075c1478aed1d1a08240c980dc851f02d4366820901ba064c5eb41538666029c84181bb0612024c1058e8d1ba21e9c3f1820902a62d8c58f870b051e20120a9d1b902a61b3467e4dd18612229c7574299a79a1b2c1878c810126229c3d687930532322c286ce8d1be631da14cd0cd1d1a31dc2868c7084170d3c82041c1824e1adc05781c127924f340dd820b16c2468490591232445082e05786b7279206ec10580b5065a0a646ee8fdb06124bac8dc81531c5e33ec6e8825b15ed4bae3c792eb01bd0a6614c825b15ee3eae0dd80931be21e9c3d691b90fbe38bc4438dcc85330c2c384832d016a06ec0498df10f4e1eb478c87df110e33da105c0af21064f2c14c8fab03764eac12d93d51bca2d841058ddd1fb60c2405a92f0a7ab4f2c8418d050376024c6f887a70f5a46e43ef86cd110e377a14cd3cb21063eac9ea8de516c237747ed83090c86148405a80df0cfe0a629ead3cb0376420c1858d0502a61e9c7dd873d245d4f2e61e8257987e1cf461c41c183820c3c12293c72542070412293cb061e0d4c0678256a79f054c3d34257861e09141718257015e4eac8419387279a06ec8448e69279e37945b0830927a7108436653cf8376420c1858421279e468490593d1a246075a9e7c30b0376054c36687a7245d10863da87b90f061f9c21053cd815e30ea9e5c30f015e0d4c1998f3aa793323c5f28c8b240a13fc1868603116f1ec445b53c786720d4a9cdd35f191d070609381c08f93024c9bb41c183820c3c94f87c8a71f3ea4844819d20e94b569858df0a1070cb41978b628f93070405787c906724c5c74680cf1e763c24193909721051f2606787c8a48b16242c186989fb7024c61e4fc59faa3f140cf8fdaa343024c57f47c9838202bc1878e8d0f924eac1939083212e061c2d9854d1f4a01ac140825f0d9e12dc6b5509782ce3e9e8398fa6a1072f545b98aed0e120c2c0dd938f1be1185632986149e77323c62a8b0b240a31dc1948f3aa0e7059c83f819d20e53eae3c791b91f5637bc6f24fab8f2247643c791b924161b3491747c998aa32441958c8f19222c2c902921f2779070609381c10b2202bc0af8011001e0104922827f27364c920e0c591015e057c008800f019201049228a81027e06148d0824903823a3464687c91e12420c84d8fab212e41fc0cd835502624b546fa4f0999f647e458f8ce70f4e0cb428f8f08a107420c5ea893512724b565b9807d17811f26346906b0e6a14943e441c1a34209245e981c1270e4eac0b3907f25aa1a5c84153c5991e2f9490293c381264ed63d687df03b54eae67d91f919fa2c7c9d1c7a7065e46e4366538f9e321e9a841c1672106068c7d35387816a2d849058aff061a4cc63d6809303761f7c0eb52d5a036420406d8fa683833154648832b038149161998337030a03241a791a1a6f246845be8be5012641040cb8f9ea3434de48d0816716e61b4c910c093203946865c68b1f016a4cc20e0cc8f19222c2c0e09204a2cb4c1c6f1514d8a52474a85bc437212702e406f47fb8a361fea83ec1c3046607e27f4d1ad01c53a7e33385c08a6b14d488091a11fcd382e05680de8a6b14d40cd81a121dd374e0c9903e94830ca41df487f911221fa448c2eb04fe07e23d1c70f24be02ac29485b50a89194606a8fde815f4d2c18a80af047e19441a946f98c4e42dc1a945359f8e06547e94387870e14d402181f6815f0c5405784c7866a08d41a941198ab61584330410b8b72198a057c127015e0c5408583390c720d4c12181190da62f445db8095089a037c3c781c5a3723a7a08ccb5f02160ce405783150c720d4c1218119191a218c19680b5038a42bc2638d9520fa) (ReplayFast.packedGroup 6 0x1cb46a448b582ce1a3c89880d91fa91d8e663874119450e3e0bd812d015e1d8c1c78b8717362f545c6830704a63b2415b834d0e122044409874b100a47645e881b927750e3e1c793d6915f45240cd8fde871f041c05787d71dee479477a86b7071e4c5c055925f224a194c32b86ab1bea22bc4d485690b22160c29a48af8fae059c627898518c60c1c12992e71d920d349ee8811037220121c7c0af0fae37141c791251bea059c9a2438f9b8a07040c3933924d616cc1c7869a8ec705ec09686b7015e0b9418e834502424f749d8838f8bf602bc6e287d719b63bd4314838f198a33ec6a38305069a1d8c40847d78fae327415e8cd08faf0ae415d8ca2871f1c2427f838f060e1c7445788b52366417c3b1c1670572094c84491250c620814402438f815e32c404a88b682f7131c093817a83cb47d413d417b8ec60d4c12186b7015e0e3c0dc817b170e2df45ea8aed171a2f443699355060e094c384832d051e13fc3eb88af0fce1c74338820e82f706e41218d05262e37840dc824302f6079458f80b51bbd07960f281e10372090c0678167064e1c247d38307057241fc8a080b51ead3e9e0b380af1632330405a828f20e642143c7867f01c105ee38480af189e3154585830704a60ca416b87bb02f5341605793210e124d6c9af908302ce341458c8b6316ba0c1c32191409a0b1c2405a937904120c1c1299298871f1d8c1a982430d6e02bc1c78fa703fe17ec6828b8717aa0c1c27f871d038a22ba682c5890bf602bc0318d050e220bdc35786d09a0b02bc990935b248606149af81671a0a02d49bc82b91dae41fc17b80c9004231aa9bcc0af26eb331c39e8cc0a48702bc00d8c6b05ee1c4c3684fa78d6e02247d38bd517a21b4c45b93fb0ed53e9e1c79375262e0224057937927ee37849219375262e022435b8fa7163e33dc45b876b016a4fee3d687930cfe037a7d3c1671d1a3e9a9fbcc551616322c9f08c76a6f31c4400d8c6b0f52078a9bacd0b26410e3e05781e925ca01140f580110026003c0c280c918d60e3c9ba871105ee1354273840e871f06149ba871105ee11ac1c75375a6aa4dd4990cc8f1bca0cbc9905375a6b64d7c0b39375016a34123b1c6b7015e0b9418e8339066e0d3c3b1935527ba17ec990935b26f207dc04488b789fe0c3445b876aa6f30afc9728011001e061406493790ca2059c15c8c4ea643323c6fa8de516c24c846ee53dd83fa07e402092e4a6ab4d545ea4763815e1d8c31481fd03f2027c9724763815e2f4c9ee8011001e06140648762a7bb4b940fb923b27b94f7e011801501454f76746938ea6970104140534799f2378c3718dcea64b41347f880d52131194682086512111391632e8e44815f02bc9a5524788d6446405393d3208947ee23590452233491c88c8d929dcb006400780a482a7024c9f0414989f2225a057c15302920c5c0578729866a47ea10ac025002e0282057c0af0e52054c0a48317066a096c38783530bf62f4c03182148e5305240578153062e096c19a870f06a64cec26a8215842a4c92365c3170d96142439440af815e4f2c093934719f23b945af4e2b9c5648d29dec33127794d1e0a9833502920c5c11e8352a36f46dc3c744df8a0e103c26f8492a6831e9c6f8520b86524d1c29293f69dcb4f7c6ed41499dca05240938ee502923b945b08ee527ba054c11e8ddd24160c3c0578c3d04b63f6c1848db1016e110c06f878f0f2246e43ee8e5f05020b449a04ee5a696054c9ee823d24160cec0578c3b1a160c2c38880931be21eb43ef8ee509ba41ac10e93249dcb0c3c19d825b1dc94fe69fa8e36a7cb0c7c1a653cd8d6e0a1a905d34b27ba054c057823d024e482c05793cd1f772d7c67c8fbb01264f7e9f08dae9f774f7c7dd4f218b0e3c82905ccfb1fb64f945b04fe9a3422d249058b5d08863fa29fbd3d91c023692520caff17f630e462c8a4118514fd69f78d44a7e7147c520c0b7088629029f8c55f0aae1c028dbd21d236d4fbe4118dec829305246a34a3f93861d0451f53ed827604e411446838a4a1a0a14ed293053902ee11680bb04514db6065936ca7d70a04874815ea7d3163431a53dda7ba4d2a9f3c6e30e5d4f966ee93e39b624f8605b844323ba4f629efc7a723724f646d653dd82a64f6e18788bea7b30ca472f4eb38e263aca9ebcded1a894f4e049809518414f2e0498c3aa72738dc6f05389a7124e4c06a80d920894f262858c990c321e8a701c0ab0c7e380c6d74e379c6e378a9a2ccd10e8233f2996cc3f0e82301a12cc7e304b14c9e2c68282a6470a1487490d90d9d4c564fa89f700550e7e874839f05014bae2118de2a5471d2c61c50e9850216441424f4f906a21341f784c9090538de3a08d449bdf0cf49514ddf99ee377c6734dd18376377a45ec4371c6d200e05a88bd0d991ffe3dd82d6898b025c30581da839f18fc9914153a1d2073c6f7831702a6218c39187250bf6142c6e88f4e839f02bc40190e91bde0c5c0a988630e461c942fd84cd0a16374461c8c21098a073c61f44c5812a02bc4318c31065e1ffc05a84c4a1d302bc5f280931bde0c5c0a988630e4632042fd88a70f5a1f7c87448039bde0c5c0a988630e461c9486685fb099a4bac6e88803278e1a248354dd18612024c0dd8dd125e3448c0ee4803a5d6054c6f783170e4a13ac39185fb219a)))) (q (q (ReplayFast.packedGroup 6 0x49c7bd467980760d44188820b05720c44057838f98764f2c458420b815e2fc46f887a7237202bc64e812716324f6465a414380760be40578143025a1f5c1058cc5191e33ec6fa8d47064e094c1a688110fc61fd48cf86d91b6202e472a82111ca2379216bd3730699082e67c803b05f2050c09682d9015e0c6c105824d05ae094c17082db0fae4e4c98b80ab24be18fc34786d9191a0c9c0b3919f0cf244c43fc80d71d4d0b5e05787d7194632746278ec9069a20443b187e30fea497c70c86d905aa467a105c0af071e33e20a1c03b015e0c441a88143040b331467d82b91169050e093803b05b20c44105835100fa081462a8bfb23f2050c58f82a183763c643d34205840a4c5c89281671e75081615082d7064e08124b0d3d91781257618284f901e2044245accc5187a3f6c458c14120821b5c87c4815865238020bdd1b91cbe32d20b5c12715d900ee01d8bd280d32bb45c68b7d064e20545ea835305ca0ce49df9354807700ec034812d02d6351c9f7939282d701a409693f9007501a601d833503be0d4c11a80691bba3f6c0938cfb27c62d82034c03b066a0d4c11a81df024e05ec101816b02f601a438c8c3b0fe305043ecc093276a37c20b5c0af02d505ee0578c9d19ee2fec8fc860302824f0a0b5cbf119822c640498121a7c232d201dcde1015e04843eb803b193a315466883071d920d34409881723b21e4c8e380f119d612dc66c806b262500ee05781210fae04b401d87d9048e453c38c816b015e05ec62747d9815e04843eb812d00760e3c12687d902ce1fc444a80ab22721a2438c91348fe304849c94763815e1d8a3ecc709015e313c6318253060e3b241a68811102620148ec81b91e96471c3b5862901e202240ff8c8109be18c602292d6871f1f5c646816b82ce449444a939282433784057816b024232745fd8c5523f20c1c370412182d600ec090834f04161f64105812704a20a8416b832704a630ec6848de285af1c640bd42a184a2094c1c7832705ae06ec61d412186a60c7419c8337024209448a7871902f608160b382d708264494102863082f72f940a093c482d733e4093816b02f60d3c1218d0b262e32340b38e8d263d09ee07d851b05424a4c08e417b86a60cdc64681671d1a104a0b5c0af0572330a01dc6b7007605ec0b58b7317aa024c45b860317a2077c0968823276105ae0bd803b0d6e02bc0b58c9d17f633ec8fc83070282024c3d687ab116e1f7c3f7860314be33dc3eb81df847a22fa0b5c0af00763f5c0bd86b702d604b43eb81df198a30f46a3825302820c0c18f8257869a475413c41df815e1f5c35b81df04ae02c4183825304f64cb212bd0f902824cb460388232545077e0578763104622c20b5c6b7066a0d4c11e88b104a60ae40b58c3d1fb637740a0830304f21fc43c987df03b619fc33d800303be44341e48d6c82d71adc19a8353047a22c41018257016201a618382b904a609ec27f83070e12094c4b0895d15fe30e46148a410652397c9f0800900d21ed404591d9237a1e0c8e3871d01d617f40b5425791620c1c15c825304ae09ee0a0827b1be122c60578cc519822fc40498603116d05ee01d86b7015e20540bd82470fae34148928df5116247e466891d91d92204c96648b1815e059c6278253071d20560578b8716e62df45ea8b8d0b2b094c0dd830b1be20c9c38487ae82f700ec0bd834f041616543ecd317024e033c79d8e8d20fe059c7844595807605ec1a7820b024e1652370c141266101f60578cc51326265c64e807d189d165601d80af0286341412882530b2a30f46478de5210634222cac2530d6e02bc1c781671dae3b4c2ca8c6b05ee06e484182d7860e1c2412987d905ae45043fb91b3233e1cb4917459582ce0084009801b02b60284064903d212e02d48d0438f860e2f94902814104f74cd43d54251815e33146278b1917e2331c84192d4841702bc0938f3b1d1a3c2415c8cc51326265c03ecbf100fa32d20bdc03b015e0d4c18e8339066e34140a18121224a059c6278be50282024c87c86d70415050e9d58c54824302bc15c8c4f16322fc46638309016a06ec128403b82f604b401d812127f22f52090c1c3015e1f5c9fc8cc519f6351c182831f069a204c8ec85791b2e04849ee86291bd9048611b80b399b602c61a088b0807705ec35b80af071e093401d8b8717362f545c683071d920adc1a6870904a62044409880523b21fb40dc8e910ed609e43148e80807702bc0bd8d05071e093409681070d6e1f5c01d93930e2202ac92f91e50c7e194c344868f0d1a195c36c86ab10ee02c46628c8f19f637d4960832704a6462414f40b18e5602bc3eb80b1060e02cc6688ec9069a204c8ec905f0ed6022420540b3860e02bc3eb825301660c9c0b3919f0ff21fdc3f3881504220d348e240b38e12261463185691d920d342c88811102620148ec81b91ea61daa058c0af0fae3274627859502ce32ac8989133075e44ba01dc0af0fae0934096831d068a048445a8cc5146e28ec6478cfb1bea37946a3830504a63b5483f834d016602c44d48811102645043fa87ed037e467c13d82790dba1b8401d80eb02864be245ac12d068a02bc3eb87631b8a4d141838253116934160c385590a9a1b4245ac1670e1204b40908345063a41fc4d488b5226d26a610287d90f061fdc409919f069a) (q (ReplayFast.packedGroup 6 0x5b618480af037605b4841831b163232c4663930b13e105b619c8e8d019e40741228e9102da2bb218dc1bb21061bb43c887b5063602d436684a501be2f5c6cc863f085e111c12286a10bbe35ba18dc30915da2d8c59f82450e1611dc4f842a181260c2401d8313080202bc18d8b191982313c05a81bb0a1a331c19c828f05421f6c980450d865a200a18dc50f19161004049830900760c4c3e482d1063607743f087730a191f265858093129231da3b4c5b10ad1143e20087691d1a024c287832d16ba3d5c5a4844301be46dc44b450f9d1a06ec37684a50f6a18fc7ab906b0a1e047a3b4c1bb0802420c37687b525d510062008c3a8ec701040d64401991a05ac0938401015618fc6a2832121fe12960dd86ed0949100609384010ec606ec376881301260c241a6867904461c2c6f14763824e06ec20086ed0fca2d446a446ed8126476413684c326b91b8600780cc8cf3024c184935d021a130c23a4595994633043a28cc688ef088c820447584de09ac8e681d684470c0c111440186420cbc6a4438fa602448c4f8437b8d564d8437e43498a121b520e0c1c118aa0cac648431b8bf6181464c8c70854317ec3028c99196109b618491d90fba09b43c1403b80763782136c10d037b09b40eb407d871e1f0201dcc3b05424e64150803b037a3eec6f887a7237201f432d8b5f241633e203ecf3b1d1a3c242ca807c807737c43d391b9054200ec1bd833f06920c6c59790af241a318c11d865b02f208a41c7c2eb11b10c6e6f887a723720c6c74d43499be21eb43ef87a72372024c1a48b2f1a86221c16893a486930cfc857838f069232321c7cdf10f5a1f7c04981bb1f56488a1bdcdf10f4e46e4150837b165e352437693bc86f700ec150837b071e0c6e122833306350e3e6f887a72372323484192ea86f74f549cd8cdb06760d2611c831b86a60a9e16d88d885433784093803b054202bc6618c3b071e0a9c18d82b719f10c6e71b93f506f50a9e6f887a70fc60e3c71b80af06360a9c9fa8349191a06ec70142a79be21eb43ef80931c6e0d14083871123ca0c344e293f50156497c64686530376335c72081d7054e176c09f81b2871f30ec71b8df123b2204c6a288ad06424fd4646437b99a2165463142d7864222b2150c12727ad09a623b847504c9096616b8cd084471e9c3d688050fbe084616a826903ad03be07580ef0ed100ee01d81e3025900ee5ea803b024e091c5cd824f0e82208c5eb403b80762f5427f8b7326ba476440987ad0fbe1e9c0498709015e2e1c182812706362e6c3a08bd704222df419081bb069a4cdc0eb421189fe2dcc23780ad112e10bc388893b126e088c5e0837b05d6098c21b84431c1e2edc5e886211c42196c7b341e397a6050e093814282f701042c38160828737840bd814303c608d461d816b028237c43d687df0f4e46e4049830d0421078e0bd803b06660d4c17c831104b2078c8448c3b012638ac82041e3815e3cb40f1809301b241048a386d7014e100487c914b0282180c660425984b20a840ce8c3b0fb2180c6ed42a18f9230ea12ccf2d012637c43d387ad23721f7c0f1819d04231f640eb860305a22d7472f8dac83c73cb46f887ad0f26024c0578fe901c602dc6d68cb50cfe1fc20bdcde10076050c0f1823d066602bc1a982dd062205ec32d8541234a4fb4835822d0dea1bc405d80cb099a009482093d30c420844767417b80760ccc0a1823d06a60c440f180af071e05ea0f1c23d066602bc0f193c70cb60b6c16e831125fe08b491a80cb015a00440ad8c3b01261f240ce903283c708f41998353062230ec0decb5f1bc637c419892d10f4d05ee0578bf11632331c6f8833102f61e9a0a1c1271bc200ec0a1816b03c642bc64681bd1bb609644ae8b5f016a033c6e08daf088619e484c42598f4e46e45324211a0d61d9426c924f081d06f685784ff060e376c5af8a651d1a373c19681bc841b0844168820c83c7050c68541bd8a361ed43dc91d9237a1f9c8e382730e3a19c433f8211032e0efa0b5c0af1985050e0578143048606f46628c8f187a0c140a0816b0fb61f848dc91b326ba12f40938b61270e472a0dec143048600ec1998127037a0c3464681e3187509462308f6a83df067483d41e38dc237c20dec0af189e2fc41288b19054237c20b6c28f0f4d050e01d8333015e050c0b68cc5191e30f41828141037605ac3ed812706a62d849c382db065a09620b6c12702863c120b5c1412555050e01d80b386661d4a01dc0af00760b6c16c82f905be0b840a18b87171a05ac0968b9b06360adc18f816d03c607bc1a68813102e47643c98e9112ba2f1c0598b9b015e2e1c15b8b7d049a4ec45e080ab0d1a1a3c205837508de2ea4459843d23e64a920b6c14302d62e6c057803b063604b45ea82dd05f205b49d88efd1e4905b65c68b9b063e02bc5c382b717aa1c241298b7d069a2044409880523b21fb40de81bf1d22471c3b580eb01de02247928b7d171a094c49c89350c5207ec09f8bc104f202e435d86bd02da104a0b5c14317aa00ec1888b731be21e9c8dc8b8d12c205aa0a1c1431bc119e625b846c85af1d2c67b40b3815e0c6c11b80b30259082e16b881a840b03c499e4143840a04b49fc8142840b00ec057831106a2081401d831105f2082c33c8bfb23f2050404987a70f5a46e43ef81d705a2) (ReplayFast.packedGroup 6 0xec16d81c5015e35143fc809d01d63b2449a40eb8a520f5432987371bde0aac2378f8f0272009403f8e4125ee200a04ec1c5007601a412c82db05b21fc43fc809d0a521cdc6a2862906320be46f08ec9015e0e441a68813191a476436c876b238e0224045809101d607ec09f834d10221fd43f18e0319f228cc51782d5037e082c14f825700ae05bc35e86bb25f10276314852907aa194c39b85b51bde1bc4155846f1f1e04e404e8ebb1007053c0fd47f98076071412c831927ad082e15b820a8fe3096401d824106321fe2287c58f0da906be0a781ae84b3071412c812c87bb176c9bf425991620bfc1ee81c500d200ec05782590a1e1fc4627450f991a221c3d185090a1e1eb43c98d95012a200a443cc8d015e0c84443893587224b6a443c0ab24be16d40838711068a47943788ded0ca611bc75d87d9829e176c0db425984b205aa134c14f036d09666468069007622c449a83dd038a02bc0838711068a18e492f80ab0b6a3b2417f82590c52194c3ec81b907220d3440887e31c05096676482ff04b2221c40888130fc647644ae82691b7e1d2c6e1425984b233ea49ac8b107ba01a401d925f0de202ac2da8639020e1c441a291e51bda18a4329846f1d76053c9a8923e917b07dc2f888b58b1a18ca458c1c51a89079618281e487bb07141ee812c83cb07944ae487fa43e38ba40dc023003a03221eec87f0076071405783dd189e328c17f86390fe3070465887f10af10f76034887f103600ea043c08707b9206e23780ad060a22c431c881b2579186e30d862d1c811e8e1a28711020e47943d1921090371eb43c9881b1b2922c61208dda8043008400d80cc84d3141c1938529068a041c38880ab24be18fc23780ad041e06e417b826926e201ba443c2b7069921fe01d82410ff34f5c0e2c03b038a08d4034875386721d4a33ccb5f19f20ca496545eb8cf2070c70780ab24be1974359856904ca17ac0a780210026028c0fb41c580d20ce401d8311015e1fe431c812716062e1c5db830509fa025408981c50f4d1e8e30d87a2903702543524803a16e36ba3fcc1e300d200ec188823f278d1fc63d68793216e32d23ecd1e505ee07e433c86b3029e15a2102c30512ba47d4102406980d22f4a3b9c62727ba1c8a32ac23515c101a632a806902590e466a2839119f11d8e13182ac8da708cc0bc833b23d501a601d806906321b4a0e0c095196101a60348341020e00ec0e180af0da61c3c17b81c10caa49da369c655272519e62b2802904c91966010801301451956034803b06221ca20e0c627020341f43919211029e02ce357834880d300ec057810103822e1c3698bd715da0c149de87b523b23a44034850d276101a60578b87060a2bb436993bd0f6a4764748803b062218e401d831117aa1cf45e88243016601a20e0cde3191a0704080803b015e420c32a8cc30d9a1ed48ec83050a1a4af232ac10116bd143e182895d1d5d0706080803b1bc632340b593991bc235141829083062208fc6858b5f0d9a1ed48ec85790ed63654044873b06a504162fd86b70e3904065e98127007619542878d4503820c64057863919f2330c15b92da800f041400381008cab049c01d850f015e330c6a28305063218e419e91651b2a4af41208627012a1eb49088793099a049405680df085e1dcc8e7450f824e4e4a12bc253056e095a286c3190c710cae43f8610854f28fc51c426d879e10dc21441e581e207920b6c0cd024900ee01d8c3a8247189439040fd863e0c9467e403b97a6143c0b680fd007604b4053812304da208c04980af1c7a0a9c67c832b07230adc661432b81264102153c341061202bc6518d1919a2352412989f106561e9c3d688b9100a1e4c0dc8d250a3a22f40568527045a34e431f93e684db029c04991fa824708ec0588123015e1654136831f06120adc4f790e70e8a3662136c093260a33dc67187ad0c0a20e4286412381260c246a18d1913e213f43028f110f5900ee287812d0ec600ec28580fd0a1e048c31287210d6e35140578cf919860c7c0498309056e22b477a914b102609b43ee87ed03a2297a0b8c35d06c2085454d41238ec603f4049850f0246351467c925f0db202bc661831f04a60adc456904110221fd414f81650cf211ba090c0af1632048466041238a1e49da07ec50f025a05b404982a701fa05c4053931100760cec0bc870f0f1a4d3c09e82db05d6098c3e082290246195432c85450a1206d42ed868507221c8a0b8c0a723f503f615380a70126143c0b6812d047605e41468203022e4464235903f205e015c0b887d124c203f481542a782da143c01d82a702591bb616e80ba854f142c37682a721991f2623087738bbe1a8a376c6ed020e05e43878de30f1a14a4055925f027a0b6c8e992848ec7143c096816d0476143c05892768ddb1cac93b46798ec6494a287c16d00760c4c0ef812702da00ec189872915da024c1848bd10a1e0b445e080b70886225c06f84eb0f224cec3ee92ee8a1f05b401d8313024e1ca45e88aed012625245e0450d99c6339c252c4fd1c7511de2fd933a880309149e3416d82da30ea18dc0af17e20c149e98c210af211348d742a186261c920b6c40102da04b2136c09304da204c45682230cf105b601d83130542433405393d308020c240b68b7d16163d2c12287a723724a8462a93d918ed))) (q (ReplayFast.packedGroup 6 0xe9c8ad4d439fce3f841d28fe296c72d8c2494d358a9a0e72675c13719d5342e18a81f91e7e07f2684c0a302aa430c9a546cb8c4e1b2a682c4f3112d33ee91381e90815111646e844511b533de021881e99d704ec0fc4c6d89de13b46364cdb8b1a18ea66cc5fb0001335e2c79270995746cc54a4c8b8c9e0dfc2c7828698733f940cb91268507160c2c382829827161440f4bd189e213b469a48918dc634f212fc31511210976991825d04bd2f362a88eee84bf0bbc12f937c978f04dc09c81b296bb2d745304b2f826e2cba5b1c64f050d2d7654a8a6696a315542b1863a891f004400780c88917123c2454b2f827206b2570d1d915292a6e9c0800494cb162c1bf4763867e1bc43b1411d8f660472520c71104b649ea4b1c96314ca29040ca81a11f8929964b181a303323f12520cfc9033643c24b1ca4112c606440ce8fc49483443487a81971f9d28ee355858f0d9d28de2cc85cc945b207c2054a11a25228447f381991fbd28460cd8197229127c627884ef1a3927be2ac854d0d9d2716193919e93530a1435590e91f212666288849a932f15942ad87009273257490f8814915f15942a986d48cf30d1433c438f813218141c7488b95024ca436b840a88ef135423b80628faf142486087248847199483542a98b221b4213ac3a7006a09d20b7c88b0551026e40d809b0ad1050e2b4801702c504863eb8b8d170e0adc5cd40b183764aa201dc939025a00ec0c78939016202bc090814301560d149eb831908461c441a281070e2e05bc0c780ab2706265c3eb88af2249108e8f8928b0845265e18c80ab24be063c3c682eb132e07e49458534932f0c6449d80170082186c0fe493ba5ca05842c68722926b449449a90f88dc300443704939816204843a981428d63004400780ca83c7474c35884e8816300ec0c78121028602c40f381eb127600ec0c780af0672078c99d8723099a14242c887038e061cda058c0b1127204b24c2c2bd1a89258e89981931fe5026e04d8025019107be7d281a303dd258683b909b03423e92058c03b031e050c09380b1049924ee12680b10259099613282f69273048401d818f03c608d4093850d12723a34067846b2232000c0ce8fac9273033c746846b2232426218dc0c500dd0486090812d00760484057831b0fae063c127814324be02ac2da8ecb007602bc0c79125126a43e444988ae926b064c7ef431b82420c6c096490d812622fe19189488ff340ec7cf819b208d0c6e0a1925f0dea02ac19f81210076063c3fc831b0cf20b6c7af878d044a11ba33cc1070e2247949e4431b8076063c12792468243050c19c87f9062604841a9424986720c4c8f885830b021c8a090c03b063602bc093812118722fc457f8bfb18524f649f987b500d64764609895d096e30c2090c1430636049c19c8121049222fc39b42498076049c18d8143031e09240908339117e0f5432e822102860ce4093803b0636048445f83d50b6a050405787f90626063c4438711012619e449a850b0572029c7749018824302bc64e8093024122fe266867884f70ca415c825304f519e601d81410ff24cec2fd831b024e024c0ed87db237219e218dc14306721fe41898353028600ec0c78249015e1fe41898887024e0ce4388831b0eca1cdc92d865f043a197411084dd26761c9415691e50b121abc5168e45121a08544cc8a110126050405b90188637050c09387f906261bd445f8c3912c6257c796831b0a16326430c8c5c917f00ec0c7824902860ce445f83d50cba1bd43fc8313024e376c5188a3516be36bc62e8443016e13ac44b49359d8640d48f280a70a16151245fc7f9099a4cec18987250b12050c388833909ba47940578127117e33044cc8b19196a390422180b70c32225c27e8cb0917f0c240498143067200ec3fc84cd26760c4c39285890bf61c4426e91e50282076c3f091b30af228d46ca86191c811fe63fc93d69087094c194827a838b147405c81c48fff14249084595860a1652366c1411735165627c884288eb11c44034223844611d408a41438286378a0e0c6b70e41050e057814319821ffc2ca9375198a143409380af163232c418881c10d9a131c62746cd86621b3405a90648847160c3914143a2ca050c21192768c7302d41df44238ffe0c443fc8639084636541828579089a02543d6879301be049c45f8e8c88471ffc18887f90c7208d46ca8c8d060a15e419787a72372049c21145eb865e1b320a1cd430ffe0c4418281430c72364c2bc87a7237217ac0938b5d06622d743ff83110d9a22fc64545eb860a1ffc18881430c72364c2bc87ad0f26025411a8c8b216e36b20a1c5eb02862f42458cbd1028230e226fcfd726521b5c53884de910f3f5c99487228fff49dc6ed93cb024e2d7c19892e88ff300ec2f581428feb0c4c95047f184a6079235ec31306a517ae0c7803a853f0bec17e8bf084b316ec8fb425786520cc467e420b83760c0c3c141c58c9a09b20dfc2530ffd05fe2ac928c827f05fc0da403b97a6071401d812c82032f3472f409d856e3a12034c023003a4db201dc0af007601a40e2809d027e1c441a1810702de497c08382330686070c38893f506320bdc2f58101146a186a0b7d1e5063228e20b5c31905ed04fe034809d038a1c5c9fa409d813a2f4a075d1ad216d02760e2812d02d61fc412c82d900d2) (q (ReplayFast.packedGroup 6 0xb61f6836e800f0e540d5818f0e2a1c4c09b82c50db2015c0168ee31d5a013c14985a924621f443e99261056601b47a0803500e60e84765835f0f12099c0328077029e001c2b44077a6a6058c7bf854d10f212549334065801e3a3c1cc806480db063c0d58ee324621f4c15987d124c20a4c36c8ed3000e1aec538400783563b8c027818f0e2209040f482331ca600bc607806d0742035473a8e9f019e017c08b8777092a001a016c395058a0bbc17482ab005a01dc375818d1d3a3b9c14a866f19fd063603b86eb0b36015c0c7804f24621f4c33482b310f622743c48267031a1c147a2418d8dd6063c53881e91cae303c1d083b5261a3da203bc59b00ae063c336824100ee17442e583b507660eb429d856d02860a4c91887d110b61cb437341439dbe3b6476e857d1dcd01de43d8881110619a40c682b324623a74026829505821c141338a711db100b6162859b072a015c17782e90556063c03b802d0482050c74e8eeb009a1a3c3448edf1dce0ed42b685cd11060acc73e414380ee166c0279231115619a41d083b3075a21ec2e5856b02861aee133878882871c5438981370d7629c40a185b71e8d00b603b86eb10ca15b4758802d1dcd21962cd85cb10f619a4432923113463baa432c86517eb013c3d248659d3a0a5467f40778b3619b437580771dce3a74775856d1346173c43d91d710da21924d1c3ad10cb0f1476e40778cda1bac2cd804f00ee19a443d802d1d6a3ac494783ad078a3aa2375c7150e1e2192016c04f00ee19a443d87d30566166c3c482670dd61e940398c0f251e15ac016816303d607a472b46eb8f12099c02780770fa60acc38283a1075a1aec1e28f47244e124474a87cd1f250f1638a871107891aee36c84db09c212a479c922708fa124435d40578356386c7028dff0b3e1bac02b888f1c4616dc709849917e9015e0c792810cd221ec02b859f1156172c1d085710ade38447128491244d223e38a870f0cda19bc70f886583d64fa2375c18f250219a443d859f0e2a1c4c38881371da638442b88eaf0b96384c336835f0ad2163470f866f0cc2388a162c39503560bbc17482ab031e1c4c38882c50dd6170471346eb8e261c443758ef10b8316ec2e046eb809e05d42dd8f831d7249b43e982b30e0a3d344d183a1244e124437547058766223a0bac04f06be1c543898711026e3b4c2b4856b0e0a21942e081751d712196389871110c91c1638987110e0a21962e08f828e0b1c4c38883b31e9a17062538704858b0e540d582ef05d20aac0c787130e22170476982c519e6326c76587051d9e12545fa8779875a0ecc79c42c5858a1c4c38887790dfa389a3bcce7f10ca1de273fc7130e221bf475c4865852239fc432926d1ea939fe38987110fa21f4c93082b3250601cc24a80350e0a3d323bcc7130e221bf477845c1858a0e540d582ef05d20aac0c787110b2e17047718e051dba3bc41d68e7f0ef2475c1c984950dfd39fe1d68e7d80e600c473f45c1858a0e540d5818f0b8216d47c18e271d723d841d6926d0fa60acc4d1c07300623a622e0c2c5072a06ac17782e90556063c38885c113460a446ff8ead0dfe3aa41d6854d0b2e1c4c3878495072620ac418920f1106498c75b86cf092211f475285712561268e2cb81ab031e1dfc3e988311346125473e8ea900ca3a2273ec18f07262fd41d68ead00ca3a3a5fac18f1bfe01946fe49a38e221bfa44ec56d17e90e5617782e90556063c26d84e1036a22744d185970bae16b42d884a91e2e0b1417482ef05563bdc77f82f305d208a438883951d3a3bac14a849918ae33d43218cee872b01dc3e988311d420a4c3888499072a33d467780650c823a524f0c2930e1e1c4466989af9a021d0468149a3826e0bbc17482ab036a161c44e87150e263b4c2b4835f05de0ba415589e11346326c4d78cf39c4e3d841d38f4c935f26bc149829b1d45326e7028edd074e3b624f0c35f05de0ba4155818f074221bc7688f17052626ba437ced71d463c7c4378f349347136c270835f09520bbc17482ab0e22268c4f089ed0dc63cd477882911d71227638987110b5e1bf2375ce990f9a3e6235dcecf0d763a7476e8e7f1dda0a5424c827319351aee14986bb1d6e39f4754856f04e61a9c44e910a8d7749b43e8885b0d7612647ae87cd1d111aee149870f00ca33cc64d86eb0d763a5a769c7150e2604dc1ae85930ad13b3e2ce859f1db93b2e7aa8f41074e386a761c5710ade3d2275dc3e50aee4ee422e4eaf8ae20e9492c4ea78b3e173a1cac05909320e5274dc507245a124a0b9c59f02e5374605e8dd09d231c4478e4e8d862a472493a86649d0306ac728c1e91dc138de2d592289c5700ec5694cc18a0e103a458c8b11981388646082aa9c3338647e88ff503223f7270cce19033a065c87b4e19a21e064c89a4e0fa40614b2701c3130e450a2618a814b0511380618990cc9beb16c49334def8a5621ca4b0c305022107be0f789609adf35bc1d983ad22a5062e0c381850a9a40da0aec15b02ba003c2a6818a821f13f40874ded8e8e4c1a0e4c1c91c410bc617880010bf60b7c0fe40338066000a52fc30314bd377e18481129bbb0b641574201827208026edcfe50326449a67bc58519ed371628a85170a222d6a6e1c491050936fe05a91ca9b5b006400780a09b2716fc2b44d6fa2ae) (ReplayFast.packedGroup 6 0x33cc156835313c23bda0d3c00709ca134c0d38a8108121a4420741a785e6139417084d30c52103434b81fc80ef069c0a183a1000e0b841778ecb00ee18c20d3c1430742001c0d38631244e069c17082ef1b85069e3bc8e13074a38420bbc6910bc9050e0d3817705860d7c003871509ca0bd426d84d3026e050c7a085930c6220cc12c8ee31f06099c3c48f26828705dc1d083b5056a01b40d1819b0286316c76c4143826e164c4198ed680db0d7c1c480070e2a139417a84db09a604dc0368a810b2618c4769864f244e0734419825904ce165c2db83df08fa050c1958f9709223e4c35386c1113219a49408eb486573b4c2cb87a10c9e0f7c0038a81039a21f443d879b0cd20cac2f6866f0c210cae003832b1ed2150c781432b89b60d7c09b84d30e2a139417a859304b215f403c92811d61050e0a18eeb0bda19bc195889c80db001c79e806d1e92152476c88a500c22304146889f092a129c7a38f4d0b32151c353929c8a9305942cf804f05523d1c2a3887b0cd21dfc14681471d4a0a6c7a64547913a14ea036c35f07121c5438981370b2220cc2b4806d1e363b64154859700ca19d47a342b582ee0e241d0856d056a3cf429dcf45031a3bea15ad22709221aea0d3c17705860e840038e1b1c222a0432781a70b8e15b42e28e1f0c522f620d3c1771c223b4c2db8e230742489c23e864f07be001c3188267150207341618e1b0a76151c2a481a71c2e19dc2488e250d82226c44486110569069e0bb8e111da616dc71181370b2620cc70283a10b2e001c54082c31c360bcc170857d2632069c0fe879b111e21f42b585ca8a7704dc0bb8e110b2620cc7028ed30b6e388c26d835f09a61c5427282f504b2389c09883a1244e11f47698597000e18c413384911c4a1a9c3608899237e17b415ace1f0a8638220d3ced30b6e388c32783df000e2a040e685930586386c17982e10afa4c640fe8e1f111e16820bbc1a7076604dc0bb88331c0a1c4c38a835f0ad216dc71184db09a6139417a82591c4e001c17482ef1bfe0ad414d853b0ad70664706453b8e221cb45c94177834e0ebc1d983a11c2e01262c8858d0a9a15c41aa82e905de0a2c970804900c237fc7028e1f1c4a37ec2cf82a91c4617b410381771c4e0aac0a3417782621a9c14d854b0faa05da0d3c2c3034e386a161c1370b0e0b0a154c7150e2216dc29d868f0cc1069e1d081a59e4e001c17482ef1d5a011477182ab0522065c0038b90828f1c4c38885c0808b22944ac88c0800f001c02283a118b622aa022c14710f201143e88007034a069c0c781370b7e20cc2c68f070ad60aa2382c04d0e090aa6750804d055217422b5cf0b0e2a1c44336866f0cc23c3a022c045000e069477d40458ad6051c00381370b2620cc0228f508ad71f4400381a5034e063c09b87d310b622ac2df88331da615ac783867d0b9a21f4907886f1df522ae0a38879800e069477f486f806a4a2242dc007034a216c432c58d1e15216e0a38007034a04dc77f88338e2a1c4c1af8d928fa71f440a38007034a069c38a8713026e165c76987d310663d547bc835f0b1a15a2419c007034e06943e885971da61f4c2cd8147000e069438a84e505ea136c26981371dfe3c5c785835f0b1a09623e9c7d30cfa3c1a3e9c18f1df614e401a83e506de483c43e85d11e0d1f463e88006828f001c0a387d1834a38223e5c87d241e27946fe43c390f6475c4368dfe808b001c0d282e105de0f0c9138491050a01123e1cf830dd721b47564147800e06940d38f07000e06940c787150e2616741d686eb06ba164c91287c3251e174433687cb0e2a1c3c78581471e051f2e33b8f0e8f87001c3758ed30b7a0eb40d2887b23ae3c5c4368ea08dd71f0c00381a50dd63c4c028818f0e261c3c2c887050ef6483c367847d07891bae1d6859d00a2063c3e586eb17051f2e419878100e600c474346eb800e0eb475284950e261c4443686eb1e991f0e00381a51df6063c1d6805105521f2a3b4c7130e221bae2de86fa8dcf0e944f243c58ae20ecc958404594e2011417982e107891aee2b6856f1f163dc42be8f5c8b5347bc753453b8e2a0bcc17487110b6e22cc113866a878b23243e181fc87331a24375439586a62782162c73d13d90b0e38a871306be1da20d5c04103d249020c6c6950dd501b638a84e505ea136c2698f4d1e720d7c12c4065a4fe48c202bc7110231001e0c782e905de0aac1ca81ab000e383476b8f27009e167c0328f3500da063478d82a90e261c44890866d0dd6479c02b8f2a8553220c1598704831b38340d58f2700da013c0c7871509ca0bd426d84d3026e0d742c98ed304b216d478f8f2f031a21ec44191d70566469c20a8c0f1e462324721418d9da616d479784db026e0d74269871509ca0bd42c982591e3e011470681ab1e4e01b40c787130e1e0b0c798818d02960aa2161c59f0ade0b0c2e68f230cde1f0c795418d94e20b8438782ef092226a2036c3b3075a3c6c78f85bb1da501960038e0d1dae013c751839503563c9c0c782e105de4a043e982b300ca01b41d083b31e3629c403bcdc3244d01b642f8e8280cb0e540d580071e4e3b5c0c78ea3250219a443d859f1c1a09040f58f2b00ca0eb478f83c5113a3cba032c56d1dae3a8c940866910f61b642cf886f0b9a0f1402bc66f1e5d00be017856d2715)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c3c09b82bf0b1a394c2b485d50c650ab600383e7176a12041568f7e873300bc19585490afa050c003859d0b4e0f9c5928bb50cee12047898f9307323e2a2d3c143005e0cac2a4857d0b3a014c003853b09022ed48d8844d14ed15f6389870f0b221b3a2a4c02f0656001c5dd800700a615242198bc48a932eb42598bd28a8f167433e91208a77001c7c582bf1cb90e4e2c3800707260afc7038f0a872b1c3c38c8bae805b00e40164393800e395c01b8e3e855b3cc4003892d0e2a1c4c17482ef026e161c2b485b30b5e0ab47768f9905262e2a0a1c02f1d16050c10fc32b000e2eea0a1c00707ca0f9c74982bf1c61016e3238641127a1ae45e4402f800e1c3c388805b005e2f845ef80ff8e7e1cf45e9846517b100be02d8395072615bc2ce814300a61c3c9c8818d056a1c6433d85c91bce21f443d8461241e475c6ce802f1c1a38440cc8e0500a6001c1ef83ed1bee07a407f8ee51bf6317c5a28e22805f0e541c9856f00a6001c0d1819b1e363b5c01a802f06de390c1ef81e901fe3b947368c5f168a3cba03bd25d043d016e02980070e1e1c4429b805b175e2ec439f8ba880b714dc1c9839500b6050c03b8f1b0ade16740299391031a3cac33d85c910fa483c3738e8280ef15bc2ce8053000e1c3c38881a303324e4470280771c4e1c6433d8d7b1ae635b42e4868f0e8e21ec7118d0f23ae2d1411e931b1bf5127e904852c8727016c0a18f831e820e5438982e90e220bbc24f854d0b1a1bec37e8f79092a3ab41558e1b1e0e0e4c7be868f02150e4e01a80590af6014c2d183931056483c1b783df07da394c0f480a6893f016c0a18f83072a3c9c7a086b7000e1c5438982e109a60bbc2708137050a124c747816104e6120400b8b850ad2386c2de81971dc50e5602d8143072a3c9c7bf8f83093e14ec77181971c3514ee38785910e26152224fc39502863dfc2c883c51ef2001c7a084e509a63c1c7038e53081e0fb45dd43c5831a3c1a1cac39500b6014c383854710fa21ec441920f23ae0acc1e28f311e9214ec712859d006a4ac43828b8307060dbc2388519079e13d424f43c580a615f41e28e871c22014442f4593a3ae19a438a87130e22249c5d885690b7a16d476c8f4721aa193454543c58b22014c389870f0d9e11f41b883c5007a37f22a3c59d00a6151c2e7857d8b22167402d80530e261c3c2be8f351e363a0c01e86cf08fa0dc440e91d70b261da4751849500b20e4a2c9ced7033638322bec1a3033238142c887130e1e389c2a4c6cf095a1da22a3c0531e62173c29dc1a31c4912a6761859d082320c444185c887872ebc5d386bf1701087e2088ba080b7050c10f805b07863c1c00387110d1e3df43968be08787050c9c8868f1efa050c3968f270db20e2426d82e90e220bbc2708ead09520abc24c829519e9087e10f805b0cda169c02985710a760f0c2e4887b23ae21b475143c38cda169c02981a30786172229dc0070e222f8402985a70cda448443d91d710da1cb402980070e1e14ec5d7873f0a6e2ea229dc00705c20ba4387871108ca497420883530d1e3ad2208cb9b0e7e2e7a10fc05b0286087c3968f470d1e3bea10fcf411e36101c003821e880f068c708421f8e222f8202dc21f0286001c02d8f411efa101c7bc8f0702163b8c2088e1b0a763b8c36c82e905de3c9c156819705262e3a29dce1b006a15dc029853b0c020dbc40e866902ee3c9a29dce1b000e1c3c388853b17c614f60cb8f268a771d0c25c8e2a88233de4029870f0e22104429d8d7b0e8614dc6b6453b80a6139426987110e7a180c3008c191ab607a4207441180a61c3c3888d751ae61cfc29b8d68880f014c00387150e1e0afc2c686331ca60f7c01c8411080e0dba208c0531e4e14f4756440780a620748eb86ea80b7087c02d8f47080e3e1c0c68f0e880f15c42d380530cf6172443d91d710da3ad2085c7150e220874085405b8b4e014c38a87110cce198410185b900b621ec2038ed90ae2172433d8ee7031a3b42203c5a700a60e542e492590cf60e6e0cd807780ee387a1cac5710ada14ea02dc05323ae21b402d85711d49016e02991d710da19a474e805b0f4a1044706421f843e19d4388839a856b3cac0d18e1e843f050c39687111e0e06347bc86711bd1069e177828482870f240a14177832e48c20a1c143000e014c5d681770b664da20bbc58700a61c5438982e105d21c3c38881370ad227ac4f683530e8226d20a1c697080e087a03bc18d1c11014e00382e105d20bbc1d0814300ee161c0d3864f083a33cc0bb854700a616cc64d82b50f8a1a5c15683951c190ad61d081a70c9e05dc03b8547000e1f1434b82b48a8f151c1d583a71e79151e70b83a31c21014e1d081a70c9e05dc03b8053056a38220bbc3a1034e193c0a18077000e161c20e8cf30e2a1c4c3878711026e384c79c83b11ea2150c7ad872d0a8e16cc2b4927302ee29747ae87191eb1151e1d081a70c9e050c03b80070b0e10746798e131e720ec47a885431eb61cb43888c9b1dfe063434b8f591e3e19c40cb8bdc8a8716b488e44078656001c27284d3031a3944207432b800e13942698409057e101a15ac3a71df5069e03b85870742001c2f485e70b5a069c15f8ee103d20ad498e869e856b01dc00383a10bd2069c77081e905c2161c2f385af0b66050c17482ef1936) (ReplayFast.packedGroup 6 0xd7c79e871509ca1c4c17a84db09a604dc2c8883304b215a42cb85b71eda19bc7ba8edf0ae23c8c0cc80651c2d015679e802f1ea20b0c7b285710656014c003870f026e015472780571ed20fb4016920f10fa042c7b88591055a20cc5de8b6f1dbe180c5f68e1682173cf41f68f230e321c3c1108bbc80af1c543878cda80ab001c020815f0dae0b8417790e8805f00bc02b805502163d94156cf230443068c70b410b80aa00bc195810b02870e64781410b8b0e0154156802f0656014c00387150e2604dc7b4810b1eda168c2f681430ad216bc2d98f751dbe08847278ee106db07a47814221826215dc1ab871107da00b440e91d7237e38dc36d8d9e828701540178f6902163db42f682ad0aee161c1958053000e1c4400b92dd039a050c7038e4f07da00b450589f3104219046fc414380aa15f2085c055005e042c3468f0282171c542d687110cc10156156802f06561c543898711026e0db402a85870b5a15a406b866102160f94501410b8d1a3c2a06bc7150e1e1a14319405581ae0ab402a83e7000e042c15f8e3e8217035c156805507ca3c2a06bc36d055a01541f283e701ae19b4017832b00a6001c1cc8f791cae381c0d585911cf212a40a140d7805e0cac0038711072a3de472b80d723d2381a02ac36d055a00bc195805506e23c1c1ca8f790e22042c11086668217042c771857700a6001c3888e7523d24454703882b1ca6483c016437180aa00bc195838900a61a041e58d5681af0e4c38a82f305d21c4433086670b72089a02ac36d055a00bc1958053000e19b402a80d7057e0e6472983711c5a0e4e003882f1da2015c0cd8e0881af0154336836d055a015c017832b00a61c5438886a30726035c1b88407035638e40cd8df6880f39940cd8dfa86e315c42ce84110285035e003870f1ef2394c02081e91c0e49042c88e751efe105c38c8d8480ab19b41b682ad005e014c38a871100aa0dc435180d71ef239d42bb802d044220748eb866b0b6a1f0a06bc2ad00a6035a1c9c21d0b7219aa1b8c2ad0cda00bc195805307323c1c06bc59d0ae24eca02ac055082e035c423436d805e0cac1b683711f0e0e64787437186e219b41b6802f055a015c19580530e2a1c4c09b83e51c460e4c2c38407082e39ec78790bd1dd6065c79743939c463df40d18f2e86e30db401782ad06560dc47be8f0f0b0e0e547c3857700a6001c7038e5b007200b44138781272e388a1b8c2ad06da00bc19583951f0e0f94029867d1b02355c55c8441097244621b6c02f06560ab41c4836d082a0dc40298393072a3de433b83cb1abd0e5638a870f11690dc6017832b055a0db41b882ad000e0afc017832b07320e5422cc3e71c7d0e5620a802f06560e2402983cb1aa50dc6017832b055a1a641b6c4150e2a1c4c09b858706da28742b4436d8b0e105402980070e2a1c4c38785b306e218cc1c98ee721aa20ac785920f1c0e395c01c83e706da0dbc23e857b0d9e3e2a1c9c3e50ce636021b8c0530baa3582156c02f0656014c38a87130e1e1c4409b8f3d072a3d042c383711e8a18cc3428f47082a28742b485af0baa0ab47a64371872a3d040178f3d0e2a1c441b8866d0ce63e547a34371805e3cf41b88f47082a0e4a1b8c5fb072a3d042c3802f1e7a0cac003871505e61c4c17081370b5a15a400b815f06e2391c0fe83eb0d1a27f21b8c007072a3d042c3837087270e547a08587005e3cf41958053000e1c5438981370726101e6c08d5313e617542b443c387d6035c22c43998e2a1c3c2c681eb0c750e5602b84071e350ab63968d628287015420b91a680af00bc0a1832b0e2a1c3c02b8f450b1a18ec0f58efa80af00bc0a18f3d0656014c00387150e261c3c38881370bf6015c7a0859d0ada19f42e6887b072a249c5d78ba31756182c1f58b6d1c8e07a434e83990b2648947a682ad1db10e66029800709a61c3c270859102ae124c1e18f48872b015c017838907950ab68eb866906ae04c48858e370dbe1b8c8df8be30bfe2efa02bc143005e014c00381370b0e015c79e87150e26249c2b485ad1e8e10545d240578b0e00bc0a18f3d00a6001c38a8713026e0e6415686731e8e16b402b856887270fac72383719c0e3bea156c39317b1050e017832b000e0ab42a4853b0b0e0ab42bb8143007a00bc1958053000e04dc1ca854708fa0dc44138781258a385a2a3c7130e1e1b3a1cac7150e26134c38784e109263dc41ca848117762f2c49986010ad217545e4453b855a050c01e802f0656014c00384d30e1e138429d85910926169c2ce85471ee212045e58bb50c0246c22a3d28923de151a2d3cf651efe0f942408bb48a770ab42bb8143007a00bc195835700a6001c38a87130e1e1c4409b853b0b4e3d941f28bbd125a24a45df836f177217f42b4881d0ce6165c3348f7d237e48942da8ee31f061b7488545a78a760ab4017832b000e169c1f2867d1771169e1568577005e014c003857d1c0e393c016920f10fa3aba2bec02f1e0514ee33682ad0bf6050c01e802f0656014c00386a31c0e14ec7b2854987ca2eea29dc5770b3a173443e920f251200b472742ad805e0cac38a870f055a3da42c6863b03d63c0a1ccc7150e262eb41c9c5d5128615a2156c143005e0cac02980070a9215f41cc82ad0a7612045d389330b4e3de472b80410725169e00387150e26)) (q (ReplayFast.packedGroup 6 0x285a0d3c74311c5069652c874114a506364ed89e30ac2154c4f586330c02001402d82c482ef007c00b9239020505d6221843511b905ce0b989fd0c1625a20b9c6010c06255a0add15d21fa0754821414788d211b4281805a828714942744135861e4f1a099c5610ab6154c2b28a2b13ee180451e410b8a064daa07fc3b3272903e609981350f05035e11b92de80e30c3c0ef406d88fe2022033c0b72779019621b8a1680c314cc02dc7110a46474a02bc48106e501562da86892585014e6b78d42809f02bc53c40498e7e2f7a022cd790e7e35da017c44b1b3500b65e1844114f5001e0168045005e001c31884e505ea0b8426d84d30e1e01241ba825c809300b41cb804585c200b49138491000e069c318402f805a12c42569226805b00bc01680610b7e42ac62d402d80923bec016805500a6011401782c300923c1c33e886f241e21f45f68ed08093015401782c3008a00b402980491e823b8c01a857707ca013c1b788270f02015c29e807080af00bc1618045005a10bc19580d901b639d40d58e5280930154022802d085e0cac02980070e2a1c4433e856d00ae3b640cd8bed009221ec101866900b60fac7238e0703561534737870d0cd63d1a02dc02d085e087a02bc02d00aa19f4022805310de483c43e8bed00ae068c76b405780a6011402a802d0cfa21bc907887d0ba1015601782c306be0114016842f0656014c38a8713026e015c0328f451ef200d41f38e5700aa3e1c2db85690b223e2c0338ee70336013c78581ab1cf2036402d406780ca00bc02a8f87000e018462f8f0a80b701c43bd920f13ca3a4a02ac0651e8a00bc1618f790ae20d54016842f00a6001c3878711026e18fc33b859900ce3b9c41985911f1601b402a869d22422eac5ee8bdb10fa1db45e184ab00b501b60328f45005a00bc0338ee700c2001c45285bf25fa015c1f38e57008207a40ad83e3094e4b8a033c065005a015c7a283e71cae00bc1618f79008a00d4217832b00a6066c9798e7903563c2a032c057005a10bc1958007057e0e6422c802d085e0cac0324057805a10bc19580571e8a01961cc8efa80af00bc161802d085e0cac02b8045006a00bc016842f0656014c2b890e5104e483c3c0887d00ce01b41ca80650cda28da036c06701f20112033c045005a10bc195805503460e647954055805e0b0c02281371e0e3c2c0cd858d10663b42017c02d085e0cac01780551eb20e6477f4055805e3ce402a8f55005a10bc02283cb0656014c00383e51746068c78f4055808a00bc79c8035005a10bc1958053026e161c0338f590aee0f941b78821111201540e680d700da3d6a06bc6730b4101560178f39005a019c7ac83e5008a00d4029857706de20743348587000e1c54389813725ba005c2b485af0b663d8476e81771e3d01160178055008901b638a87130b5a280c2b44067805e0b0c79c8587005a10bc1958053000e1c543898711026e0afc1ca80d71c963d6c1f38a030ad216bc2ea879d1ec101160178e13005a10bc19580451c3e0e64704406586be00b4217832b0e2a1c4c09b858d073215a42db8f0e80af3de41cc8f06808b01142fd835f005a10bc1958053000e1c5438981371c36388c708867d0b6e0f942b485911c4a015c3e5926e80af386c2cf8e0500c2317c9c886a3177101160168053000e19cc70d8e110b32382402b8df7164a446c4108849008a37ec2b58e0504364bf2022c6730089015e0168e1107ca10bc19581ab1bf610646c1404588320f0a016c02f005a011470d80558586384a022c02d00aa00bc0228f550b0e00bc02980070e220f2420e85431ec23d6c3968d78808b00b402a82c3077a0692016c02d00aa01140178e130216388a022c02d00aa011402b802f1e3e068c7ad80650d1e3bfa032c053000e1c3c3888bab17ba03fc5ed40578cf6015a024c19b009e05ca022c02d00aa015c2b683bd00ce0ef42e18053000e0ba41778f2f0346012402282ab1d6a3bac5c4829502e901262df85bb1dd62fd47cb402d80aa015c2b685c300a619bc2cc802d1df638249c885cd11060acc3828ea0805b01540a3859900ae19bc2b68053000e1c3c388804900ca483c1de802d03462ebc5d88bab00da00d44be860b16da090c3a08b94805b015c2b68053000e0b841778f1b005a050c72140658b3219bc2b6805310fa17345f681a300ca3b5a024c0570ada014c024887d0b91012670880570ada014c003920f005a37dc0248e06828f015c0178f391dfe384c2cc866f0ada014c00382e105de3c7c0d1912110fa483c0168e4b028707a41cf86d680930ef40244057805e015c7ac818d1dfd015e1618057078a3de202bc05702170ef4033cc5b0551015e029800705d20bbc02b818d1f0e042c1de806700f2129c710814680cf1c44033410b831a0ad202bc13700ae042c432883282170e6c76840f98e0a3ac202bc35f00a6001c38a84e505ea136c2698711026e3c3c785858d04b2015c78b4065877a316a02bc72d077a2ec202ac32b00aa050c7b4405580aa3cf40178f5105863d942b8805300ae3db407c887d241e00b41b68e4e80af3c8c0178f5105863d9402a8f3d0ae2014c38a87110b6e088402b866d0cc63c0c0f4821d1c9e3b7c2d4802c80af00bc7a882c31eca3c8c11080571ee23cf402985d110fa483c4f28e8a80af00bc7a882c31eca) (q (ReplayFast.packedGroup 6 0xb84179800703ed138e0a38a350a5e14cc025801f002e0094387928723a602a416f81030d124842218ca1d086227a2245d03f032a416a10fc147146a012c31f8017004a028c27185010926152432d848b0aca237446688df043e23141e787b9017a147c9594565812a280a2a4ca0b012a23ba271c4e30a0323a40a38a350972280c22389e889c7009400b80a3028e28d402587410926138c46e88ed01324a1c46544e3828e28d40258095140a024c9438956892714dc7268e4f0a6614bc8e94175826a05d2222c445089611444ed42b5812e4112132c1fd031b0b941a94177861e4a820a3c04b026a051c0bac9d10e8e29620a3c04b026a15842ad866b028e012c0b9c31303bd051e0258133826a019208cc141206503d618881de80cb296439f8a52809704640258065092628d2032c04b085e0464032801706c20d74281810b00b610242fd84e30001019602580f513fa019447140f582ea27cc22688de809704cc0258119002e009407a81730142051a0b9c5050ae20b7c90840f581ea1592099c04b0ac2154c31b8133031a28d2099c3eb01eb012c08c85610aa605cc07a8a73031a18da07ac119009605cc19c85610ab6154c00b8a3501ea1cdc266817704ca199425487870d7a034c11c815f12c6250a07ac119009603d40b9831306721c442b0855b002e1cc435e82b523a61c9417688af02664faa15ac119009605cc15a83390d7a15842ad85530a1618dc099804b0aa6007c00b815f18be38644a142b58232012c0b983130bf6326451a84f3140625bc15a860523b221a450b84b38a2614b215ac871152a23720b9c2150a86051e38885230a6615842a9863506c20d748e9840f000a05cc52589730c0a281207ac14702321c442b0855b01ea0ad4284933b08ee17ec00081331285063629b84a881eb012c08c85610ab6154c1af835d0c6a08542a48061146a1404259818d00b6178429b80f48a930d841ae8cc08a87018451a4147809604642b08553099a13742918a35096e051c31a826586c20d7410a840f02ed051e2b0855306c20d7499d8215028e492a0c4c0b71a0905de2b085530c6e4cec030413384721992030c0610a92292a030c749148d012e2b0855b0cca046400b80250a86028c2b5804b00c2099451a40618266018408c41338a8615842a9804b0c6604642ad8665004a005c051856b11d2007c26a91ed000a062409985371ce1012e08c85610ab619942a183190b2614142b8921102ee08cc02589428b2704642b0855b0cca150c0128017014615ac2b2457d88de04b22b8c50500b515ae0e183430ac2154c188823503fa1af4319456587d628d20c4c11903122d622a3c50d0e9223b22a1ca470a1a15842ad86650232150c11a8547146a15263a48a528a8f0d841ae850300b6000429b8f768a8727443a58a52891714cc0c44363800e07e215ac36106ba0d8c24582b4871f0c241c7453da3ba047a29dc605176512a62b0855306c20d7410a84090816142c31a43eb93a21d3c523426584ca27243a68a4a84cb1d241f541cb83960992249c135035706ac21f845511bd1206707895c87d71d3c4ea439b86be0d741cd917f074a0f5e1d68ffa87370d7c1ae917701fe462a1cbc83910d50b0e1a182c283370c641ca86270ffe22ba09ac135068e124a0c4c107072d05b650e8913218a262a0b1d21d0c7e10a20b0c3f1218904d61f5855b0aa6007c00b802511d2058c0b680cb0926066c48488f3073613840c488fb017204d40b083d68737090c11e88f711f609d605c8d0483371044012801f0196156c2a9801704ea090c11e815f0312066c498891f0902246a0cdc23d04860e6c05b819b01c20efc3c8832d23b221c44a5419b8336420434b89628337064c0cd80030d2e41ea1cdc98112b602d419681bb0efa0e6c1df89f30f7201ac3f389df041211840c9800284eb009400f80cb09c209d44c08931016a12a49e34275803e009406580b704e9138619c82c309b70b749e344a98ab6007c0c48553002e0c440af83d684eb154c00b93c70622057c1af835d2116423483a908920c2419c7d4938f00b209d2249c16d16b1058e474801f004a058c122823b048226fc066897b12a2120423789048903431423fc7b508334764438416391d20fac00f802502c626fc289816d120a032c20c8469a372219c22cc4f30a5905b600f80250a520d14411816c883343149ec897b1342196c9ab4163a78e0c3c18985530a56005c1888163083211a4012801f08b2033410a81b70d164e22234d0af0672154c1ae836320d61cd42669251036e177c24984ba88b3196c0bc87c688334f1c188830f002e154c0b1855b003e106432d8af10359106619c906b0e6a14944cb44118a26145c484426d817209b2203c313278d0fc63d9852c87d723a42208a1c878b0f144f9844111b90f16225843311bd0f0e86283cf017a10cc8b343bd865a18e21cfd1b91b7d0e6e08f8e5f016a26021ccc33d25d90e5e388914c872b0c64313872287270c648ba437186420d320b8c50d02e10db64ae8851090d0cae40988ac85eb06ec05e8f0c85df10d41f842e98a120b16313933a8587196c11642bf8c4e304215ac509092501f6119807c855b096c19982aa8553276c04c895284bb1a3c05542598db209ea110c26d243a1e9a10fc8c511be4314466421b8c162eca0d5c8e30882) (ReplayFast.packedGroup 6 0x191e190834a8c831cfc4e946398e9e1d1c52646338e9a1d1c52d461b949e184e3a58a428b831c441a291e48a03170451844a9888212ca19bc749138d032606483370952433a19bc29b0a024492064d1510a02435a054c0c901520b6409e813705010326054833701920cd447c88f511fa06ec181833311fe0c741298339122e1c2c461812b12161ebc43840c981520cd419983390192267c4ba89b1131e184c59789468c2704e409b8167028243ba064c0a9066a0074011833701920ccc18e86130c3626ac31985eb11c918ce129870b0f6a082c4b5461b802a008c050894d119e02d4910461381520cd44c344e38256260a0eac4611ced042e4a3873f126d02a627180a8820725c44af874912c902a600a813b003a04f4011810b06260bdc00081030bf63264054410b82162cbc4b581d50256186a0eac96b002a008c0ea80a10c41075609c813703aa184a310c139026e40ec7cf81932065186e4a2893709fe231c9ae87a72372049c47885171b7e01a448e410b82162392309cfc721f2065c877410b800247942b1855d0aaa0074309863516a2042c34883fd08c20f6c09c8137036214d402989248217005401180a1061e04e409b8b2f021640cc81d9041032224844a28271116d042e5978139026e171c08580db1fbe3f1c0c88fd28c27005401180a1027204dc82491032256452c0c88b2f0b8d184609d813d062233ac66c82f68c170cdc18991e4817f0c4400a813b026e008c12180bf19d5180605b8df28bff007401188230199081612982048bfb005401180a10a1a4f7a2fbc9d7056e26c22f2c78327410afe11b82be8bab09bc3ac90c68b9f148c9a645218a2e148428f8db28b9728643208a428b930b6415545c7812624622e2c09312d5170e4e685c18e9a293a2dfc2b7108516a630985a907aa133426c921105ba17e22d4c2d905ca484426885f88b4f0e6c3b245a18de6151a2cfc2b70fe110d621a91968b3b0bec15e834c8b2f113c557843f1559113e228844f08722b022c9c455088230aa2b8c45508822d2a116c0af15a1031611693ed018915ae00c800f0145088611085788857146421e838b085515a672f84410bed15963cb80e08ac3122c39b455b8de61bbc0cd45538a2e36fa2a4c09325e221c2243c4710a5a41e424345478a4a1cca2a1c5230a0a1cdc24583d486db13e4078836c8a030a54148912c8953435c14990be892700ec470448b8b6a48442f881a4888b017c3bb443181ba46b40894411881629c4001411d8a2e0474296431b8e02290437d4017802e0c6a204c0170fad0fae00b861a87bb005c72240c5802e03121e2c0171d210e9600b8ef28737005c7204363802e4bda1b0c0171df10d7e00b88a286bb005c97342b5802e2fba154c01726cd099600b86208403005c9b241db802e48ca0d5c0172181069e00b8726834b005c62e419b802e15a2015c01700550666003819906c23b120ccc007033e066475e4175802e2cbc1ee41718a9a1bea0b6c70f08ee0bda0a3c01703fa07e403f8c00826b0ce4341413385d60b7414040c18282076a02dcbd3178a2dd45dd853b17b1012e00b80c1020500966cf87471a35007e00b87631c89005e02d84b9003e005c012804b14b206943a28a47250e05c4054896f14060264218849280c3213c41b405b80b628d200fc01f13a1012e299852f0095016e00f80608097012c9d3805a8187148c399406182ea0faa014c33f07a9007e0258061003e00a403288ee805304ac51a80610186069a00fc0c30256009400f80cb00c2237c025802920da051c51a81ab11c6233432290a50a8e11aa032c52920d50186093812b146a030c032812b146a01840618a470052012c00f8017004a143405180cb143a11ac2b592491315030e01482430622009406186271c02066c6848264818704ac0308a34814b09149504029825628d427988e9005210bc093896f112e244c05b8a1c80c304cc0304065948e1d0c52c403786721cd2014c029095204ac51a8135005238040324029825628d415a8445078a00a41af918d06ba460415a900d074e1042014c029025628d42b085530c7618dc061831306a6102419b816c80530ad42b085530052007c00b8025074a18dc1b18245047a00dc052820100060e6c49382a909150e961e282b506be0d748c6918123320e94208c9db12a6005c01280a520ba236a1e2c2b5009617ec208869907360f12208c5fb0096104434f82b50ab6154c2f04411856a156c2a985e1056a156c2a982450bcd0f164a989db0c0a278a15ac35f06ba0f2c2a982b5078a04ac2ad85430626178c3948410856b0d7c1ae83cb002e009405483c50ac21404061896f11d20ad45014501878a012c34f823d082304ac51a812702db13cc208852d10ce46e40b64409847a012c2b085530d3e077c189863a878b04ac1e28a3486c7012c3504361832a0684702421f85e60d8a10ac3a9076a3fe20a3c147119a02dc47d4147817a02e4462410b9bb6000a025c147146a012c1b0835d043e118c281810b081218a410a421f8a92087c50144e385c20d4a10fc4e3043e051c51a804b0ac2154c00b835d004a14cc29780a30a0218ec54d91d30aca02649bd456586ba124c72b83e51c8d140612185008a93051c29b8a34843f005c012821f1372028c46a8095028e28d44df84370925140600f810323a6)))) (q (q (ReplayFast.packedGroup 6 0x8c050834f06a2134c2e1806909c623942b1855d0272007427280cd0cd606643498697081a19dc71c86370322390a085c0690b8625142e3810a833306643248ee3040e39d2269c4d309aa47922e3c12b0dcd138e4c6898f0e7e138a034c6e706a223942b1855d0aaa00542b38023027a1704050809b0b8e1d6c03445c78dce0d4409e84dd20d6159c2aa85630aba170404d8015004602844728139026e1bac47a80b51cc639847358e290322171c12286648dd7024c034c0691c511ba64c68971122a024c05a8e288dcf170c37389d30cea1402373c8e50b861b9c31986e9147d19be33789cc8dd31ba433a894f13ae04a40dd89010bd61ee43f3829913751ba64bc8741131d1b9e2e186e712f21d3433a89828dcf092c12388e50b861b9c48780ab0d1a2f1a2ffc3450a5217fc09246e78dce26ec3a68675141d1b9e1968e5f0f6a47646f8896a8c93192479781911dd51b7e3d491e48c830d040b545c3804e2392280c5c30a02270a319c6330c82275a36ec14f20f91b6e3a38ade8daf49ac99f87328d831a842f886a2876f0edc14546bb846e478a13ac32721a10756220827480af141c0ea403d807a015a07fc3af01fd17f612185fc8d3b001c96c467b86661dc2179c58324a10b8617282f2843f0b8410f461d8c3a38ca324c0071d9918e60038ec08c6f001c71a42238612088a210c3270841151638785448c230c9c324460b83d633ea108c2c9042117f618c86f88bef14648f045cb8616349a2e2c32f1ca90e9618c87a285e70bcc1d2457d8a4a156c39b456197b21d0c5f044b38a4a0afe189833902db1584835413d827604f4388833905ed05ae387816a81cb0d0c17b409d8646027440a40d186320afa034c069017202dc47c406992fe02d4483402780d21c3c00a801d004e0c6407291e5020e4e7430880bf02da08fc11a850d08ee034434e892b11e2025434840e581ca0d3c2fe86ba844f110484940e5844e009c18c8069027604dc07286270bfa07fa113c027063201a42e08227067204b2113c0270a1a0c642e080690e1e005400e91e5025a02fc2fe847726222c0c249892b11e208d434e80950d220342013c0150046028401340e58c7200ea013c0691462039411380270a1612cc21784550882114450989dd219a189418b87210816264435b8375141a19ec2cf89a4896703942598227003a008c3a3897508de0334411874f12c912ce07282271a0a1d1c056842308de2882211c87123b221a427984b281cb01a407289c3129e13cc43891d910d2108c25989ba884701a44e184411375089e034812d01cb009c38783130c161aec1a7816d1c02479423b80e5047223c448c893f09e6115444b80b7125d039635d834f0e1e0c4c8f280271c0213742b1855d0846158c2ae86630b8a29542e58e58804f1c3c2b18555044e009c189860b069e479426a933b0c6e1a5411e881b1ce1009e03485f701ca170433b83170d82009c5e386d70db6037c056857c8db71a7422584510bbe27622fbc069025903963608027044e03942fb823b0c7318e44eb8743138d17de36e844b0dbe17dc4bc8d05017226ea2fbc139027a1b6c3a3899f06961e342fb46c1804e089c034824f048e04b441186df0cee1b0436ec6dd136d1b061238341049e04e409d84ef08961b04373868f046202b444b46e7827204dc7d18dd30005009e1138069002a00740138023015e257c98a8995012e05b44e18139027a04b437389370dd20d2c15b878d134d1ba609e831f0642269c3a889828dcf2a543d687df0606050415e81d705a20d2a0b6c069027604f4189834f092609140b689368dbf253c3a389748dbb1d1c50346d78cee01a43c891d90dba1b5c4ca887112991b764fa895509e6377a36bc79123b21882323c5170ef918861828578844f2cbc0548069027204ec09b8677025a40a48198621126e248c48c892b0896341405686d705b20c5c1138921123a09bc32346d78b821b0649b89230e8e251a034c0690256273235cc129120119868f68e7081cb04f409b92ae80d304e409e80e505b20c5c03482ab13560adc4cd406981ca0be403482d90dae04a4330834d102246e42ae85670d721b0411d86dd0a461cdc25787008dbb29544c385eb121d1b0636089408d7301a494385fd165e1ae42e390408daf039416c86d68db70c94190898e8daf04e409e82aa8d83039418b8069250e17f409b85c512d6266c0a090348d7315742aa8139026e14d425c85e681cb141439285550ace04f409b84b501c901a6387855d0aaa04e409d813d026e1ae4360834300d21b5c18c823305ee178c37489408daf04a4521890f0b8a22fc50c40698d721b041a1812900d11b0609483470aba155409c81370d8214341258b2f0bc614d44a046c19486261c48789ff0d7b02d4226880f25911aee09d8137062607dc054460b820e1c3c30546b994aa1d14521469d889611544fc46918aa61a0e05a91dc8cfb19d451c467b827204f43c64675895e19d233bc093012a255233aca4f0cde0bfc30d85cf0cea04a433b890f130e286486287b523b21dac044867b13fe0404472467b8aaa00542318629096a12e451646778cde186c2e78987149e04a44878a2712d6239443f8df08ceb0c8c190812911f119ce238836c8ce30c54140466f94aa1d0452745c1820e1702091c50b02451986191831f11fd) (q (ReplayFast.packedGroup 6 0xd6452b870b0a2a132c40487b11096015c15f8e0114020fbc279835506b60d5e54a896d058a0e5428486b70906288a0ccc2bf00ae0fbc1ab842520d600dc266852527e24cec0cc85fb0c3210b45008a1b0a7625b2216c3ef13f628545d98966884b295c2b383ee86af155c2af82bf00ae0fbc70081030b52380c99d86b709a214242fc81c706ae14541f784f306aa0d6c1ac83570e1620242718a2286af0fbc279835506b6282451289770906214454a42bf94a2015c212833909a6286c03082bf0c7e194c32d823113120d5c21642bf87de1c242128a1b0a26015c279906b006e149436c82bf145110b621283ef1436144c3848a290b4224421abc3ef0a260d5c1ac842c884b29441f7873f14ad066e189819a80c30fbc279835b06b2127c0308a1b0a26294438492b480c301842a7854d00ae0c4c212819b0152121451140618a9e153402b84d30626066c51180611c0613d60548485890a2672030c54f09a6153402b83130336288c24f862d0b1a18ac2c4896d1402026403080f1050e2672269c3ef14a21d24522449f94360fbc22088e6884b187c701405780ae273a1b6c509013a1c8202bc3ef09a61d1c52b8a1b0a2613cc02b84250c7e0f5439a85250db2127c514405787de134c27a874714ae286c3a68a5106b610cc21c8a0113ce4334091862505ba0c5c35b8615133a0db45118057013a136432b83d489a70fbc27a866d05b2273c3a6874714a2295c259834506862804488898909a610cc50d44d389a6286a265c3ef09e60d6c1ac870b0a2a132a2d3c58d050d127e1f784f306b60d5c24f89988b430fbc279925f0db20afa1f1c3e300be11ba250c3ef0a220d6c1ab84a0885b431405e842c890b0fbc4ae80f10f56213c24244e98a121c9439082db0c56186409e820121e6062209cc71107aa4ea416c813909d217cc908457d8ca616a2216caf50859128607d88151a2212822b3c743148912161aa835b09da12122b1c1891312286c21f84d28abb195c2d0455b8a2610cc2124501868a149a1f7c3ef146513d64e7874f148910961ab83590ec21092259d0cd14890996284826487df04ac1f7406186aa0d6c1ac806087df156c469812912060fbc27c850109650fbe2ad812b096a270215fc35b06ae0afa030c4f507de018424245018ab612e44d9843d1379134e1968500896726f41ad835706b2134c05b851f05a612ca249c51b0925156e094855a8087010c8e1455b8972279c4738a1b087a24442ad8a1a8aab499c87685548ab70c8c269c0b709a5126e36c849a857f0afc42a45558cae030a2a2c38106fe003c69a454386fe29942c787208a0302f426941a78686069a272d1d91e85138e425848289a70d5c1ac851f160a047a259cec7101512761ad8357092703ec24e88590f7a2052245c48b017202d45a5448b98f202dc586440984821f621f5c5131022206490e883b15ca10a21cdd39307361d343a38dea87374e4c1cd8d4c87bb02bc569439b8e7e353a1b1c3250e1606ec17e85e486bb070c16d826103f21aec020802a86a302543418dbe866f0c9c98742bf86b20d6c40342b59986370435f8de0855308cc3e04225844a01fc76d42a787fa29920b6c4fd112d001619c83130a1600140b64265800a0afa11cc005096508c6002857c840300142d341e3800a156a0d5c0050915069e0028542828f00140a3401f800a007a00bc005002d069600281e2833700142044199800a0faa0c4c00507b904f6002839a827700141b14139800a151209bc00506b9042e00282b48207001415440bf800a0992054c005040102860028876813b00140d5409b800a069a034c0050349019e002819a80570014015406385b61c7c35a40278c9a0bd2002c5c3014200140548311004e33ac2fd8063027a04ac05f8198804f00145978067004e231a033c0670206248a033c005027604dc054831103f217ec000813d017e026a011c3170da9007617d809c802b0af41a54005804600740028015047a170c33a8068804700740118005002a08dc11e88d1129e26ec4eb810b138637c43d391b900ce1ae2085c005002a08f400e85c30c650076002801d0029008e00280150216007609d81390cb60d0c118801d0046208c065410b800a00542e1823d13a618cc33e40158b86042c153810b0b8608e452488eb08aa00141a8823512e200542e08a1f0312245211cc10b0b860054309810b0e92001409c8137138e0d4411c813d0f5224fa085c4930256042a04dc945128e1cf449f400581360cdc002812b0925001604d80050b860052002c337000a026c2b1855d0cca42ea19bc09b0217170c0854005800a026c2e18493054f0a9c3a68336854f274c3a78a48800b026c00285c3027204dc1a8823f027a124c3d489450e9224fa0ccc0150925042e30d89cc8143140433a89cc8137026c2ff8005048604b42e186750141040e4a2874d0cea24da050c0050486273204dc0050486170c33740698c660a9a00ac09b14b61d0c52440058b861b9c1a8806909c60d3c47285630aba005401180a10216198c00291e5020625c452d8a490126190c72d4103821601a447285c70076026e3a48198800b170c2aa8563021618d400a8023014201a4472855d0ace041c002809b0dd2171c081803b0c06066639f8a4c82171b9c1a8834f027204dc122810b0dbe1b9c122810b002a) (ReplayFast.packedGroup 6 0x32467080c918a6163458e43d9861611ec07542af861603ac0a482430c4e14342798313159e2c0c172833903f2052c6c7844b055e14b428a8dd8829303ac32a814886b70c14080414986622b3c185850d0a5605245ab85171b1e0d446434331824e03aa157c86923b2188465f4163819e4e22069c13d0a81007e10080d3003d052630984a11b9903ae07584b901d612d4185816308860cc494390cd159e0abc044814907b20d6c6ec8da90a3a2d5c2428d6687b34a1c2e787390c7e36a461b8b5705ea321a0a4cc05165a348c6838d2f016e10f40a442af861603ac0b184430a0a189439090cd062e12d49b086b705b20b6c231840d08160f6405082af1a7a36f465f859f19e1121605b921688870cc42218acf061603ac0b192870c6a12146c792c90f4e46e42fc44859a2e2cb469186031a81110e567830b01d6058c9438635014e173c198855b019e14dc81184b90aaa3e6c81083ab1aaa10dc6ae41a7816e14f20b1cdd50662058c56781a7061614346d48b57121a30da198c12901d5058e0b18d411a76069c075830b159e143460280931a4604a459683311291058e69d81a701d60c2c56785230a1a30140498d23088604a459689490a3e02dc300831d112e1e3c1ea84c102c5069e6ea8d3d0996363c18580eb0e562b3c2268485034e0c64094867c89971d146ec4485959e34f42428c870d7a2d5a242c30b01d614146ec8c87071e0e9461b40eb9b9e12141858acf01d61434265869d0bf21abe23f8c368d3b30145968d230d0713cc22092be8997132c41186830e8e3762341c4cb1046433417c850d180a4d8c69184f30126044c2208e0e89971434265467d9b1e30dc6d48b57016e05b21f7c3ef2591132e2658c8681d734f43a38485159e03ac09646778d3a08aa075c0eb10463762075c6771b2236ac644809501d64b2233bc0ab0c7e0bfc6c78da9190e144c322c0b9044118767e680d10b220c6431286bb0082070c083809f06824b940b588a10d5e042c30e8066837b1f7417d8321037606f410544858c8a121233ace0f10e119be3c990b68c8b34f43a78dd483bb025c30281dc886b144c05c8645086905be411816e8c5b144c1868e1d0441170604a87ad0f26424a2d4c3050225168690192c88b1b154c8dc88670a2e127e277849e8617375c180c30b02560c021dfc56b24690c061858301077e19bc69e43bf8b9e1632180c30b0b1a18b4567830102521684067855b077e17042d48d8e877f13fc23184b91b522d5c6b3851f087a0efc44b908f00d630dc1208bce8b831704637466f8e823762316c30b0b1a318456784ff0cde118c25c81291a0e2cb4067855b1a460cb428f843d077e423c44b806b0c5a3012337cacf18c2345c3af80950f5a1e4c85b8d228b1b163469e46658cde32fa259c5db1edd0c2e1858dce890b00ec567430b8e9a0c2c69e8dcf090a2b3c33284b3088236a2259cacf096630dc4118d0516ae02dc6d4466f8d7e36f2332c0f50909172e28b8664890b2b3c01d8acf0caa049c3a48485186a024c5668da7016e157a2e3c5c70b95138e2898d228617138c69e81271b9e2b3c3378c8716ae0c2c61b466f8622090c9e384b2861711fc2a941bf861606ec0df46638fd220ec29641af848206ba271c66309c519962898b468cc7049c567803b09e22b343a48c851b4e2d542a9851307e119260b3820d0c2218fc36c80368ab7156c9c2464388fe36fa271c4e31a71079e0f081e705ed18de9d1875e8c6b02540498c1e8c67145c1f885528c5b09045cc461b8e9200ea309c4551b15180e21b80b70a7517fe3c78791051e476416585788bf32d5c1918b571cbe36a22f9c71310490d6e192832316b50a2609e925e849b0c54144824d03f903be1ad881e80af015c077400d80ae00322f2c0570ead172e02b880c8a97015c2a545c780ae1d9a2e1c0570eb91706584810118e916a696487ad0f26025485b8da88b430c8c1908b088b1b1d2c6ea45678bf638ea2b1c31106ad087e28f80b7044103160dd85ca813f0d040838629062a070c11b8c1501ae3acc10f809f02163e24062455fa35e1daa2adc0b5016e31d229dd1dd277913d619081bb19ba22b2271c7490e9a34ea269c253138908d611a93da89a311042258d7c86373acc18d44cb9b52075461b44b38e7e3762250c4550896363224fc44b0a59127628f8da4890b1d245aa435d826e0d72216c51f085911ee1218406885b191405e90c515ea10d2212c24306a50fbe2898e0e87c7145421983cf218a02f4326916684d709ac844435b802611ea1acc1c30686196c11b854123d602ec35985bd026e1aea0b7c65b27520d0c11b91eb10a615043888311160605bc94b435784864a821aac2430ea50afe2dd83e28333149423985090e1e1c8490886c705b20b7c118936f07a9019618c850d06fe29942c7872280c3163c1bf405787de13cc1ac835b00c2295c28a870b1012212c26587b100ae0afc2128e0114020d541ab406180ca18fc02b82bf06260fbc2798061096628042ad8a1a80c3015c19c8065057e01841f781991222145c2b185590abe066c1188a23145213d424e82a1135a04f492d4199824e015a032c06100ae066421684250672019401b823104021b644888a29094226b2216c2bf00ae0fbc700842d20d61334162933b0bf6280450d8bb312d910b61f784f306b6))) (q (ReplayFast.packedGroup 6 0xc4402a812704ca16b495c82c70cce19ac345854f038e07e415484b10bcd0aa62ef86b30c06193c8aa84ad09e60aa2163c017062201549e342a98cde0aa4163863319060d9c63942c796d217045a942a998d218cc59b4265802e0c4402a92a106be49ac29583db06a628449e382e504ca12c423342658d460b1c9c486230c4e16dc13282a887b70c449e3866686bf0c44950835305ca0ce4333817f0c2606d42dc835f0db62bc2154c6030a7e0f5c154434986920e521c3cdb90e7e36da13fc09520a909961e584ab070d015600b83110a5608fc1218757024e199c2ba846b005e1c442928339215e1cdc265822f0de601542a7927d0ea6099411c87230daa1354746827f03fe0644044856b096200bc1ed837f07ae1c523abc01704860b940e3822e8ea7110c39c8749192a16346ce47399b361634649422f8cce01bc1174727992a1d24649435da4221c8c284936083032f643a48bde809706041ae804b05ed0eee2fd83ba86bb098c0c1835c8e3f02e457441438e22050a375c4ef09da36220cad147032a1bac8b085b30bce161c001819d1fc91c565bb869115cd1bae0d18fe48d8b11042288d608d8311042258cae8d7b16c40da46b983b6051a337cc510c662c6a0abc66f016a055a337cb4f01722c420cacc39228d06460018195033e064489f4195a2e60654898440984fe0bda02ec05d03690dde1bb83ca8597067400142c78d421b0433542a997621cfc5d74157816e31fa00bc52b002e055c9d790af04ea189c1ca81990d6e1bac5528ac9153a167c54c4275954a09363a68ada82af14ac096852b002e0934286839b055209d4694851308821b9c055925f0dde13cc296886923b2195c6a6830d022602240ab42a98a5604b4126850d04ea329400b852b07361b9c8578525269a497c44a81e3095a1a746698d3304a6079415c8b9d035f176c0d742758a5604b4126850d0e9a13cc295839b0a4a005c9a68c95215e34046db80b90a261104373925f0db2078c296886704ea10245ef424d802e0aa433782c70c4e0e541c986090d8a135427586bd004a09342258d4f18ca34a428a876103890b1e295812d0cde34a468d83cf0a560e6c2928017269a319405c85130bf202ac31f871f05960b1c997466f8552005c3a3866f072a182436285050d7a00946dc92c9012a1e9c3d691b90f264ab48498b690d72325a35ec57d03c6019c32b85468cdf1d34295839b1b3a14949a692c9012a32543d6866f1b6d0aa600b87150726142415487270cee009422586bc8e4f0aa438a85f90e4e005c1c985090d791c9e15485f9002e1c541ca83930a1208649b08627063214ac09690af24be225428081e301421b842c88583247a48fc120825d00be258c1eb84b117291af66528d331a9e170628a871285531c5400b83930a120e5435b862706321d1c2e081c3046e19dc068826127ba372c66680412476167c1548d028b8314143a380170e2a0e541c9850904324d8431383190a561c9c0128db90d7a170464b47278e4e04b2398c0b9016a2d32393d0af24be225428081e301421b842c88583247a48fc120825d00be258c1eb84b117591c5600b852b073614949a690af0e2a32946328d2901720c1438f863f1e011c7e28982211a351c563a68d011b3a332c64a831f056e0bec37d834d16ce2044055921d1b6e18fc289826c8e2713cc240470d9a3a1cfc68f46dd99521cfc65346138c46153c2a682410dba184a37dc3230df5005e00b8705954a1aee3a78ad4802f005c28683c58e0a1d3c3a68de6802f12b429583c50dfa1c1435d8609025a1c4400b46bb878a1bf4857802f1a5234cc6698ca50d7616543d387ad23721e4c9ec8b311c1614021e2c74f0e8e1d346da8dc71b3637a46f384ed0e2242bc67f831f0e1a182417f810116ca005e08380ab078a005a386d0af19fe0c646da8dc719924b2404a859f0f5a1adc2b3c8390ace1c8a383ce0f25911c166a587491a991bf66a787431a951bee7428552849b042c06b4017820e0c54055925f0a020d1400b86f30dc248ec74681c70be209340ff46f980da34b233bc5252699035e11b81c3062a035c0fc8d0b0d3615ac0aa86768dd70e542be855d01511ba61f18ac28dcf071c30a46df862a3852126c27f04991b6e2b581fc802f140492f80ab00421b8400b4427864a0c7c591410f8a260f3c219842680db13cc2898579012a0f3c08782cd00da218235cc3190682187406882610d72149a35ecccd12ba372a320c1c30c81113e220844f08aa357a35dc0951a351ae6020923a8cfb19f45644205856e081235ac6b5087e10cc55c46b59582112455a45f58a2e144c5344157826e019c0ab887481cb1c440e180e4810f17d40434485890a2d4a359c14b048246d234ecca51a9a1afc699467d95b61afc54c46138cd61a6a017c455005d0f5e8bf80ff07ae45da301c4510882112c6a942618c4e1aea0b5c26102d5180627884ef1b4117e6220844b1a25155627684ef16751416220844b1b05132e935933f0269128659a873f1665121635f8b1a88f72b6c3a48ad488872d9c3a48b6487b32b7439f8ada86632da439f8b66855f0abc56f874915b10abe39f874315ad05260a4874d0db50526554873f154d032618580eb062605241ab81df159e0c2c2868331055e05241ec86ff01d6090c313831306a60b940fe856b030a) (q (ReplayFast.packedGroup 6 0x324288866310c61bac3b080250a0a1682375c6eb0a220d1c2fc91a90e0d16862d084588f7b093418b83470a561d1c33180a70a0a1ef403a824b08d617e404a904480eb497c0558345014e0c5c08386f50afa133c7558657063602a4739872309aa01d49c447bd9b7207543a946638cf2433436d424d849a0c841a381070a560f141cd874d0156497c1a284f30c7e195c2ba84410a2602e40ea8c47002e0c5418d81b90cc6083a3d9c871188d186e30d8a948f6306ec2a447af8e8e1d346674763895220f421547358cb61f1a170c823073508a619d865b0ec60b8411442f385e649442c4869a8e074ca4449869a8823000c9948410853b094c0b3881501f60a7226ec0c12246044a26ac6890155130e2618afe85d72bfc2618b188357135426e81ab27510aae17282eb055505d62848392827f019c0ba813e8d8f07ec0fe859105ca1c0a1b6c6250afa43341b682d90cae1cd42d786988d871424390869f0d8e1b0c08545c985b617223d4d36105b2178a33dd2450401178e948840b01421cda2aec57d24be02ac2da836c89d315f43b8855c88e72e1c1298b8c8507096c14185e30f9e16bc33d414388e6050a152c0fb054a20520e4c1c909d2186431586c303120802261c14115d907260e484e906da1b1c32f8200837b47646ef810d098606f228dc3470f49127628d849c8f4b1e9466141ab83561cda3d1d361256d1de62be8541269a1334034477582822e322aec57d06da027430f87a3020510ce21990c4899f157426746f58afa1de492d86f50ee91df617f877c8f4b26145e947a3827a4a522e2c1c50fd617123d0d21f1b7d1e7689180c08f130c8415dc2bb06991e1e09e88d6888b1114933478394ca2004351477f879e02e421b8519265d1df64ae82bd10511dee35b8a5e8d4b02649e88a9486c70adc129836285df13f43028099152a405c177408381064362222c4450d4905ae0e1833b02d51a962db8c5b045517fe05a80950bfe1a922e0c5c11a351de62be84cb0ee315343b847758de204f408182f08ee3195c10044e1847a13823b6cabb1b12229c6114769984a4d7455e47678ce6372a219d1bb05ad0d66225863282c310cc0b041e186264d34266857d01a6187c90840e586b20392099c1e102651d861ca857d24be02ac2da80a8858b0e54162857d0152133432b906a8ebf16d418d427785aa09da108c21104151d764488cd28bf317e468d47438e86366a3adc75b181a1d34625475b8e8e1cfc60547598a26145469647578b16163c701475398921d1c604457b8a56310c2bd46d598921d0c620464f8daa193a38acc490e7e311a374c1790365012e003804a894312843a3874d16d51b6e29586fd1bda1d3c6f446d795de050458046d58e7e1d0c6f346c599261d0c64b46b5886631ea11fd1b9047d15ee625857b18891ace3b58a95189519be186876b01120a1408281fc8ccf311c3a48c408c9f37a43a48dea8c3710cc70743c38a2e0f0a309c09514fd180e04a8099151115d62ba8d28890f14442434597848a4b1a0f5c24103d50b1e21982c6889f113c2cb43c5878a4f5a213c323084d098618c82608af719b430d40c9802e032201ec57b0079121e27684868a930c242a445f98e9e366a267c57d062e132c05484cf0e46187c08181e31e5117063a68d9c8aeb1d346db40558bf20152265c31701521c921b5cd2d0e7e34aa1b4c36b06d2171a006d21b0019131e3a78c928957025c85b43bb83aa3022178c3170d921c8a02aca9f08662a8200bc0170622131c02a404b8386012a0abc00107760bc202ac01700aa055c09384ab0a1a12c656e8a8f14da1ba455d44ab80aa055c1ec423f847e2a4a0abc01706aa055a0c8ca8f017a2b0a0acca8f218a2b0a0abc05502b2055c255848a82af005c093805502ae056402a8017062214ac292833907aa08bc2a791f106a611ec53e850d08ee11ac35a80b3032112ae29290af0dad122e56e874315a908fe56390c514dd056600b8055024e2c0c19c815782ae14341574157847e05640ab874315820f8c55c423f94d61d0c5374195887e2b520acca8d0e862a4a0abcad9158e29bc2168abe80ab005c32a84b1047e055c02a8017032a18a418892a1081214349e381590091065611f815700aa1434295818106f211b40ca4409830e49ac2d9869a847f12c411f4379888211546da423f802e090c0ab80550a1a14ac2f4846d089e06043938127019e110c28b80b50d220ef4850808903464c920abc4b102ad07ae31487c882af005c188823f00aa14341a98339024e1b1418e81ea82ab0de41e5405582aa005c02a93330622049c95084090962055c29584670d421a7c31186270bce01242d98158881312c402a80172666055409381570a562c0c18e850508ce1a7c31381eb89e60cc428b82f707e2047a0acc04500d607ac0ac43db96ca1d0c5b4426584ca325a17bc0b5016e31ea0abc0cf0a5611ac0178157211d099639f8c9483d71cfc64a939f1a01056664b939f1a0501260248be082ab005c0938055069e1dd40678243005e14ac235823f0ea6158423b80b30006055c7d6819d213102ce387823f062207ac0f0826526761c8c17b815902aa02ca1afc73118f602dc587415789161d0c0ab42658e1e07ac0f0826512750b1e289919680ab015400b8127019d0aa62ed806684cb10243914055802e) (ReplayFast.packedGroup 6 0xcfc2be83d50cf60804266861f0e41192e15f925e87e30fc4323cd0d0e9a35da0b0c4ef02c105ee2ef817a8c870c64313864186ba1de2276c4ed0dd50c6e289831a85c30b841e24283861e0a0a24dc3090d49113624a875c86a311341a841e7864e126a003c00703cd18b636d927683570b7c0d5449d8a2e12720b5c5570ee10426084816a8c07041c32045ff86ae313a0e7c267039d172e18c8772827304e4399458d9c021d5c1bf45898b121b422b4c5110a2e2cb213bc27703ad156e16c86ec8a2b4d745ae435986b2300c4ae8bea86b32a541ac8d1501e23282271c6250ab9132e28884e282ab05548d4447f88fe38ba264cd3f01f63352243c44b1671113e18b81de889302540498af88853122420143e387c62dd21fcc335006e1cdc32f865d099a132a1fac7b315b50f8e4388a7c828b02340a24155885e055422743c399fe1d2468042178a22172a0c4c3430312085c75941358cbe1bcc09a436986d211621c7c3f507f21a621b5c36b0e9a1d1c6dd402da3fe00b21acc30909e6044217ac56915890abe1878728847f2d943a78b30839f032411f81cf08520d5c02c830b1c022b3c0538635055e37145ab86af1b7d0abe5678e010672100437a84d1019e156c98b869120362bac0b38b1c847f03241ab80590852073c11f82af06b20bd461a43598a2e11241a88ace85eb191c56742af86ae10a40e7830b1b1e0c3c64c85fb159e1ec461b423f861e2d54567830b01922bf41c787b115ee2cf20e7c429039e0abc02c83570992005c11f82f506b20f0c543873f15110f0e00b85171b7e1ed48ec83c307c61cfc61743c38c061aca1acc4c9047e0bd419685170c8e2a543d391b9218a047c563873f090d0bd600b852520d618fc1e18c2d0c8e0bd211fc0170992133c11f83e3185a191c561423f802e13bc11f8359151108fe3238a95047e1e9a157c429039e0d5c28a80170b1a0f7c27782ae8b1b0ce4999863f002e0f0c2ff858d158117fe2ff838f150914560e7835700b229b400b8b01071e07545a541cf8a2a145c2148357039e005c316864b0cae13cc321873f157a36fc90f87688caf005c28b88630eda1e8455d46438a2e2afc3218c268c97005c70085170e2a190c1ec462d802e1494835863f05ea15ee279857a85eb2a1417a8ac28af7145c6df87b5237247644338871095230b22a4c7431b3d0abe24586d5016a00bc44b41cf839e005c256876d0f4e46e42a98aba839f005c28b81cf0a920abc6df847f0af5152618787bd0f8232640dd85488873340c39f8d0087e3145c862843907e116866e4873f1b9515a621c8ab2839f14940028017065a145c23d8667266636fc05a81bb039d14561ab80590993005c53684c7960207545a64401861e100224dc1bb261d11462288632890f02f405a8ac4887f2cc43a68b66885301645ac441f8ae229ac21f8a6886af0d5c62843d381260ca42b44375865203ec08e435786ea0d5c02c8b0f0e2e0f4c393835504c90f4e5478be7012631ec05b84410abd0d5e02c8375161e0d5c1e98a9104ca0d5463e868317d10f4e587872706af145c18783d31c0213cc6398a8f089614b44338869237247641ab43e1888234121abc39906ae032440a8c5687a7145c43184f319262a3c64184550a5a219c43491d9106a0e642868c7300da31ea1bac3d300b20dd4587807510c61e2c6368c65190e31cc1918747192e1bd462b80fb0d6a04721bac3d300ea133c166c6bb18c909468ec83ed07c2044c1668806820b0dd412881051d350f4e2638c6480eb1684632405980b201d41e9441ba1fe0f421e9c12718c90e664388be686d3480c438417d8e92332a02cc05900ea049c65240cd879e0da2042cccd0e7e332a037c4550cad011e14380470922335a02cc127019a01d402c8085083e0c54037408580ea016420f80eb019a02142888aa51a52110405c845910ce487490384b71a1a0e2c21585f70c7e13240be4085862a021420f80eb09e61d842888aa51a52334c6998d4d088202e423887090c5a14b468d886710d218a43f19207101247643b5808926062e740b3820d0c7e106c0bec49b1c91033609383d2810b041c12d839914821e342378085263605f406643d380ea0f4a20fc127002e0f4e55283bb1a510f4622a8d0486d30c6c41e84a88637110405c8428838f0c9c076406f868a041c055925f00de16d40e3831a8593219c25440ed8376144c05c844124ae4cbc3f484c1107612a202cc075024e1bf49d684f30a560164076801726c60e6c28686cb004a34dc225852d10ce21a48ec88350df103b63e2805989e614ac3858515065e1f1c00b831501921f241cd83950cc61b2c4e586b7004a34cc225847108b2121c433886901da22e4903880923b22134397841f13320f4c1e885790906192c02c82c90d520da23e4c6d907321d723e3c75303aa34a23e2cc0d03aa34b23e1c6e315391f0618b90cd09151ef618b850d219a1b52375c4510a5915262fd85488d771d1c64b45a18e9a3252126c5110a2636a203ac24d18a209343a787470e9a324c64b8a8f192a1d8418b90cd00e9093612685a10e8e333454c80ab197218fc28980b905fe07541108bf30a1a32ca32bc441196d1686126874d199509361a3852b049a0c5c2d093af0cc61aec0558abb0ec215f432b8a85158602a497d8bb28b43093418b83470f7a))))) (q (q (q (ReplayFast.packedGroup 6 0x2a14105870907e9034e53680c916060a7453e40a186221092029c01d04ce014c857830b042e158c050865b047a138405686b12542494c39a82f905ba05e438180d309e60384087887101264764434811909522f12087c4f3185a308c08083cf0c420b4c3d391b9243a202408d8497021d03869a684d9099a1504378865b02d602fc30a8b27081e161410040d3969a0f8458040a1803a014c2b18055215e085c18580a10882034c1b48be681a71104066c4f30c650286616847f18f501565a68b0f03aa2c02029c0530a2e007402a85410cee05bc36c830b0e6a059403a8ce917fa0276220836880eb094c19482a480ab0074029851700aa01d418593330c7e02746df832d016a1ee48dc87e710ce495c61684f30951027662b8c7b013a4f6203ac07518ae205404ec7b5010f47641cc407589e6145c6df847f23720b24616405586aa0072029c01d169a144c220835506d22c0200ec01d154a00745ac882318ca099c03a801d16b2015407580ab24be16d437781030332140406488230dc2494c85788950afa078c31f834500a6048c2f180a10b06164412e8d51079a021c433921d035a284418d8b9680a7099c029808789e612a469440558156497c24a805509d214242718eab0726029c04340559046319424a864b0156497c2da857d0a56033402a81230d5606e40334055892a015404e40cd89e61254411864b0a2202ac31f925f0b6a15f42868319072a189c02a8275014214b4144846f10ce21ac2c18591015a1b843f18793247a0974120820d01c20f5c00183cb03262e5204ec4f3099614b4029c86923b20d6200ec07500a60074411925f015616d431f8a8f1586027454e90af09d211bc0758ac9015a257433987a70d6e487409182c7157502762be8253056e033435b809d03ca2b22066c32102460e5455d834b1509007602980750afa29b400e8a9d215e13a40758ac915860334547934d01a6133430f87210d6e19ca066c1c72189007615b805314da2b0c00e80eb019219dc5428433151d0076029801d14d9014e03a826716b2208c02990af09d20934066826d1906110438940cd96b214ac03a805308de02b42be828909d213cc857864b01d60c8406681a503730acc25d40cd90461b8430f80ab0c7e497c2da85290afa099c2868319072a141491d86b70142160c2c886c703fe033412e81b907ae1dfc1e58d58819b19cc6d1405380ea2d6406680eb0156497c2da86ef020613cc28080c910461b8492980ad0afa078c44a8345034a048c2f180a10b06164412e8461051614d40d680531759069628291ab01db037c3c891d90b5103365ac80ab0c7e497c2da80751046125438086ab02460e5428280cd18ae03b463d40878b6a14a4083857d0e2214242ae81a509aa1a1c043938884eb0e5431386ab06ba1c02136cc7b0cb6190c32b8c2d085e0da20e3c7b523b2257209dd1d9259103b687f80ec819b144417d80cd088202e407681d504422fda076c2b707d61aca066c511019a2fe466f844b06d1033615b86b31026476423780ad09ea4b2460d407584ea04ec411925f015601d42ba86d90c7e194c28980b904f603b4325826d019a0a241598305038d09b618582750c8e0e2c215883f24021dbc4358999097e12a2076c275002e0eea066c13b04f60ddc411807519a60c9c2ba80ab0c7e033427880ec838f08842e040ed8a2609d407684a91812219c0f5921d04da1702066c5750a2609d40e381eb0b8227c4066437799a6208c44a827500ea15d405c8441173a059c15c841304ba44c213dc2750276208c03a85750172144c05586530c7e1d3417d827b1a0242bc144830b0c9613cc11085c105661d8c32342b38bb211841bb427b86420bec05c8441056e1ad209dc43f04ea15d415985410cee1b641f8813b047609ec114c16b045109ee1858275087e1104669832909920dd209dc275087e15d415983f1016e110428b813b0c8e35342788b9d0a5a01ac2b2413b84ea10fc2ba82b307e219dc18585410db202dc220851704ce04ec2788b9d04f6334c05d8c09028214b4434886b0fba1e4c26280df0b8202242308410827709d421f857505660fc46a640bb8cb615041a182370386214c09d842101761ac434d8a8303f5108611b91ea87e319dc18585410db21d3419192ad0b7e46e4680881102d616745ef823b045305e42598228856715d421f851704ea01d40678dbf2372219c21082b30982191c2768d33095a191c13a85171b7e1ee490080b707e20c2a260c43f0aea01d406784210d920ace13a85171b7e1ee49008793016e11043a682fb0d221bec1de82b71a0242bc18582b30c8e17dc26086328567063c13a84410cda0e842ef8c0f0566220c2e890a12122118412085c10956311a210c275087e145c03a8dbf237220443dc9201019e15d405b86bb08420c2c364864707e30fc426085f6884301d400b90af1812091c66983030376422473484208d9301d413a8575088210fc25b8bd10c651aee3a6837117bd071e6958cd5038e302a264c4bf09e213243fd46b587d60d321b8c2fb057a0dc2359c2fb27c918162fd835c89bb0c1404c860509b9005600a814105a2126a240c4f3090234ca30dc4f30c3505f60be8cc88d5f0b6c6ee46a984b60c5c17886c9264d0a7615c829c8d4b06ec24d429d865a0a72226c44d1a9d19ee3d786dc8caf) (ReplayFast.packedGroup 6 0x1d1c6e540a589de2aac1cb84a8810f016c00293ad09e621c48ec88690952029202dc05b02e601d629580050736001403a80c9024e021a03ac00507b2063438a807501c5034e386874701a5063632a805a810f1c5419883870d060f6203ac441070d016e0028075059a021c064805b0e8e06341ca83930d6e1424002876680b7021c064807500b600140c683950726143435b8509033219cc68a86210f4e48740e28d20833719cc69941998ce634da0c6c075000a14ac1cd4169856e1aca071c51106d1034e68f874d1b41021e03a8005059a016c00280750ea6075404380051b7102966dc80878e8e34a203ac075014a021c174839501921adc3398c82810f02940438245024e2c3c28b807506260d4c18e805b01a631cc31087a723720bdc08f4087814a2f9c0698c730c26016c22580a700ea0c4c133888716fe050408c816901c6021c3c84169800640d434b81a32071029603a80d300b6029417483950d6e032428884f302d2112c7078620814b01d405280d300b60c4c122812706a60c7405384f3031a308c31087a72372154c580418d8376024c8208e3d0445029603a831304ce02940b7c243031a172a0b4c6731b11029602d80d3014a049c0b440a58aa61ed48ec84f3014905a636b8b430d4a2c02092c2270f2e12a208dc5110dd5034e700807580b600141328075024e0cc203ac0050aa61ed48ec895d0b4213cc00284b708a2011202dc00500b6049c9d6405b80b60014258405b800a016c2958e01275d016e00283d8803f42a48378499213d007619480fb01a5001600e80050e0a007c279805b01d6032428080ad00ea1d3c22a8897181101d600e800500b61c1406484f3188221c48ec8869095236d202dc01d000a1c1429583c5003e144402d8511003a001429583c5003e0c1438280ab0c7e0d142948db500ea14342fc8125015a088203ac01d000a1c146da8441003e13cc62090ff112d016e3a78455090214241d2841b1811007e5ac8005824e001432a800500ea143400f8a6d00b62c3c5a186210f4e487421a8b4c80b700745b2801f80ea00742958339000a2c0c12480c90a2214340d5801f00b6115408d850d08d6033c17b908f0166000c0b0d0a1033e426208dcb7f06a22eea02dc01f000a01d4286801d0e71007e00280750a1a007c55d8a8f085a2b0a00fc0c90a22143400e8a8d157205845604005823601d4189801d02d20014580887101261eb43ef8b65169a0bbc5a18c990bf603043948aee800b05a4279811b00ea0c4c00e82670a56007c0cc8455000a029c23591ab0b521eb439487930492221c02d905b000606840714005803a06640028525033636a40b78c368337142c15086b70626326430c801d033219cc0d28c2d17fa30cc9ec819b0f6a197c8ec8729006e09641f141a590e20f443d380b72372205467441999b6a31041e98cfe832b369c67783d31869007e0b484f3023601d4189801d04ce14ac00f80a7235211ac8d585a90f5a1e4c394904d110e016c16580e2803f0c4c64c862b0c32007a0b4c11b00ea00741338195042e05a4580857106d1065619c82392666142411782190be2380a0b4c4f3003a05a422a863317ce31ec0b7c0b707a105a66da8c4103aa324a08ec45508962d02087c10f151d046e5368075003a046c56782390a162b0c56a8a8505de2aea08dc01d02360654561401f803e4a8208dc11b09e6145c08e813186ea2a7208ec4f31c1e13cc4ae85a9159207248d5411b951e0074087cad5150a37445614075803a01d432a847b06f2110c28b872708d2154a069c7fb097e047203ac01d0cce110c23d80538a2e0de41b4401d80a6049c00e4053803a014c1aa80751c02034c22484f3021e16a408d91d910d212a45838677168d046e03a801d06aa131c069410f80ea0074029835501a6380422484f30a2216a48ec88690952127c59c407580a601d40698131021e00741aa8e01060a046c3d391b902d219dc9998c7318f618fc10f416999e24f646d44131821e099c00e83551c020c4c27991ab0b521e9c8dc881518ae2ff46748ce50ef218145d9410f803a0d5428b8dbf0f6a476400e8e01021e046e27985a90c4221c44ae8635095a3072087c5171b7e1ed48ec847f0c42308a069c05314da034c00e8173151d034e00e8e0106aa2b0c27990c50f6a4764052d1ab0b5101d603a801d00a6078485782171c020d5427980a5161e11242d480bb8f5a47643c98869044e121c29640a5803a380427484f306aa078485780a518e6112c33a8be6814b029431a84d10d2102966df87b523b20c142bc847f12ba307203ac01d215e085c0298313014a07847008355151e01d45348a610c36299a03acabb150a06ec54a849b0f4e05048dc90c514e9014e00e826700a617d403a80d309c202ec3588a8509c208f4950925305ba03840878ac304362aea087cabd0c362b12069c05314da17d454780cf03220cb408f87b90fce1ed48ec801d06aa13cc542896101a60914087870904d6082a087c7b523b2257427991b910ce2b2c25b82f50a59034e00e8355150a0c148ec84f3022602340dd89610fba29f40a0820f041207642d2813102d217b402b83f50e12181c10582550a9501d6029801d153a29b406985410cee1b64185807502ca1cd2069c05314da2a74129801d0bea0ce454783270322047c3da91d901a6)) (q (ReplayFast.packedGroup 6 0x760e1833b0be6042c11b81c3067617cc2108183009604dc0fc4017a3b20c144b080f900ad001e05e80b5152d00162958007003a18b4012874f003a005c00380050a561c141e2802d047e0c5c02c80ab0cc613cc17f8db50cba197c2fc8579015202542b387ac804b007400b8007000a14ac38283c5005a08fc18b8059015619e432e865f0bf202a404a87230bf602940038d28803b00bc00e805300d2015403683410092001c01280450ea501b61ca86270c0608dc12f40558092005c036805480d3012400b800500b201a4036c74716d101a6002805900ab005c0038b30808b112c0b680ad0a4e0112017c049000a00ba00ec0490039014e024800706d6012400380550292034c22580530e8e18041f74055800e0014024867b002e128402c8149013e1d6c1b584410845014e024800700a6034c002867b002e128402c8341020e05241b58069062a070c60a8eb30216025402a80d680d3001c024836b0eb2014c069861b0eb5014e0038005009219ec00b84a100b2052404f875b0eb202741b54049802e0014064804914da014c9a684cd16362d341c9878b062e2c045a19211012e01562fd80a480a7014c00b80c9009229b402a878b10c6073c5a185550a22112c3834055800a005c0648b1a80a7001400380c9002e2c4c02484cf10c6298c3c58b43089615542b4852d1c1e219c4348835002e001c53180051626218c595806d165101260648017000e10fa022c0e301d500b6664874f1949009600380050a560e6c016878b004900be003802d994a1d1c666401d800e4eb200bcdef000f001c00b80450319001e00b8049000e0114002848b003a1b543de8655005e03341ab401d808a005c2458379008a005c038848a802f001c0248045067206ac0938407002e29b400e86090caa143458180b323e20474577800506ae14ac067846b00061cc40b0401d8092001c0938045002e29b42798b0110e24764434801d083e015410b852c803b01240938045002e29b4580887123b221a42798005039e0d5c28884a90f62383c33f8b4a802f001c024833903560c3c0228017005a0fe411a86d900a6007402a8195186e33c40a98da880ab101c19c81ab061e01a200ec04506f213cc28b852d003a21a420c8bfc805b005c0038045000a0d5c016850d09e646a4319402d802e00141ab85532372219c02481cf0a2e011402a8458802f001c02280170a1a46a400b865509e6145c29688672372056200bc0070092101c19c81ab061e005c0168acf00d34ccc09a865d031202a42d382f0805b01241878007067206ac00b83f900a601141578249080e12549f88eab031241ac26680690b7a16ec037802d02aa057c4b1406f89e604c2029c6a904b60d8200bc045021d001e022864f008a001c0938442800f014c00b830b0a2e045c19c8049061e0114002847b046a0d4c1ab8b030aa602d40c087b90f6e1f9c3fb811f07860a0c12d80cf06f20ef4446800703dd015623f859280a7011423d80530ccd012602a80490caa01140cc8075000a01bc038c51706d1012603a8049000a0d5c038850d034901c603a800506ae154c3da91d910e20662024c045000a05f2022c0451c0201240428863000a01c402c8555039e14441ab8a6d1686112c1b4845910d22c0404a83950c4e090c2fe86b702ee052c5908aef08122d4c0b384711e9e09448954085809201560028127163501260228e01009201c4279800506ae0154282863280ab01240388045022e380402a84b0809301d40228e01000a012407a839306ae13ac36086328093066403a8045000a21c43d391b90aa6071a022c055000a0214022807100b20cc2022c0bb010e0014042830f03be0d5c2a991b910ce1edc3fb87b90fce1ed48de91d9016a073c02a8715048605dc1a9843905c60b9407d84f3023619bc0228c670092059c30886e31bd502ee0438005010a0c3c0ef835708fe073a043c05507b1021602a80050109015606480551c02021c00281a1099e100437a82c5089e13cc0e783570176066c57d8449024902ee279821708fe024c05d85148343032400281a103720d5457941b980aa00140dc81c782e60d5a0dcc0551c02021c00281a58d8203320d0c0c900aa0c4c7008087000a068458b8b1503aa2ecc1ab85fb0c81068628b80551c02021c00286c106d1066e2a980b50f721edc8dc87e70fee219c2548b7117f2047e07d864880ab021c0648005023e01c41aa83570af6015208fc087023e0d540ccc00517e5047e00280c91636024c43887a70f5a46e43c9855306ae19dc1858815193e08f432d80c9000a4a8427082dd0ab602b407086c101bd0326002882300b1021e002807500e2049c1ab8a6d0bea0cb40c8811f0f761fa403a8071024e29b40c8800506ae0cb41aa8a850376100453e81e704122a740b282ac80eb001454c405b8b660ac2002c00500b614ac31680c909e601d41898729010e016c0028561033215240cd86550da9066e31087ab0fde1eb43ef8095060a050426e80c103ae17ec16a933b1c06142435b827d01e2371a0ccc05b000a326428685fb0daa024c3ce88708193021c03a831300b6001436280c90a9218843d391b90aa6063609383da8193016c0028c990a1a17ec3d886d4810f001402d848a80eb016c002864e80b7016c03a8005010e1d4c064839507261adc284819b0ce6) (q (ReplayFast.packedGroup 6 0x4d40a981a5039e094c326870b0161075e08a8087027605ce700812c8277012408a8087027601cc0968313048a05cc203835305ca075c174862703fa0e542b5835d04322bc4335859723bd075e0968245014e02640e6c0cf203a05360b880b3017205320dec29b20d104ee0248115010e049c0de805304ce00b409d80fd0382099431091d9102622b40e382610c060e5432c8c6a838309940a484370166025427e81c0827709944118095027605b412884fd086e070605c80ec827705a409d8812837b01cc0374085810a07ba09bc127026d06960b080b902a5026604a809903a905c605a80b702a9023604685e482cb0bec04981bc822b011456a40e380e618840fc40c19bd2432c67f40978aa205c201dc2e10259005601681cd002a07e454a834b05fa1eb41688323064a0c843ef849b0436079c2ff81dd10460ab200ac02d012e00541a5803b06460c94190819b0312208c0d24097812e32ac3f04097839a038c04b802d09fa0454078822f032a0c0c06081d7098a17ec16a82170a120c0c0e0827919561fca08ac30302ca045212dc1a50bfe0af40a940998126026412f403980720f9c1d880db06de174c12d42158e1e0852163cad5058e2a9216dc07f1a190b1e3a28adc8553175c15442bba2d645bc1d38ff085570aac0a9832f02690aae1928321023908b62ff895d0459044608884f90465044617f92c9022208040788232854b08440ac8f37049109de8ed86b284c70bec3c4937309a5085638880a4838b07146b8419f833e3f2c0d19116833f067c0ce900481ff098c1eb80ff042909b625383b9276d098e1eb826307620e8c80242639ffa0eac8bc4221863e0aea106d26721da16dc061407b80f6171a0f5c75d089a35020e2c7451af106be0e3814100dd05e6059823d017905963d687ab0fbe1fbc13b409f834a02e40af402d80e200b203ad1d905fe024c6f881bd03dd00b60a481650f1e00b403a80bd00a60124163809f016605e413282ff017206bc0e3824103d61b9c064843d01be04b4044801d051106be3ed87a70f1e024c0dd8df1114e075c08680df04de10bc0ff836d03dd05960168075215e03ac05e805300920b1c04f80b302f2099419091b90fc6487471780af08de497c055864b015a18fc3299257041a04f40b282b3035e032421581d882f30bfc04a85790f5a1e4c85b8148805b00b403ac071054900b60168075023e0bfc0248045058e04b408580b302f20e6c28682650af21e9c90e81c5029105e601680750092034c03781c70376024c0de87e505320522016c26d005a01cc066402d84da00b403982a4805b09b4022802d025a042e19d817904761d441558263261212cc085402d84da04d403981f902a600b409a81f9060a058405c851d0c9a0884108850d073500b60a9832f0e1609b40e78093037600b43f2829902c10b4e2c2858b0d450b3693388c10d790abe1d882ae8597151c93342c9816a0cb49ae8f8d24ad00160028f62858f001428d42c5800a11ca15bc00509850ad600282b4809f001402742af800a3aea156c00511610486002812084af001412b40fd800a03f2152c00507210a860029082853f0014764429d800a2f92141c005161509f60028c8e84f700145174275800a365a136c005154509ae0028d7e84cb00146ca425f800a2ada12dc00508b90966002845a84ab00143aa4251800a3152126c005193909260028ce2847f00146684239800a33e211ac00519f908ce0028d86845f0014698422d800a3202114c0051b81089e0028b3e8447001458f421b800a2c6210bc0051a8d08460028d18841f00144c9420b800a2fc2100c005196107fe0028cba83f3001465141ef800a33120f3c005198d078e0028bfa83c3001461e41df800a2bfa0ecc005185107560028c20839f001460341c9800a30c20e3c005187506e60028b86834b00145be41a1800a2dca0cdc00515d906660028b8c832b00145cd418d800a2f520c4c00517ad060e0028bb6830300145e9417d800a115a0bbc0051b6105b60028ce682c30014692415f800a2f020acc00518e105560028c7682a70014631414d800a2d220a5c005196905260028dae826f00145b04135800a3522098c0051b3104960028de4823f00146f1411d800a3242054c005187d028e0548ca4800305e400086d30466028c08e82db2499028e369823300020074085826311b101fe6bb87411af1007631188028003000416d807d0ea20efa000c07d00fe08cc0e1811f000207e402080a2800317ec31180010039047e11986d300fa05e40e1856b0cb248ec0a3814d10ae16040d8411d838622f48f1411ba79a120a087c343234500ee002803b14f1041e16c92d281f300146038d471a3213ec63140f587fe2212071c005180e1b3465140d7800a0baa069c005053d033600287a4819300146b540bd800a00ec56840bb890a2d9a059c005191902be0028b5e813b001404e40a999961d2c66440a5814a02a43a587411bd102a66a5873d1a9d02966f38deb0e8a353204fc23b045102761c9803a810f00146f04085800a0f7203ad3af00e700140574071800a08b2037c005198501b63a08dca80d30e840394059a576204202bc7c315b900be002802e80ab00149a34053800a3512025c3211d0a38ba024c00515a10116002803a805f1dd45fd402d8fba0842012c74115b5) (ReplayFast.packedGroup 6 0x35c05a81d5012a03743c787912372476486285eb069e02a414781bb03b102a654a80a883ab04ac13582230172090c09581d500e608041818245030605040dd809923fa1f6c3f091b90fc646cc19b82990b2a09240988233024e13a485782271c5e0c2a111c12b02f1088605a80dd08621e3c25e839e843f2de421b8b7a83fb43b415840bf82d600a43b292910de202fa0fbc75f07a907be01d827c83cf0e842e641e5874209620f1c3a106dd07761d0922a83af0e842e8417d874205f2013c3b3004d01ae035802683a3111c01341cb887a009a0e2c43b004d07062298026837b0ec401341af875e009a0d5c3ad004d06461d5802683170ea40134187874e009a0c2c3a3004d05d61c6802682e70ed401340e3a592038a09ac3c7026905be01a82ae803b090400e416785ce06aa082c4610209039641180e482bb36e43a08db6813703ac04d830a827704ec0ae9071052242720aec293037904ee14b9086804748440118720826b12d4400412182421c7c5714121816a02dc5bd411986be064453641018202009a08ac38b004d015e02b8ace822706bc0c0410795b62b743a08aa482030aec9ac8fed075645a207fc2d3103d03260168049038e0054132809300de047c0298181064a06bc3be903509be08a203fc3cb01fe009a02cc367004f01fc6bc8059004e343203fc11500fe356459b80c91562040468690bb013618fc6bb830d043e358203fcb371562358402c8d0d255a1ee43c987b523b20c8c05b807f1aee143460b8093114e252406f8d651ae210bc1b6407f80b203245588b371ac2343495687b523b2147c28187090e9613fc6f8876b1ae2305c04484630c52103425a84af079a359423a8d6680b304ac06440278e5607143a28325022a2cdc0138c69022608ec5d68ab1020e167402c8d60804f045459b80c90e56071403f9287182e009c6b041138192044c0948b36822b04a406441138e561d1408987a7038a01fc0648ab10202041c23186250d8625746b24113a3722ac49568d60820304045584107868e35c40808cad0f160b6a080c3231ab20bfc0808d6081a7489c14040cd814201c406640a180920114069866d0622090c950802f024e0d540898223046a17ac31b80a10f6a09248ec86290ed602240834113822a063c0894115824e0c4412192a106aa19b4017811f015e06042f5863716061ed413284e50e75044e18882432542080c0398113031610240c286290ad607dc17280a08227059c1218127040601cc7d7821b05724492069c655016503460dc815f06b6060a036c0d7016e057c0a5814103b1012e08a80a30d3a0c8c02586bf12ba1e9c8dc8e5f1b6d012e6e4804b01a21992025cdc900da0ad42e78c8301a6118c0518dc9060e045434e8129097202ec6b280b50096368c0678273087a418a069c0a31b920c1c15a8d8901a6173c64181130d3a42ec6d1863f0a321912089cd891b92025496487ad0e3220e42528da281a73724036c11500da1a72068c4af0569028e15a8119153232e4665871b0e32028c65e84f7056a18f437285230b9e034462880b923822fcc06980bb019e431408087b51966476423186290226428c06d8fb0823304ac34e40a38146045609582b481a704a415a40d1864a0c84666934d18a1015638b839a805f021c0248115027601540398019063205bc0248073005e010618282ff03f100be09d81150092021c02a80730032010401782490422080418f877d02ea08ca017c049027601540398041005e09340fc92c923b60882017c1150092021c09d8055003201cc020802f046e0702058c5c50269010609081b90332060c0ca82770af100be09d81150092021c02a807302420064313802f03f6098482086310316452c8a183ed054900be090856b005e03440c28934805f0c64020893a803301cc00c802f01620484069801b014e02640b98119112605743fc4173839e078c7d081d4816301cc05881d50416078c09381df065203f61ad81d8816301cc00c8099014e0c4c443802f023209341008309024e086c1948101029500be03981a1030600540cc81b9024e066c194835b02bd00660398019037206840c1801502f206840dd818306060664093832703364f3c2bc40198032091c7c0807301a60484017801504c900be0e781d501fa3e1200dc201002a082a00cc0730e1e0c4c11e8179110e11dc1a7802f030a061c00c801b0ab2155c0e5402f8132029c017903102ce092435281e2805f00bc0b3903d033a3e72017c02f0499015608a8049010e04ec02a817280f3066c956815e80ab142c02a8823072602c202ac07300aa075c07e818100de1df4114405583ae380403981210c4a157425680fd00aa1bfc03c8f330a1a034c25b84df069a444440881c70192074440282c500d63fda0ebce0100a504ee0438049022a04ec0eb807303ba187411d88231c02071c03781230d6e07940f386ff005a45420f3ce0103ba208c30e81c700de048c35b81e5047600b4256837b22a107960168055095a08a445381e500a64764167832a81a7034c18281f883bb1434058ce01005a01cc05884e30156497c866812300a64d8431f86ab05f21adc14f834d0e02204c28091d9015a08b427a81e30416167c0e440b180e600b4155806f060a02c41a6881303ba04740b280a883bb08e40e38363016502c6155823f02c2)))) (q (q (ReplayFast.packedGroup 6 0x6c05a8001085e3f5c006806d01ae407406f853b019e1e448ec80210cb60bcc2a04021815204c200dc46508c209942328049012a1194038800100921184010805d0036060c00a81a080bb073c00a821080371194038846100020124010801b057a118401080a720821194096868f0156000403880c8804311940008461085e008402e807780e2012403b821103f2069427e80ec80ef01c4020804900f21e4c06f80ad029a01f403b881323b2038c13580b902b101de03b834d0b3a096c85b814a80fb11bc15540798f5a205c071807784020dc40ac405d88ca01c411b81c30002172c01d402180e20104024842f030606e40ca857909fa1e9c07691b9015a027c03c81c3046e11bc2e580768003119433684610002017403e8717005e0a3401680490132029c2ef818f1ee64104827812d0d1e1a5412e905320a20aac81685ed0b3215b40f3887d10f61e6c334860d0c1e49a41a5802080fb017400084650092118401680b100fa03e2058c46500ba00ea03ec1c701660b5c40988170fba1e4c03e80c504c901f613a84ab02ed01760c780b5000211840538465009202642ef904700ba410414683470cda0a8c0eb405d816a0d1c00085df031e119402484610cda01f439580a701320174823407d80021184232842f024e012404c80af0a42095c024853d016e0522000c4650142000202ec1d704aa21744404021842205840588152800311943368001005e1c5c12085df004204b40da88950735008601084650cda00040178717048211840ab80e50735008612085df004201742328049005a194202ec24103e606da010c4650cda00040178717025a0084055839a8043000407b8241258d000612085df08c211940108319000204b402e807d003a053c0828225036101f62328021063204b407a805c8043118423280f300fa008402e8105018e05fc07e807106920e4a07ec0f300ba118403e802101fa04162a6854f08de19aa07ec0f300ba119407ac0c70735017612085df08ca1a6c05586270735008623080f300fa0cf412081570bbe008437080f50d36185c311805d03b617cc09f40f58dc20084120868700ba1ae2063c653051101f612086d30386000403e86870212031c0a340f388ca04b206cc1d1039609aa066d001030a4022047d1852322061c808408da00e0614807407b8f0e194c014406997221b8c5f04051a712012201cc0db01b23c54086400d807212e40068fc7220243e40db81a3030100e600691010072000c0b98fc6807314dc0069101007243f40d58fc680733afc02890fb00720fcc1fd86390946230400681b10a6a43bc88090ad217243e43e68291220e066494d826d056101460069101004e3f1a01ccfc72172003488081ab004e05cc02690fd21f6000c2b990ad220e00c4073856f0072151407a82a707020dfc25784a72066440c007854d2212227c1db859b0d4e441483a827b0bda01ea01cc00d096a12b4460853503620602006c00d1f8d00d608a830a801b00d400180fd21fa0f240c390fb263a00341fe81fb215a42e407390f9007200c4819805100d2023403893610c7a4e342c6802c811b43e48569107050e09cc1058093009101a687c847d0922441c1438273041e03cc105808d0f31003607e90fd006a000c1e4818721f642b485c80e721f200e4018931d20660144400857308fa12342448b63220e09cc107820101e6023c0064039823a00d607e90fd032212e405e80fd21fa06441e390fb0cda177c0829075007240cc0b78141006a441420a8383105a21240be83df014e033487c403581fa43f40c885df078e43ec0829075006a0144417868521de440c2bb83e503c6209c3c08069032e43e20a0c5a30b56441441790ee807319b406d80390a7205020b7c0fd21fa12e40c841418cda06440b791030d0a441420a81e5242a0e0a082c66d0322014406c841702de079488188450d0a475c88285a303b903f61e08fc701fa000c0de8105259e43ea09bc00f103d03f629b80fc820b0f04082411d8a6e000a082cc5b035903f608e907501fa041208ec5b107820a2a082c0031f8e036402440fd817a0f042d892f50d16441483a81d318b6442416590ef04561cb4103811c81bb404c8cd8191232503460e58ad4816b02d40958048816b04ac042c08501a205e407e830701ba090c09380b5020a077a05ac127048a090c0d08085016a066a07ec245010a04dc12181a101a2049c15b80b582f202d40dd834f01fa4d0209bc127048a090c06882b702820416068808502f2013c1218c5903b236fc3da91d9237a04847a1830709fe257408281c8824301ac0e583bc81fb46e414793bd0311037604991fd224637c2068c08502f2090c038820b1be21e9c8dc814b218a049c10d4085809e38040428243009e38040f08303048a06340a08179012647f43f091b30fb646e46ef84bd1b7e04da027c1270256091412181d5009e05e40688095014e08f4067814d2032053406780a700e21e1480d8f9b032e407a068c6a50341013e12180a703aa08f412280dd01fa033c09090bb02f2013c0cd832d01a1048609080950c7e1a24347902520460fa410f843715d20b245b840fd81ba09140958179009e066c15080d081bb04ac12181d5048a05e403980d7065a02d406e8193041203f410542098376082457087e481bb05e4121824500e6) (q (ReplayFast.packedGroup 6 0x19b49509089211e003405382f907be1014845803f0afe00ec0ce81bd03c602cc4108827065a212422f817d0016147c01c403ba6ee088413e402d8142005200ec1851f7d0056039805300aa010401680bd007619b40968015005e1c5c02e881323b24b2402d876b04ca090404484b70e7618a400e81490736497c37392510462192c03c811501d5017600a834d05c20a7a02ac18100a600b405e866d025a0054017871700aa0b8411c925f016601bc36c826280b737c40e3404f8396069a025c5e90066012a002c005095e0054236812d000202ba002c4af000a00540964005800a04ac256833300e202f404f80b5056a49547f5916318b606448af404b8012016c2f0403d9532072c65c40218cfa012c05d40098bd200cc3174005895e12b402480bd0076021403887f50c7900060a4842f000201240278e01000a028405b8008800b02840bb812503c202dc049853a800300042e780050092045c217812d047a028426d80178b9e19b401782c3015a00268e881c6800b00042e7804f0cb6045c002823d25420b742ad80e0800314dc00480010162012408b842f10e6028401080b502e2033c02e85072116399c8e883f3053a076462c814302420c040d08115059a4232004c117001202840964009800202c4217804f07be0174384804902e211f418684ff23a201cc2af81d9053a082c62c809101160cb486283bd0f6a00248ec91bd002e17bc413803d06e615dc38e405d809205c400080b1085e19b401784e9215e078413e849d065a0252022cbff0d5d00560648127005a012402280630736218c284806f013a047c02e8053038e044c1928015012622b4132881302461f743f6877a80bb047c1cd804900c6142404e804510c601bc0168053038e042c19280b300ba22b2031c0630179020604287f480c7049c01dc05300a201c4020803b00de00b4155834d10264764040403b80a2047c029812d00e201240208325007600b41a6881323b24b24088861d00c602064ae822880c707fc453820a80a3018c05880010092014438b80c5016a01c415a863d01ae458c32d869f0bf622dc06d8fea80c7031409640518cda00bc028809f00090146336802f01b201442b1821680a3037c336802f010e0cfc0b58049018a15f40b386570cb6033c07180e50c3e040c344813d0e6e135c03185f301020142072c6a3010a0012071c68d0fea001206fc001016302c425d40d98cda00bc1a38004816319b405890af005d02c60388717016214949a680b50c7a0ad406280d78092033c0a69094816342bc05840c9824e0012062c071024e19b4002802f0163014c11c8229040a01ba019c0b1019216142ed85dd017a00cc0d48c5b017303148aa40338b02160c2ed927901ae17742ed80b10192161405c80df0bb602e42ee81d30bb602e429185810b06032405885870b0a17740c780330f7e19a406c879f005212bc75540df83a6031e0638fd88067000c019806b070a45ac8b781871fe1036610192790006063c54581d322de46348c7871904e20a1c66540d782560292064c5db0bba4c32063d13b030e44f2062cfe5030e456205cc0c3021e1e7a058c5dd016207140e08ac28163176c2ee80d11b6902ae7dc818b1f6902a605580a9037a06bc7f940aba2d63fc4013917281533fb40b9916c812f43ac0de90de811b061c87040778f160db486681230c4a15f43d4406b80d6463c8078187230501d61588097083901b6790828713de179a019c003006600fc7fd406b80d645ec0c88ffe80d706f4046401b83ee1cda002c049017a00140168053009e006c06c806d04c9001605e8049005a01c402982ff1f0201ac03b80a9039601d4409834d000a42bc055864b0566031a03ac053009201c40168f8100d601dc054842f00ea072c8ec895d016212dc0e440b1a3b20124038805302ca37c411684e903dd01d610585ff01720b5c27a88130c7e195c03a40a980a60124038802d00ee02a410585ff012602e43ca82d6815300b402982ff01520d3419080b28153014c0248071005a01dc4088813102e46e43c992ad038e0124029809302ca037c87f828280ef05540ec8077029501ae09680a900d61b9c9a1825d24be1bdc09e82bf00fe0df425d406b8dce0124016925f0dee1bc409e82bf01d602c48a28fdf022a01ac0af40b1855209a2054c6e724be1bdc09e82bf0565027e05a87f481331aac2874095812614f203ec0ef26e101e68af871922b901de16b805d82ca204a027c00108cd008604c80a7009e049c0e6401b8092099400c807100ba006c010405d8032099402480e323b2204c038804100ba10dc0b0816902da3dcc0aa8321005a0d3202ec265003200860248095000200b48a3904d0482029a00cc019005a012400080710042099403e819500ba025403c807680fb00640108265005a00040364079846e451a036c071008201242bc8095228e413409691d9014e15ac0f681f103d2204c11b923f00fa0d32010c049029210dc1324019816a0064336802f0fea021a00cc0b500921c5c0508073014e026400c904b096e18f200dc14b086e080200cc0b50142026400c8719209100660398717179a162403640018036119405080b50002012423080210fea0062010c01b08ca02840248461016a01c40938099014e0084036d04b096e0ad2010c46108ca012404c80a700e2) (ReplayFast.packedGroup 6 0x1fc07d86930d1a2a740148036804b00440178a6d005a00ec00f80b5159e00fc5648471008200ac02480250d261a34561811509262a7405f8037807a041a012d2271592023404a80fb01e22a7454c929f0f160a1c51d86ae803f00ec008801f153a2b3c020803f159213e4238802f14da02ac49c881506ca489c54c87b5109a046a00fc011007600d401f8acf008200ac00f80ab244e0b4c3c18ac3022a02842f8862500dd007e0088035154a010401586a1003e01cc055401f8d3e02fc312802515b90046020803f005600bc008938901561ac407f4011805a0064008802f008200fc015801f00f200a4048868d00fe01242c78077009e02c200fc02d0076004401a80eb005e0104015801f0d2600dc04d803da422015491b86ae806f04540e590572006035484f80cf217a08ec03a401f805a006401d8011006a03ac017828d008200fc01580ad012a01fc9138049003e04540e5819f231600862ea8002803f007c20686250135007e27380870d32026c03e85c92199004601d8041007e00ac01b86ff005e00d400c802d01d600f4913804900a6304c2c28011001e01640108047050e0a0403686cf05be436429893890476046404b801e804300ec0758041007e18f401080ae80b3048c3c580cb26c249cc9c481a90476046400f813b039633a2029c6ff015a0034046809503d60a546768d0301e21d0464f878b1a0101262a1807300c2322c059403d8dfe007403f81010156023c14a869319da102c02c8ce4806f00bc016803b008200fc015803d00fe02ac01b868d00b63aac9f884790b5e019a01ec0630092017c02d8053019e046417182d92712007c069868d007a072c04a80f11b45017e91380491d56207c1bf848f00ee046490c807b009f0a1c0104037806e01fc055868d00b60f542d7932b0e020b8c16c81390d560a140534041807e00ac01d88c1013e01a402f8035005e03ac03580712712020c02e80a9004e022437f8427002a010414a8ced16420164672860b19d22ff4049804e80b3074402c827e810700ec46081fc80e323041c48ac914da11c424981fd153901ae01d8df480d300ec3bb40418366258c1588068805700ec015856b1b5a18a4020809f00e2444c6fa838e808300ac2b58dad0c52003c01d803f006a03ac020802f010601ac0108287244e07a40554083a53618f44f7807f0dbe49ca035c06b182602c2015c03b007e00d40758041005e00ac041853f244e010c34c8287223e02ce01080b181ba02c40d5818b201d02c68038173231d020e03f8027015223041ce85bb00ba00541588295135e0222015c03b007e00d40758041005a00640178cf71176029c79080ab1d0201b414386b7003a040401f806b24321b3c938808f0d5a03a414a80b11152020c01540b182a20b643578053135e07aa053c63d004201aa020c041014e36b409190cd0f161adc021821926c21ddc03f801d24e6040415486ab011e1abc14a8ced0ce6327a057c1070136072c08a918e813b00e401d809f1bea43b400a408d811a02747df408d815e438c0b990e080fb08742dc866b02fe153c03e401d803a43740468fc0803b00740c881bd21b502b605680b122de05cc8b840b1835606448b9409d9f86062c7e04097820e072c04d4095813a025485981912169025604e809502e642c2006c00d233a40540c89194810f0fdc5324027810e025c013817321b9007600e8fbc815f06440d590ea803700dc00d40ad9fe23fbc0c58ff2815702e40558185037a3f8a055cfe10322454a037c06f020d02860fd815b1509027e01d803f008b01143bb854d026d02760558fb681370574694400d801a40240b99190811f023c06681bd032245f204ac1ab03163eda048d2270b0e01fa045c5ad0009022637f844d0029021e7e08fbd035e3f0a027c51f009d021666987451a0502060e280d080f7409c85380db1f650006909800080f301ec0004073826a0002038d265000101be3c3800080c7026c000405d841a000202dc0c30001015693c800080a7468c0004051a6920002024c5cf000101169e0800080834a1c000403f896a000201dc4af000100e625c8000806f148c000403582560002017c129000100b62998000803314bc000401788524a9a00ac015002e40440d79014802f009c0de919c802b461c8008173230900360c581ab2021002e29b8000800b17a401985e08003012405e801500160004002400b807602ba002c017001602f40028f73000a00540168073017a021400c888b02260032002c0170072052400580bd002a02140e58005088a00d48ac4017807602bc05e866d005e0524016801704ae397c3da91d900b5005e05e8015000219b40178717029200ec0058335005a0214028865b006e41ac999869f1d564fc426c863b06a60b742ad80172192072a01dc1270029002e00a8127015e05c4005802d0166071c00a80bd00760ce4336802f03760a3c9a0403b865a02f4336802f0e1200b403982390a42071c03781bf1b7d002e01f8089017a0054042800100161a8c08b8039019e05c401680731b5a4a8484782f90076010484581bd02f6177c9c781808083005405e8085008a0f1c0c8908c807f02f400a80850002045c0b1400b822e033c05e80150002021401c800b271100e605e80810029002e03981f50112045c0678171017a0054000802d010a))) (q (ReplayFast.packedGroup 4 0x1fc9138095015a0bb416f8281000a059c003c63d003e02c2002c003005a00fc01d8035002200a40524003801600640168039002200d410a803f0076000c00385e9000a00cc012802b0ab2023c16380a501de008c0398c1319ee100c0078660800f002c00a80450019000e01d8039007e000c0228011007600e401a800b000e000c46082b1004e02a414a8cff00ba0212001c007006a00ec075800b0072004401f80ad00fe023404a922709320a54073819f0006006c8029117009a00c4097826f04260b0405887fd008621042e1814520b1006e04086811b69000e01f803900fe489c0108002800f002c00c802d005e00e40088035042a00fc01d85e9009600140198025005615642d98057018207040038073182633dc07786b11ce202942018022800f040400e80c705220212001c035007603ac8c58003233a12648754003a2c200fc01c807f244e00ec01a801100061bfc0528065049e1ba41254003a2e6402c01f803900fe489c001819d012a09bc875802f231600d401d80eb02ea04540088037019e092c850801b189a001c58b4037a2e6080c028821d21a644fa015c0090116016a00dc67102660c5417182ed003500a63d18724804b16c4002401f84e6028a008c03900160044020803b159e007c05a802f003200b45368025003a) (q (ReplayFast.packedGroup 1 0x1fc0028007000200342a1400180aa000404c400d802e100c009932a800f01fc9138095000e28ec1434007800e02b2002c03f0072002c00880030012) (ReplayFast.packedGroup 0 0x580030db2027401c8011000600240058019005a00d410a803f0076)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38606 : (runProg 6 (evenMask 217) (s38606,get4 s38606 0) p38606).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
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
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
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
  have Z6031 := (m.poolC false [5, 6] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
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
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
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
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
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
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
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
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h60 h64 h72 h76 h80 h103 h108 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s38606 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3585,(R Z6846 u68 68),(R u1 Z3 1)⟩,⟨Z1147,(R (R Z4611 u60 60) u124 124),Z1147,Z1147⟩,⟨Z1966,(R Z5456 u103 103),Z1966,Z1966⟩,⟨Z2748,(R Z5974 u68 68),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z226 65),Z3797,Z7099,(R u65 Z226 65)⟩,⟨(R (R Z1354 u74 74) u92 92),(R Z4803 u72 72),(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨Z2156,Z5567,Z2156,Z2156⟩,⟨(R u64 Z2857 64),(R (R Z6186 u24 24) u74 74),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z535 u12 12),Z4210,(R Z7506 u24 24),(R Z535 u12 12)⟩,⟨(R u29 Z1504 29),(R (R Z5219 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2356 109),(R (R Z5705 u60 60) u124 124),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3049 u124 124),(R Z6462 u24 24),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z979,(R Z4392 u103 103),Z7743,Z979⟩,⟨Z1760,Z5342,Z1760,Z1760⟩,⟨(R u113 Z2549 113),(R Z5792 u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3359,Z6666,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3635,Z6892,(R u65 Z28 65)⟩,⟨Z1184,(R Z4646 u103 103),Z1184,Z1184⟩,⟨Z1995,Z5476,Z1995,Z1995⟩,⟨Z2772,(R Z6014 u68 68),Z2772,Z2772⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3854,Z7146,(R (R Z294 u72 72) u78 78)⟩,⟨Z1383,(R (R Z4851 u72 72) u103 103),Z1383,Z1383⟩,⟨Z2215,Z5599,Z2215,Z2215⟩,⟨(R Z2891 u128 128),(R (R Z6248 u24 24) u75 75),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u80 Z758 80),Z4262,Z7544,(R u80 Z758 80)⟩,⟨(R u29 Z1555 29),(R (R Z5255 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2398 45),(R Z5725 u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3205 u128 128),(R Z6502 u92 92),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z1005,Z4472,Z7835,Z1005⟩,⟨Z1818,Z5372,Z1818,Z1818⟩,⟨(R u49 Z2586 49),Z5816,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3427,(R Z6721 u68 68),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3684,(R (R Z6971 u24 24) u92 92),(R u65 Z67 65)⟩,⟨Z1240,Z4708,Z1240,Z1240⟩,⟨Z2039,(R (R Z5503 u60 60) u124 124),Z2039,Z2039⟩,⟨Z2795,(R Z6058 u92 92),Z2795,Z2795⟩⟩,⟨⟨Z322,Z3890,(R Z7322 u75 75),Z322⟩,⟨(R (R Z1437 u12 12) u60 60),(R (R Z4879 u72 72) u103 103),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u45 Z2299 45),Z5643,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2970 u60 60),(R Z6356 u24 24),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z894,(R (R Z4302 u60 60) u124 124),Z7625,Z894⟩,⟨(R u93 Z1593 93),Z5281,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2496 49),Z5742,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u64 Z3268 64),Z6548,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z1065,Z4527,Z1065,Z1065⟩,⟨(R u108 Z1852 108),(R Z5392 u103 103),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2626,(R (R Z5844 u60 60) u124 124),Z2626,Z2626⟩,⟨Z3489,(R (R Z6771 u68 68) u75 75),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3738,(R (R Z7041 u24 24) u74 74),(R u65 Z130 65)⟩,⟨(R u93 Z1292 93),(R Z4769 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2068,Z5536,Z2068,Z2068⟩,⟨(R Z2834 u103 103),Z6114,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4030 u72 72),(R Z7362 u75 75),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1488 93),Z5193,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2323 109),Z5674,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3017,Z6426,Z3017,Z3017⟩⟩,⟨⟨Z933,Z4351,(R Z7661 u24 24),Z933⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5305,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2516 113),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3322,Z6596,Z3322,Z3322⟩⟩,⟨⟨Z1122,Z4568,Z1122,Z1122⟩,⟨Z1930,(R (R Z5416 u60 60) u124 124),Z1930,Z1930⟩,⟨(R Z2675 u124 124),(R (R Z5866 u60 60) u124 124),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3533,(R (R Z6819 u24 24) u68 68),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3593,(R Z6854 u68 68),(R u1 Z10 1)⟩,⟨(R Z1169 u24 24),Z4619,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1972,(R (R Z5461 u60 60) u124 124),Z1972,Z1972⟩,⟨Z2753,(R (R Z5984 u24 24) u68 68),Z2753,Z2753⟩⟩,⟨⟨Z247,Z3813,(R (R Z7107 u24 24) u92 92),Z247⟩,⟨(R Z1358 u74 74),(R Z4812 u72 72),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 Z2164 108),Z5576,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2870,(R Z6200 u74 74),Z2870,Z2870⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4224 u103 103),(R Z7510 u24 24),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5229,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2361 109),Z5712,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6474 u24 24),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z985,(R (R Z4411 u60 60) u124 124),Z7761,Z985⟩,⟨Z1765,Z5353,Z1765,Z1765⟩,⟨(R u113 Z2553 113),(R (R Z5799 u60 60) u124 124),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3382,Z6678,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,(R (R Z6905 u24 24) u74 74),(R u65 Z32 65)⟩,⟨Z1196,(R (R Z4683 u60 60) u124 124),Z1196,Z1196⟩,⟨Z2001,(R Z5483 u103 103),Z2001,Z2001⟩,⟨Z2776,Z6030,Z2776,Z2776⟩⟩,⟨⟨(R Z298 u78 78),Z3861,Z7150,(R Z298 u78 78)⟩,⟨Z1404,(R Z4858 u72 72),Z1404,Z1404⟩,⟨(R Z2241 u75 75),Z5607,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z2916,(R Z6260 u75 75),Z2916,Z2916⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4277,(R Z7572 u24 24),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1565 29),(R Z5260 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2424 109),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3209,(R Z6514 u92 92),Z3209,Z3209⟩⟩,⟨⟨Z1022,Z4496,Z1022,Z1022⟩,⟨Z1824,Z5377,Z1824,Z1824⟩,⟨(R u49 Z2590 49),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3452,(R (R Z6736 u24 24) u68 68),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3691,(R Z6977 u24 24),Z88⟩,⟨(R Z1250 u72 72),Z4714,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2044,(R (R Z5507 u60 60) u124 124),Z2044,Z2044⟩,⟨Z2803,Z6066,Z2803,Z2803⟩⟩,⟨⟨(R Z347 u72 72),(R Z3987 u72 72),(R Z7327 u75 75),(R Z347 u72 72)⟩,⟨(R u29 Z1469 29),(R (R (R Z4886 u60 60) u72 72) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2306 45),(R (R Z5647 u60 60) u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2990,Z6378,Z2990,Z2990⟩⟩,⟨⟨Z907,Z4314,(R (R Z7637 u24 24) u92 92),Z907⟩,⟨(R u64 Z1613 64),(R Z5287 u103 103),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u49 Z2502 49),Z5746,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u64 Z3278 64),Z6560,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u93 Z1083 93),Z4540,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u108 Z1861 108),Z5399,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2649 u60 60),(R (R Z5850 u60 60) u124 124),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3496,(R (R Z6795 u68 68) u92 92),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z153,Z3759,(R (R Z7057 u75 75) u92 92),Z153⟩,⟨Z1309,(R (R Z4776 u72 72) u103 103),Z1309,Z1309⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z5548 u60 60) u124 124),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R Z2838 u103 103),(R Z6123 u24 24),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R (R (R Z4040 u60 60) u72 72) u124 124),(R Z7368 u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u93 Z1492 93),(R Z5200 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2328 109),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3022 u60 60),Z6434,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z942,Z4356,(R Z7688 u92 92),Z942⟩,⟨Z1729,(R (R Z5311 u60 60) u124 124),Z1729,Z1729⟩,⟨(R u113 Z2521 113),Z5779,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3327,Z6612,Z3327,Z3327⟩⟩,⟨⟨Z1133,(R (R Z4580 u60 60) u124 124),Z1133,Z1133⟩,⟨Z1938,Z5429,Z1938,Z1938⟩,⟨(R Z2679 u124 124),(R (R Z5870 u60 60) u124 124),(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3542,(R (R Z6825 u24 24) u68 68),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,(R Z6861 u68 68),(R u65 Z20 65)⟩,⟨(R Z1173 u24 24),(R Z4632 u103 103),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1976,(R Z5465 u103 103),Z1976,Z1976⟩,⟨Z2757,(R Z5992 u68 68),Z2757,Z2757⟩⟩,⟨⟨(R u14 Z258 14),Z3825,(R Z7112 u24 24),(R u14 Z258 14)⟩,⟨Z1368,(R Z4824 u72 72),Z1368,Z1368⟩,⟨(R u108 Z2176 108),Z5580,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2878,(R Z6214 u74 74),Z2878,Z2878⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z4243 u60 60) u124 124),(R Z7520 u92 92),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1528 93),Z5234,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2383 45),Z5716,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6482 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z991,(R Z4438 u103 103),Z7774,Z991⟩,⟨Z1788,(R (R Z5360 u60 60) u124 124),Z1788,Z1788⟩,⟨(R u113 Z2557 113),Z5806,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3393,Z6684,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3649,Z6946,(R u1 Z37 1)⟩,⟨Z1200,(R (R Z4698 u60 60) u124 124),Z1200,Z1200⟩,⟨Z2031,Z5489,Z2031,Z2031⟩,⟨Z2780,(R Z6036 u74 74),Z2780,Z2780⟩⟩,⟨⟨Z303,Z3874,(R Z7257 u74 74),Z303⟩,⟨(R (R Z1410 u75 75) u92 92),(R (R (R Z4865 u60 60) u72 72) u124 124),(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5620,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u113 Z2933 113),(R Z6276 u75 75),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4284 u103 103),(R Z7580 u92 92),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1569 29),(R (R Z5265 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u80 Z2470 80),Z5733,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3254,(R Z6524 u92 92),Z3254,Z3254⟩⟩,⟨⟨(R Z1038 u68 68),Z4510,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1831,Z5381,Z1831,Z1831⟩,⟨(R u113 Z2604 113),(R Z5830 u103 103),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3458,(R Z6743 u68 68),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3715,(R Z6987 u92 92),(R u1 Z92 1)⟩,⟨Z1254,(R (R Z4723 u60 60) u124 124),Z1254,Z1254⟩,⟨Z2048,(R (R Z5518 u60 60) u124 124),Z2048,Z2048⟩,⟨Z2810,Z6078,Z2810,Z2810⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4006 u72 72),(R (R Z7333 u24 24) u75 75),(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 Z1474 29),(R (R (R Z4895 u60 60) u72 72) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2315 109),Z5658,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z2994 u124 124),(R Z6404 u24 24),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z923,Z4328,(R (R Z7641 u24 24) u92 92),Z923⟩,⟨(R u80 Z1646 80),Z5293,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2508 113),Z5752,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u64 (R Z3285 u60 60) 64),Z6572,(R u64 (R Z3285 u60 60) 64),(R u64 (R Z3285 u60 60) 64)⟩⟩,⟨⟨Z1102,(R (R Z4544 u60 60) u124 124),Z1102,Z1102⟩,⟨(R u45 Z1879 45),Z5408,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2653 u60 60),Z5855,(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3503,(R Z6801 u68 68),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z164,Z3764,(R Z7066 u75 75),Z164⟩,⟨Z1322,(R Z4789 u72 72),Z1322,Z1322⟩,⟨(R u45 Z2084 45),Z5554,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u64 Z2842 64),Z6138,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u14 Z478 14),Z4190,(R Z7490 u92 92),(R u14 Z478 14)⟩,⟨(R u93 Z1496 93),Z5208,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2332 45),(R (R Z5695 u60 60) u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3038,Z6444,Z3038,Z3038⟩⟩,⟨⟨Z957,Z4362,(R Z7699 u92 92),Z957⟩,⟨Z1736,(R Z5319 u103 103),Z1736,Z1736⟩,⟨(R u49 Z2525 49),(R (R Z5783 u60 60) u124 124),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3335,Z6620,Z3335,Z3335⟩⟩,⟨⟨Z1137,(R Z4590 u103 103),Z1137,Z1137⟩,⟨Z1948,Z5438,Z1948,Z1948⟩,⟨(R u113 Z2708 113),Z5935,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3568,(R (R Z6831 u68 68) u92 92),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3618,Z6887,(R u65 Z24 65)⟩,⟨Z1179,(R (R (R Z4638 u60 60) u103 103) u124 124),Z1179,Z1179⟩,⟨Z1987,Z5472,Z1987,Z1987⟩,⟨Z2768,(R Z6006 u68 68),Z2768,Z2768⟩⟩,⟨⟨(R u14 Z267 14),Z3842,(R Z7120 u92 92),(R u14 Z267 14)⟩,⟨Z1375,(R (R (R Z4835 u60 60) u72 72) u124 124),Z1375,Z1375⟩,⟨Z2209,Z5586,Z2209,Z2209⟩,⟨(R Z2887 u128 128),(R Z6228 u74 74),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4254,Z7540,(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1535 93),Z5242,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2393 45),Z5720,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 Z3169 64),(R Z6494 u92 92),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z998,Z4452,Z7803,Z998⟩,⟨(R Z1813 u103 103),Z5367,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2576 49),Z5810,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3412,Z6704,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3675,Z6953,(R u1 Z42 1)⟩,⟨Z1232,Z4702,Z1232,Z1232⟩,⟨Z2035,Z5499,Z2035,Z2035⟩,⟨Z2784,Z6052,Z2784,Z2784⟩⟩,⟨⟨Z310,Z3880,(R (R Z7308 u24 24) u75 75),Z310⟩,⟨Z1415,(R Z4872 u72 72),Z1415,Z1415⟩,⟨(R u108 (R u76 Z2286 76) 108),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z2952,(R Z6288 u75 75),Z2952,Z2952⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4295,(R Z7585 u92 92),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1583 93),(R Z5277 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2490 49),Z5738,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3261 u128 128),Z6536,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z1042,Z4520,Z1042,Z1042⟩,⟨(R u108 Z1846 108),Z5386,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2614 113),(R (R (R Z5836 u60 60) u103 103) u124 124),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3464,(R (R Z6758 u68 68) u74 74),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3724,Z7003,(R u1 Z103 1)⟩,⟨(R u29 Z1267 29),(R (R Z4728 u60 60) u124 124),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2053,Z5532,Z2053,Z2053⟩,⟨Z2820,Z6086,Z2820,Z2820⟩⟩,⟨⟨Z360,(R Z4010 u72 72),(R (R Z7344 u75 75) u92 92),Z360⟩,⟨(R u93 Z1484 93),(R Z4900 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2319 109),Z5667,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2999,Z6412,Z2999,Z2999⟩⟩,⟨⟨Z928,(R Z4338 u103 103),(R Z7652 u24 24),Z928⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5301,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2512 113),(R (R Z5758 u60 60) u124 124),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3318,Z6584,Z3318,Z3318⟩⟩,⟨⟨(R Z1117 u24 24),Z4554,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z1905 109),(R (R Z5412 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2666,(R (R Z5861 u60 60) u124 124),Z2666,Z2666⟩,⟨Z3525,(R Z6810 u68 68),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z194,Z3774,Z7087,Z194⟩,⟨Z1329,(R Z4794 u72 72),Z1329,Z1329⟩,⟨(R u109 Z2128 109),(R Z5562 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u64 Z2848 64),Z6152,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z528,Z4198,(R (R Z7501 u24 24) u92 92),Z528⟩,⟨Z1500,Z5213,Z1500,Z1500⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z5699 u60 60) u124 124),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3045,(R Z6454 u24 24),Z3045,Z3045⟩⟩,⟨⟨Z967,Z4378,Z7735,Z967⟩,⟨Z1751,Z5331,Z1751,Z1751⟩,⟨(R u49 Z2529 49),(R (R Z5787 u60 60) u124 124),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3351,Z6656,Z3351,Z3351⟩⟩,⟨⟨Z1143,Z4606,Z1143,Z1143⟩,⟨Z1960,(R Z5446 u103 103),Z1960,Z1960⟩,⟨Z2731,(R Z5958 u68 68),Z2731,Z2731⟩,⟨Z3577,(R Z6839 u68 68),Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3586,(R Z6848 u68 68),(R u1 Z5 1)⟩,⟨Z1148,(R (R Z4612 u60 60) u124 124),Z1148,Z1148⟩,⟨Z1967,Z5457,Z1967,Z1967⟩,⟨Z2749,(R Z5978 u68 68),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z227 65),Z3799,Z7101,(R u65 Z227 65)⟩,⟨(R Z1355 u92 92),(R (R Z4805 u72 72) u103 103),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2157 u44 44),(R (R Z5569 u60 60) u124 124),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2863 u24 24),(R (R Z6192 u74 74) u92 92),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R Z536 u12 12),Z4211,(R Z7507 u24 24),(R Z536 u12 12)⟩,⟨(R u29 Z1505 29),Z5221,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2357 109),(R (R Z5706 u60 60) u124 124),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3050 u124 124),(R Z6464 u24 24),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z980,Z4402,Z7745,Z980⟩,⟨Z1761,Z5343,Z1761,Z1761⟩,⟨(R u113 Z2550 113),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3361,Z6668,Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3637,Z6893,(R u65 Z29 65)⟩,⟨Z1186,(R (R Z4663 u60 60) u124 124),Z1186,Z1186⟩,⟨Z1996,(R (R Z5478 u60 60) u124 124),Z1996,Z1996⟩,⟨Z2773,(R Z6016 u68 68),Z2773,Z2773⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3855,Z7147,(R (R Z295 u72 72) u78 78)⟩,⟨Z1384,(R Z4854 u72 72),Z1384,Z1384⟩,⟨(R u108 Z2217 108),Z5603,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z2892 u128 128),(R (R Z6252 u75 75) u92 92),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u80 Z759 80),Z4270,Z7559,(R u80 Z759 80)⟩,⟨(R u29 Z1556 29),Z5257,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2411 109),(R Z5726 u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3206 u128 128),(R Z6504 u92 92),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z1009,Z4476,Z7844,Z1009⟩,⟨Z1819,Z5373,Z1819,Z1819⟩,⟨(R u49 Z2587 49),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3428,(R Z6723 u68 68),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3688,(R Z6973 u24 24),(R u65 Z68 65)⟩,⟨Z1242,(R (R Z4710 u60 60) u124 124),Z1242,Z1242⟩,⟨Z2040,Z5504,Z2040,Z2040⟩,⟨Z2796,(R Z6060 u92 92),Z2796,Z2796⟩⟩,⟨⟨Z323,(R Z3982 u72 72),(R Z7323 u75 75),Z323⟩,⟨(R (R Z1438 u12 12) u60 60),(R (R (R (R Z4880 u60 60) u72 72) u103 103) u124 124),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u45 Z2300 45),(R (R Z5644 u60 60) u124 124),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2978,(R Z6358 u92 92),Z2978,Z2978⟩⟩,⟨⟨Z898,(R (R Z4304 u60 60) u124 124),(R (R Z7633 u24 24) u92 92),Z898⟩,⟨(R u93 Z1594 93),(R (R Z5282 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2497 49),Z5743,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u64 Z3272 64),Z6550,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R u93 Z1070 93),Z4534,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u108 Z1855 108),(R Z5393 u103 103),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2628,Z5845,Z2628,Z2628⟩,⟨Z3491,(R (R Z6773 u68 68) u75 75),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3741,(R Z7045 u74 74),(R (R Z139 u68 68) u75 75)⟩,⟨(R u93 Z1293 93),(R Z4773 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2070,Z5537,Z2070,Z2070⟩,⟨Z2835,Z6118,Z2835,Z2835⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4036 u72 72),(R Z7364 u75 75),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1489 93),Z5194,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2324 109),Z5675,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3018,Z6428,Z3018,Z3018⟩⟩,⟨⟨Z934,Z4352,(R Z7664 u24 24),Z934⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5306,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2517 113),(R Z5767 u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3323,Z6606,Z3323,Z3323⟩⟩,⟨⟨Z1124,Z4576,Z1124,Z1124⟩,⟨Z1931,Z5417,Z1931,Z1931⟩,⟨(R Z2676 u124 124),(R (R Z5867 u60 60) u124 124),(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3536,(R (R Z6820 u24 24) u68 68),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3594,(R Z6857 u68 68),(R u1 Z11 1)⟩,⟨(R Z1170 u24 24),Z4620,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1973,Z5462,Z1973,Z1973⟩,⟨Z2754,(R (R Z5986 u68 68) u92 92),Z2754,Z2754⟩⟩,⟨⟨(R u14 Z249 14),Z3818,(R Z7108 u24 24),(R u14 Z249 14)⟩,⟨(R (R Z1359 u74 74) u92 92),(R Z4816 u72 72),(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u108 Z2165 108),Z5577,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2872,(R Z6204 u74 74),Z2872,Z2872⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4234,(R Z7514 u92 92),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1509 29),Z5230,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2363 109),Z5713,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6476 u24 24),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z986,(R (R Z4412 u60 60) u124 124),Z7770,Z986⟩,⟨Z1770,Z5354,Z1770,Z1770⟩,⟨(R u113 Z2554 113),Z5802,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3384,Z6680,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,(R Z6909 u74 74),(R u65 Z34 65)⟩,⟨Z1197,Z4694,Z1197,Z1197⟩,⟨Z2002,(R Z5484 u103 103),Z2002,Z2002⟩,⟨Z2777,Z6031,Z2777,Z2777⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3866,Z7165,(R (R Z299 u72 72) u78 78)⟩,⟨(R (R Z1407 u75 75) u92 92),(R Z4859 u72 72),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u108 Z2270 108),Z5612,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u113 Z2921 113),(R Z6270 u75 75),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4278,(R Z7573 u24 24),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1566 29),Z5261,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2435,(R Z5730 u103 103),Z2435,Z2435⟩,⟨Z3211,(R Z6516 u92 92),Z3211,Z3211⟩⟩,⟨⟨Z1028,(R (R Z4502 u60 60) u124 124),Z1028,Z1028⟩,⟨Z1825,Z5378,Z1825,Z1825⟩,⟨(R u49 Z2591 49),(R Z5827 u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3454,(R (R Z6737 u68 68) u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3707,(R Z6979 u24 24),(R u1 Z89 1)⟩,⟨(R Z1251 u72 72),Z4716,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2045,Z5508,Z2045,Z2045⟩,⟨Z2805,Z6068,Z2805,Z2805⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z3992 u72 72),(R Z7328 u75 75),(R (R Z348 u72 72) u103 103)⟩,⟨(R u29 Z1470 29),(R Z4887 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z5650 u60 60) u124 124),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2991,Z6382,Z2991,Z2991⟩⟩,⟨⟨Z920,Z4316,(R (R Z7638 u24 24) u92 92),Z920⟩,⟨(R u64 Z1619 64),(R Z5288 u103 103),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u49 Z2505 49),(R (R Z5747 u60 60) u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u64 Z3279 64),Z6562,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨Z1091,(R (R Z4541 u60 60) u124 124),Z1091,Z1091⟩,⟨(R Z1867 u68 68),Z5401,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R Z2650 u60 60),(R (R Z5851 u60 60) u124 124),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3498,(R Z6797 u68 68),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z160,Z3761,(R Z7058 u75 75),Z160⟩,⟨Z1310,(R Z4780 u72 72),Z1310,Z1310⟩,⟨(R (R Z2080 u72 72) u103 103),Z5550,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R Z2839 u103 103),(R Z6126 u92 92),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u14 Z465 14),(R Z4042 u72 72),(R Z7371 u75 75),(R u14 Z465 14)⟩,⟨(R u93 Z1493 93),Z5202,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2329,Z5688,Z2329,Z2329⟩,⟨(R Z3023 u60 60),Z6436,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z945,(R (R Z4358 u60 60) u124 124),(R Z7689 u92 92),Z945⟩,⟨Z1730,Z5312,Z1730,Z1730⟩,⟨Z2522,(R (R Z5780 u60 60) u124 124),Z2522,Z2522⟩,⟨Z3328,Z6614,Z3328,Z3328⟩⟩,⟨⟨Z1134,Z4584,Z1134,Z1134⟩,⟨Z1940,Z5432,Z1940,Z1940⟩,⟨(R Z2680 u124 124),(R (R Z5872 u60 60) u124 124),(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3543,(R (R Z6826 u24 24) u68 68),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R Z6871 u68 68),(R u65 Z21 65)⟩,⟨Z1174,(R Z4634 u103 103),Z1174,Z1174⟩,⟨Z1980,Z5468,Z1980,Z1980⟩,⟨Z2762,(R Z5996 u68 68),Z2762,Z2762⟩⟩,⟨⟨(R u14 Z261 14),Z3826,(R Z7113 u24 24),(R u14 Z261 14)⟩,⟨Z1369,(R Z4825 u72 72),Z1369,Z1369⟩,⟨(R Z2187 u74 74),(R (R Z5581 u60 60) u124 124),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2879,(R Z6216 u74 74),Z2879,Z2879⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z4244 u60 60) u124 124),Z7523,(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1530 93),Z5236,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2384 45),(R Z5717 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6484 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z992,Z4449,Z7784,Z992⟩,⟨Z1789,Z5362,Z1789,Z1789⟩,⟨(R u113 Z2558 113),Z5807,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3395,Z6692,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3651,(R Z6947 u24 24),(R u1 Z38 1)⟩,⟨Z1228,(R (R Z4699 u60 60) u124 124),Z1228,Z1228⟩,⟨Z2032,(R (R Z5491 u60 60) u124 124),Z2032,Z2032⟩,⟨Z2781,(R Z6038 u75 75),Z2781,Z2781⟩⟩,⟨⟨Z306,Z3875,(R Z7259 u74 74),Z306⟩,⟨(R (R Z1411 u75 75) u92 92),(R Z4866 u72 72),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u108 Z2279 108),(R (R Z5622 u60 60) u124 124),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u113 Z2934 113),(R Z6278 u75 75),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4288,(R Z7582 u92 92),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1580 93),Z5266,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R (R Z5735 u60 60) u124 124),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨(R Z3258 u128 128),(R Z6527 u92 92),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z4515,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z1834,(R Z5382 u103 103),Z1834,Z1834⟩,⟨(R u113 Z2605 113),(R Z5831 u103 103),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3460,(R Z6745 u68 68),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3716,(R Z6988 u92 92),(R u1 Z100 1)⟩,⟨(R u29 Z1255 29),(R (R Z4724 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2049,Z5526,Z2049,Z2049⟩,⟨Z2815,Z6080,Z2815,Z2815⟩⟩,⟨⟨(R Z352 u103 103),(R Z4007 u72 72),(R (R Z7334 u24 24) u75 75),(R Z352 u103 103)⟩,⟨(R u29 Z1476 29),(R Z4896 u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2316 109),(R (R Z5660 u60 60) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z2995 u124 124),(R Z6406 u92 92),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z924,Z4332,(R Z7643 u24 24),Z924⟩,⟨(R (R Z1654 u92 92) u128 128),(R (R Z5295 u60 60) u124 124),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u113 Z2509 113),(R Z5753 u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u64 (R Z3287 u60 60) 64),Z6578,(R u64 (R Z3287 u60 60) 64),(R u64 (R Z3287 u60 60) 64)⟩⟩,⟨⟨Z1112,Z4546,Z1112,Z1112⟩,⟨(R u45 Z1880 45),(R (R Z5409 u60 60) u124 124),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2654 u60 60),Z5856,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3505,(R (R Z6806 u24 24) u68 68),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3765,Z7082,(R Z165 u12 12)⟩,⟨Z1323,(R Z4790 u72 72),Z1323,Z1323⟩,⟨(R u109 Z2110 109),(R (R Z5556 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2843,Z6146,Z2843,Z2843⟩⟩,⟨⟨(R Z483 u12 12),Z4192,Z7493,(R Z483 u12 12)⟩,⟨(R u93 Z1497 93),Z5209,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5696,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3042,(R (R Z6450 u24 24) u92 92),Z3042,Z3042⟩⟩,⟨⟨Z959,Z4364,(R Z7706 u92 92),Z959⟩,⟨Z1737,Z5322,Z1737,Z1737⟩,⟨(R u49 Z2526 49),Z5784,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3337,Z6622,Z3337,Z3337⟩⟩,⟨⟨Z1138,(R Z4592 u103 103),Z1138,Z1138⟩,⟨Z1951,(R (R Z5440 u60 60) u124 124),Z1951,Z1951⟩,⟨(R u113 Z2713 113),Z5947,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3569,(R (R Z6833 u68 68) u92 92),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,Z6888,(R u65 Z25 65)⟩,⟨Z1180,(R (R (R Z4639 u60 60) u103 103) u124 124),Z1180,Z1180⟩,⟨Z1989,(R Z5473 u103 103),Z1989,Z1989⟩,⟨Z2769,(R Z6008 u68 68),Z2769,Z2769⟩⟩,⟨⟨Z270,Z3845,(R Z7122 u92 92),Z270⟩,⟨Z1380,(R Z4839 u72 72),Z1380,Z1380⟩,⟨(R Z2210 u44 44),Z5592,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z2888 u128 128),(R Z6242 u75 75),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4256,Z7541,(R (R Z746 u13 13) u16 16)⟩,⟨(R Z1552 u78 78),(R (R Z5244 u60 60) u124 124),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2395 45),(R (R Z5722 u60 60) u124 124),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3171 64),(R Z6496 u92 92),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z999,(R (R Z4458 u60 60) u124 124),Z7805,Z999⟩,⟨(R Z1814 u103 103),Z5368,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2577 49),(R (R Z5811 u60 60) u124 124),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3413,(R Z6713 u68 68),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3677,(R Z6959 u24 24),(R u1 Z43 1)⟩,⟨Z1234,Z4703,Z1234,Z1234⟩,⟨Z2036,(R (R Z5500 u60 60) u124 124),Z2036,Z2036⟩,⟨Z2785,(R Z6054 u24 24),Z2785,Z2785⟩⟩,⟨⟨Z314,Z3881,(R Z7311 u75 75),Z314⟩,⟨Z1418,(R (R (R Z4873 u60 60) u72 72) u124 124),Z1418,Z1418⟩,⟨(R (R u108 Z2289 108) u124 124),Z5633,(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,⟨Z2953,Z6350,Z2953,Z2953⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4296,Z7589,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1590 93),Z5278,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2492 49),Z5739,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3263,Z6538,Z3263,Z3263⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4522 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1847,(R (R Z5387 u60 60) u124 124),Z1847,Z1847⟩,⟨(R u113 Z2615 113),(R Z5837 u103 103),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3465,(R (R Z6766 u68 68) u75 75),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,Z7010,(R u1 Z104 1)⟩,⟨(R u93 Z1281 93),Z4730,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2055,Z5533,Z2055,Z2055⟩,⟨Z2822,Z6088,Z2822,Z2822⟩⟩,⟨⟨Z366,(R Z4012 u72 72),(R Z7353 u75 75),Z366⟩,⟨(R u93 Z1485 93),(R (R (R Z4901 u60 60) u72 72) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2320 109),(R (R Z5669 u60 60) u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3011,Z6414,Z3011,Z3011⟩⟩,⟨⟨Z930,(R Z4340 u103 103),(R Z7654 u24 24),Z930⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5302,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2513 113),Z5760,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3319,Z6588,Z3319,Z3319⟩⟩,⟨⟨(R Z1118 u24 24),Z4556,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u109 Z1906 109),Z5413,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2667,(R (R Z5863 u60 60) u124 124),Z2667,Z2667⟩,⟨Z3527,(R Z6812 u68 68),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3793,Z7089,(R u1 Z195 1)⟩,⟨Z1330,(R Z4795 u72 72),Z1330,Z1330⟩,⟨Z2133,(R (R (R Z5563 u60 60) u103 103) u124 124),Z2133,Z2133⟩,⟨(R u64 Z2851 64),Z6156,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z531,Z4200,(R Z7502 u24 24),Z531⟩,⟨(R u29 Z1501 29),(R Z5214 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2337 45),Z5700,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3046 u124 124),(R Z6456 u24 24),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z969,Z4380,Z7738,Z969⟩,⟨Z1752,(R Z5332 u103 103),Z1752,Z1752⟩,⟨(R u49 Z2530 49),Z5788,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3352,Z6658,Z3352,Z3352⟩⟩,⟨⟨Z1144,Z4607,Z1144,Z1144⟩,⟨Z1961,Z5449,Z1961,Z1961⟩,⟨Z2734,(R Z5960 u68 68),Z2734,Z2734⟩,⟨Z3581,(R Z6840 u68 68),Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3589,(R Z6850 u68 68),(R u1 Z8 1)⟩,⟨Z1164,Z4616,Z1164,Z1164⟩,⟨Z1969,Z5458,Z1969,Z1969⟩,⟨Z2750,(R Z5980 u68 68),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z232 65),Z3800,Z7102,(R u65 Z232 65)⟩,⟨(R (R Z1356 u74 74) u92 92),(R (R (R Z4810 u60 60) u72 72) u124 124),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R Z2158 u44 44),Z5573,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2867,(R Z6194 u74 74),Z2867,Z2867⟩⟩,⟨⟨(R Z537 u12 12),Z4212,(R Z7508 u24 24),(R Z537 u12 12)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5224,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2358 109),(R Z5709 u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3051,(R Z6470 u24 24),Z3051,Z3051⟩⟩,⟨⟨Z983,Z4404,Z7746,Z983⟩,⟨Z1762,Z5345,Z1762,Z1762⟩,⟨(R u113 Z2551 113),(R Z5794 u103 103),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3373,Z6674,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3639,Z6896,(R u65 Z30 65)⟩,⟨Z1193,Z4671,Z1193,Z1193⟩,⟨Z1998,Z5479,Z1998,Z1998⟩,⟨Z2774,(R Z6020 u68 68),Z2774,Z2774⟩⟩,⟨⟨(R Z296 u72 72),Z3856,Z7148,(R Z296 u72 72)⟩,⟨Z1386,(R (R (R Z4856 u60 60) u72 72) u124 124),Z1386,Z1386⟩,⟨(R u108 Z2220 108),(R (R Z5605 u60 60) u124 124),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2893,(R Z6256 u75 75),Z2893,Z2893⟩⟩,⟨⟨(R Z776 u75 75),Z4274,(R (R Z7567 u24 24) u92 92),(R Z776 u75 75)⟩,⟨(R u29 Z1557 29),Z5258,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2420 109),(R Z5727 u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3207 u128 128),(R Z6510 u92 92),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z1016,(R Z4482 u103 103),Z7846,Z1016⟩,⟨Z1821,(R Z5374 u103 103),Z1821,Z1821⟩,⟨(R u49 Z2588 49),(R Z5823 u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3430,(R Z6734 u68 68),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3689,(R Z6974 u24 24),(R u65 Z71 65)⟩,⟨Z1245,(R (R Z4711 u60 60) u124 124),Z1245,Z1245⟩,⟨Z2041,Z5505,Z2041,Z2041⟩,⟨Z2797,Z6062,Z2797,Z2797⟩⟩,⟨⟨Z340,(R Z3984 u72 72),(R Z7324 u75 75),Z340⟩,⟨(R (R Z1439 u12 12) u60 60),(R (R Z4881 u72 72) u103 103),(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R u45 Z2303 45),Z5645,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2979,(R Z6360 u92 92),Z2979,Z2979⟩⟩,⟨⟨Z904,Z4306,(R (R Z7634 u24 24) u92 92),Z904⟩,⟨(R u93 Z1595 93),Z5284,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2498 49),(R (R Z5744 u60 60) u124 124),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R u64 Z3273 64),Z6552,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨(R u93 Z1076 93),Z4536,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1856,(R (R (R Z5394 u60 60) u103 103) u124 124),Z1856,Z1856⟩,⟨Z2640,Z5846,Z2640,Z2640⟩,⟨Z3493,(R Z6793 u68 68),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z147,Z3756,(R Z7055 u75 75),Z147⟩,⟨Z1304,(R Z4774 u72 72),Z1304,Z1304⟩,⟨Z2073,(R (R Z5539 u60 60) u124 124),Z2073,Z2073⟩,⟨(R Z2836 u103 103),Z6120,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z406,(R (R (R Z4038 u60 60) u72 72) u124 124),(R Z7365 u75 75),Z406⟩,⟨(R u93 Z1490 93),Z5197,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2325 109),(R (R Z5677 u60 60) u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3020 u60 60),Z6430,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z936,Z4354,(R Z7674 u24 24),Z936⟩,⟨Z1712,(R (R Z5307 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u113 Z2518 113),(R (R Z5771 u60 60) u124 124),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3324,Z6608,Z3324,Z3324⟩⟩,⟨⟨Z1125,(R (R Z4577 u60 60) u124 124),Z1125,Z1125⟩,⟨Z1936,Z5426,Z1936,Z1936⟩,⟨Z2677,Z5868,Z2677,Z2677⟩,⟨Z3538,(R (R Z6821 u24 24) u68 68),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,(R Z6858 u68 68),(R u1 Z18 1)⟩,⟨(R Z1171 u24 24),(R Z4622 u103 103),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1974,Z5463,Z1974,Z1974⟩,⟨Z2755,(R (R Z5988 u68 68) u92 92),Z2755,Z2755⟩⟩,⟨⟨(R u14 Z255 14),Z3823,(R Z7109 u24 24),(R u14 Z255 14)⟩,⟨Z1360,(R Z4822 u72 72),Z1360,Z1360⟩,⟨(R u108 Z2173 108),(R (R Z5578 u60 60) u124 124),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2873,(R Z6210 u74 74),Z2873,Z2873⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4236,(R Z7516 u92 92),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5231,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R Z2381 u78 78),(R (R Z5714 u60 60) u124 124),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6478 u24 24),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z988,Z4414,Z7771,Z988⟩,⟨Z1773,Z5358,Z1773,Z1773⟩,⟨(R u113 Z2555 113),Z5803,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3385,Z6682,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z35,Z3645,(R (R Z6921 u75 75) u92 92),Z35⟩,⟨Z1198,Z4696,Z1198,Z1198⟩,⟨Z2003,(R (R (R Z5485 u60 60) u103 103) u124 124),Z2003,Z2003⟩,⟨Z2778,Z6032,Z2778,Z2778⟩⟩,⟨⟨Z300,Z3868,(R (R Z7203 u24 24) u74 74),Z300⟩,⟨(R Z1408 u92 92),(R (R Z4860 u72 72) u103 103),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R (R Z5614 u60 60) u124 124),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u113 Z2927 113),(R Z6272 u75 75),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z4280,(R Z7576 u24 24),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u29 Z1567 29),Z5262,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z5731 u103 103),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R u64 Z3216 64),(R Z6518 u92 92),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R (R Z1036 u68 68) u92 92),(R (R Z4503 u60 60) u124 124),(R (R Z1036 u68 68) u92 92),(R (R Z1036 u68 68) u92 92)⟩,⟨Z1828,(R (R Z5379 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u113 Z2602 113),(R Z5828 u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3455,(R Z6740 u68 68),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3708,(R Z6984 u92 92),(R u1 Z90 1)⟩,⟨(R Z1252 u72 72),Z4718,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2046,(R Z5513 u103 103),Z2046,Z2046⟩,⟨Z2807,Z6070,Z2807,Z2807⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z3996 u72 72),(R Z7330 u75 75),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1472 29),(R Z4890 u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2313 109),(R (R Z5651 u60 60) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2992,Z6388,Z2992,Z2992⟩⟩,⟨⟨Z921,Z4318,(R (R Z7639 u24 24) u92 92),Z921⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R Z5289 u60 60) u103 103) u124 124),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2506 113),(R (R Z5750 u60 60) u124 124),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u64 Z3280 64),Z6564,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z1095,(R (R Z4542 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1871,Z5403,Z1871,Z1871⟩,⟨Z2651,Z5853,Z2651,Z2651⟩,⟨Z3500,(R Z6798 u68 68),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3762,(R Z7059 u75 75),(R Z162 u12 12)⟩,⟨Z1315,(R (R (R Z4781 u60 60) u72 72) u124 124),Z1315,Z1315⟩,⟨(R (R Z2081 u72 72) u103 103),Z5552,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2840,(R Z6128 u92 92),Z2840,Z2840⟩⟩,⟨⟨(R u14 Z466 14),(R Z4044 u72 72),(R Z7390 u75 75),(R u14 Z466 14)⟩,⟨(R u93 Z1494 93),Z5203,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2330 45),(R (R Z5690 u60 60) u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3024 u60 60),Z6440,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z953,(R (R Z4359 u60 60) u124 124),(R Z7691 u92 92),Z953⟩,⟨Z1734,Z5317,Z1734,Z1734⟩,⟨(R u49 Z2523 49),Z5781,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3331,Z6616,Z3331,Z3331⟩⟩,⟨⟨Z1135,Z4588,Z1135,Z1135⟩,⟨Z1943,Z5434,Z1943,Z1943⟩,⟨(R u49 Z2682 49),Z5879,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3564,(R (R Z6829 u68 68) u92 92),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,(R Z6872 u68 68),(R u65 Z22 65)⟩,⟨Z1175,(R Z4635 u103 103),Z1175,Z1175⟩,⟨Z1983,Z5469,Z1983,Z1983⟩,⟨Z2763,(R Z5998 u68 68),Z2763,Z2763⟩⟩,⟨⟨(R u14 Z262 14),Z3830,(R Z7115 u24 24),(R u14 Z262 14)⟩,⟨Z1370,(R Z4828 u72 72),Z1370,Z1370⟩,⟨Z2189,(R (R Z5584 u60 60) u124 124),Z2189,Z2189⟩,⟨Z2882,(R Z6220 u74 74),Z2882,Z2882⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4246,Z7531,(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1531 93),Z5238,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2385 45),Z5718,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6486 u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z993,Z4450,Z7785,Z993⟩,⟨Z1791,Z5363,Z1791,Z1791⟩,⟨Z2574,(R (R Z5808 u60 60) u124 124),Z2574,Z2574⟩,⟨Z3397,Z6694,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3672,(R Z6948 u92 92),(R u1 Z39 1)⟩,⟨Z1229,(R (R Z4700 u60 60) u124 124),Z1229,Z1229⟩,⟨Z2033,Z5495,Z2033,Z2033⟩,⟨Z2782,Z6048,Z2782,Z2782⟩⟩,⟨⟨Z308,Z3878,(R Z7266 u74 74),Z308⟩,⟨(R Z1412 u75 75),(R (R Z4868 u72 72) u103 103),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z5627 u103 103),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z2942,(R Z6280 u75 75),Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4293,(R Z7583 u92 92),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1581 93),Z5267,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2476 80),Z5736,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3259 u128 128),(R Z6528 u92 92),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R (R Z1040 u68 68) u92 92),Z4516,(R (R Z1040 u68 68) u92 92),(R (R Z1040 u68 68) u92 92)⟩,⟨Z1837,Z5383,Z1837,Z1837⟩,⟨(R u113 Z2612 113),(R (R (R Z5832 u60 60) u103 103) u124 124),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3462,(R (R Z6755 u68 68) u74 74),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3718,Z6993,(R u1 Z101 1)⟩,⟨(R u29 Z1261 29),(R (R Z4726 u60 60) u124 124),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2050,Z5527,Z2050,Z2050⟩,⟨Z2817,Z6082,Z2817,Z2817⟩⟩,⟨⟨Z354,(R Z4008 u72 72),(R (R Z7335 u24 24) u75 75),Z354⟩,⟨(R u29 Z1477 29),(R (R (R Z4898 u60 60) u72 72) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2317 109),Z5661,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z2996 u124 124),(R Z6407 u92 92),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z926,Z4334,(R Z7644 u24 24),Z926⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5299,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2510 113),Z5755,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u64 (R Z3289 u60 60) 64),Z6580,(R u64 (R Z3289 u60 60) 64),(R u64 (R Z3289 u60 60) 64)⟩⟩,⟨⟨Z1114,Z4548,Z1114,Z1114⟩,⟨(R u45 Z1885 45),Z5410,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2660,(R (R Z5857 u60 60) u124 124),Z2660,Z2660⟩,⟨Z3506,(R (R Z6807 u68 68) u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3767,(R Z7083 u24 24),(R Z166 u12 12)⟩,⟨Z1327,(R (R Z4791 u72 72) u103 103),Z1327,Z1327⟩,⟨(R u109 Z2115 109),(R Z5560 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u64 Z2845 64),Z6148,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z524,Z4194,Z7495,Z524⟩,⟨(R u93 Z1498 93),Z5211,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2334 45),Z5697,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3043,(R (R Z6451 u24 24) u92 92),Z3043,Z3043⟩⟩,⟨⟨Z960,Z4366,(R Z7725 u92 92),Z960⟩,⟨Z1749,(R (R Z5324 u60 60) u124 124),Z1749,Z1749⟩,⟨(R u49 Z2527 49),Z5785,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3339,Z6624,Z3339,Z3339⟩⟩,⟨⟨Z1140,Z4602,Z1140,Z1140⟩,⟨Z1954,Z5441,Z1954,Z1954⟩,⟨(R u113 Z2719 113),(R Z5954 u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3572,(R (R Z6834 u68 68) u92 92),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,(R Z6889 u24 24),(R u65 Z26 65)⟩,⟨Z1181,(R (R (R Z4640 u60 60) u103 103) u124 124),Z1181,Z1181⟩,⟨Z1990,Z5474,Z1990,Z1990⟩,⟨Z2770,(R Z6010 u68 68),Z2770,Z2770⟩⟩,⟨⟨Z283,Z3849,(R Z7126 u92 92),Z283⟩,⟨Z1381,(R (R (R Z4846 u60 60) u72 72) u124 124),Z1381,Z1381⟩,⟨(R Z2211 u44 44),Z5593,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2889,(R Z6244 u75 75),Z2889,Z2889⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4258,Z7542,(R (R Z747 u13 13) u16 16)⟩,⟨Z1553,Z5252,Z1553,Z1553⟩,⟨(R u45 Z2396 45),Z5723,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3183,(R Z6498 u92 92),Z3183,Z3183⟩⟩,⟨⟨Z1003,(R (R Z4459 u60 60) u124 124),Z7806,Z1003⟩,⟨Z1815,(R (R Z5370 u60 60) u124 124),Z1815,Z1815⟩,⟨(R u49 Z2578 49),(R (R Z5814 u60 60) u124 124),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3417,(R Z6718 u68 68),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3680,(R Z6960 u92 92),(R u1 Z44 1)⟩,⟨Z1236,Z4704,Z1236,Z1236⟩,⟨Z2037,Z5501,Z2037,Z2037⟩,⟨Z2786,(R Z6055 u24 24),Z2786,Z2786⟩⟩,⟨⟨Z320,Z3888,(R Z7312 u75 75),Z320⟩,⟨Z1424,(R Z4874 u72 72),Z1424,Z1424⟩,⟨(R u45 Z2297 45),(R (R Z5635 u60 60) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2964,Z6352,Z2964,Z2964⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4297,Z7597,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1591 93),Z5279,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2493 49),(R (R Z5740 u60 60) u124 124),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u64 Z3266 64),Z6540,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u29 Z1056 29),(R Z4523 u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u108 Z1849 108),Z5388,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2616 113),(R (R Z5840 u60 60) u124 124),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3467,(R (R Z6769 u68 68) u75 75),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3735,Z7011,(R u65 Z126 65)⟩,⟨(R u93 Z1286 93),Z4732,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2056,(R Z5534 u103 103),Z2056,Z2056⟩,⟨Z2828,Z6092,Z2828,Z2828⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4016 u72 72),(R Z7354 u75 75),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1486 93),(R (R (R Z4902 u60 60) u72 72) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2321 109),Z5670,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3012,Z6416,Z3012,Z3012⟩⟩,⟨⟨Z931,Z4349,(R Z7655 u24 24),Z931⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5303,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2514 113),(R Z5762 u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3320,Z6592,Z3320,Z3320⟩⟩,⟨⟨(R Z1119 u24 24),(R Z4558 u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1920 u103 103),Z5414,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2670,Z5864,Z2670,Z2670⟩,⟨Z3528,(R Z6813 u68 68),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z218 u13 13),Z3794,(R Z7095 u24 24),(R Z218 u13 13)⟩,⟨Z1332,(R (R (R Z4796 u60 60) u72 72) u124 124),Z1332,Z1332⟩,⟨Z2136,(R Z5564 u103 103),Z2136,Z2136⟩,⟨Z2852,(R (R Z6172 u74 74) u75 75),Z2852,Z2852⟩⟩,⟨⟨(R Z533 u12 12),Z4202,(R Z7503 u24 24),(R Z533 u12 12)⟩,⟨(R u29 Z1502 29),Z5216,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5701,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R Z3047 u124 124),(R Z6458 u24 24),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z970,Z4386,Z7739,Z970⟩,⟨Z1755,Z5335,Z1755,Z1755⟩,⟨(R u49 Z2531 49),(R Z5790 u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3355,Z6660,Z3355,Z3355⟩⟩,⟨⟨Z1145,Z4608,Z1145,Z1145⟩,⟨Z1962,(R (R Z5451 u60 60) u124 124),Z1962,Z1962⟩,⟨Z2736,(R (R Z5964 u68 68) u74 74),Z2736,Z2736⟩,⟨Z3582,(R Z6842 u68 68),Z3582,Z3582⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3591,(R Z6853 u68 68),(R u1 Z9 1)⟩,⟨Z1167,Z4618,Z1167,Z1167⟩,⟨Z1971,Z5459,Z1971,Z1971⟩,⟨Z2752,(R (R Z5982 u24 24) u68 68),Z2752,Z2752⟩⟩,⟨⟨(R u65 Z233 65),Z3811,Z7105,(R u65 Z233 65)⟩,⟨(R (R Z1357 u74 74) u92 92),(R Z4811 u72 72),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R Z2159 u44 44),(R (R Z5574 u60 60) u124 124),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2869,(R Z6196 u74 74),Z2869,Z2869⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4222 u103 103),(R Z7509 u24 24),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1507 29),(R Z5227 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2360 109),Z5711,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3105,(R Z6472 u24 24),Z3105,Z3105⟩⟩,⟨⟨Z984,(R (R Z4410 u60 60) u124 124),Z7757,Z984⟩,⟨Z1763,Z5347,Z1763,Z1763⟩,⟨(R u113 Z2552 113),Z5797,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3375,Z6676,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,Z6898,(R u65 Z31 65)⟩,⟨Z1195,(R (R Z4682 u60 60) u124 124),Z1195,Z1195⟩,⟨Z1999,Z5480,Z1999,Z1999⟩,⟨Z2775,(R Z6024 u68 68),Z2775,Z2775⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3857,Z7149,(R (R Z297 u72 72) u78 78)⟩,⟨Z1401,(R Z4857 u72 72),Z1401,Z1401⟩,⟨(R u108 Z2223 108),Z5606,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u49 Z2895 49),(R Z6258 u75 75),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4276,(R Z7570 u24 24),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1564 29),Z5259,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2421 109),(R Z5728 u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3208 u128 128),(R Z6512 u92 92),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z1019,Z4494,Z1019,Z1019⟩,⟨Z1822,Z5375,Z1822,Z1822⟩,⟨(R u49 Z2589 49),(R Z5824 u103 103),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3451,(R Z6735 u68 68),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3690,(R Z6976 u24 24),(R (R Z87 u68 68) u74 74)⟩,⟨(R Z1248 u72 72),(R (R Z4712 u60 60) u124 124),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2043,(R (R Z5506 u60 60) u124 124),Z2043,Z2043⟩,⟨Z2801,Z6064,Z2801,Z2801⟩⟩,⟨⟨Z343,(R Z3986 u72 72),(R Z7326 u75 75),Z343⟩,⟨(R u29 Z1468 29),(R (R Z4882 u72 72) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2304 45),Z5646,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2989,Z6372,Z2989,Z2989⟩⟩,⟨⟨Z906,Z4310,(R (R Z7635 u24 24) u92 92),Z906⟩,⟨Z1606,(R Z5286 u103 103),Z1606,Z1606⟩,⟨(R u49 Z2500 49),Z5745,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u64 Z3274 64),Z6556,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u93 Z1077 93),Z4538,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u108 Z1858 108),Z5398,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2644,(R (R Z5847 u60 60) u124 124),Z2644,Z2644⟩,⟨Z3495,(R (R Z6794 u24 24) u68 68),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z148,Z3758,(R (R Z7056 u24 24) u75 75),Z148⟩,⟨Z1307,(R Z4775 u72 72),Z1307,Z1307⟩,⟨(R (R Z2078 u72 72) u103 103),Z5541,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R Z2837 u103 103),(R Z6122 u24 24),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4039 u60 60) u72 72) u124 124),(R Z7366 u75 75),(R u1 Z408 1)⟩,⟨(R u93 Z1491 93),Z5198,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2326 109),(R Z5682 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3021 u60 60),Z6432,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z941,Z4355,(R Z7680 u24 24),Z941⟩,⟨Z1723,(R (R Z5310 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u113 Z2519 113),(R (R Z5776 u60 60) u124 124),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3325,Z6610,Z3325,Z3325⟩⟩,⟨⟨Z1132,(R (R Z4579 u60 60) u124 124),Z1132,Z1132⟩,⟨Z1937,(R (R Z5428 u60 60) u124 124),Z1937,Z1937⟩,⟨(R Z2678 u124 124),(R (R Z5869 u60 60) u124 124),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3540,(R (R Z6823 u24 24) u68 68),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R Z6860 u68 68),(R u65 Z19 65)⟩,⟨(R Z1172 u24 24),(R Z4630 u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1975,Z5464,Z1975,Z1975⟩,⟨Z2756,(R Z5990 u68 68),Z2756,Z2756⟩⟩,⟨⟨(R u14 Z256 14),Z3824,(R Z7110 u24 24),(R u14 Z256 14)⟩,⟨Z1362,(R (R (R Z4823 u60 60) u72 72) u124 124),Z1362,Z1362⟩,⟨(R u108 Z2174 108),Z5579,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2876,(R Z6212 u74 74),Z2876,Z2876⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z4242 u60 60) u124 124),(R Z7517 u92 92),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1527 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2382,Z5715,Z2382,Z2382⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6480 u24 24),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z989,Z4418,Z7773,Z989⟩,⟨Z1787,Z5359,Z1787,Z1787⟩,⟨(R u113 Z2556 113),(R (R Z5804 u60 60) u124 124),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3392,Z6683,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3647,(R Z6924 u75 75),(R u1 Z36 1)⟩,⟨Z1199,(R (R Z4697 u60 60) u124 124),Z1199,Z1199⟩,⟨Z2030,(R Z5486 u103 103),Z2030,Z2030⟩,⟨Z2779,(R Z6034 u74 74),Z2779,Z2779⟩⟩,⟨⟨Z302,Z3873,(R Z7207 u74 74),Z302⟩,⟨(R (R Z1409 u75 75) u92 92),(R Z4864 u72 72),(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z5617 u103 103),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u113 Z2928 113),(R Z6274 u75 75),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4282 u103 103),(R Z7578 u92 92),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1568 29),Z5263,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z5732,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3237,(R Z6520 u92 92),Z3237,Z3237⟩⟩,⟨⟨(R Z1037 u92 92),(R (R Z4504 u60 60) u124 124),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1830,Z5380,Z1830,Z1830⟩,⟨(R u113 Z2603 113),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3456,(R Z6742 u68 68),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3710,(R Z6986 u92 92),(R u1 Z91 1)⟩,⟨(R Z1253 u72 72),(R (R Z4722 u60 60) u124 124),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2047,Z5516,Z2047,Z2047⟩,⟨Z2809,Z6072,Z2809,Z2809⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z3998 u72 72),(R (R (R Z7332 u24 24) u75 75) u92 92),(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1473 29),(R (R (R Z4891 u60 60) u72 72) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2314 109),Z5652,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z2993 u124 124),(R Z6402 u24 24),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z922,Z4326,(R (R Z7640 u24 24) u92 92),Z922⟩,⟨(R u80 Z1640 80),(R Z5291 u103 103),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2507 113),(R (R Z5751 u60 60) u124 124),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u64 Z3284 64),Z6570,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨Z1101,(R (R Z4543 u60 60) u124 124),Z1101,Z1101⟩,⟨(R u45 Z1873 45),(R (R Z5405 u60 60) u124 124),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2652 u60 60),(R (R Z5854 u60 60) u124 124),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3501,(R Z6800 u68 68),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3763,(R Z7060 u75 75),(R Z163 u12 12)⟩,⟨Z1321,(R Z4783 u72 72),Z1321,Z1321⟩,⟨(R Z2082 u72 72),Z5553,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2841,Z6132,Z2841,Z2841⟩⟩,⟨⟨(R u14 Z476 14),(R Z4048 u72 72),(R Z7489 u24 24),(R u14 Z476 14)⟩,⟨(R u93 Z1495 93),(R (R Z5205 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2331 45),Z5694,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3037,Z6442,Z3037,Z3037⟩⟩,⟨⟨Z954,(R (R Z4360 u60 60) u124 124),(R Z7697 u92 92),Z954⟩,⟨Z1735,Z5318,Z1735,Z1735⟩,⟨(R u49 Z2524 49),Z5782,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3333,Z6618,Z3333,Z3333⟩⟩,⟨⟨Z1136,(R Z4589 u103 103),Z1136,Z1136⟩,⟨Z1946,(R Z5435 u103 103),Z1946,Z1946⟩,⟨(R u49 Z2694 49),(R Z5907 u24 24),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3566,(R (R Z6830 u68 68) u92 92),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3617,(R Z6876 u68 68),(R u65 Z23 65)⟩,⟨Z1178,(R Z4636 u103 103),Z1178,Z1178⟩,⟨Z1984,(R (R Z5470 u60 60) u124 124),Z1984,Z1984⟩,⟨Z2764,(R Z6000 u68 68),Z2764,Z2764⟩⟩,⟨⟨Z263,Z3833,(R Z7118 u92 92),Z263⟩,⟨Z1374,(R (R Z4830 u72 72) u103 103),Z1374,Z1374⟩,⟨Z2204,(R (R Z5585 u60 60) u124 124),Z2204,Z2204⟩,⟨Z2885,(R Z6224 u74 74),Z2885,Z2885⟩⟩,⟨⟨Z724,Z4250,Z7533,Z724⟩,⟨(R u93 Z1533 93),(R Z5239 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2386 45),Z5719,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3158,(R Z6488 u24 24),Z3158,Z3158⟩⟩,⟨⟨Z997,Z4451,Z7789,Z997⟩,⟨(R Z1812 u103 103),(R Z5365 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2575,Z5809,Z2575,Z2575⟩,⟨Z3399,Z6696,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3674,Z6951,(R u1 Z41 1)⟩,⟨Z1231,Z4701,Z1231,Z1231⟩,⟨Z2034,(R (R Z5496 u60 60) u124 124),Z2034,Z2034⟩,⟨Z2783,Z6050,Z2783,Z2783⟩⟩,⟨⟨Z309,Z3879,(R Z7285 u74 74),Z309⟩,⟨Z1414,(R Z4871 u72 72),Z1414,Z1414⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z5628 u103 103),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z2946,(R Z6284 u75 75),Z2946,Z2946⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4294,(R Z7584 u92 92),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1582 93),(R (R Z5274 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z5737,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨(R Z3260 u128 128),Z6534,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z1041 u68 68) u92 92),Z4518,(R (R Z1041 u68 68) u92 92),(R (R Z1041 u68 68) u92 92)⟩,⟨Z1845,Z5385,Z1845,Z1845⟩,⟨(R u113 Z2613 113),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3463,(R (R Z6756 u68 68) u74 74),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3719,Z7001,(R u1 Z102 1)⟩,⟨(R u29 Z1266 29),(R (R Z4727 u60 60) u124 124),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2051,(R (R Z5529 u60 60) u124 124),Z2051,Z2051⟩,⟨Z2818,Z6084,Z2818,Z2818⟩⟩,⟨⟨Z357,(R Z4009 u72 72),(R (R Z7341 u24 24) u75 75),Z357⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z4899 u72 72),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2318 109),Z5666,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z2998 u124 124),(R Z6408 u92 92),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z927,Z4336,(R Z7646 u24 24),Z927⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5300 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2511 113),Z5757,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3317,Z6582,Z3317,Z3317⟩⟩,⟨⟨(R Z1116 u24 24),Z4550,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u45 Z1886 45),Z5411,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2661,(R (R Z5860 u60 60) u124 124),Z2661,Z2661⟩,⟨Z3521,(R Z6809 u68 68),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3773,(R Z7084 u92 92),(R Z167 u12 12)⟩,⟨Z1328,(R Z4792 u72 72),Z1328,Z1328⟩,⟨(R u109 Z2116 109),(R Z5561 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2846,Z6150,Z2846,Z2846⟩⟩,⟨⟨Z525,Z4196,Z7496,Z525⟩,⟨(R u93 Z1499 93),Z5212,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2335 45),Z5698,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3044,(R (R Z6452 u24 24) u92 92),Z3044,Z3044⟩⟩,⟨⟨Z962,Z4367,Z7733,Z962⟩,⟨Z1750,Z5330,Z1750,Z1750⟩,⟨(R u49 Z2528 49),(R (R Z5786 u60 60) u124 124),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3341,Z6654,Z3341,Z3341⟩⟩,⟨⟨Z1142,Z4604,Z1142,Z1142⟩,⟨Z1956,Z5445,Z1956,Z1956⟩,⟨(R u113 Z2720 113),(R Z5956 u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3575,(R (R Z6837 u68 68) u92 92),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3633,(R Z6890 u92 92),(R u65 Z27 65)⟩,⟨Z1182,(R Z4642 u103 103),Z1182,Z1182⟩,⟨Z1994,Z5475,Z1994,Z1994⟩,⟨Z2771,(R Z6012 u68 68),Z2771,Z2771⟩⟩,⟨⟨Z292,Z3852,Z7137,Z292⟩,⟨Z1382,(R Z4850 u72 72),Z1382,Z1382⟩,⟨(R Z2212 u44 44),(R (R Z5595 u60 60) u124 124),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2890 u128 128),(R (R Z6246 u24 24) u75 75),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4260,Z7543,(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1554 29),Z5253,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2397 45),Z5724,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3202,(R Z6500 u92 92),Z3202,Z3202⟩⟩,⟨⟨Z1004,Z4466,Z7810,Z1004⟩,⟨(R Z1817 u103 103),Z5371,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2579 49),(R (R Z5815 u60 60) u124 124),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3422,(R (R Z6719 u24 24) u68 68),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3683,Z6963,(R u1 Z45 1)⟩,⟨Z1238,Z4706,Z1238,Z1238⟩,⟨Z2038,Z5502,Z2038,Z2038⟩,⟨Z2787,(R Z6056 u24 24),Z2787,Z2787⟩⟩,⟨⟨Z321,Z3889,(R (R Z7320 u24 24) u75 75),Z321⟩,⟨(R Z1434 u12 12),(R Z4875 u72 72),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u45 Z2298 45),(R (R Z5640 u60 60) u124 124),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2965,(R Z6354 u24 24),Z2965,Z2965⟩⟩,⟨⟨Z883,Z4298,Z7606,Z883⟩,⟨(R u93 Z1592 93),Z5280,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2494 49),Z5741,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u64 Z3267 64),Z6546,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4524 u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1850,Z5389,Z1850,Z1850⟩,⟨(R u113 Z2617 113),Z5843,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3488,(R (R Z6770 u68 68) u75 75),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3737,Z7029,(R u65 Z127 65)⟩,⟨(R u93 Z1287 93),(R Z4768 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2067,Z5535,Z2067,Z2067⟩,⟨Z2831,Z6094,Z2831,Z2831⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4020 u72 72) u103 103),(R Z7356 u75 75),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1487 93),(R Z4903 u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2322 109),(R Z5672 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3015,Z6420,Z3015,Z3015⟩⟩,⟨⟨Z932,Z4350,(R Z7657 u24 24),Z932⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5304 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2515 113),(R Z5764 u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3321,Z6594,Z3321,Z3321⟩⟩,⟨⟨(R Z1121 u24 24),(R Z4560 u103 103),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1924,(R (R Z5415 u60 60) u124 124),Z1924,Z1924⟩,⟨Z2673,Z5865,Z2673,Z2673⟩,⟨Z3531,(R (R (R Z6818 u24 24) u68 68) u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3795,(R Z7096 u92 92),(R u65 Z221 65)⟩,⟨Z1342,(R Z4799 u72 72),Z1342,Z1342⟩,⟨Z2145,(R Z5565 u103 103),Z2145,Z2145⟩,⟨(R u64 Z2854 64),(R Z6184 u74 74),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R Z534 u12 12),Z4206,(R Z7504 u24 24),(R Z534 u12 12)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5217,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z5702 u60 60) u124 124),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R Z3048 u124 124),(R Z6460 u24 24),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z971,(R Z4390 u103 103),Z7742,Z971⟩,⟨Z1759,(R (R Z5337 u60 60) u124 124),Z1759,Z1759⟩,⟨(R u49 Z2532 49),(R Z5791 u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3357,Z6664,Z3357,Z3357⟩⟩,⟨⟨Z1146,(R (R Z4610 u60 60) u124 124),Z1146,Z1146⟩,⟨Z1963,Z5454,Z1963,Z1963⟩,⟨Z2742,(R (R Z5968 u68 68) u75 75),Z2742,Z2742⟩,⟨Z3583,(R Z6845 u68 68),Z3583,Z3583⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38606 ok38606)
