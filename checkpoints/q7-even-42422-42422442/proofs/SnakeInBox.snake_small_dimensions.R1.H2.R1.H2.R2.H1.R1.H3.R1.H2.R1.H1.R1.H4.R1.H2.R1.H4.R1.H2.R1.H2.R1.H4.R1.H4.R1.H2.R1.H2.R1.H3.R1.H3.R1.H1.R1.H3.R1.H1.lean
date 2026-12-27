import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s20272 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139650057355316) (lf 57349) (lf 57349)) (node (lf 62125695688749) (lf 7305658325498614562824) (lf 62125695688749) (lf 62125695688749)) (node (lf 64327403610133) (lf 1062968266563715140) (lf 64327403610133) (lf 64327403610133)) (lf 16577896691)) (node (node (lf 13624270987) (lf 138550679928886) (lf 13624270987) (lf 13624270987)) (node (lf 7010591510958326464662) (lf 828739301813977100) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6510321693) (lf 2056435)) (node (node (lf 1286173) (lf 1130522262853320712) (lf 1286173) (lf 1286173)) (node (lf 4228243487) (lf 7969786154746709934100) (lf 4228243487) (lf 4228243487)) (lf 16443580645) (lf 3309861)) (node (node (lf 12416589961) (lf 1130504673351368752) (lf 12416589961) (lf 12416589961)) (node (lf 128107132035209) (lf 7674737337554715590692) (lf 128107132035209) (lf 128107132035209)) (lf 139104127639725) (lf 3309929))) (node (node (node (lf 4630618117) (lf 139654083887216) (lf 4630618117) (lf 4630618117)) (node (lf 3691421747) (lf 7674737322161552801800) (lf 3691421747) (lf 3691421747)) (node (lf 65426780905495) (lf 8781695128555888640080) (lf 65426780905495) (lf 65426780905495)) (lf 16980549845)) (node (node (lf 3154370575) (lf 138552156323916) (lf 3154370575) (lf 3154370575)) (node (lf 1515703) (lf 6051198666989325418510) (lf 1515703) (lf 1515703)) (lf 16980353181) (lf 1148555359906676926)) (node (node (lf 8191210140077751713934) (lf 738668412469018638) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575609) (lf 6789140491931134230550) (lf 12953575609) (lf 12953575609)) (lf 15638257863) (lf 3211577)) (node (node (lf 15772016811) (lf 1130537659237564472) (lf 15772016811) (lf 15772016811)) (node (lf 100344237589254090412032012) (lf 9076590809066900946982) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 8523751535) (lf 3219847))) (node (node (node (lf 2617368583) (lf 112160789856286) (lf 2617368583) (lf 2617368583)) (node (lf 64325255864341) (lf 7305550241306580729868) (lf 64325255864341) (lf 64325255864341)) (lf 1777753) (lf 16577880247)) (node (node (lf 14161436819) (lf 7527172396562072010796) (lf 14161436819) (lf 14161436819)) (node (lf 1466539) (lf 7674593210272011567118) (lf 1466539) (lf 1466539)) (lf 1843297) (lf 3285391)) (node (node (lf 11611185285) (lf 1130512368053829652) (lf 11611185285) (lf 11611185285)) (node (lf 127007083520135) (lf 972859988790247446) (lf 127007083520135) (lf 127007083520135)) (lf 16175145191) (lf 3162439)) (node (node (lf 130304007577741) (lf 1130537660177088582) (lf 130304007577741) (lf 130304007577741)) (node (lf 5033746447) (lf 1071953475719954480) (lf 5033746447) (lf 5033746447)) (lf 1144046262788341934) (lf 1671244))) (node (node (node (lf 145136138895364) (lf 105564793733166) (lf 145136138895364) (lf 145136138895364)) (node (lf 9002857885867424645268) (lf 7674584201973245181964) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 104576584825608356753915930) (lf 16443580633)) (node (node (lf 10256777044238822162438) (lf 9372026953419035902006) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953559213) (lf 8781623034677966864398) (lf 12953559213) (lf 12953559213)) (lf 1925351) (lf 3277079)) (node (node (lf 127005875364007) (lf 1130512369127571492) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166964745) (lf 7674638258362913259556) (lf 48933166964745) (lf 48933166964745)) (lf 16040943819) (lf 3391835)) (node (node (lf 91276186993368266130636814) (lf 6124949611188743929864) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 131955422757064) (lf 8560181064089500958776) (lf 131955422757064) (lf 131955422757064)) (lf 7583965233) (lf 131951999451166)))) (node (node (node (node (lf 1138821) (lf 116561118134336) (lf 1138821) (lf 1138821)) (node (lf 1369155863667154990) (lf 7969786148149640167432) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 102762974726248130400632852) (lf 1108013059601662020) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16309182643)) (node (node (lf 42334217805837) (lf 116561118134336) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653869361651826838) (lf 972854491232108556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8389369933) (lf 114852565098911132447113276)) (node (node (lf 85837127663780156267462668) (lf 1130537656016338952) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575599) (lf 972858889278619668) (lf 12953575599) (lf 12953575599)) (lf 16443547813) (lf 3260711)) (node (node (lf 828759099600830600) (lf 1130522265537675312) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8560262142083443769480) (lf 9076689887159191650340) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 139104396091597) (lf 3482023))) (node (node (node (lf 9463472261) (lf 95667980976156) (lf 9463472261) (lf 9463472261)) (node (lf 12148170899) (lf 8560226073697495678984) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881991) (lf 8781695132953935151192) (lf 122610110881991) (lf 122610110881991)) (lf 16443416757)) (node (node (lf 86871016292486) (lf 139652204838996) (lf 86871016292486) (lf 86871016292486)) (node (lf 1581241) (lf 7305586271203111387150) (lf 1581241) (lf 1581241)) (lf 778327) (lf 8523849793)) (node (node (lf 15101075613) (lf 137998239301646) (lf 15101075613) (lf 15101075613)) (node (lf 55531042086981) (lf 7969732112650693017622) (lf 55531042086981) (lf 55531042086981)) (lf 16577781959) (lf 3473723)) (node (node (lf 26941055082509) (lf 138003205521476) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062970472298815690) (lf 1044926379994939430) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 8523735087) (lf 3539325))) (node (node (node (lf 4765048839) (lf 139648580960286) (lf 4765048839) (lf 4765048839)) (node (lf 93091568025198314593337364) (lf 6051198665889813790732) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1549291054346977352) (lf 16577781975)) (node (node (lf 10182981059645083369476) (lf 8855256906177794457646) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9224227824150015983770) (lf 8781478919489890746382) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 123709890961617) (lf 3482023)) (node (node (lf 15369281669) (lf 1130494776001740822) (lf 15369281669) (lf 15369281669)) (node (lf 126457260597382) (lf 8560181045397803286550) (lf 126457260597382) (lf 126457260597382)) (lf 15638257865) (lf 3539277)) (node (node (lf 8707709976289488486564) (lf 1130537660848177232) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12322920488879407054862) (lf 8560181059691454447664) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 7584211049) (lf 1966192))) (node (node (node (lf 145140366778374) (lf 139649654702126) (lf 145140366778374) (lf 145140366778374)) (node (lf 65425170178103) (lf 9076536751577721241612) (lf 65425170178103) (lf 65425170178103)) (lf 2056413) (lf 135256306679992)) (node (node (lf 819742003734659206) (lf 9298239989218691383372) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12685058205) (lf 6493992585651732906004) (lf 12685058205) (lf 12685058205)) (lf 1876069) (lf 3440925)) (node (node (lf 11208532105) (lf 1130517866685792292) (lf 11208532105) (lf 11208532105)) (node (lf 44535120437257) (lf 828752495953510436) (lf 44535120437257) (lf 44535120437257)) (lf 68726792478797) (lf 3539291)) (node (node (lf 97318524477583) (lf 7969624018563054534664) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839167571) (lf 936857579513495620) (lf 5839167571) (lf 5839167571)) (lf 132507192074449) (lf 105564659515436)))) (node (node (node (node (lf 1204363) (lf 112163608428616) (lf 1204363) (lf 1204363)) (node (lf 16174686383) (lf 8560117987306438590472) (lf 16174686383) (lf 16174686383)) (node (lf 1098997070630109332) (lf 9076734941847163109446) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 13724936101522781798484)) (node (node (lf 112711552966797) (lf 139650862661696) (lf 112711552966797) (lf 112711552966797)) (node (lf 171527639580724) (lf 7969885229540465754124) (lf 171527639580724) (lf 171527639580724)) (lf 15101305037) (lf 1139548160517701820)) (node (node (lf 14832345229) (lf 137998105083916) (lf 14832345229) (lf 14832345229)) (node (lf 12819292319) (lf 8560181044298291658772) (lf 12819292319) (lf 12819292319)) (lf 7986815079) (lf 3457325)) (node (node (lf 1044936280432230536) (lf 1130537658700693552) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 15772262603) (lf 8781587017975575740452) (lf 15772262603) (lf 15772262603)) (lf 139104127590573) (lf 3309941))) (node (node (node (lf 11074117765) (lf 116558702215196) (lf 11074117765) (lf 11074117765)) (node (lf 1089971177462849682) (lf 8560262102494514708488) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 118211661586583) (lf 2023543)) (node (node (lf 1204243) (lf 131956428636256) (lf 1204243) (lf 1204243)) (node (lf 1548467) (lf 6789140487533087719438) (lf 1548467) (lf 1548467)) (lf 778271) (lf 8389533793)) (node (node (lf 123158188507292) (lf 1071934784021946382) (lf 123158188507292) (lf 123158188507292)) (node (lf 11953940565910847266820) (lf 7305658333195195957270) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 1908841) (lf 3408193)) (node (node (lf 90671650296583557193433100) (lf 138005084799044) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1062970472097464460) (lf 8560181054193896308774) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 132507192058031) (lf 1277980))) (node (node (node (lf 13355786375) (lf 109962706092076) (lf 13355786375) (lf 13355786375)) (node (lf 134702591025317) (lf 8781316788803793485836) (lf 134702591025317) (lf 134702591025317)) (lf 15101272279) (lf 140204310192311)) (node (node (lf 954848892909928580) (lf 8855337970971087274030) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8389140541) (lf 1044913185855406094) (lf 8389140541) (lf 8389140541)) (lf 1013431976714764496) (lf 3260681)) (node (node (lf 1324087980348203014) (lf 1130512368188047382) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 44535120453701) (lf 6789149506826970382372) (lf 44535120453701) (lf 44535120453701)) (lf 16175145161) (lf 3408215)) (node (node (lf 1433647) (lf 1130534363923857512) (lf 1433647) (lf 1433647)) (node (lf 6510223437) (lf 8781623053369664536624) (lf 6510223437) (lf 6510223437)) (lf 62129856716849) (lf 109961632350236))) (node (node (node (lf 109960357789828) (lf 131953475846196) (lf 109960357789828) (lf 109960357789828)) (node (lf 65424633159703) (lf 8560036924712169029644) (lf 65424633159703) (lf 65424633159703)) (lf 1826971) (lf 134155989614776)) (node (node (lf 963870386419851398) (lf 1130484879457419272) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16980091037) (lf 7674584206371291693076) (lf 16980091037) (lf 16980091037)) (lf 7047258149) (lf 3408159)) (node (node (lf 12416508041) (lf 1130512369261789222) (lf 12416508041) (lf 12416508041)) (node (lf 57730333810761) (lf 8560118002699601379364) (lf 57730333810761) (lf 57730333810761)) (lf 62129722466349) (lf 3514795)) (node (node (lf 131403384938639) (lf 8781316786604770230280) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309215443) (lf 1098987168514752580) (lf 16309215443) (lf 16309215443)) (lf 1085498367919587536) (lf 100067235512366)))) (node (node (node (node (lf 1409359877) (lf 138552156323916) (lf 1409359877) (lf 1409359877)) (node (lf 132504104607917) (lf 1044909887320522760) (lf 132504104607917) (lf 132504104607917)) (node (lf 65426915254343) (lf 8781695123058330501190) (lf 65426915254343) (lf 65426915254343)) (lf 16443662549)) (node (node (lf 918828892453707914) (lf 139651399532616) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12416639157) (lf 8560262104693537964044) (lf 12416639157) (lf 12416639157)) (lf 16980353237) (lf 115457101795695841518534718)) (node (node (lf 10551960982613777399822) (lf 1130531059214909452) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325151) (lf 8781623037976501747732) (lf 17114325151) (lf 17114325151)) (lf 7986798663) (lf 3244337)) (node (node (lf 11745468587) (lf 1130517868027969592) (lf 11745468587) (lf 11745468587)) (node (lf 44535388921925) (lf 8781623046772594769956) (lf 44535388921925) (lf 44535388921925)) (lf 9298240007368015970476) (lf 3309943))) (node (node (node (lf 1543577607) (lf 94568603549726) (lf 1543577607) (lf 1543577607)) (node (lf 64324987412517) (lf 9076842994153359736840) (lf 64324987412517) (lf 64324987412517)) (lf 9076798002144061571222) (lf 13798732086116386390070)) (node (node (lf 12013707411) (lf 139654889193596) (lf 12013707411) (lf 12013707411)) (node (lf 1564851) (lf 7969732108252646506510) (lf 1564851) (lf 1564851)) (lf 15101321375) (lf 3162371)) (node (node (lf 1315106070263595045) (lf 1130538755930636302) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 56630687899719) (lf 7969786155846221561878) (lf 56630687899719) (lf 56630687899719)) (lf 13282160193960349040712) (lf 3195205)) (node (node (lf 97318390292621) (lf 1044943975603830854) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449747527) (lf 891809487940780080) (lf 7449747527) (lf 7449747527)) (lf 1144046262788374758) (lf 1474612))) (node (node (node (lf 11208417415) (lf 131952938975276) (lf 11208417415) (lf 11208417415)) (node (lf 6936804533563976614036) (lf 8559964867118130970636) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 15101272265) (lf 16577896633)) (node (node (lf 1237015) (lf 9298059833138968330294) (lf 1237015) (lf 1237015)) (node (lf 4094009373) (lf 8560226076996030562318) (lf 4094009373) (lf 4094009373)) (lf 1594336947366314084) (lf 3244303)) (node (node (lf 12282355879) (lf 1130533258909286422) (lf 12282355879) (lf 12282355879)) (node (lf 48933703852103) (lf 7969741127546529169444) (lf 48933703852103) (lf 48933703852103)) (lf 7449976939) (lf 3277145)) (node (node (lf 61026184060943) (lf 1130537662727225452) (lf 61026184060943) (lf 61026184060943)) (node (lf 123709085556937) (lf 972878680487919672) (lf 123709085556937) (lf 123709085556937)) (lf 62129722499121) (lf 138548935098396))) (node (node (node (lf 9597722763) (lf 112162400469046) (lf 9597722763) (lf 9597722763)) (node (lf 100617327796375) (lf 7969786150348663422988) (lf 100617327796375) (lf 100617327796375)) (lf 9224371956932425629850) (lf 1007731)) (node (node (lf 221203) (lf 1130504670667014152) (lf 221203) (lf 221203)) (node (lf 4362592303) (lf 9076536755975767752724) (lf 4362592303) (lf 4362592303)) (lf 7852564549) (lf 3522847)) (node (node (lf 15637815461) (lf 1130533259983028262) (lf 15637815461) (lf 15637815461)) (node (lf 119311039013063) (lf 972867685371641892) (lf 119311039013063) (lf 119311039013063)) (lf 139104396091627) (lf 3178857)) (node (node (lf 8781505959783715651726) (lf 7674521149379438624776) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48933972369477) (lf 1071971067906097220) (lf 48933972369477) (lf 48933972369477)) (lf 1085498367650955440) (lf 131953073193006))))) (node (node (node (node (node (lf 155653) (lf 139650191573046) (lf 155653) (lf 155653)) (node (lf 62126769446959) (lf 7674593206973476683784) (lf 62126769446959) (lf 62126769446959)) (node (lf 51132995510293) (lf 1062977062656868420) (lf 51132995510293) (lf 51132995510293)) (lf 16443662515)) (node (node (lf 13624500363) (lf 139650191573046) (lf 13624500363) (lf 13624500363)) (node (lf 9076653869361651925158) (lf 8560117989505461846028) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6241820749) (lf 2056427)) (node (node (lf 10478164980977407000588) (lf 1130531058946473992) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8523341871) (lf 8781442893991406600212) (lf 8523341871) (lf 8523341871)) (lf 15638241445) (lf 3162407)) (node (node (lf 15637881009) (lf 138000521003056) (lf 15637881009) (lf 15637881009)) (node (lf 1044953874766045382) (lf 7969885242734605287460) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 139104396091621) (lf 3342697))) (node (node (node (lf 2483200005) (lf 139654889193596) (lf 2483200005) (lf 2483200005)) (node (lf 7717953587) (lf 7969885227341442498568) (lf 7717953587) (lf 7717953587)) (node (lf 103366625961301253300994070) (lf 9003056057440805912656) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 16980549813)) (node (node (lf 9961448981879698046982) (lf 139651667968076) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12953526453) (lf 7674512145478718750734) (lf 12953526453) (lf 12953526453)) (lf 6510338135) (lf 9408965512754617893054)) (node (node (lf 12953313437) (lf 1130494775464869902) (lf 12953313437) (lf 12953313437)) (node (lf 12953575601) (lf 738672806824542230) (lf 12953575601) (lf 12953575601)) (lf 16577847527) (lf 3277113)) (node (node (lf 1053937981860438154) (lf 1130538758749208632) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 100344827939109294114947084) (lf 891803990382641190) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 69826572574767) (lf 3391869))) (node (node (node (lf 4764852231) (lf 116558836432926) (lf 4764852231) (lf 4764852231)) (node (lf 64324987297813) (lf 7969633027961332547596) (lf 64324987297813) (lf 64324987297813)) (lf 53332287348821) (lf 17114783975)) (node (node (lf 1220629) (lf 7084369475098456277038) (lf 1220629) (lf 1220629)) (node (lf 2056371) (lf 8707655914397899292686) (lf 2056371) (lf 2056371)) (lf 6510288977) (lf 3293443)) (node (node (lf 15369347237) (lf 1130517865612050452) (lf 15369347237) (lf 15369347237)) (node (lf 127008023044231) (lf 1044917583901917206) (lf 127008023044231) (lf 127008023044231)) (lf 16175145191) (lf 3260743)) (node (node (lf 103915460010125) (lf 1130538759688732742) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375923727) (lf 1107982273275789360) (lf 6375923727) (lf 6375923727)) (lf 1144045712696983726) (lf 1736788))) (node (node (node (lf 1188989884648439812) (lf 112161863598126) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1499191) (lf 7969732107153134878732) (lf 1499191) (lf 1499191)) (lf 1827037) (lf 16443449529)) (node (node (lf 118208171532435) (lf 9372080996614564446262) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953559197) (lf 8781695092272004923406) (lf 12953559197) (lf 12953559197)) (lf 1990887) (lf 3326231)) (node (node (lf 1035927981531652230) (lf 936838887815544859) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729259986953) (lf 7969786163542802956324) (lf 57729259986953) (lf 57729259986953)) (lf 16040943787) (lf 3440987)) (node (node (lf 91277957943850287122169870) (lf 6493884492663606050824) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131956429430988) (lf 8560226100085774745656) (lf 131956429430988) (lf 131956429430988)) (lf 132507192107241) (lf 138549069316126)))) (node (node (node (node (lf 1204357) (lf 131954281152576) (lf 1204357) (lf 1204357)) (node (lf 11879702701) (lf 8560081958509419560968) (lf 11879702701) (lf 11879702701)) (node (lf 134704470319253) (lf 7969930297422576746566) (lf 134704470319253) (lf 134704470319253)) (lf 9224480056519836713138)) (node (node (lf 95118293049483) (lf 117660629778496) (lf 95118293049483) (lf 95118293049483)) (node (lf 1515577) (lf 1044912086343778316) (lf 1515577) (lf 1515577)) (lf 6241755165) (lf 1139548161054703836)) (node (node (lf 10537312397) (lf 1130538755527983112) (lf 10537312397) (lf 10537312397)) (node (lf 12953575583) (lf 1044916484390289428) (lf 12953575583) (lf 12953575583)) (lf 1099008067021611172) (lf 3309863)) (node (node (lf 1044936280432230564) (lf 1130531061630828592) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1044953874766045320) (lf 7969930278730879074340) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 139104396091565) (lf 3424627))) (node (node (node (lf 10000343173) (lf 100066027552796) (lf 10000343173) (lf 10000343173)) (node (lf 16308936883) (lf 8781587002582412951560) (lf 16308936883) (lf 16308936883)) (node (lf 135804250415303) (lf 9076843038133824847960) (lf 135804250415303) (lf 135804250415303)) (lf 139104664461525)) (node (node (lf 95667109314694) (lf 131955757547606) (lf 95667109314694) (lf 95667109314694)) (node (lf 417835) (lf 7674521152677973508110) (lf 417835) (lf 417835)) (lf 8523604055) (lf 8523751521)) (node (node (lf 12886196380) (lf 1130512367651176462) (lf 12886196380) (lf 12886196380)) (node (lf 11953940565911115726917) (lf 8560027923010472411158) (lf 11953940565911115726917) (lf 11953940565911115726917)) (lf 16577781927) (lf 3506491)) (node (node (lf 59926672416805) (lf 138004279394372) (lf 59926672416805) (lf 59926672416805)) (node (lf 990906280989769868) (lf 1071947978161815590) (lf 990906280989769868) (lf 990906280989769868)) (lf 140203907735787) (lf 3383707))) (node (node (node (lf 9597689991) (lf 95669054717996) (lf 9597689991) (lf 9597689991)) (node (lf 101716973740181) (lf 6493920523659648335884) (lf 101716973740181) (lf 101716973740181)) (lf 1549291054346960968) (lf 16577781943)) (node (node (lf 99516339626117) (lf 9297978763947629002798) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362575925) (lf 891790796243107854) (lf 4362575925) (lf 4362575925)) (lf 15101305049) (lf 3178761)) (node (node (lf 125906229502117) (lf 1130500273559961622) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575462789254) (lf 8560226081394077073430) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16175145189) (lf 3457359)) (node (node (lf 8707655931444491223180) (lf 1130531064315183192) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12322920488879004368910) (lf 8781541988576371720240) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 62129856913457) (lf 2064508))) (node (node (node (lf 145140366778372) (lf 100067638165556) (lf 145140366778372) (lf 145140366778372)) (node (lf 31339772698647) (lf 6494001588452941152268) (lf 31339772698647) (lf 31339772698647)) (lf 1827027) (lf 135256306548920)) (node (node (lf 963857191810515078) (lf 137997836312584) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16980091061) (lf 6789140490831622602772) (lf 16980091061) (lf 16980091061)) (lf 7315726437) (lf 3473693)) (node (node (lf 15637733541) (lf 1130500274633703462) (lf 15637733541) (lf 15637733541)) (node (lf 57730333745221) (lf 7305739405685070168100) (lf 57730333745221) (lf 57730333745221)) (lf 68726792478765) (lf 3318163)) (node (node (lf 131403519221927) (lf 8559919828922833928200) (lf 131403519221927) (lf 131403519221927)) (node (lf 7718232147) (lf 972886377069330500) (lf 7718232147) (lf 7718232147)) (lf 132507192074417) (lf 109962706092076)))) (node (node (node (node (lf 80273610948740) (lf 116561655005256) (lf 80273610948740) (lf 80273610948740)) (node (lf 132504104607919) (lf 891787497708224520) (lf 132504104607919) (lf 132504104607919)) (node (lf 1098999269653364884) (lf 8560262136579375169606) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 13724904574675183108148)) (node (node (lf 774704907278172292) (lf 112163608428616) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 171528109367350) (lf 8560181039900245147660) (lf 171528109367350) (lf 171528109367350)) (lf 16980386013) (lf 9335178535360133824700)) (node (node (lf 8117414155484147122316) (lf 1130512367516958732) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114325175) (lf 8560226080294565445652) (lf 17114325175) (lf 17114325175)) (lf 7047274567) (lf 3457327)) (node (node (lf 1044936280432214152) (lf 1130538758212337712) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 13758980235) (lf 9002947946860493013028) (lf 13758980235) (lf 13758980235)) (lf 139104127393965) (lf 3162487))) (node (node (node (lf 11074183301) (lf 131951865233436) (lf 11074183301) (lf 11074183301)) (node (lf 1482805) (lf 8781623031379431981064) (lf 1482805) (lf 1482805)) (lf 135804116066455) (lf 65428660084791)) (node (node (lf 1543675923) (lf 138553498501216) (lf 1543675923) (lf 1543675923)) (node (lf 1548459) (lf 738668408778031118) (lf 1548459) (lf 1548459)) (lf 8523603999) (lf 8389533761)) (node (node (lf 15033958558) (lf 1071941932995690510) (lf 15033958558) (lf 15033958558)) (node (lf 11953940565911115702276) (lf 6789194535126662774806) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 62129454243913) (lf 3506497)) (node (node (lf 90673421238059478307651620) (lf 138005219033156) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062970472298815628) (lf 8560262118987189125158) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 140203907735727) (lf 1294366))) (node (node (node (lf 10134610055) (lf 112161729380396) (lf 10134610055) (lf 10134610055)) (node (lf 134702591025301) (lf 6051207673089068548108) (lf 134702591025301) (lf 134702591025301)) (lf 14564384969) (lf 9372058511608756486326)) (node (node (lf 954862087519248530) (lf 9371846805035894243374) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4094074925) (lf 7674737325460087685134) (lf 4094074925) (lf 4094074925)) (lf 843877) (lf 3293449)) (node (node (lf 1324114369164197927) (lf 1130517865746268182) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 48933166964805) (lf 747687702660694052) (lf 48933166964805) (lf 48933166964805)) (lf 1974505) (lf 3424599)) (node (node (lf 26941189349415) (lf 1130537662458789992) (lf 26941189349415) (lf 26941189349415)) (node (lf 7583965261) (lf 9076770958549554233392) (lf 7583965261) (lf 7583965261)) (lf 7584194665) (lf 112160655638556))) (node (node (node (lf 1138699) (lf 138550545711156) (lf 1138699) (lf 1138699)) (node (lf 93696104730989123407855638) (lf 8707610877302113878028) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1728715) (lf 2056315)) (node (node (lf 7896026205551422750854) (lf 1130485978969063432) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9298023808193998979228) (lf 7969732111551181389844) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 7852630117) (lf 3440927)) (node (node (lf 15637733513) (lf 1130517866820010022) (lf 15637733513) (lf 15637733513)) (node (lf 48933703852041) (lf 9076626836764408348708) (lf 48933703852041) (lf 48933703852041)) (lf 59930162339885) (lf 3162467)) (node (node (lf 7010555477762724118670) (lf 6124994647185017716744) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430134419) (lf 1107994367903711300) (lf 14430134419) (lf 14430134419)) (lf 1085498367919587504) (lf 105564793733166)))) (node (node (node (node (lf 2483101701) (lf 139651667968076) (lf 2483101701) (lf 2483101701)) (node (lf 16174817457) (lf 1071931485487398920) (lf 16174817457) (lf 16174817457)) (node (lf 48934106488855) (lf 9003056051943247773766) (lf 48934106488855) (lf 48934106488855)) (lf 16443662517)) (node (node (lf 918828892453707908) (lf 116561923440716) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12416639157) (lf 8707836057283482812428) (lf 12416639157) (lf 12416639157)) (lf 14832803997) (lf 1148555360443678942)) (node (node (lf 86441664369572064459407374) (lf 1062926485121359884) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1581121) (lf 8781695095570539806740) (lf 1581121) (lf 1581121)) (lf 7986798631) (lf 3424565)) (node (node (lf 11611234443) (lf 1130531062167699512) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162629) (lf 9076770951952484466724) (lf 59928820162629) (lf 59928820162629)) (lf 9298226494919463764140) (lf 3342711))) (node (node (node (lf 2617319431) (lf 95668115193886) (lf 2617319431) (lf 2617319431)) (node (lf 33538930286613) (lf 5534662810227242549260) (lf 33538930286613) (lf 33538930286613)) (lf 9076770979996205891734) (lf 13798700558169410289718)) (node (node (lf 14161191059) (lf 7379472334386467536924) (lf 14161191059) (lf 14161191059)) (node (lf 1564843) (lf 8560027918612425900046) (lf 1564843) (lf 1564843)) (lf 17114587351) (lf 3187075)) (node (node (lf 1315106069726666756) (lf 1130494775867523092) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 47833655336967) (lf 9076590800270807924758) (lf 47833655336967) (lf 47833655336967)) (lf 1621353597059760200) (lf 3260741)) (node (node (lf 97318390243469) (lf 1130531063107223622) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436399631) (lf 936845484885573680) (lf 5436399631) (lf 5436399631)) (lf 9372026984762366017710) (lf 1490998))) (node (node (node (lf 13355901063) (lf 138550008840236) (lf 13355901063) (lf 13355901063)) (node (lf 9002857885867424759972) (lf 6125057699778824273932) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1008925627905638600) (lf 16577798361)) (node (node (lf 47832446984211) (lf 9371846809433940754486) (lf 47832446984211) (lf 47832446984211)) (node (lf 8389107757) (lf 8781587005880947834894) (lf 8389107757) (lf 8389107757)) (lf 1892581) (lf 3522835)) (node (node (lf 15503581351) (lf 1130534358420930582) (lf 15503581351) (lf 15503581351)) (node (lf 57729796874311) (lf 8781397866791225835556) (lf 57729796874311) (lf 57729796874311)) (lf 16040960235) (lf 3293529)) (node (node (lf 61026049810471) (lf 5239505895649074839560) (lf 61026049810471) (lf 61026049810471)) (node (lf 132506252353741) (lf 1044936275599589432) (lf 132506252353741) (lf 132506252353741)) (lf 7584161873) (lf 139648446742556))) (node (node (node (lf 11476770955) (lf 116560447045686) (lf 11476770955) (lf 11476770955)) (node (lf 135801968418967) (lf 8560081960708442816524) (lf 135801968418967) (lf 135801968418967)) (lf 6510321749) (lf 1007723)) (node (node (lf 1286299) (lf 137997836648456) (lf 1286299) (lf 1286299)) (node (lf 4362592287) (lf 8781397857995132813332) (lf 4362592287) (lf 4362592287)) (lf 7852564517) (lf 3178789)) (node (node (lf 12416491657) (lf 1130534359494672422) (lf 12416491657) (lf 12416491657)) (node (lf 114912455614601) (lf 1044925280483311652) (lf 114912455614601) (lf 114912455614601)) (lf 132507057873101) (lf 3211625)) (node (node (lf 8781505959783715618958) (lf 8559964864919107715080) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 46734814781461) (lf 1098992666072973380) (lf 46734814781461) (lf 46734814781461)) (lf 1085497268139327664) (lf 138550143057966))))) (node (node (node (node (node (lf 1161938600137375748) (lf 109964048269376) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 62126769446957) (lf 792708305771692040) (lf 62126769446957) (lf 62126769446957)) (node (lf 64327135043605) (lf 1071984262045827140) (lf 64327135043605) (lf 64327135043605)) (lf 16577880275)) (node (node (lf 1155085) (lf 109964048269376) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651925142) (lf 8707691942095406694412) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8389369941) (lf 2072701)) (node (node (lf 10478164998020038606868) (lf 1130533257969762312) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8523341855) (lf 891794094777991188) (lf 8523341855) (lf 8523341855)) (lf 16443613413) (lf 3211559)) (node (node (lf 15637815433) (lf 1130512369932877872) (lf 15637815433) (lf 15637815433)) (node (lf 1044949476249747592) (lf 8560181053094384680996) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 132507057823949) (lf 3195245))) (node (node (node (lf 4630683653) (lf 86871887822876) (lf 4630683653) (lf 4630683653)) (node (lf 3691405331) (lf 8560181037701221892104) (lf 3691405331) (lf 3691405331)) (node (lf 103367511432038939215151126) (lf 9076843033735778336848) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16443547861)) (node (node (lf 96217938911371) (lf 131955623329876) (lf 96217938911371) (lf 96217938911371)) (node (lf 12953526453) (lf 8781316789903305113614) (lf 12953526453) (lf 12953526453)) (lf 794719) (lf 8523849841)) (node (node (lf 15100797085) (lf 1130500273023090702) (lf 15100797085) (lf 15100797085)) (node (lf 869299194305118384) (lf 7305649325995941199894) (lf 869299194305118384) (lf 869299194305118384)) (lf 16040911047) (lf 3359035)) (node (node (lf 1417261) (lf 138001997414468) (lf 1417261) (lf 1417261)) (node (lf 130306155323595) (lf 936839987327434790) (lf 130306155323595) (lf 130306155323595)) (lf 7584210991) (lf 3416479))) (node (node (node (lf 2617434119) (lf 131951999451166) (lf 2617434119) (lf 2617434119)) (node (lf 93089501971846011145191444) (lf 8559928838321111941132) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 48934106603593) (lf 17114783959)) (node (node (lf 46732801122323) (lf 7379517380278345973806) (lf 46732801122323) (lf 46732801122323)) (node (lf 2056363) (lf 9002803819577788989454) (lf 2056363) (lf 2056363)) (lf 12986944728738600517712) (lf 3318163)) (node (node (lf 12148056197) (lf 1130531059751780372) (lf 12148056197) (lf 12148056197)) (node (lf 126458200129735) (lf 7674737329858134196246) (lf 126458200129735) (lf 126458200129735)) (lf 15638257865) (lf 3293511)) (node (node (lf 130303739076749) (lf 1130531063778312272) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449665551) (lf 7674737344151785357360) (lf 7449665551) (lf 7449665551)) (lf 1974385) (lf 1753174))) (node (node (node (lf 1188989884648439812) (lf 131953073193006) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 31339772796967) (lf 8560027917512914272268) (lf 31339772796967) (lf 31339772796967)) (lf 1810643) (lf 15638143161)) (node (node (lf 118208171532423) (lf 9298239982621621616704) (lf 118208171532423) (lf 118208171532423)) (node (lf 16980123837) (lf 6493929535256949604372) (lf 16980123837) (lf 16980123837)) (lf 1990891) (lf 3375389)) (node (node (lf 11879637157) (lf 936838892849070116) (lf 11879637157) (lf 11879637157)) (node (lf 48933703852101) (lf 9002803831672416895012) (lf 48933703852101) (lf 48933703852101)) (lf 9224444023324234301610) (lf 3473755)) (node (node (lf 97318524510375) (lf 630578719186059272) (lf 97318524510375) (lf 97318524510375)) (node (lf 131956429430984) (lf 8560262128882793775160) (lf 131956429430984) (lf 131956429430984)) (lf 132507192107217) (lf 139648580960286)))) (node (node (node (node (lf 1138823) (lf 138551351017536) (lf 1138823) (lf 1138823)) (node (lf 106114751783085) (lf 828737102790721544) (lf 106114751783085) (lf 106114751783085)) (node (lf 134704738771093) (lf 8560226107782356140102) (lf 134704738771093) (lf 134704738771093)) (lf 2007157)) (node (node (lf 95118293049477) (lf 131954281152576) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737953558581) (lf 1062926485121695756) (lf 35737953558581) (lf 35737953558581)) (lf 8389369885) (lf 1139548161054703804)) (node (node (lf 12684861589) (lf 1130494775330652172) (lf 12684861589) (lf 12684861589)) (node (lf 17114341567) (lf 7674737328758622568468) (lf 17114341567) (lf 17114341567)) (lf 1892455) (lf 3326247)) (node (node (lf 1044931881714614408) (lf 1130533260654116912) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1663051) (lf 8560226089090658467876) (lf 1663051) (lf 1663051)) (lf 132507057627309) (lf 3195253))) (node (node (node (lf 11074084997) (lf 105563585773596) (lf 11074084997) (lf 11074084997)) (node (lf 12282388627) (lf 9002947931467330224136) (lf 12282388627) (lf 12282388627)) (lf 119311441649815) (lf 139104664330421)) (node (node (lf 95668115988618) (lf 138552827412566) (lf 95668115988618) (lf 95668115988618)) (node (lf 94905178124558540946620442) (lf 6125057700878335901710) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 6376054815) (lf 8523751489)) (node (node (lf 15033680028) (lf 1130522263255973902) (lf 15033680028) (lf 15033680028)) (node (lf 11953868503918762827780) (lf 9076536757075279380502) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 15503777959) (lf 3350935)) (node (node (lf 59927477755949) (lf 138004547862596) (lf 59927477755949) (lf 59927477755949)) (node (lf 1062963875027697804) (lf 7674737338654227218470) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 132507192090799) (lf 3473791))) (node (node (node (lf 10134560903) (lf 98967589650476) (lf 10134560903) (lf 10134560903)) (node (lf 134702322573461) (lf 7305577262904345001996) (lf 134702322573461) (lf 134702322573461)) (lf 123709622509781) (lf 140204310421719)) (node (node (lf 117110136348821) (lf 9371765740242601426990) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362575917) (lf 936826793187901454) (lf 4362575917) (lf 4362575917)) (lf 15101305041) (lf 3211529)) (node (node (lf 1026919682631049348) (lf 1130504671606538262) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 126458200121478) (lf 8560262110191096102934) (lf 126458200121478) (lf 126458200121478)) (lf 15638241481) (lf 3424597)) (node (node (lf 8707709976289488486540) (lf 1130538760896692312) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 9076689893756261417008) (lf 1712209) (lf 1712209)) (lf 7584211025) (lf 2080894))) (node (node (node (lf 13490004103) (lf 105565196386356) (lf 13490004103) (lf 13490004103)) (node (lf 65424767508519) (lf 7305658327697637818380) (lf 65424767508519) (lf 65424767508519)) (lf 1827019) (lf 1108019664322756792)) (node (node (lf 963870386419851410) (lf 1130480481410842632) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12684992669) (lf 738671707312914452) (lf 12684992669) (lf 12684992669)) (lf 7852597349) (lf 3522845)) (node (node (lf 12416589991) (lf 1130504672680280102) (lf 12416589991) (lf 12416589991)) (node (lf 48933166948361) (lf 7674674287159932289060) (lf 48933166948361) (lf 48933166948361)) (lf 59930564993069) (lf 3375457)) (node (node (lf 131403519221903) (lf 8707493781512778776584) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430150867) (lf 1044943972181000260) (lf 14430150867) (lf 14430150867)) (lf 132507191877809) (lf 112161729380396)))) (node (node (node (node (lf 1089541) (lf 138551887888456) (lf 1089541) (lf 1089541)) (node (lf 12953460909) (lf 936823494653018120) (lf 12953460909) (lf 12953460909)) (node (lf 1098999269854716052) (lf 8707836089169320017990) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 13724936101521842143284)) (node (node (lf 918820095354028164) (lf 117661166649416) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 171528109367348) (lf 8707754992490189996044) (lf 171528109367348) (lf 171528109367348)) (lf 15101304989) (lf 2089087)) (node (node (lf 1302559) (lf 936825693675937804) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 8781587009179482718228) (lf 12819226783) (lf 12819226783)) (lf 7047274535) (lf 3506479)) (node (node (lf 3154485291) (lf 138001057873976) (lf 3154485291) (lf 3154485291)) (node (lf 128656552321162) (lf 9076734923155465437220) (lf 128656552321162) (lf 128656552321162)) (lf 9298240007368016167084) (lf 3252619))) (node (node (node (lf 1105927) (lf 138548935098396) (lf 1105927) (lf 1105927)) (node (lf 31339638579237) (lf 8781695088973470040072) (lf 31339638579237) (lf 31339638579237)) (lf 9076798002144061571270) (lf 69826975031351)) (node (node (lf 82814444134824463330082835) (lf 138554572243056) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1548443) (lf 7305649321597894688782) (lf 1548443) (lf 1548443)) (lf 15101321431) (lf 8389402689)) (node (node (lf 15033958556) (lf 1130534357884059662) (lf 15033958556) (lf 15033958556)) (node (lf 1630279) (lf 792716002353086486) (lf 1630279) (lf 1630279)) (lf 13282160193960349040712) (lf 3547567)) (node (node (lf 90673421238059478307651596) (lf 1130517868967493702) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436432455) (lf 8781623047872106397734) (lf 5436432455) (lf 5436432455)) (lf 140203773485231) (lf 1409068))) (node (node (node (lf 11208351879) (lf 116559775957036) (lf 11208351879) (lf 11208351879)) (node (lf 134702859460773) (lf 6124994649384040972300) (lf 134702859460773) (lf 134702859460773)) (lf 15101272277) (lf 16577896681)) (node (node (lf 954862087049461892) (lf 7822338320538517733428) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4094074909) (lf 7969885230639977381902) (lf 4094074909) (lf 4094074909)) (lf 942181) (lf 3326217)) (node (node (lf 1324114368627269638) (lf 1130522263792844822) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 57729259987013) (lf 7305658340891777351716) (lf 57729259987013) (lf 57729259987013)) (lf 16175145161) (lf 3178841)) (node (node (lf 26941189316623) (lf 1130538761970434152) (lf 26941189316623) (lf 26941189316623)) (node (lf 7584096337) (lf 891813885987291192) (lf 7584096337) (lf 7584096337)) (lf 62129722695761) (lf 116558702215196))) (node (node (node (lf 1006739467) (lf 139650057355316) (lf 1006739467) (lf 1006739467)) (node (lf 101717107859607) (lf 792710504794947596) (lf 101717107859607) (lf 101717107859607)) (lf 2056403) (lf 1024123)) (node (node (lf 237595) (lf 1130494775062216712) (lf 237595) (lf 237595)) (node (lf 1564735) (lf 8560027921910960783380) (lf 1564735) (lf 1564735)) (lf 7315693637) (lf 3473695)) (node (node (lf 12416589989) (lf 1130522264866586662) (lf 12416589989) (lf 12416589989)) (node (lf 57729796874249) (lf 891802890871013412) (lf 57729796874249) (lf 57729796874249)) (lf 68726792233005) (lf 3195235)) (node (node (lf 8781505959783715651750) (lf 675614715459846152) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1089988771796639890) (lf 972891874627551300) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 8892402629997261095088) (lf 109962840309806)))) (node (node (node (node (lf 4630585349) (lf 139652204838996) (lf 4630585349) (lf 4630585349)) (node (lf 1080969475564880044) (lf 1098953083654275080) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 65426915254295) (lf 9076843028238220197958) (lf 65426915254295) (lf 65426915254295)) (lf 139104664576213)) (node (node (lf 25840603750411) (lf 117661435084876) (lf 25840603750411) (lf 25840603750411)) (node (lf 12953526455) (lf 8707908114877520871436) (lf 12953526455) (lf 12953526455)) (lf 16980353229) (lf 1148555360443678910)) (node (node (lf 10671546511) (lf 1130485979371716622) (lf 10671546511) (lf 10671546511)) (node (lf 4362543153) (lf 6125057705276382412822) (lf 4362543153) (lf 4362543153)) (lf 6912794663) (lf 3359031)) (node (node (lf 15772000427) (lf 1130533261190987832) (lf 15772000427) (lf 15772000427)) (node (lf 44535388872717) (lf 8781695104366632828964) (lf 44535388872717) (lf 44535388872717)) (lf 9298240007367613317292) (lf 3449251))) (node (node (node (lf 4764803079) (lf 98966650126366) (lf 4764803079) (lf 4764803079)) (node (lf 31339638464533) (lf 6051171644292049518604) (lf 31339638464533) (lf 31339638464533)) (lf 9076798002144061472918) (lf 17114783987)) (node (node (lf 12013723795) (lf 9297978755151535980574) (lf 12013723795) (lf 12013723795)) (node (lf 1564827) (lf 9002749776382260445198) (lf 1564827) (lf 1564827)) (lf 14967038111) (lf 3195139)) (node (node (lf 1315106070263537668) (lf 1130500273425743892) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 12027736550504451858438) (lf 891795194289618966) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 1621357445551800392) (lf 3293509)) (node (node (lf 130304007577765) (lf 1130533262130511942) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449747471) (lf 972874282441408560) (lf 7449747471) (lf 7449747471)) (lf 1080995317913796782) (lf 1572928))) (node (node (node (lf 13356032135) (lf 139649520484396) (lf 13356032135) (lf 13356032135)) (node (lf 9002857885867424759956) (lf 738667309266403340) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 761931) (lf 16577798329)) (node (node (lf 47832447049751) (lf 8855355989767643299894) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107741) (lf 9002947934765865107470) (lf 8389107741) (lf 8389107741)) (lf 1925349) (lf 3277077)) (node (node (lf 15503646887) (lf 1130537656955863062) (lf 15503646887) (lf 15503646887)) (node (lf 44535120453641) (lf 792723698934480932) (lf 44535120453641) (lf 44535120453641)) (lf 15906726091) (lf 3342681)) (node (node (lf 61027123585063) (lf 5460866824533992112136) (lf 61027123585063) (lf 61027123585063)) (node (lf 132506252353737) (lf 7674737348549831868472) (lf 132506252353737) (lf 132506252353737)) (lf 7584161841) (lf 105563719991326))) (node (node (node (lf 13624254603) (lf 117659958689846) (lf 13624254603) (lf 13624254603)) (node (lf 105015642742935) (lf 8707655913298387664908) (lf 105015642742935) (lf 105015642742935)) (lf 6510321741) (lf 2072827)) (node (node (lf 1302683) (lf 1130512367248523272) (lf 1302683) (lf 1302683)) (node (lf 4228309023) (lf 7305703368091958116372) (lf 4228309023) (lf 4228309023)) (lf 6778560549) (lf 3195173)) (node (node (lf 15637880997) (lf 1130537658029604902) (lf 15637880997) (lf 15637880997)) (node (lf 119310502125705) (lf 1071946878650187812) (lf 119310502125705) (lf 119310502125705)) (lf 132507057873069) (lf 3228009)) (node (node (lf 1450033) (lf 7674584199774221926408) (lf 1450033) (lf 1450033)) (node (lf 64327403610181) (lf 1107999865461932100) (lf 64327403610181) (lf 64327403610181)) (lf 7986913395) (lf 139649654702126))))) (node (node (node (node (node (lf 1106053) (lf 112163071557696) (lf 1106053) (lf 1106053)) (node (lf 1369155862660497452) (lf 7305703361494888349704) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 102762089264516544363790356) (lf 1099005860212703300) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16577880243)) (node (node (lf 42334217674757) (lf 112163071557696) (lf 42334217674757) (lf 42334217674757)) (node (lf 9076626847213796245654) (lf 891789696731480076) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6241820701) (lf 8389566573)) (node (node (lf 10478164998020038606860) (lf 1130534357481406472) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575607) (lf 936830091722784788) (lf 12953575607) (lf 12953575607)) (lf 15906676901) (lf 3227943)) (node (node (lf 15637880969) (lf 1130517867491098672) (lf 15637880969) (lf 15637880969)) (node (lf 1044953874296258696) (lf 8781541981979301953572) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 132507057823917) (lf 3285391))) (node (node (node (lf 4630814725) (lf 94568469331996) (lf 4630814725) (lf 4630814725)) (node (lf 12282405043) (lf 7969930263337716285448) (lf 12282405043) (lf 12282405043)) (node (lf 119311441748167) (lf 8707908156658962727000) (lf 119311441748167) (lf 119311441748167)) (lf 16443547829)) (node (node (lf 783713206178758790) (lf 138552693194836) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1515701) (lf 6051207674188580175886) (lf 1515701) (lf 1515701)) (lf 8523620447) (lf 8523849825)) (node (node (lf 15101075615) (lf 1130504671069667342) (lf 15101075615) (lf 15101075615)) (node (lf 46734412161093) (lf 7674584207470803320854) (lf 46734412161093) (lf 46734412161093)) (lf 16040911015) (lf 3391803)) (node (node (lf 26941055131685) (lf 138002668585028) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323533) (lf 972868784883269670) (lf 130306155323533) (lf 130306155323533)) (lf 7449960495) (lf 3473789))) (node (node (node (lf 4764917767) (lf 138549069316126) (lf 4764917767) (lf 4764917767)) (node (lf 93091568025198314593337380) (lf 8707502790911056789516) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1549287205854937160) (lf 17114783927)) (node (node (lf 46732801187861) (lf 7527091332868290822190) (lf 46732801187861) (lf 46732801187861)) (node (lf 2056347) (lf 7674674275065304383502) (lf 2056347) (lf 2056347)) (lf 15101321425) (lf 3449251)) (node (node (lf 15369412773) (lf 1071941933398343700) (lf 15369412773) (lf 15369412773)) (node (lf 117661167575174) (lf 7969885235038023893014) (lf 117661167575174) (lf 117661167575174)) (lf 1908967) (lf 3457357)) (node (node (lf 6936768500368374268044) (lf 1130533262801600592) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12322848423588385046542) (lf 7969885249331675054128) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 62129856946281) (lf 1835104))) (node (node (node (lf 1188989884648439812) (lf 138550143057966) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 65424767508531) (lf 8707601870102859120652) (lf 65424767508531) (lf 65424767508531)) (lf 1810635) (lf 135256306680024)) (node (node (lf 118209782210711) (lf 8855355999663247949896) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058221) (lf 6125057704176870785044) (lf 12685058221) (lf 12685058221)) (lf 133056612319460) (lf 3391773)) (node (node (lf 12416508069) (lf 936838890701586468) (lf 12416508069) (lf 12416508069)) (node (lf 57729796874309) (lf 9076590807967389319204) (lf 57729796874309) (lf 57729796874309)) (lf 1941613) (lf 3490139)) (node (node (lf 131403519221931) (lf 7305541231908302716936) (lf 131403519221931) (lf 131403519221931)) (node (lf 1728595) (lf 8781623057767711047736) (lf 1728595) (lf 1728595)) (lf 132507192107185) (lf 95669054717996)))) (node (node (node (node (lf 1204359) (lf 139650862661696) (lf 1204359) (lf 1204359)) (node (lf 12953460911) (lf 7674674271766769500168) (lf 12953460911) (lf 12953460911)) (node (lf 1098999269854716114) (lf 9002947965552190685254) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 68727329169461)) (node (node (lf 112710479093893) (lf 138551351017536) (lf 112710479093893) (lf 112710479093893)) (node (lf 1405158271937331252) (lf 1071933684510654476) (lf 1405158271937331252) (lf 1405158271937331252)) (lf 15101305045) (lf 1139548161054572732)) (node (node (lf 14832345237) (lf 85221546950668) (lf 14832345237) (lf 14832345237)) (node (lf 12819292335) (lf 7969885233938512265236) (lf 12819292335) (lf 12819292335)) (lf 7449944167) (lf 3391789)) (node (node (lf 1044936279761125512) (lf 1130534360165761072) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 630859) (lf 8707800041680603316260) (lf 630859) (lf 630859)) (lf 139104127590605) (lf 3277173))) (node (node (node (lf 10000375941) (lf 112160655638556) (lf 10000375941) (lf 10000375941)) (node (lf 16308953267) (lf 9076734907762302648328) (lf 16308953267) (lf 16308953267)) (lf 135804250415255) (lf 9298262528114529304756)) (node (node (lf 95668115988614) (lf 139652339056726) (lf 95668115988614) (lf 95668115988614)) (node (lf 1564861) (lf 6493992582353198022670) (lf 1564861) (lf 1564861)) (lf 1040479) (lf 8523620417)) (node (node (lf 123158188507292) (lf 1130531059349127182) (lf 123158188507292) (lf 123158188507292)) (node (lf 11953940561512800755716) (lf 6494001593950499291158) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 9076870068535266164902) (lf 3375425)) (node (node (lf 59926403915789) (lf 138004682096708) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132620) (lf 7969885243834116915238) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 140203907735783) (lf 3506559))) (node (node (node (lf 11208302727) (lf 100067101294636) (lf 11208302727) (lf 11208302727)) (node (lf 101716973625493) (lf 8559955859918876213260) (lf 101716973625493) (lf 101716973625493)) (lf 14564384981) (lf 140204310323415)) (node (node (lf 810733704834072708) (lf 7822320302841473335342) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362575901) (lf 972855590743736334) (lf 4362575901) (lf 4362575901)) (lf 15101272273) (lf 3227913)) (node (node (lf 30239724199943) (lf 137998776172566) (lf 30239724199943) (lf 30239724199943)) (node (lf 1646665) (lf 9076843001849941131286) (lf 1646665) (lf 1646665)) (lf 1908965) (lf 3539285)) (node (node (lf 8707709976289488437388) (lf 1130533264412213352) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436448841) (lf 8560262124484747264048) (lf 5436448841) (lf 5436448841)) (lf 7584210993) (lf 105563585773596))) (node (node (node (lf 13490004101) (lf 112162266251316) (lf 13490004101) (lf 13490004101)) (node (lf 65424767508503) (lf 7969741114352389636108) (lf 65424767508503) (lf 65424767508503)) (lf 2056415) (lf 135255501242552)) (node (node (lf 963870385950048390) (lf 1130481580922486792) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980091053) (lf 7305649324896429572116) (lf 16980091053) (lf 16980091053)) (lf 7047258181) (lf 3359007)) (node (node (lf 11879637129) (lf 137999849914406) (lf 11879637129) (lf 11879637129)) (node (lf 57729259970569) (lf 7969822192339821985828) (lf 57729259970569) (lf 57729259970569)) (lf 68727060930637) (lf 3408225)) (node (node (lf 131403384971407) (lf 9076428662987640897544) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309199059) (lf 1062958370958917700) (lf 16309199059) (lf 16309199059)) (lf 132507057660081) (lf 131952938975276)))) (node (node (node (node (lf 872488965) (lf 131955086458956) (lf 872488965) (lf 872488965)) (node (lf 16174686381) (lf 972852292208853000) (lf 16174686381) (lf 16174686381)) (node (lf 1761367) (lf 8707908146763358076998) (lf 1761367) (lf 1761367)) (lf 16980549875)) (node (node (lf 918828891447050372) (lf 138551887888456) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 106115288719541) (lf 8707800028486463782924) (lf 106115288719541) (lf 106115288719541)) (lf 14832804045) (lf 8523800687)) (node (node (lf 10551960982613777399830) (lf 1044920335097200652) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325167) (lf 8560262109091584475156) (lf 17114325167) (lf 17114325167)) (lf 7449927719) (lf 3178801)) (node (node (lf 7181000715) (lf 1130512370469748792) (lf 7181000715) (lf 7181000715)) (node (lf 1679437) (lf 8560262117887677497380) (lf 1679437) (lf 1679437)) (lf 8855504637150434525356) (lf 3277175))) (node (node (node (lf 1006706695) (lf 139648446742556) (lf 1006706695) (lf 1006706695)) (node (lf 31339638579221) (lf 9003056017858387312648) (lf 31339638579221) (lf 31339638579221)) (lf 8191327264458147414166) (lf 13798732086116386390102)) (node (node (lf 10134659219) (lf 139654083887216) (lf 10134659219) (lf 10134659219)) (node (lf 2056381) (lf 7674584203072756809742) (lf 2056381) (lf 2056381)) (lf 17114603743) (lf 7584096321)) (node (node (lf 1351717) (lf 1130537656418992142) (lf 1351717) (lf 1351717)) (node (lf 5839069255) (lf 7305703369191469744150) (lf 5839069255) (lf 5839069255)) (lf 1621357445551800420) (lf 3178821)) (node (node (lf 90673421238057828838834188) (lf 1130522267014070342) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6376005703) (lf 9076626843361478115376) (lf 6376005703) (lf 6376005703)) (lf 140203773452463) (lf 1425454))) (node (node (node (lf 13355835527) (lf 117659287601196) (lf 13355835527) (lf 13355835527)) (node (lf 134702322458773) (lf 6493929530858903093260) (lf 134702322458773) (lf 134702322458773)) (lf 14564368585) (lf 16577896665)) (node (node (lf 954862087519248516) (lf 8855355988668131672116) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8389107765) (lf 8560181040999756775438) (lf 8389107765) (lf 8389107765)) (lf 942183) (lf 3457291)) (node (node (lf 1324114369164140550) (lf 1130531059885998102) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 40136939708425) (lf 7674593222366639472676) (lf 40136939708425) (lf 40136939708425)) (lf 1908937) (lf 3211609)) (node (node (lf 61026184060967) (lf 1130534364192292972) (lf 61026184060967) (lf 61026184060967)) (node (lf 62127843418185) (lf 936849882932084792) (lf 62127843418185) (lf 62127843418185)) (lf 62129722695729) (lf 131951865233436))) (node (node (node (lf 80396297311661228071944203) (lf 105565330604086) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 135802102669463) (lf 7305703363693911605260) (lf 135802102669463) (lf 135802102669463)) (lf 2056395) (lf 1040507)) (node (node (lf 253979) (lf 1130500272620437512) (lf 253979) (lf 253979)) (node (lf 4362592311) (lf 8781388850795878055956) (lf 4362592311) (lf 4362592311)) (lf 7315693605) (lf 3490079)) (node (node (lf 11879620745) (lf 1130531060959739942) (lf 11879620745) (lf 11879620745)) (node (lf 57730333745161) (lf 936838887815807012) (lf 57730333745161) (lf 57730333745161)) (lf 110016824881924623630630988) (lf 3342691)) (node (node (lf 8781442908838841073806) (lf 7305586267904576503816) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1744981) (lf 1044949469739221060) (lf 1744981) (lf 1744981)) (lf 1085498367919390896) (lf 112161863598126)))) (node (node (node (node (lf 2483134469) (lf 138554572243056) (lf 2483134469) (lf 2483134469)) (node (lf 1466419) (lf 1107960283043233800) (lf 1466419) (lf 1466419)) (node (lf 65427317907527) (lf 8560262142076933308496) (lf 65427317907527) (lf 65427317907527)) (lf 16980549861)) (node (node (lf 25840603750407) (lf 131955086458956) (lf 25840603750407) (lf 25840603750407)) (node (lf 12953526455) (lf 9003074034455920082956) (lf 12953526455) (lf 12953526455)) (lf 14832738461) (lf 1148555360443547838)) (node (node (lf 12819095703) (lf 738668406630473742) (lf 12819095703) (lf 12819095703)) (node (lf 11806208975238779568176) (lf 6493992586751244533782) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16040927463) (lf 3178809)) (node (node (lf 11745452171) (lf 1130534360702631992) (lf 11745452171) (lf 11745452171)) (node (lf 59928551661581) (lf 6789194543922755797030) (lf 59928551661581) (lf 59928551661581)) (lf 1957999) (lf 3187075))) (node (node (node (lf 1543626759) (lf 105563719991326) (lf 1543626759) (lf 1543626759)) (node (lf 64325255864357) (lf 6493893502061884063756) (lf 64325255864357) (lf 64325255864357)) (lf 9076798001593970114710) (lf 16577880279)) (node (node (lf 14161207443) (lf 7527082324569524437036) (lf 14161207443) (lf 14161207443)) (node (lf 2056383) (lf 9076536752677232869390) (lf 2056383) (lf 2056383)) (lf 17114587295) (lf 3219847)) (node (node (lf 12148121765) (lf 137998641954836) (lf 12148121765) (lf 12148121765)) (node (lf 127008023060679) (lf 936831191234412566) (lf 127008023060679) (lf 127008023060679)) (lf 1621357445551784008) (lf 3342661)) (node (node (lf 103915728511117) (lf 1130534361642156102) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449698375) (lf 1044931877553078320) (lf 7449698375) (lf 7449698375)) (lf 1144046262788374702) (lf 1638472))) (node (node (node (lf 1122313) (lf 100067235512366) (lf 1122313) (lf 1122313)) (node (lf 9002839869819446395028) (lf 7305649320498383061004) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 680011) (lf 16577667257)) (node (node (lf 10256777031044682629126) (lf 9371864823832450269238) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953559221) (lf 8560262105793049591822) (lf 12953559221) (lf 12953559221)) (lf 1990885) (lf 3162391)) (node (node (lf 15503515783) (lf 1130538756467507222) (lf 15503515783) (lf 15503515783)) (node (lf 57730333745223) (lf 7305703376888051138596) (lf 57730333745223) (lf 57730333745223)) (lf 15906726059) (lf 3359067)) (node (node (lf 61026049777679) (lf 5534653800828964536328) (lf 61026049777679) (lf 61026049777679)) (node (lf 123159329734856) (lf 7969885253729721565240) (lf 123159329734856) (lf 123159329734856)) (lf 62129454063665) (lf 112160789856286))) (node (node (node (lf 11476787339) (lf 131953610063926) (lf 11476787339) (lf 11476787339)) (node (lf 135801968320663) (lf 9076590794773249785868) (lf 135801968320663) (lf 135801968320663)) (lf 8389402717) (lf 2089211)) (node (node (lf 1269907) (lf 1130517864806744072) (lf 1269907) (lf 1269907)) (node (lf 8523341879) (lf 7674638249566820237332) (lf 8523341879) (lf 8523341879)) (lf 15906709733) (lf 3260709)) (node (node (lf 15637717129) (lf 1130538757541249062) (lf 15637717129) (lf 15637717129)) (node (lf 119311039013001) (lf 1107975676206022692) (lf 119311039013001) (lf 119311039013001)) (lf 139104127639757) (lf 3260777)) (node (node (lf 35737416622125) (lf 747672309497905160) (lf 35737416622125) (lf 35737416622125)) (node (lf 48933972254741) (lf 1044953867785797700) (lf 48933972254741) (lf 48933972254741)) (lf 111830139851395719213236274) (lf 109963242962996))))))
set_option maxRecDepth 524288 in
private def p20272 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d5a147c31d009209b403587030f3e1c7c14782411b15367627c84050c25366e0b98b8c9b3309b4665806a9b2f2e2c1b0818713f9081e38b82069b2b34ec5c5835316ed364e6c78b809aeb01246ba47258f561c941564d8f9b1e34ea6c8c6e10f0e1b426c7c35716ed363629083449acf1e7c3658d728f3313942de475b84d6353a20ac06b0bfa18ec6b3870c8823104423284148eaf0ffc01284470eae1d6c3d0876b0e721e6419884d50c75362e5788d89805601c26c0c0491b0134ce20b84191a6603ba69fcd3f067935d66a7806b04c635d45ca4d8789ba16f26c2c15504121c5e38b870281e700a403840a781e6029a6c1c26b02ad360628c8d3f00d535fe32d8661172a2e4c34b85fd0c7135f605980e09af709c468a8d4f1a7f34fc3a24d798076019a6bbc03900cd35d621780ee9ae734c40334d7183a202aa6b7ccdd00d135b631e84e69ad700f428c4d698c060b226b3c72d0f35339e3d0877509b11b16362873c8f271e7c3c9406399ce018a6b2c0790155358e08580d099e300ec035c51b19e101a6034800100d5358600e83309abf156c2de4d5d992e2c9a6adc5e30a3e16f26acc4171aaf098c0774d558dce1bc2673cce70e71354e00e8d2c9aa3146c13881569a7734ec5c64d4f8a3a055a6a6c31d0411352e0ea81549a930c741494d47821600bc66445198a32106419e4d458ba614da6a1c18116c13486690870c837f09ac1208ccb1a0906e60df81b90591350612980d49a7f1dac3854d358e8a34d429a4d3d88da0ea269dc5570f7d34e6275853a9a6f148c32984e50b8534d63b587809a6709dc5ca4d31803a2dda697c1d702a934b627c83fd066111ae55b843d823a03b221dc43b08d610f2695c05d18d134a61f684389a4f0ffc1984d17808e0d542108d151a2e0382692c03901c2000c0334d2384e23412690c72d0f0614da68fc34f1a3b14ec68dc4ef16ed346600d801714c1345e6588742912b106c44a4d158a32108419e4d139a0200f4688c78100ce343e3b586d2851314a4028834a850f0a1c15c82889a1b00a467b4d0b84da055c670853c8e0f1a7c2e146d98e0e1e5436c4d098016001c0744d07800e03aa674c15519d2019a682c515008a055a681c0b304d6055c070870919631e1c370426180ae0d2212fc2610562097a078c42b068903b6078800f01d916763238cb08b33167426e85988d430adc15786a08e231e243884d018a2614ea67fc079012533f6188831502c533ee3968782835f007c0d7813a99f302dc06a4cf780f2025a67ac52b02c50fbe1f7860a8f1b1e843c64cf380f202a2125c24b019d33c6136815699df012419e4ced8dfe1e3e3c3878e99d7149c2734ce98b7e1b2a673c7a10d9933963ca871899c714e40aa8ce18b7e1de238bc79f0e2d337e0328cdd8e821e7c3654ca5801e32923a6c79d0e99336e27386810c0b181423c4cd98f3e1d0266bc04d00e133563e287bb01ba1eca669c4ef06ce0cba668c5bd03320b22667c23d09e2008c09e4ccd89de0dac29d4ccb85221c0c3cf871e8c5b18b43474cc9816e0342663c38f08fa0e8204dc4bf06321a8204cc0990012026a24bc4970755331633f84bb0ca21a7a661c0f70602028408c462b861a19fc31e869e8c3b18ac30e84e68d2319fc18684b70d3e148c17284930d2233062ad80d68de712dc33f830d0d411b1e21286c70de532fe24e869081af19f434786910c02141427340d381a6002c06b46bf800a1afc35e4cbd8ac20e5265cc05b197132ee33f863d0d3e11ac3054c79800231e265cc43318c132de18b86a2996b172c287853c996713c409d4cb186261a72657c20f026532b626081309957143c2e4853c8d830b8c09646bb8e3e1c8c35d86c10f261dfc654c63b09aa14ea653c11d01d6329600880a8994704cc24a812a98fb000463e4ca18a420d2a64fc2270505326e08e8c9b014d1c8637e8720993b10b41a64c9b802203aa64cc79f0ef1325e05b80ee8d4719fc3514c958f0e1c8a649c3f7088d1e46648853a8d8b1b143c84933926a24cc23c4c918dfa1dea647c76b0e79323608e80e90022029a37ec7a10df9322e35f834d0eae105c2234c89823a02b2643c42d06f20d1a642c5210691320e356885c990310b41bc834a98ff02dc019825701a931be08e8c6e98fb13bc29d8c7b988e0cc263cc447189a0cc263bc7870eb131d604080a881e700440794c7386120c921e3c3c718e31b2437a4c6f815200440744c6d8cfe1a82635c67f02c6149c29586a298d314b41a44c67816e03a2632c83f024a20b2631c8b70d6222e2630c5290699317e093812910493176296834c98b714b40b14c5198a2212236ec7870db9316624883aa98af19f4348474b8f421ce2364c6c90e951c3e3d2870e8d8f1b1c3a94c55841e0c92629c89118a3048c41b4c4f8e7a1dac3804c4d8e721e843ab4c4b8e361e743744c498552155c337469d8cfe1a72623c7390f421dea622c55b0b29310e0cc81f49883138c27285b884e70bdc1394c3f8e621b9e3d286e6987b04fc17381c69877149461cc05b069130de07a848d020909ce11082728b831bec2dfc79f0e0502be2df84e10b8102b6056800d015d1dce35d877309b11eb60f187ad0e271e243894c35828a063a3d1c7a50f4530ce39786ef8f561bba618c7af0def1dc437b4c2f85ce0722616c3910751) (ReplayFast.packedGroup 6 0xc06f84d30a1e145429f8b9116ae17140f581630ca216ec2ad8dac81bf367c070400399f603844fe827517162c9c6548b950a5205b420b828f16c21de43bf87810f3e1e1c3b586df0e061d643698daf0892019c6928b570982000c68c826302c6037c085820f022a04c2125ccfb04ea2e2c4fe80e102da105c5788d3b0daa1cb43ae87830f3611241258433172a144429d853d09aa1aac31b424b82da105c13a8b8b13fa2db40708af11a761b54396875d08921304365879f0dbe1b4c3b5870b19f60a3c5b08b27195236bc6b380b3172a2d5c13180df00ba04546578cf482db09d45c5828f16c227f407083891a3e092c5ca851104ee1b8c02d816d192e2d5c131803b02ae2e3e386872d0f062252371c0e104962e542888275171627f45c0803d0dc509de1c4828f16c227f40b68b570076347c4fe82751716092c5ca8af104ee2e0402d80e11a761b543968783069a149468e4277807a146466e8d3a8497347c1c4828f16c227f44b4896504ee369457880b7192e03b40068007006a016c02c811f17022d5c5c78d910216092c0dc80929b4b0e241478b6113fa038432c816d17262d5c2768515007614ec3bb8d3a9a3f03845938d1f16ae14544fe8275171600e46cfcd9f16ed30fe61f831e9b3f00746888ccc995310746544d1d99562e425c7c0e10a261b54369872d0ed61e0c3858d390a7a05545c785c503a2367a371c5190e8a1dac3c0889484eb0a3c5b089fd01c233ec13a8417085610b45ca8b2719522db437182711b5132a613786e38dc630e62888ca884eb0a3c5b089fd071209d401d8da884eb0e2467d89fd01c230e45938d1d1b4a2e5428882751a762bc26d9c1df02a909d602d80e1192e098c13a8b5702ae1c3439687830a7613b43318b929b4b33ec61c8b2700b60e241478b6113fa038413b865902da325c5c98b5715e213b428a80190a76311c6d24d1d81c21b5468f872d16ae1e0c28a8d1c9b4b016c64b8af101c219645c98b7709da10141984c3998720e2407086d50da61cb43b587830e16347c5ab85151a462e5432c8b931ae713b429d4d1f9b560e265b6838900d227f261ccd7313f90e2667d828f16c227f407086d507121cb401a803b007200dc3c18b57164e2adc29681e9069634c461c438999f60a3c5b080e10daa1b4c396876b0f061c2c1c4805b1b4a2e54288806b1a3e2d5c6d8c52d0695369607085291b2a347c2878515172236945ab43898da61dac38586d50e5a1e0c67d80e1164e36bc5ab805d0a5a0e241a58c3998722e526d7c5151b050e261c48cfa9b5b174c5c74dab851e05b45b04da982da2d5a6d2c1eb1a6133ee67d8b809b3f16945c885231abd364668c80649a63016413f8cf499f727f401e8d7301c21b5439687831a363402654c7830f3632a2371c72d0daa1b8c692428f93fa34c4147841719f62e046c88b27086603845ca851106ee367c6d1c72d0daa01a26cfcd9f01c136460708377007235cc07083770daa1cb43c18d7f09a6357429f4d7f81c2357429e4d67807234ec6c88d7c99f703841bb8513007a35fa44acccd16ed0a3e14780e103fa14c467d818c871314a46d1428f81c227f4698844103fa14c45c083891b4a063401e80e10a260ddc44a8af10032019c14786d50a321cb45ca87831acd22560708377112a2c9c02c8275192d369e20d833c9b4b038429881fd032534c66988b8a9b4701741a647538ea61e743b14da18a2a352a6cfc7831b2f177429e4d7f851e0cf26b3cd5d0cb214e42768b929abb17740704d3193fa03840fe8531031a064c32f866305422e545c985dd0a2213b429b87790f021e7c3b587410da6359c5c0805d0a5a366c02e852d01c22e5428884ed0bba14dc6988453069134c63bd87a10e7203842768b77003a0cc42028af11a6200e46ae4d6781c214441b1803d067a345420b8b2700b203bc05b8af1007a03841b18d3b80320192698c01d1a2133ee02e8c5c9873144468f4b8d8daa33ec29c477799f61b52147c0e106c6359c3a040f189d6175c29c40e1971a0a3c2908d3b069e038438f89fc81c32e3414785211a760d3c61c80e11afe34ec13880f1172917ae38684d90e5a1dda070cb8d0bd6060c0708b60987330e459340e19afe00ec0708b950a36055c381879f0d9634c403040e19a760d3c5c6828f0a4235fc01d8d95164e365c02b8ab703aa054438187090f3e1e1c36586e101c1365602d84330695038669d8d7f00762e341478521069e018400180e11b27105c1a24d7f971a0a3c2908d3b069e364c5ab4d03808a340a2f5c28f171a148469d834f0bd61c7e02883488bd736545ab8b6d051e34ec5c689fd1b2e016c593826b1b422e541438d9f007601ac381879f0e3e0a4c386872d0f36146c3308d7f17262e446a485fd16c218e42f586ad10fd36864fe8b8d1a76196c6cfcb8b06da2dda6cdc34f069103c65c68b7706da2e2c1478521069e03c220ac03b0a3610526cbc28f1a760d3c6428b8c9b2b2e3414785211a760d3c6c9c05d06910a3e5c68d9313fa061c6ca828f16c136566c989fd030a2e32147cb6d051e364c4fe803517020134593804f16ae1d6c381879f0e3e09ac6a44d8f848236623c2c7a10f090a3e5c08d3b171a0a3c3328d96851f2e046ca8b6d17022e346c789fd051e06145b0428f971a19845c9865b172a34ec1a7828f1b36)) (q (ReplayFast.packedGroup 6 0x67c01580b703d60a2420b8c7907ee0ff406a8b930466094c5b686bb05210a260b680b7000600ac08680e116ee13bc1a7804d01de14ec63e877f07ee1e1c06a872304660a641488b6c83d703840e7c4ef032d067e0b68cb9172a038428a810d00062ddc277837d17160d3c0268af102621d5c39e84170ed60d343c085250a6a1af45c841978a2a065c0ab410d81c2000c5bb84ef06fa2e2c1a7816d009a25944b48263039e2d5c2968c5b00de32e41a68b95082e144429d82690efe2bc43c380b718ce1d640098cfd088e067c1fb83fd199203545c9810d049a0b220e7c34f00060df45c58b7701c205b465c8b9504da2db428a826309de01340e78af1005602dc64b84170a761dfc3c38759088e0fdc1fe86e0839f0d3c001837d17162ddc070851504d105b6001816d009e2c9c0e78047170214b41a48b27039e011c5c0800303d60d3c0b6816f0891073e0f5800302da013c06284d90a5a366a0e5c1cb0566073a0f5c38902db2c9c5ab816d03d62adc070804505122ddc277834f0a2a1b8c5b081d5032e0552371c003030205b2200cd2d189a112a0f5c045018a0384001828916ee13bc1a7851500a207ac578818116c210045c58d5d0a721dec3bc87a10f3e1ce4381815503a202ac001802b01c213bc008807914c200841988d2d07ee1b866a08b9283d70a245bb8401171603841a781310e7a1dac3c084ef0a2a1b8c0f58b608513000c02280c500a20a241388b950a520d22144c045018a10045c58289000601440708515030234145b0870d0e5a1e0c3cd834901c214a42928b951722172c31d84d50a6d10060018045018a038428a8425172a09c43718b611a0a1c3439687830006100407085370b961b845c846e38302000a31bc417068d0a26144800282db2c9c5ab804509b20d3c5ab8b6d00060114062805102da1b4c5c8416d84d6038428a84011a0a1c34396878302d9136626c8b8b164e03845b6863716ae14541358b8f1a090a2620b841d05122e5235ec5c901c118de001816f018a1126070800316ee13bc5b68b6100a20c742ee853f0efa1dfc3ca87870e321c8c14982630892316a098c0250261136600180c501c210042128b950a2218dc3708b910d7a2d5c26c8d428dc30df436fc0510da714941a446bd86fa014463446518a22065c691463781c2000c0628425172a14441be840100a22db411d8c6916ad10961be842b05110fee289863719323402125c0b707f503160708b8104962e2c1af80030a2610940628b2708360cf43a2876b0f0235fc6a14425884a03845c0824b17160d7c2898b6d018a2c9c20d8d3f1b5d03165c0824b171603841af842500060314289804d016e18dc3cf8779112918de381874102ae356419e442596ae2e041258b8b018a109459380e10a260d7c20d8637067910965c58b81016e109431bc7450ed61e04070851311291096001804f01c20d7c289833d0a32105c5ca83fb84fe03ba125c0c501c22e0412583fa883f00ac66b43fb87f62d5c20f842516d9107e200800301c2144c29d87790f3e1c0c6d78b27009a02dc6ba43fb800605c4001841f16da0fec5938003009e100407085130a761de43be877f0f3e1e543c387410e321c8c68a8b951aba0c74149826319ea11260e8820887f7000c02783fa883f05bc5b043fb8802038428983fb0a75100668d80e087f7038405b80030056144c3bc877f0f3e1e1c3a08723067a105c0778263052208cc06a84571b11031622483fb16ae03145788b810802107c593440181c20d7c289841b067a1d043a1879f0f0e1d5437084471afa10041388b930cb22e5220fcb8108920fec5ab80c50006350c001804d01c20d7c2898d970ef21e7c381874102aa0cf40e881d51a66107c55b44499702038412584488c67012c038450f801202aa26cc1d70b96338a235c7450ed61e042ee8538889303145c583fb16ae2e04212c425164e35ec32f8b94884b000c0c08b6101c2144c3318b9309da34043bc879f0e061d040ab8155067a098c0ea841708d5107e00880aa87f703141c4c171000509d625d8cb6818b2e040628b8b15e203841af851316ee09a60128ccd188e04c2062c0c501c22e04125c35516ed03162208b6d15e203845c0851312ce258c1258b7709de03145ab823b04cf3404012877b0ef21e843cf87390e820cbc198833d08060fec254838f08c21d4c212423b80d6065e670853a818b2bc45bb8b6d1702009407084ef0006144c4b3896302de2d8413a8b950a761dec3bc877f0f421e7c3c387750e721af43a08723065e0cc419e8483071e0fec20f84610ece1dc4395831d05260a5413382690c6608ec06282ad000a065c26c428f809a329a125cb8115e202cc5b680e116ee092c13a8b9484ef0cf43a2876b0f02340213ac02501c213bc289853b0ef61e8439c8331080a195c5c9424b84de345a0f5cd5d0a7107a61c58348800727f4070800306de2dda0b6c5c90a6d000e4fe800316ae00ec4fe82751716000c5ab80e10a2a367a001cdab000504c62778d2681bf0074033400382da105c1478b6113fa038467d8003006a00ec01c803716ae2c9c55b852d086607a45ca816304c6368c61c400399f609d45c589fd01c205b40018433172a14446cf400399f60384298800300ba063a001c16d01c209d45c58b6d19f627f45938ca9172a14a4125828f16c2) (ReplayFast.packedGroup 6 0x38429e877b0ef21d2c2df8cd90d76055419e826303a60ed41db8c9701de2a840588ab30eb600943b286bf08060fa403b870284cf1e2c10483bb16bd06e6036806f069e0df40dc8aa7155a2ae4559851509de067c55080b7192e098c14c819701aa0fdc63e41b9877a08245b181b916b908263b185df0b7e14fa0dcc515008213bc666819f032e1de413185bf0ec62c7c64b8ae8807f028c001803f00eb2aec1dd8b85157601b424b403f80ea0604051834f007e2ab4558804504d6065c2778ab2807f01d40518003007e1e2c03683bc821f09bc0dc403f807e06045b484ef00da0d3c3288b73077631845b5403f807e0d3c0878dae8373107443e40758302028c036834f000601d4490891f154e2ab455d8ab10a2a06e455a80e107062acc22084ef0476065c13180ef016e099c55041b98a2a01b41a7837d15722acc0cf8ccd15421dec05b874b01de1d6c1318a3d039e31f408fc3f71a8d01d6051800300ea1b640c0806d069e31843c34075814601b4037834f000601d4104876b00061e2c3cf80410006047c07782630f2a055a08fc0410006004407f80bd016e1e540ab826301da0eec4b08b7515de13bc012853b0ef6047c3a581b9065e0e5c04b47958b7e1de41dd8b750bb61d7a104c181014601b41a7837d04122d445b88b69008213bc3ca80b701de1dc613181968413000c24b8209077b0ef41a6852516b50826020820916f213bc11d8cb91735082628a8041041213bc0e7819f0476098c07780b719722be2104c041041209b465c8b7e841314540ab810f8b7e1de41044075814601b4001810f0ed61dc403a878b87762d523b8c3bb14bd01d603a80410f3e0eec5ba80210f151dae1dd8b84892f0ef41a685251739043e00180a300de01b41a78771016e03bc131876b021e296c5328041039d043e1ce80b70f82004c1c98497021e0eaa3b8c0a306fa000c3b88ae715e629245768af50a2a1d6c3a5877b19991e565b885150f291dc6051837d00da000c3b88b5916f2298c5cb80410a2a009403a878b8eb61cdc2df800502ae02c46ab477180061dac1de834d0a1a14940cf8b9c8ed70ef41a6852516f91d6e010875a8eb313e419847178ebe2aca051c0a30f7d1b661dd8b248413176c29e40a38146000c38b87710ed5028e05181730146013c6d887590005028e3ba80030146082230ac4f30d0e1852104cb5506a22d4a051c0030eea1e740c3878b0006028c3ba879d030a061c36c803f04d60eec5af81d50bc20c7410446d9964a2c8458e8b1f008614740ea85e10db11e7e28a851d17091e7600187750eb11e6e2108b9a8f2f2ca420c8b2c8f2b2da45758b71033e2dba3c5cb6b06a22da23c4c41b083a2e223c3cb2b16422c8c5968b1d09de010411d453f8ef214f629f84d30a791e0e1de83bb170d1dd602883468987130c225477180a232823b3c4bf024103ae25b84d081471efc02687671942335c014800b000603ac077811504c61dac0c281730776297c5aa8b5f00ea01040ea80a28ed72ad41a88ab28ecf000c02687670f7d1da6623875e8ecf0d1c3acc759170a0d9c5ba47658ebe13bc0128c7a8ec701046d047618a2a05523afc4ef0a711d76292834a8e2f2aec1b38ab28db30c746c2420984121c5c0a840a381461b640a8475b873a334a3acc35b06a22dea3abcb5f0bbe2e123aac5151a151d4e01d8ce88e8f0d8c68947458a2a365a11dc51504751d0e01d8d988e83014c646473d80a6326a39cc05318dd092e02c824a882b09b420a47358076363a396c0491af51bce024875a8c5b19f431646918d221bca395c3d1198d1ca662f8c64820b03d4082411981ee0462344c6750d11041e07a8106821303d4084410381ea040a139c28d04e5046e07b811a822f03dc08b46998cee1a62098c36b026102d639a80b48df31cd437c46ed8e6a1bb2370c7710dc11b5639686d48d871dac36147278ed61d1203bc78900ed1c8e3c487468bff1e742ff471b8f3a1c6a36dc7a50db51ae63d286b88dc71eac371471d8f561c7238cc7870f2d00163cf80048bff1e2c2ff44618ed21182386c76308c11c0e3b284608dc71d7c23046e18ece118236dc76108c10ab639582ac8daf1ca415646b98e4e0ab205ac6db016901de36b8076800b1ae400246c38d86001235ec52506891aee0248d4e89ef0d846b543ef8d020fba0d7c4f7035d1a8625b86a08d3f19f465f469b8962330a349c05b190d1a3e02d8c808c171a04305468d8cfe1a6a345c67f0d3d044e07d81128acb1a0c2b244d98cfa1a3a224c67d0d190e2633e868a824303f409042898cfa1a4a134c5291b29094e1898cc4813719fc04d416d80ba316a070c04300922ab2062c2c105760a0a001c0e1170203140248b5700862adc001816d009a094c63780e702b202b2129c00301c22e040628043156e0a3c0b6410d87da10d2070c10d02da03842968003009a0d22087c10f19910386086800302da01340708b570a2a0d1c2168b8b16ee0dac1348d8a833f0dac134410d800605b41be8b8b033e2d5c0b88b6d04a602dc015852d021a03845bb84ef069e013465c834d172a105c288853b0d761dfc148878704661d6464980d484a7000c1be8b8b033e2d5c29680e116ee0d3c0b6804d15e20ffc0988c8b0e7107ae3008652833f038428a810d00062ddc277837d17160d3c0b68cb9172a))) (q (q (ReplayFast.packedGroup 6 0x192c2c24c67896e0c4c3454c6589220f6c2684c618b66026a363c6c7022d31761c7848308c1316e311844885830b9c160825a820f123408345938b261a7a627c4c102650bd618b85b30d390466258868b0d1a0bd42cf8aef02311d9e3218d6c8e8f0c6425f809b0d1616bc6b642ad86321d9a0f0c2f703fe065418f82ad04ca0782301c01d09de1d1a05cc0b90c051d8601d8760853313bc14c8d52989b013464b4c398a4a16e2618c02709fa04ea3c8c4fd0f211dce3dc80c70f6119ee33c867b0ee52e766488cb2973713bc19746c58d8a36725cac5230b792e4e2598118972313ac29c4b8f8cc613625c6c0fb01fa04b2103c1d7040e1eaa5c5c41b15750ad615a80fb057a03f40958b8985520c925c3c55b1ab51fbe30b860a8fd3185c26c47e78fce1fbc3f4820110151fbe0ff82030fdd1f9e3f387f9040a1fca5b0c03316c12e0601e8cdf09ed2dfe688875e803700f400d4b77807a0cf25b9c55b19d52dc6288853a96df188426c4b6d86f21b4a5b5cda30e7d2da601e85d709d60d8c289842896cf0e7c1b7832e80c7018c197462d89320bac3164b5f8112041a2c2c57b0b0a139a573c3d108fa02240838ae716bd2d9617884a116ae315c30b8b5c96c7056c29740e58d06158423c40e381c603940094b6184ae101a5afc47d16452d762c1857909cd023e047811296b72fdc51483571819126e24d862116af0bc426c407d80fa11e23d3c4890f4e2ca2593c4a1164d117e16681ff16ad101e284814c8733117c1cc840696b30c5c0fdc64509761a2a0fbc1fb057607da5abc19503692d4e2d98b5296ab12dc5a9c31718d92d462498c568f5b16a43d68698965b183c1244aeb85ca315a08dc4b3060a18d408d424585b22bac30786ed0f522ca20d3c1a70489046e06e86991862046a0f1cb2d03c52cc6323868a965b1bdc38a42898a12141c1444b2b832a08040da4b298aea12243444b2785e2315a592c55303252c8e1c783a29643188c26c457d8b0e15f42734b1f89260bbc25b831318ae1a2c636858101ad2bce1778af2963b0cd421a4af985de2bd624984d895e7124c57940d78a46035a3a7c6ed0e9d0f261c783c895e7162c62b4af180b6319a577cc7107912bb62948344878f12c406e8337078e046a160c2c103911b8637087ae847308e40db4aeb85a6120c04480c702112ba60848ae78e461baa55fc5290e3d2af61ca84788f4f1e9c500c72307451c4e019871293ef016c1a349f3957a27dc024804713e527de55e8a01008a27da55ec039007600f45984abb80760d8428e806719ba0cf2225c3ff089631dc012873b1a4d2ae63db80a10f651e7e3cf823f0e410ece05b802f07652ade28e8154956b247c29e43b780aa0eda053c11d00a6029a389c0bb019d1b5e0f187130dad2ace18c84bf0d152ac625b868a955f015c3694759880a1d62556c51519991e662718798954f00641b68d2695430dbc530c4ef0a7527f616486038c0608c2458c3d1116125a62ee853c80fb01f465e434986f20d2200dc51306c6006c278842892cf158c0d1496581760fd24b1c3631a01258600b806488532e3403244278852109c23c492183be1d8248fc781112b343c034487d89060fa4381c3a30e461c0a0d4c4fb03511eae28b8d2e869b105c1a6479f847e1e7a3d2c05b19091e8627e832e8f3f13ec09e479d87221592390c72105211e6e0298d648f2f145c01d81df19d11e5626081348a1f143c03841a9803e06a409d4791804a08f409e478b808a360a3c4c42d0ee91e1e2df87790f07177429b477d88c610e23b5c6fd0ef614e23b4c10b02591d9601680708eaf13f409d8c4f066109de27782768e2f0aec0e646d9999e13c43c846bf84d6065a1d9c40d01a9073e13581ce875b0eb423383b281b716fc32886bb0022355a002c51d009216fc66c86510d760cf403980db0009074e01281d28ca3147402485bf1ae205521dbc1f1076b149c0b142298f2e106c3cd40e18ed21d6a051c0471b4d01be30b84e6807f0edc01f80a300060ed455a8651154e011c1a7817302e205bc0378abb155e144c07085df15721c5c3bd877915661d2c66c875b1a2a28f455f84570d7e2a8408580d301a208a4008809305ce195c12d4651876e0ed455a803f01460d3c001817302de2aec55785130bbe1c5c3bd874b0ca22ae4559875b147a115c6a38aa10d7f009466983d108b21f1a328c44107050ede01f8173076e0eec001453f860e0c921dec7110dad0ede01f8171076e00fc02780a3069e000c1de8527069a2e143ab853d0efa1dfc6728c95009e149c1a68b5f16d614fc0e88d4c8a7f149c1a68b5f16d6130e0b182631a91125e0d084e68807311c29e43bd98ba1e0a1dbc16f007d0ed601f804f18b901ee03d81a2865b1e245924299988e14d2133c40f01a908261cd8cd283a70ffc19641b9898204b2058c493071101de292834c80eb01146d7403f8146155c051800300ea00fc0c580a3000602c403b40e188361f12058c34f0162099c5568aaf156a011428a85df0e5a14f455f877919b20cf420d865f157102c6036834f06fa03845568ab9156614542778ccd0ca21dfc55f8c770cb202c455e40e1877a14541048b6316ba13bc66686510efe2d9c63b865916ca02c61fe84c280ef00fc0518003031601b41a781b904ce248448f8aa7155a2abc55a85150bbe) (ReplayFast.packedGroup 6 0x279c289835f1a721de466c80a313be04744ed8043067a146420b89ef1a6209fc63085ad0ca632641ca860498e70a946394d0189de0d546804da78a2a14ea1c9c2410725338e28a8ce2832712cc181869b0b521bdc0c94d178142345a590c2eb09262c826aac30d0d1534f600e84f506612dfe00e851316fd332e66586ba99df14746774d11940a0d4c503425b85be096c1924c37913e2164044883288030ff420047d9892234f426847d79536133c54b47d5892a044a08bcc371aaa045a3e9c2e5196d11ee240847b0faa1f643e987d71b161adc3e7469d862e1a723e9c4810fb211ec3ea87d30b120c4266fc57f0f3930fe0508d1094630b5408247158536337a180c29b0601117e153845e8c0f0bbc30341e18e2a07821fdc04907f5036e02980da8a030b6461f414b8a02052a50bca1706ce28c26d2c00d000e024a6d1c52d09cd288e6cc8a17144628c212dc2b9055e096a6d0c0110016025a6cfc0bb01a11f6623f84810fb11f4e240847d0fa536761b78bf49b3706ec1d64d999b322ffc1ab8c1294470d545114d9986c60dbc5f54d499a92201a6cbc8a7088622b26cac2b9055e09626a4c7f703fe1fb264cc00d19311e9e2ba82db0f4d186630c8d48862312641884111811215c408841a781ea031c0d38d4a817b03f405e81209b2314142cb452185c6148256ec4ff18890a7614e82a304612b66284862e9583141c0a641bf8a8e19ba05ec0bd059105065608add037e2b62046c1410119324e1788c9284f702ac0f740bd84f602f211ac009046902a600480070151181e2c8861f089102f605e81ef8c0e08c20d8c0f503de06c4084469985fe1a626c7c2e51655092611082489b170b945b745eb8bd6054a6c3c63f07e210d26c2cd3301e5336e2948cda9b0700b466b4d7f832a0b4c35c4d7d8b1a321216bc2d70d1135ee26d850702c531262298c488fd30bbc3f44c33851a30ca6bac2ef0591092616a82491a95035e06b8c568157004400780aa9a53191469440d78b02035a625c30d17112cb616a8d4b18962cb26b8c60907e608c20f5c1eb0ce135b622b80709ad7004404a4d6785c2355a34cc4ab0d3135763738d4a8b270bbc2c94b6f89322dba124c0c7049134a62278d289ab716241c44b5f893a2d7a2aac5550bf50aae0c582ab032135661728d578612083c5c44d5385ca13625afc58f0d3f187c1c4406f893a1a7c26c857f0b1e01ba595c3070a430a7419243bd8a42139a188c621071108d600380aa81cf0c4407341b1847a08dc1de81b083df0b4c11a4111965604445af407f859207bc03f41a78dca1ba4392871b034d08d637286eb0e4a1c4411a47138e26103a155c02d080d08d6155823503610fbe22b8670845f362452641e5845e18641f740c583ca03126a7c56707592cb60638b2c8c4b18943384d4b85aa121c0638104819f00ac067464b85fa192a639c21318e5092662582489a9318942734ce9891a0b7467481069a8700c4017825883670b340d94c878b6a321a6a0c5270b7106d616681b49a7f0974019825a9a670034003809698ab0c2462a4b93860a2e4a697c9090d0e2412693c5050b29347e28385949a3b056c0fb46998c6a1a624b3c2eb164101fe03f89669927128459380d70ab6026a24fc49d0d3e15fc06b42e9992601c2047c49f05d2023a68dc3f308f12cc61898b309a33016c0774d17832a34423d6c4af0f59064e3d7869882c7062c0c9804f02c53456192830b0259344e323828481cf12f407381209a2316940f14d0b84361b1a682c5530bf533a63768ce88d8f0c3419244ad87d212b436340d79566035c04d476985ce08541518325027e0a8c10a82e705720aec185876899ff0c24106832499fb188c5ab812c99f7149c2dd4c3785ba30da67ac5410cdd33b61f8863f0c3608aa510c3551441324e0268c9299d31ea43444cdf844e191c1414c3d809a03ba0a5c14b05811da612c8769187933761a7853a998f064c0c5804f19e90ed602783b4998b00ac12f4cc38c8e2aca046c08d038d184e676861280ab12fc18c8054997f162c62d4c8b8c462d5a3a3c09b0b561d1a1dbc58b164d015602a83b7191532de2c4869e9967155c3384caf8c4e19c2239c46508e60ec2654c5530be5329e341819d059131ae173814b0c4e096a22fc553042e04fc0c540cb843e1c92047c0cb011d0e4622f81118e221baa03ec111012201f2180c313044e15441c8859d0c8e0c042d58ceb050501566988c6b00aa0ab2362c4db1b0d0ede1db8c6b00b20482115c22b0c150e4e3628758872308ac30d8cba84eb191413a43018c4e19a20f1c69b0602078a0d1c3910726068a24bc497059132860188cfe993715442fc4c3398660c7a64cc01101dd324e02582ac991b2acc5ca809a991712fc18c86a2990f16dc2734c8585da02440e6464b81ba12b408b46418c82192c2734b918b5a16c427343c785fa0f1a14cc3770531117628a8b90873311741cc4ae785b22b9a5c0c361170103861b380e0990313b45b84921807624823abc0270ead19e60128d2681f301046a540b581f202d22ffc6790bfd31ee16c8b5e98b70bac62d410785ba041a3d0c0270f412ade0248ab698f30db46a94759804a1d62594c2db165109360238d148173093405c4b5185ca2d425abc4a116ad31be02e8db096bf122c5af4c3f891630fc5af4c698c82)) (q (ReplayFast.packedGroup 6 0x1c2c3938cef13360b1415f82c303ea27441e283b9125e2714056811d0502255c20d826b13960dfc46242478d061a04273422f851e07ca111c17f02d205ec3bc8969135625dc39b813b1376147402481f102aa1c2c3938cef082e27540168681057e11a433f82c308ea136c28481470ca6274c1408759009a251405b80d51ada103a0f8c17f13aa05a44bb86830cfe07440eb89d1035b148c2e141ab89e60ff41cd832a827705fc0b4897702ee1a0c1628477058e11bc15f846908ea26ac09d89d519b6109427485070a12050c4e5840f139e274c1fe8d2d065600841cb839b12322714686837b03e624bc0ea88ce827705fc0b4817702f625dc4cd86830d020afc33f82c30c62146c13682830276139c27485070a12273c4e985fd035627440d681eb83a2170a0d6c97704da146c02881530e121c641a6863a8357075c2ac85ea827725dc13682c5057e14940fa89d103ae217a09cc0f11ae62762084c5130a2a25c202fc5bf0ec625ec1e28970803726ec4d583571205002627784ed136100161ee83db0bda17942f480990036017c54e8a7b13d61b7c5498005001229940d587eb01320424545400994f60f74545800902130d4c4f2400982d229c40168a450a3a03e43858727099e335c6778a9908362962002c5e900be0f6c04c83dd003627ac36f8a930bda29ec2f28a9d079a012c1118a8b09ea133c54c800503561d94532400586a60264538804b0212299401381390eae1bec1fb83ff000a19445278a5900123322084c04b0ec9017e00d83db013217941ee85c500be042409d81ad13b62abc0f541ad93da13ac0d681eb93ce0d7c26789e8835b34ac4f081d50e2504ee00d83db0132179408489ed09d6017c1ee85c50276279c5578d2b13b606b44f0413b80360f6c04c85e5021227b4275805f0b8a144c09d89db035a010c4f081eb099e27a429a877919b20cf40518519082e277c4f7827f01d907ae084801b0c0904ee00d83db0132179408489ed09d617140f5822f13c207c409d422f8092338a0f5c01b0212074409dc605015904261ed80990036017c2f283dd0b8a1b7c09d8247021207ac54a8a73151a144c277853904961de20f5c4eb0132042402584cf03d6145429c877b0ef21d2c1258a87152219e4117424b80961944004807083d70f34536824b0a2607aa123c13b07ba1b7c1ed80990036017c2f2810907b602641ee83cd0b8a091c278824b0a2a06b429c8a470ef606ac37e8138849713c45398a6d0356144c3b58138848f17141238a73148e06b42778a8c848f1714275824714da29040d6c0410359091e27583dd0b8a144c1238a3d005a14e43bc8cd9099e335c52180a31475091e28984eb07ba171402181ad03d7296c0168d35099e335c53780a314a906b60ea8ce282770f7436f83db0132006c02f85e50b8a088c0b48109035a144c09d8a3d14ce010c27584cf14c614d452e877b0ef21d2c66c833d082e028c28c867914a629a41258a488277144c04c83cd09e214e43bd87790e961bf466c867b027206ac48d8a4700860cf41e083c3151a009c198887d0f4104e646088bb027204ec618838f09160b540118ae9074106b60b48a951b56297a084c10906be0dac543410982120d542678a888213133c548405f8bda0f744f186df14ee017c2f683dd0dbe29dc2e285e90bca29f4275810914d6088c51f8043035a277429385130b8a110429a877919b20cf428c841714fe34c40b8827f0b6607aa111c04f03e2143a0d6c5130359042608489dd0dbe29dc28a82230a6a1de466c80a314ae335c00583fa844701340d6ca57099e29e469a80a282131b7c53b805f86aa29d200dc3db013217a42f285ed0b8a006c02f8a7b14d629f4084836f14e9042601d845d0f02343c032801d14e9017e1ed80990bd217941ee83cd0532109c02f80990fd620443e8838f05b2180c24583a1151a1d245b486ed0032042202fc3dd07b617942f480990532109c00d85ed099e133454c809914e2147454e805f0fd620443e881ab035a15b42ba857318f6064440a86e50dd20a2c62b8b5107121c7438d8a8b05d62014306801d0ffe07fc5c58b8104e6091c11185ea884f0d8c6d4429987b602642f483dd053216b429286d3068a003465e861d1232245c2138a9906da2a2a213c4c9084d18761b7837715121324488890f084d16b654984cf06ee2a4214cc01b00be0f6c04c85e90bca17b41ee83cd0fd620443e8838f053215d440a849318ae2d441c482af05660bac40287ff03fe1fd40c685ad0b6207cc5b0861d155e293406388128533122c1d187490dda31ea00dc3db013217a42f285ed07ba17146958a830036133c54883771569006e1ee83db0bda17942f480991506006c3018a7480370f741ed85ed0bca17a404c8a83079a0d8c2e2801b0fd620441c7829902ce299c5b4801d14b90a661b18811053220143d38b69003a0c7454047a7863a2a1214cc3630a2617145a888150aea1e9c3eb829915192a0e6958a9d14f62a4c6d48dad02ce2a0c18e87eb102220142ba8b51102936b653d8a651b5706ac3f54da986c227962678a9893bb133c53c460587b602642f485e50bda0f7425c89ed099e133430247138a2a14dc3bc85bf01f22adc4ed8aaf13cd18164f589e90c0a06444f0818d0a2a27940cf89dd049e034c5b087128c0b23b407e8d2b0a4e) (q (ReplayFast.packedGroup 6 0x4c4084843f0276053c0ea81eb03e3265c4c2897112a2269403a84ef0f0d07ae1a78355129e25bc4ca807504d6108426787091a06116c38c893f0c7610342fe89b083ab270c1aa89b2835710b44fb414f829e0d6c1b389a4829f26d41aa89a6827704ec1aa835f135104ee4db836b1349017e012805f02fe05dc4c5817b13360c740bf816912ee05ec4cd895704d60afc1628177005a00941a782c3050218cc0f9898b125e075415b8325118504c60128051069e1d92087c6830cfe092a06dc02500bf0d3c6c1402582fe009402f80db1375017e012817f027616fc0bd899b02d225dc0bb898b00be255c66c867f0092147455b86bb19de1eac07c81d104c6053c20b8d3713a1036e012817f027616fc0bd899b02d225dc0bb898b00be255c340867f01b624bc0ea804101f20544035850d04c60a3c4ea40db82fe05a40bb817b004a262c09d85bf133625dc02f895719720a6202fc6830cfe01143c5826b0f5614340a881eb13a1009609d8cd90b7e05ec0bb81690d060afc33f82c301b625a43bd874b004a0a0402f85150ec604c4087868108de19fc23a894d123a255402581f112be06ac4a884370092194c3d5852312b506ae3418477058e11bc234852919b6141c284894f12b225740d5895306f609820f8c95508de11d4318826d1b0210e40a9895103ae01dc4ad41318ec61454098894d123a07c44af826d0d76054c4a881d706fa2abc4ad41f18cfe10944a88049156e33bc3d581d1082e34dc4ad41318a2a1a0c33f810f808a1e2c69181550f56267c4d181d10359017e0b482c3057e05ec012828102ee04ec06d8cd9005a1a0433f8949021e04244b880a3008e09344ba833d12fe105c329852300be25ec49183b9009625cc1bf8070821f00940b4894902f625b416182bf050205dc09d80db12d21dfc63b8793005a11bc23a81310a5225fc0f889750872043a0f8c05106fa01c2098c1f100a21a0c34084e712de14244be813112fe09bc2fe863b082e10741a5837d12e904c6340867f0ca6109409841f18d061a0433f850d0a22139c4bf896f0a12194c212897d0263105c4ba83fd088d00960b4817702f604ec06d89690ef61d2c012850d0a2a07c4084402582d205dc0bd813b01b616fc340867f026200943b1815502ae0744131814f04e60b56294828f8866194a139ccd90b7e1eac0ab826302aa07443b184770d0211bc234867f08ea09cc32985230e8224ca139c417067a1d04495414f84c605ec0a7822f8e82249a0a7c13b0b7e01ac3a08938804b04c40b4817702f604ec06d8cd9057e0b0c0a78971067a105c139822f05060092117c683058a0afc33f8523045e170a139c05f051e248a012c169189a24ec4b8817b02ee04ec06d89690ef61d2c66c802d12fe14644ba8c991b060dfc4b78973004a1d6c1048b9b121a25e41cb81c5012d053e0b4817b02ee04ec06d89690ef61d2c01682bf0586053c14181f105aa24ec4b7819f04e625d216ac04d189a0cfc03841f185860afc0b4817b029e0a0c01686830d0211a423a84e712de14240a3897d0eb224ec62680b7085a099a0a7c68308ee0b1c2378469084a09a466d897506f6141c284896f12e625e40d5897c826305a40bb817b0276036c4b4877b0e9616fc34184770d020b1c23784690cfe00040a781310a5210942198cdb0ca6142413181f112ea25bc696897c83e31d8c0a981d10e7a24b44948d2d126d04c60a7800102d205dc0bd813b01b625a43bd874b0b7e1a0c33f81f100920b54098834d03ae06b44df434d82a6098c3a04131858a1a0415f867f03a207d40a9852304c6194c4d2842f09de0cc44db83f7026234b44a08c7f138107c60b4817b029e00040bb813b01b625a43bd874b058a0afc0f881f512de2e6c291896f12e2010c491804d0d061a0433f811d19e616e44868b91073e141c4bc41f192e2010c6448922829f05a40bb817b0276036c2df814f03e20b544b8804312450b563b18049125507c616182bf03e1053e0a7829985860afc0b4817b03e30a0c39c414f83e205a40bb817b0276036c16282bf03e61edc0a7829883e30b0c15f816902f60a0c00081770276036c2df8683058a19fc0f881f30fe20a643b181d7049624d214cc6830cfe248c0ec824b12f507c616182bf02d205ec14181770276036c4b4877b0e9616fc34182c50d0207c40a9874103ea149455784e706f625bc2838973041225e2125c5250b8507c60e882c3057e05a40bd82830e81036e2df896b1302145403a894b03e21dec3a580db132609b403586bb130a092c139c37d0f11092e4c48983000200b40cf8c7d1a5a24f41fb899104ae33e206dc5bf130207c43bd874b00ea252c66c868308ee0b1c237846901b62624125898504d2336c1bd85070a12260c4c3898d03562642125c98100ea252c33f8ab70d7633bc0e88263082e34dc4c783c5051e249206dc5bf0cfe10942178985156e1aec0e882631a6e263c1e280db124904ee0bb816902fe1de409d898b12d607c628a853b09de260a09dc7790e6e05ec0b4817f005a0afc1618969133625dc09d89bb009207c43188d810e5a01ac14189cb12ae1c2c3938cef082e03b408e892f077627141bf8cd684471a0c34084e7135614243ac89d283e305fc0b4817702f61de44b48737027626ec4ea81f10496148c1118246849725dc28e804902aa) (ReplayFast.packedGroup 6 0xdbc19783971ac20fdc00a805f006e07ac341867d006602dc0f8803b029e065c13180d501a2051c09f859b041226f40858061122508263418477058e11bc2348d1919b610b44e641f1816e00cc3418477058e11bc234897112fe336c0a380d483d70dbc27782bf058618c428882830a761dec3bc874b0b7e33c44b8897d00b631e43ac8975127610b464b403786de13bc00e86830d0219f428481eb0a2214ec3bd87790f021d2c2df8d0f1ac20cbc67883f7072e18bc0a2813f0b3625e40308067121a00dc67b892283d714241b784ef0d0611dc34082c708de11a40f884e719b6143429d87811a1e07aa0fac3f704ae18ba0f8c36f09de00744b889c31b4e1e04687814f0cae26da0f5c97f03bf00ec0b441dd8d0611dc163846f08d226cc66d89a4829f0ddc6bc405f932a25b4012805f132e053c0c8899b09de009447c83570a3a007401d84290b8a04c42e9899c829f009447c805f132e0d5c4b682c5057e19fc0bc85031302091c2a185490a3e07d44cf81d711a61684468405f8d061a0402f899b0a060ef202fc96d002a009447c803b00be268c28d82c3057e0a0c298836f0322053c292899f03ba1d7c2e285c7026226720eec03b0ef216fc0aa892103a208ba0a7c4ef0a36009447c801d00761a0c340867f09ce141c284899d13422a842fe877b0ef2339c3a585bf0ab208240aa899f133207442f685ba80bf1a0c23b8681058e11bc234867f04d210cc2948cdb069e194c274854f04c6065c4cd4015804a017c0bc801511f225b44cd803b0a2a053c4ca81d583aa29820edc03b03ab1e046878168829f0dbc4ca40a386de14ea030c01709d62d9a00ac05f02f2009400a80a3029e25dc4ab803b0a3633c43858d0f13560074033834f00361d0c11981d500c2101c0a689d309b6364c20a41d5800e00cc4a286371a0501860bc8977007606ec48c801700c1053e02f801505860afc140814f03b604c40ea894912f209bc2e3887e83ab076c0988511014600ec678870b0b7e343c3bc81d502d226b20edc511014617140ed853d0a6e0dbc26a896f04da33c438487190d2e18e20edc7790f0216fc6878cf1129200e40b4896e829f0054288805f014618c40bc82c3057e0a040a781db042e07744a4897b007217b42f3897312f20dd427585390cd21e045b08d0f1a7624ea0eec14f0a2200ec67887550b7e0dbc1b187790a6e13a43418681134a139c29289ae83b7053c09881dd09d6076c4bc41dd8a2214dc3bc85bf03ba33c40ef897a83bb077401d823a83bb2524137887e829f14442e2813103ba25e44a4897b09d6077c29d877919b209340a741df86c6053e0a7897083bb17140ed41318d0619f409841db807601ac3858d0f00d200ec035870b1a1e05a41b189a5135e053e341867f1871028e0bc8025120623d447980a303b6073c483852511fa053c39641db9a4616fc3bc8515004a14dc27788fa839f1a0c33e85c50b8e2414098c1bd1a3d028e69185bf0ef2145401286830d0219fc47d84ef0a6e17142738507120a171c2dc8906802b017c0bc82c3057e0a0401286810cfe0054051890311ea23cc485851500ea14a42df86530ef223ec2158ccd1201028e34184770d020b1c23784690cfe028c4bb894912fe00e42948cdb0ca614244b7842b12fa05a44ba81310d99028e01d80a30a5227544af80750e16343c4d9816986de037a051c03b0d061a0433f84e709d21424051816903b6194c21581ce83b71afc4af41cf8a2a00ec35f853b129e25744aa81310ef505a605186810cfe27544d589d30ca60074033842b0d9a272c098c74b18f1028e340867f014627544d5865306da10ac4e540a38d0219fc1bb836f136626a42158652802b017c0bc82c3057e0a0401280150146006c0988363027504c6012814f11f9028e4f981690146240c47a81cf11f5028e0b48131014505a6340867f12ae257c4a8894f0212194c20b8276826309ac09886f300ea26ea098c6810cfe1c243858cb11a1e34940338417003a194c4d940a392ee25c4301896e802b00944f9805f02f2143400a897711ea25244b8897f06c604c43658d0f19b21e040518d7312ea195c4be413186c6019c00e896e802b009402f8179002a148c4ea890b12be270c1b18075112a1c2a00ac02513e6017c0bc82c3057e0a0400a826b11e6255c4a8895b02621de42df8ab70b4a253c1b18b7e829f009406dc90306aa23ea00ac50d02ae16fc3bc8709192a136c0bc80250d0619f40b480db03a2082c1088595002a053c4818907120a075627585c70a6d00562868025002a240c69c8904802b136c2868753002a0a420b4c025137626fc65588fd02770dbc4d240db8a1a055c2df87790e16343c3848c9509b605e40fe802501b6171410b813b029e240c68088fa829f00941b1801a8277009429e89030522019c00ac233002a0532098c8f312ae256c1b18caa81b719fc33e813101b60d3c33f88830b52274429e86ad052504c633f867d026204ec48389d106c60a4c46c86a911b504ee33f867d03be076c0ee87ad11c623843598292826319fc33e80db9192232c35288cc80bf00940c88547004a06442818246804b05a40bb817b004a0d3c02f80db02622afc09d84250212053c1aa894f12de26544c180750b7e1de432b80090f05053e08481f08263036c02f802502f605dc0b4846f08ea))))) (q (q (q (ReplayFast.packedGroup 6 0x19fc48387ab008a23cc00082d5121500060048025120e00540ba88f700be1de42df87ab000200dc08580a302fa18c4333806b11f5042e0048025002a05d447b803700be1de42df876311de145403082630cbe242c69188f3085a10f2051c009004a00540ba88f7006e017c3bc85bf0ec623bc02b834f155e241c3d5804511e6028c480842d068d028e1b588fa80f30d543ac406182a61aec0e881d711fa043c483405f8012009447d8025002a05d400488f7006e14542778d010a7614dc47e834f0b96017c4834009806e00540ba80790e0a16fc3a587790012198c0514009806e002401b80790b7e1de44b180608213071468f406180f216fc3bc87050e9600dc00a817500c2028c0048da706ee0dbc4d440a38d0219f412885090c5e0fdc06f80a31305037e277836f1ac1028e4d483770e89018600a866300f216fc3bc870b1a1e00dc0ba800900c2028c1ba836f134d028e28a85390146260c2ef89a6814700ec06f4061802a198c03c85bf0ef21c2c68787050e9600ec01b851502ea1a0c33e80a3069e0de44c289a512c2018400e8b9b122626f41cb8507016b07142cd40a38012028c0048983134a017c4d785cb0a6d01e601d8037002a05d403c834f06de0d8c4c187ab134a017c4d74079806e00540ba80b50212042c03c8744821700740354109806e04240ed8079807600540ba8037016a1e0468789610ef21eac3b1876103a226bc494891100f2042c691894f00a6043c32889a4821726bc341867f035a26ca084c0091b4d02d628a803b03aa260a035c4ef0d0219f412885090c5e0fdc1988c471b4d01862eb845c80bf1a0c16282bf0cfe149455781f30b8500de00a817d12ee009401b895700be26ac1a7890300760db400d89cb0cbe198c4ea89d304e2146c2fe81570e121c6431d8639082e1a5c35e89d080bf0a9c0be8025120600ec0ba898b0d061a044d5801d00ca1b34365874b0b7e1eac4e8805f1376149427384e90a0e14246b0832f139e274c1fb83fd0736272c4e28b6d0446052400780d51289017e3968b8b13aa197c4e54037802a0a84153817d12ee00944818175131626ac00e803700be01846bc8025120600ec34186810d9a1b2c3a585bf0f56274429284e7044613a40a4894500e63582030c36906da27144e5842d0d1e346426d800b0299017e012801502ea05f41508903006e25dc01d898b0d061a040d2814309ce14944e885cf040d00de48189ab003a25dc4c589bb0036147439c892f01f21c2c6878d78802b009415f82c3002a017c01b806b00c206444bb80b5050604244dd80b513aa09b434184770d0211a433f89ab0216085c0a181bd0376082c27389cf07622464292839f118e274446f85a311b9042e00e805b13aa33c43858d0f00761a0433e811f128a1cd4085806713a6002c0a2814906da18bc4e5844f01dd047e05b8b610cda10b468c410b8e6a1d0c4e98233080d042602f803700c225dc0358015004a064405a89d519e21c2c687803b066a26ac00d80de816b26ac05a8025003a047c0848657139635e4366874b0262273c27a810b154e2d844a241318d0619f40de859b16c20e5c0e989448213009408f801d016a1a0c23b84690cfa04244e781bd0262179c2cd82110bde27441d587970f3624ba08fc34f04d2006a084c9d309f202d415b82c30216053c119825d021224640cb811f1a79065e39d878f1a8e0fdc30a4109803a04220a7c56713a611dc2348475029a00cc0188945082624641d88241080a0e7c46a410b803a06ec48c8109873e0cbc39f86d51af102d601d80250d0219fc26d85070a1205240a389cf13a626ac00e81091376006c28e80b502ae098c3298417085e2aec4e541099356274c01d86830d0219fc1348433069e194c13180b502ae054426b851703a20e4c4e889450b7617b405b838b08ae035205ac7050e961d6469e894500e70fdc67c406b806e009448180618a06151c123403780be005401282bf058614c40c8803711ea23ec28a84ef00c223f40358001008223bc65c8283121609b40398da70a6e0d3c0e78aaf120d01ce012890b09de1454340867d0ef61de43a585bf0f26054c0e880a7082e10b431d89010bfa0dac0cf8909066223c428481f480d7009403088fd0a2a1a0433f80730ef216fc03581571216098c16a4073804a018447e805b09de14545568901085a01cc485823b0a6e0d3c0e7875d120d01ce66e826880c3009468084ef06aa012411d890b0a2a23ac06c86730cfe1dec3bc87810e9616fc66c815502ae0cf40e8826304ca105c2548d37120e0f141df85a711de339c0298d650ca20fac476807300421b0c198832f0906317438680b50eb217fa01bc0250a62064402f8015006e180c1b1803d0a2625bc03089b30216042429e410b86c600f4289867f0ef216fc66c815502ae0cf40e88263082e34dc4d783c5014e24a2030ccf119c2042a01bc0250a62064402f8015006e25bc4d2803b00c233c42df877902160dd41bb89a70d2626a2085c5150eaa042669c85c5026226b2030c9a50d0219fc4d981dd086614a413484e90ca60d3c3b8403780be0054277836f006e07ac030874b0ef614ec6d38109197225fa030c01500be00dc0f5836f09de35841fb80611a1e1e0429d8da709ae25f40f883931275018602f803706de01840ef897d0eb224ea030c4ef003a) (ReplayFast.packedGroup 6 0x7ea085c2a5064904262c48b2681e30bbc2c5844881c3352c3a7840881bf08c403f40db83fe02de0ca80b58142078a053c4990147162c5754097861a07ea03cc2f1022501ce14b853e80d712744b34069844e0c4c689406786261c52032cb510255018e24980ea802f005c5e340618b82333a02fcbbd06ae2f1a02ecd9906c20ddc1b68bec80a70d4c1af8a1880930dac5124047874e070404b404384362e2201ec4c708f100e61b78a20806f0b8410a8c4a804b0b7c639401b896e319200cc5230bce357a00bcbd308422ce200ac4db09c2165a004c4931aa500060008015069e34ac00a8009000205ac01288fd027626ea00ac009000205ac00a801713762ad40048017000205944c2816b13761a0c33f85c50b9635044df4017800200dc283852d002a05940b580171316263455a86830cfe17142e385b9131d005e00080370a0e14b400a86830cfe0124000816b002a005c01b85070a12006c296805d0292051c01e8019028613a400e867d13a6273c4ab803900ca1b343a5832f18f20e5c4e58379008d00664e28019138d00f601e89c51392271c02185d7128614f46238758807b1a0c33f868f007a012655a85c50bae172c2dc89d6807b00744e989cb16d634b200dc015001200040b2816b134a26ac4c180370a0e26b400cc5d71569005e00480010032142401b89a50002006428480370012006c4de816b13760054341867d002e0e5c1ce859b038a244a00bc4ef003a005a00dc00102d6002400c8509006e26ec0b289850bbe0f34012868308ee1a04234856707520e144d2839b11ce33ac2fa4019802a00040b580250032006c01e803709d2012402985d5123e14e2029c9ab12ae00741cd803900c5012602e852d193a0f34296805d03d1011e44b88930aea2142021c46908ea02dc64e8266807b006c2b38019002a0024000816502d626ec02189848037006c00c80150002059401e8507131a010e48f8138807b006c00c8015001200040b286830cfa00dc4c289c1134a177c6b9801d01c21dec489874b19a60e5c05a89bc806f1a0c3408da280370024000816b0d061a044dd89cf0a5a00da00cc015000205940b586830d02143400c801b139e00de28384e6803700040b58165002a006455a8009000205943418477058e11bc234801b0bbe14444c28993131a141c66d401b800205940b586811316273c2e8850716e6274200cc0190bb217544c5401980322ad44d5401989a600741cd801796d60cba00ac0090002059c0b2816b004a1a0c23b868108d2240c47b88fd0a5a017427388fb09d2141c28481430292051c48289090bae14f43bd87850e96005400b890716da23fc1d4839b065600646978576803319f4450860f0ad622fa00bc8f7120624142eb88fb08ee11a433e859f069223fc2fa83a90736235c474860f0655005647c890911ee175c29e877f192a1dec3a588fb00ba14b448083fd1a5a0cac010839711da005c00a8906802f32cc369401591ee167c26182c5057e33dc0fc4009802a00040b580250012240c289816511ee23ec277846b0d021a0c00b8025000200240b58903002a0064479801b09ce056c0ae8527120e0f1405388ee8037144c3418681082e0cf402188ef09ce057439c4019802e0054000802500121a0c340824d0032242a00bc00102d60094004890311f613bc00a851302ca23dc0b388f90d020adc15f867d0cfe136c28385090292051c48289090272175c3bd874b0eb223c400b833d082e006c479824d1216194c1928159063a34bc03085f311c9006e3a5875911e21e3401b80b7121603542fe83f70c220cac2b48ce6802f144c0238c7d00e623ca00ac00102d6009406d8009866a00040b580250012006c000816502d600244c58167133600f44d5801d00ce1b3436586cf0da21d2c66c8ce5192a012400a89d1078a24bc1dc80171389012601e8009000205ac4d5801d00ce1b2c66c86cd0e961a0c34089cb18f213dc4e989d50a12006629584e6802f00744c5899b056e0afc33e801712ae09344ea865713a60c9427c831d06620a54307888e802f0adc15f811d099e0c9409940158d0619fc29385c30b7207442e28d4c8013180c1b185131ade2ddc20b800913621424000816513060d8c289803d002a253c01b89b309ee26a400b891100921e046878067003224fc12b83b280931a0c33e80f10a7a26b42e28108802f0d8c340801700d22da468789ad0f0232d45b989ae806f1a0433f852b04fe194a00ac41b049a26a432b89b280130d8c289891f1ae500060008037004a23d44b7801502ea25ac004860312e100261b7804912ea198c4be865f12fe32043bd87810e96343c06f83f7001101261b7868308ee0b1c2378469009225fc66d85070a1225e44be85d7080631e2024c36f09de0074340867d0a222dc40cf877b12761d2c12780df1a5a0fdc56c897c801300743ac893b0066093c06a80b71aee2522000c025001223ec0048025002a05d447b803700be1de42df876311de000447e80490f56241c55b81d100c2148c4858d2311e6014c66c877b0e9613bc1aa851907f6240405b866311e201e448440618d0619fc2e140018012009401b805f0ef216fc28a86830d02028c08589010002149408784e703a223ec284815518fa0ff44844001804a00dc28a8009002a05d447b805f0ef216fc03082630d02)) (q (ReplayFast.packedGroup 6 0x1304080807d064208541708d150ed203f425e830b01c607641f683d50b2604620ecc0af0982034c20483d50b260f8c0fc8aff162a2a8c2e781d90ff10c863b482e1042a2cac25d830d0d1631b40968b8d01c6100a03ec4c102021da417082151656048c03e84370b260f5203ec0fb05c219fc25d830d0d1631b4327842f07e601f208cc2e1042a2cac33e849908f22bac26c855d02320c8221bc43f087a10dc3558393102d10fe3f086ab0fc910f63fc86ab0ff910de41087e50446206a0cec2230f6501f603e819c885f1a2c2018c6c833b357c0ce85bc838b34c421b4141958e0504551419b85c20aa410a8d1482bf18fc0e240e38022002c05580e28233066c1ca4001800217cc2e1815f09ba04620f7c2e101fa12f418581ef085e10e2219cd8709cd07163248659038a1122217c7a50869025604a80f28857012c28741bf855206fa20ac453055231246598557198e14241bd43b788ca0ff45788434857f2114358884683df0fc46b88ca709cd04661bd81ef194d040608c83b7189e1e5420a842b057e0404629442d86ee0dac50a442b823210ac1dbc3b70f290b0615382c088571abc35a84151171077630c81dc8233109c2c981191016201c355880f021e2d643ee82230fe504662c986b70d5e205c41084bb021e2d6432287e10ff207e4050c38f01420462213c4270853202c358880c884f1adc35a881e884b1aac44844158982104e08781328823085c682424b87a2206a0eec44f0c8a199c2a8844f07da12ec322824b03ba30ec21a440d81fe346a204c7730f85073634d87f2833b06740e644038c9a19fc2018231194e07a2201c4db09be13741188cd082bf100c0af87068807138c272870687fb11943be41c78332082c0e3411f96b600e408f8be8868715142a684e682bf08c465340d5805601e2045c34302be14ba009c0d50026022c03c43fb80220fcc55e408d85da0232116c22d04fd09d62d9827487d72124353884687ab318c35386ab11690c8619082a313f90f361848042878b003c00380d48173128405c42f595661d1c32b8583016108be2d9822f16a6118c17a86430c7a0f0c5ae869e87871d9c34e40b9878a0c5c17880fb0cfa322c1e18b57164e185c30f8015190e125c2ce80b904620f266d0807887870bc45ab8b5f00de185c1e143c58c0e07243f483c3990e190c34e43c18d5a22ba1dfc63d190d07162c881c4877b30cc34d43bb8aa619a21dccca307530f741d4438985c20e221d9c2190d8d0eae24883d907531164075437f86fe0ba21d0c21902150e7e25080a2873b159c196439b8c860552111c4b104450b062a982c10cdd088e2d280a10d3631c41114393894e0e461e8838f0d3602842d48aee8713086459541e58c3219a42a581e509cd067e4b38c5b05d6188c23284630b0615e40b487670572182c0cf868c86f7192431f84e686f300546af43638b5608ba071c4bd01c604820edc2f102ea01bc5b2855b03b50a060f4828103ba0c5c29285bc869b16bc0ba41d7862e075a162c2c509a10b0610b813f198d03462bf84e6805f00bc6b580d08297151c09f8c2f02960b040ce861b09cd0d2e1528d8b01a5090e121861302790d26282855d09cd01160228d50867b35a426c4331992604ca197c5a9016d0cb6044839118f50cae25a845118c90c7622c8c6486270b9403742d58bf2156c2fd427d832200b40c5427984fa09e416442cf8a9e1892163c489071e1182162c4b9025503be005800701dd0b0e35782bf8d4e223a029c36100a500e61b38038856f080468b42998bc62b72086c44d02190a561708cfe82a70c1c0a94069853601a2000c2b70001069e16c81a683630b640d841e18e66078203ec0fb00f90a4e0de8d9a851f13fc6bd414b89fe052a141c3070a41035e17780d6850312ec0f4868a84ff19f46ba4105859e122c08242778cbe195c12f427387d20382136c1ff063d099e24e8d5a83a7197c5594079894201e20e7c26703a6073c59941d384e2074c5cf4267976e074c59d411b8b52028408d42658b8617da130c3dd1935095e1108b2c84ab123c22a84d084a303dc2588250845308a41968b8284a30e3c381424f96ae0024095424d8c421154208424b897634a2124c23d0e42333a123c4b716a508ee1578280845f15e41178c6d08c611b462b82b30ac908be15782bb18ae119c2b24227851a0922111c3d3079108261ea87c883f313041ea88b1113d07ce0fc8b7303e5081e1e887de83eb014c5094095801a001c04a41f18cea121436d41eb96022b9420d8afc8343068466f41e98c9e193427341e3987a002c66b41df896e35520eec4bb0d19076e2508b2716ae07246c841d7896e124c34581c318d9038624380c701c1062632e818883ab12dc05741d384de09ac5d041cf967609b4597416989b2118c3b3868a807713bc01d81690eee369a0e4c2ef0fd2181c62b81c58b02139a0e1c5231982315a0ddc64718cd06b62ad852509cd067e2d78b5c832f154c2fc410d896a04320bec0310386095420341758976191434641678a2213b429b415d9afe1cc20acc00b1a0d055625b868c82a70a5c64f414f84360aa4592414985ca2e22065c0cb05910006162800082770d6c1ba8a1280e70b7c039400180020722088c2d90221042e16f810a82730bf4098c0dd0959047e1b18a148227196c559410f8632) (ReplayFast.packedGroup 6 0x19bc03c817b010a08a40f585dd045a0ca461886fb0cf60942116cbff181210745a141eb802e07ac1ff8b35083a2f0a0e0c15b03320234292834103ee329400941bd85de2dbc24981c91642315c2c0822d052e05841938283038206f403c83c50416151c1f08bf70b922fe40ea8cfb038613445c78274858f20fc35688488507124c0e483e10506173c2ee8bf90a3e2fda116c3d70f7d02960cc830f045900ee2d285a110d1007e00e84930392035c05282ef18ae2dbc1638547037a07042868b2101a60694166834f08b202bc14585a502c200ec0c0816f003e0ca4173844b15ee2bec58d8c3119222ab2173cb9917ce2c6436c8c2880770d3c1c3852d003e0ca4173844b15f62c6c01d89f085cf30a45da803b1465007e6028a8f16fa2eac2788da7003e2e72166c2ef16de2c8406983e1052e05841eb832708122c1a0faca2300ba07d2163c257003a124c16382c508b20a5c141832702c10b1e12b801d1642034c26780af051616940b08bd117820ffc581416191121ab445440a5825603f424987e903920bbc5b78b2118ae160426c85050cfa066418a827f04160c540cc84b901fa07cc052811d072a11e4060823107ea19040b0845108761494621429b905a2224063886c852f2214356889885172184356886885072eec2e685db1782147c5df42758cde063c22c8d8881af0074177849301ae075c0cec19d0f6d095e3db82030f7900763e387c10472095c2cc87cb0f921a943e68129003a1edc3d881110f6900760ef856f025209b404c801d041e29f200ec5e10bba2a5c54e84cf07c20e0454d834f13da2a3400e84010caa2a7a136c7b101121ed212bc7c90f961a94121424b824e1eca121c0370f9908e63e587bd0d661f22117c64502a9084e09287b2840f152c273414f89f6090a062c2970c8e2cac2ce80c50ac6053a0fcc2cd05f209b20f7c4c101c506de17083b2834f191c2ce8301053616ac2d781e508b601f209bc62318b60a6c2c185790c820eea081c2d905be096c12e81370186040c3758711036d05a637b87af0d31054e31483ee829f2e542de852702a50526173862318b6181c2c081688107179c593407d8aa619ba000c083000201f444386af16b2228a03ec07d0002227c04b86ab114501f6041827504260c2400088a30d4e0524450400187a2053c03e8001021e035606a86b70849035645b86af1119000603e8083029e000418a81f90246025c0d38d8b022a0354355857115ce314206ac4c107c6026423e88b7186e20cc0f788a5094a0e3c33b89150dca1bac37380d4834f2164355885c81030844654407d810609d43e6807d0d5e1ef203ec001010609d40a783150426048c04c807d01020b940d3832481ab1b8c391876f0e560fe406a41a78516084c3da87cd0f621f0c33b80891b1e00941a587bb0f72102417f8221034e292a040c67d097a03f424c808115d615e41fd41f983f60f520a7c08316b2020c0fc814f07aa22dc35b8d59112107e604186af0d56053c1ea8d591119053e260813301061304184814e83df216463d883283c30fc43f741dd8fca1abc3ee414f8d82010a073c2a318a902de10885b11a39029e35787ce81071edc05b809701061f32045c2db0aea19d463d80890dca1bac67487250e2208e2041c7c101061aac3e44083816e029c0008083164e2d5c6458b650af2160c018854104360aa414182ab082a022c1da814e8107029c05b81230105029e05b81f905ca06e418580428107129c34a839107d50206172867d097a0c2c07e83ed0c5a126462b84d908f215e41ca80810106039c4fe408b96ca19242a0814f0116029c03841c5838a10d20ecc3031075066e41888a5022221520a5c2a7029504be33a82c6817308bc05c40f1859a078206ac481098902de06a86af033603c445181750b3e00046a487f7016e1fb2078c12f040e03c20cdc3d101e104be06a80f1021e1abc125410183b205d206ac0d501e304bc0cd86b510ce066c357812f10d2066c35b812f01e21304080886483372184097c0f1025e1abc35a81dd1172077435a84bb108e066c45041dd8d6e07740f4c6af0f9907760ee81fb055e2dbc32284bb03d20d340cf8b6503de028444d41ef8d360284378882f1aba21ba0f4c6450976028444f41dd89820404422412f81e204ba0ecc34d0b560772097c887107e04bc16188910976066e32280a0825f20fc443812f07262242097c83f195a2d5c5938505025e088c446412f89760d8c0f480a082030d345b2812e81e31ef435a86af01e21ef435781010f99057e4258c7b10510406649879481e3043c45c40e3866204d206ac3d1100d00ce676862709cd00c60a68033006201e2053c02901a900ee1b7803a80fb09d405140018202359c0008101012e01f405380a280030004080807d043213040cd82e1074232fc15282bb061634546be87cd0d4e1fec3f18393103100062608001025a01f4080839f0336028e3e586a70f9900062608b8d020201f410c82e106160c9409184bd1656038c00085510a961974332854103dd000608082e100fa086459583250516066c26081d90b26028c2c580f102be11942fd80010cc610d419f83de83b3066c0ec81f98d4e1f2a0ecc8231006207440082570fb5046608c87fc8337025c08041198d361f9203ec101098201f40568123033501f6260807d025a))) (q (q (ReplayFast.packedGroup 6 0x35a065c0cb0dde1db425187cb08fe082426240d79b2e1ac445240cb8c961eea033c2df0cfe032c033406b8f8a035403580010fa602a4051406b812e0f540358000818b1e7427340a985be02a2034c16d038900ce6768645069a05d42d5803309ce152c333406780d22cc403380c508e209e2021c30d0085035600c8c4e8197094c0d340a98546342a00cc0190f6d027e3048230803300643dc408b831609f456040198116027c25f8d5501360c64085801918b602a405ac7c90d621f2a054c31905be010a04fc08b0152027c05a8428813f330c02a87470c4e152c15381470316027c285408b8116032c18582df024620dc35580431065032e054808b105a224464582c2816f051c285408b890203d425280b70002028c31687c10f8a1f343e1838f0d5616a404587c9026e1eea05bc06b014502d617583190c460524224809b093e0de2054c6b70d6a0c6c054887110ca22d4175862301aa316c5ab8319093e05242b38833113e0cb442c40a98636130435787cb0152038c43a40a9833e322c65f806b18b621a442e8837073a228a052cd5f09b6311204cc09d0131028617982c8813f179c04d409d813a10b4009409d86ca0dc41b98a188133285c5134095856208ea046c31716be023403782b1012a321c0d084e6812b185c65d408d89c216dc1e1403185e212841448030811719dc1f486e10d3101f621d83fd035a315a00ac30503b1004616e82db104d001600887c7000a00546b381270116218c420808d11460e2443c81930c6218d444e8451055201f2046c2a9036d022e0938af30712090c3d987cb091212cc07b86770f6e2ae43dd8b93071e064c2d486f50df2118431886350d920f9c3e283cb096a114458e401f910218d44564015800a1f1c00887c10f6a00540948063003e00943d8824b18f61bb425987a9091603d43e587b90aea091416b812f0f8618341f3848f08aa103a00fc01f002b1f0409480150496018c3db83050cee09b43da80f7032a1f2c3d8848905ba15d40838ce901161b9430687b90552086c392821f0205018e5a880090c2e2d742a085790b062c84154821b055633ac2958197099e06fa00ac24b0252005413687b10f96041c37286ef0d361eda00ac6910f9900163e38011000a00543de8063003d02260b4864a802b1f0400a87bc810f183c07040158f8e0044002801500c72bcc0404015802a154c10b87cd0f66084c0dd874700aa161c0a18087039602540c640158f6e04543e684b703762ae43dd801507721efa00ac38f079e018a002c7c7002200543e080050f79021e1ee8554800b001412387cd01031aa43e540058f6a124c043826d01021ec43df848b18f6001437585670e460e3c1e783a2810311641ee82c4800b084468280050101021e5908125164e2d942c180310b621504108815b016e09840c680a90c65007e12387cc802b1f1c00887c10f6e1ef400a801f0d521f3200fc7b5003e09b400a81ff032a0be43e587b10f9a124c245832d0a0219dc2b381b118ae0bac3dc401f824a1ed40ff80150f9a0cbc3d940158f821edc3de801f002a1ed42ba832d0f61005600f8125002a1ed2031c0a1078e19143e2401583761ecc3dd80150d35007e00f809b024a09b400287cb05ea018a00fc12b003e2d943e5401f8b5e0e6a00ac67501ee00542ba81ff032a0b4417c86f10dee1c3c3d186b901e206d40d98b29044a027c04e808709f61b0c380813c803b0b941e6401585f20a34110815d03f100463e3801d00221f243e08015003e049c0ce401f80122d4428282e5092619f4184820d03320a5415a827f067a049c0f98ca5053900563e48b51001214142cb855f0ab61a44172867d1642362c6ac812901a600544298863114620bc437889b040206542d183030cee03d416c8d4b018e2c0c37289470646032a00acb211b16034c348809904da0054425885d104e213442a85a3018e294200ac01f040204440ca8c3f18bd004600e80110f921ef4044808d10a6218c590886f0d5a228c0dd8879051a07e439787310dde1b9c00a882f1a96226c5b7831106f21a8200ac1bb10f204945938841002a076c325889c811b022459080a51096213410182f9059602344138c830376213c146831f0e621b9c0828d4b018609340cd408d824a0232052c0890ae2081405280b5043a09b404c8a7d025600546af809a803f15c4414801f02bd02d60528089051604443568836814b0224249867d01f6049424d8b57164e185c00a8349014a12dc0ed847907ea02ec1e440a5840a0a2c2d28195016a0b1a046c223107102263de87c101121ed4136857107a61ec42458c7b0dd61c8c591408985e2075c35687cc80db08143da401f8dd6122c044838f07a62802008c7c900da00745908af90c420044306889b110e218c4378203011a20bc00f812510822c8443782cb05f22c7c1de8878811b089c43c81bb003d01b63e4801d05de075c0088887003f1ab4451401397ee307c1b68a288023035c00e801f024a0b1c008820b0025004609282c7037a0044009c2230515004609282c705de2dbc0b084930fd2315c2c0834308b20724590801103820e0a008c49308b2049459084c70332120c1e987e905de315c2c08343039214345b780fb0ace069433e808d02b607041c3806d0026004465280a507f60e540fb80ed0f8a11e40e183e90176) (ReplayFast.packedGroup 6 0x1efa080c35f0f7d03a61ad87be81c70d643df40e186ae1efa06fc3550f7d036e1a987be81af0d443df40cb86761efa062c3390f7d02fe1bb87be813f0dd43df409786e21efa03ec5330f7d01de06280be80df145403b40658546019202cc01b01950106020811880672c8404e40138eea3634009401b8c8a025c019809f08a208bc5ac81fb021e167c15d80d700b2006c1d5806f0f321b1403e862f0cce04545c38c850fce02b455c8ac51586038c34380db108d016606f809f0976114406b849509a2043c0dd834d0752016206fc09f01be02643df40df813e12ec22880d7092a13441a783e081af043c04b812a80df027c0fd82bd16b208bc25d86450202123c08683ed0d8a041202fc3650f7d00ce04e84bb0c8a06ec228810f00be00cc06f84d080671914228805f0066026411781fb055e0ae45ac84bb0cfe11441f084910d8a33b4153806f0a8e19ac5c384e70c5215841d8840d1a86358a02fc1fb057a0abc15c845100662d641178b21037633b425d80970c8a035c002849107561b143df82a700de151c12c8b870296139c0b5817f0fce039402f8431039e21fc43b86b31101035e153806f02f2096200bc0170836106459d40c581c22d342108c2a81832cdc00b841d179902fe5a48c13083a3072009c01307161efa05dc3370f7d024e64c80ef012502862d8854316c500e61c280390f7d012602487be813f025c209408385d2063a032c215027e096a031c58d0151016e1ed858d082100c61cb8004800300042c4800480032c9c00080050fa600c42f883db026900c62a0854b0002099c65b861705660312000c6850b8a00c40004053854203b2018c09f0bce160c032805b01062bcc02980a10c2e2dcc031849309a212e4590812b00620632050c49309a212e4127405380b6124c04184d10972014c17882e50255014e050809f0b12016c249808309a212e45798b211b0a018c09580531b121f52050c09f00b6124c04184d10972093c30b811b16b9027e2498b51164e016c04182c480cb016c249808309a212e42a085e316ca0192041c0830bc6198405840838106099c002408388b2016c30f86170cc6027c24985e718ae020c5798005185a0eb4675817d1b4a03cc0c7409f80b6185c30f866315e62c8416a85fb19d6022a02dc6850b8a00041ed800480b32d4c33f864502ea00cc04f85e90b5617b402c8d090cce035c66b80e9031a016c20381430865027e3228175087610e42f485ab0bda34ac38f83f10cce139c284818c80fb1254075812501f606ec25b867f16422d5c24d8b270c2e0f841d283a708f201e405d83c507ea03a403e4069813e028202cc4bb00b2015403480bf01d101de690807480af015c03b40018f920004060800480a70bc45b78109078a014a055c0ab0591046e2a883dd0a4a0e0a08cc5171b65045633381830cd504460358c3481a3163c068410581ca0a02081c37d0ee9038e447886d0c1e2222070c41908362d3a01cc0e1023e00e409d40e1823e03841b483511449038650c835d17d9032e1a28aed0a4a0552037c2a70cdd017e02f8d111411017e02f836d06c22ee2004cb510afe002428282e500de11441bd81be8173083c3db40a987b617ea000c0011165027600087c6800b0004002409980020eac0024043808601b618b8ab080870efc5aa4037855e1c5a009c099013a00dc009836917fd00de1ba8d9c803b01b43e4401985f602a2000c0190f72000401b87c90d561f32000c001006e02e2000c043003a0002053cda501e5000601b8043014e032c05c80371b1600043e087cd0f861f1433b84a708860fa409187c3046611ec3d8840901ea038451840cb80861304060c1090fa604d205cc1e90f79029e01b80a70f6e1ecc3e083930f99029e01b804302121f4c2c481dd062202e40538d4b0dca1bbc08c86af0399029e05387da81732024357881c816b15ec6348cf503c9028e11e803e8087028c01bc043006e07ba055c27b0179010e01b8043084d00de01b80ab1ab202d2055c0b919860c340218233016a0b9404d8ab3097e03f433f8c8d0ac602f405580ca816b010c05a40b9806e030435881b901c602e43e540e381821ecc3da82b70f6d03063e480438182010c6308cc300aa1d1c2a584bf0c56026c2d58ab30a46086c154828f02c6064413e80e306fe040a021c4c1008604b2081c66f0ce214243b3404381820b8c02140c183de1ef435a87ca80fb07ec15c80c1055e19140ba807d07fa187c26c40ff906e2094415811b105103c62c280e281cf192c34d885e81c717dc2fd85ab040d038637286e90dce1b8c3a6876f07321312043c3e9010d036e43380db10b50276220809c80c72bcc03140c18c7e078204fc0c1013d037e23183b681af03fc1fd40d58046053a066cba717fe01d45a040cb8f32037a054c2f71179017630d80a880a734cc03c40198982014c099823300ce0062029c2330032014c0658c8b02460172065c4c1041e04d2029c23300320c54085805319160176161842718c222e435a889080a708cc00c831502161e52024ca2303ea017402980488153189c643809a80d70514662406785be039a00cc0190982019c67e80a280cf0354054801901aa01ac2608cfd057e105c03380ed061a042c152812d019618a4066825f02f2054c0b28209015a2ae41f281411555032e20b80cb0886)) (q (ReplayFast.packedGroup 6 0x34c04b409381262efc5e7811b1415034658680df160d017e02f80d081bb039c58b40d381a62f9406d8bda81a70cd406f80e0812f2f845ea811517bd01be27a806e80bf017c04b80d280bf0374071805f17d9037606e8bf681cf039c06d81151621039e5858101160903865ec810117a901be2e9806e81bb036c60640d381a2040408a8be881a303445fa8beb01d22ffa068c0d11816037c60f40d181ae0434609409d863a0272063c32b0139030e62c809c81832bd404e40098012027204cc0990139010e021809c817f0eac04e40bd8376027205cc1d5013902de394809c816b12d404e40b188aa0272056c451013902ae22c809c815312e404e40a787b60272052c4d10139026e248809c8127024c5de81191411024e05f8115140902360468093145e043451c40938232043c612408d9812287c04f8bfc81172d0c604842117d9022659f8b4501be2d2a024c387009100f604e849501f60e9401e407b82520272034c069011201ec5dc408980d201ec08d8a06810f1ab43e4408588560ba407782ac8107102c4b2402f824a027200bc017018100560418015005e04045f740839802309c06f8c1480ff2f2c5e080db17a101ce0ac8cd680db009c199406981162f1a033c06900ce043c0868a1080d32f5c507811917c5019e506809f17b501765a5810f1685016e08681191459015e35e8aed0d4500be00a8c02804b2f8c5eb80df17b9005608a80db182d004600a8005013a015c04e81270f66005402d809d0252004402e87cd060a001400a84af043600bc183829f16560ac4033828501b20092033c3db18d202a432d87d8805f004402e87cd060a0274257812702523354012c7b10812045a008c7cd060a001400a809d0f8a12bc10d812707b604a416f810b005e009415280730572004466a80e701fe045c378848d01861b9c3d1825d020e18340428d4f0d1101760028015013a1f3410d83db032e005404e800507b6086c3e284550b3e02243dd829f016a341202dc0050fa61f2a00ac09d0f92002c00a801880b300142c987cd0f92006635287ca80171f34005809d003204a402c8005048e023411c401982560164021801908aa0aa41674019803600143e283ab003204243e140198636006c00287c500b201b431880430a9e02340dd801900ba0a946574019899e01640368631000a091c04684b70376124400d80eb04aa110402d801906361f14033805d80d201743948843108e021c41e405d85fa037402e4069905621ec440808710d5017625687c2803300644458877107e04e444440198d66006202dc87f108a22ac09c88a4803322044238019115a04c4453405980361f140dd80ed000a0eac0568ab900b2335405d8aa880af077c32184b70c560f6c10d80f080171f34005809c80ab1f2435987ca806f095c3e4400b800a002c02d80050016049c2c9823880170c6400d8005013a0eac04d8ab10016015c13482ac80170274002800b07b60c6455886430c7a026c1d584cf024a049c01b855b01a2349c6af82990ce20a9c03f4037813a00dc18c8ab100aa195405887ca80ab0274002800b07b60eac2678127003a049404d803b043a0234021805d00fd002e18c809d1562190c31e80050756124407581130cae002c06880b0806f027400d800506322ac404d83ab09221a1402a80430d7a153c01b80eb0cae002a01bc09d00d20154021854f0036026c00283ab0d7a1a1401b812700ba049403f405d80ba02da03fc319156212fc33f801d05e6133c01d81ed03ce02f2034c31900aa010c2a7801b013600141d586bd0b6a1a1401b81bb092212fc07e867f1a4e002c1d28479024e0494267801d0ce200ec0f382a700d1002e18c8ab10c7a026c0dd80fd003619fc0758125024e00e40e982e903c6002c03582ad04620bcc03f40558376015409280050d0a00dc18c8ab10c86026c1d58491097e03f400d85bd0d7a029409380e5003a087404184cf08e600ec0538093031232841564083892230b201bc3191562190c31e809b075606ec24884bf0cfe091c1ed812718ca1d1c2d58585024a015401b81d30226195c0558111028e020a055c0fd05e602aa057c6ad1059022e50480e1177900ee091811f01be04545e34015800a164c019800116a20c4c6c582e5024e1a4415480091aae151c0578ab9015a0054045852b0cde133c05c803b15c6176c56d40b980021f2200ac0af025207f405c8015116e21641978844802b07f40568ab90b4a2b8c2ed8adb000a0f640698aa50f72031c00a84cf10ae21540848ae0818f22a40638836802b06541698677002a168c4988aa50dae08dc564413791560f04445401d803a1ef209ac135159e2b5406f8ade826b04d4565811515ad04d606d810115a104ce0828a991526036c5454105820a2a2406f8a90820b040408a8a8680f7041406d8a0480cb00c41994063899e027201bc1a300f60eba017c2a50432042c15c8c6b036e0094170809d025204cc22a84cb099e018c01780370bf2019430d8b7308bd00de330865b0a82097469f857d1b3e08aa017c2b9006e17ec017866104b9018e031858d185a1504132413387120094160412f81d2037c5fd412d972e2e1406d8b7a82472efc5e480db179d047e5de81011771046e1b687be82330dbc3df411586d61efa087c3690f7d04361b387be821311143df410586c2) (q (ReplayFast.packedGroup 6 0x12005c0b5002202d400980248013026c052802d0f92002c00c80090009000e008800702fe061403987c5000600140958017003a00dc1768091038d000e0058695000e151c00681850ca60164620801d000601fa006c00702e6061c0c28073050e025432a80c1165608e2003c0110052001c016801d000a164c0834007805200b4017803300921f140c080970046362420f8035009e012c0bb81350042042400283970136003403b812d001e036c27e80271372001c5d8806d04d61cdc3cf85bf18361e2c02081510c02143460c81d1010616f405c80e4801f2fb420d8b42801b0124002802d0f923624027800f001a00ac20f8181012e0454080807d134a2cf45ba8ba30f1609ac38287090dfa32541488233047e033c1e28bf1081600c409981af007a0052018c0470ba60052010c0491b12013c20f8181012e00e4018802100ea033406f8bae80632d1c06f8b40804316fc3bc80490302025c20f80391b1200340158021020a011c00a84eb0062144c6a24031809236240278beb00de2eba010c7050dfa1d2c0248d8901762fac5c184ef004200c201cc0491b12013c0968c1317fe2d345d984fd004e1bcc382874b0dfa00c609e8233078a0fdc03240238f8a00cc024802f004603740188c1317fe032c0628039025a1e4437d85bf02de2ecc379815700762d32018c03300460124017803102ee04b2018c0330046037411e802f0f8a042401880db08362d0c024816f1752332c01dc26303c500c65f68039025a13f43c88701191e00c4036403982ee0122011c033009200bc01c80e7022a0404011817716e9008e08087c5021200cc0248ccf047a008c12486ff04c61b7406480b303c6001a01cc033009200bc01d8039007e2e0c667823d0df61bfc64a8045168e335c0778263052101162df804900ea05bc5d7403f806601240bb802e8073037c019803b0f8a0124017817702de00e45d3826304d6078c5a0403b9612037c587403981be144c0658b79174e01840ab403380c600a2017c02900c600ea014c00100bd007e00f80138052000401680130aa6017a016c0a7000900a604c87cd005201ec01787bc80530014063809d002202a4095401f818e0012003cb49022a2cf2001c7c90b42002a000c0630002198c32f8665015602b401985c5000631bc003808d003e00e401f804d00ba00a404f8119005a2e92014c05b005209c40288045145501460868045143501360768002808b1a5c2fe85110c721c643bf8166807f02ac05686bd000500e627784ed00b6027c5fd402d8a2214dc67080448053280c08689fe803f02ac05680030d7a0004332801f015a02ac03180330006001c32f808d180a1a5c005401f8156007c08780ab00c6000433280ad0066000c003865f011a002c34b86bd1469007e000866500c602b405580330006001c32f808d00161a5c35e8c20800f0604028810a800702ac03180010cca00e400f80d10052198c071865f0006001c06b8405183a17f406a802c800f000433280630072001c014865f015a022c3e2402d8052018c00086650072197c05580ad0f8a001c045817b01ae2e12001c0010cca02ac0318039003e0344014866301c6197c5fb80e10bfa101406a817b000500a605580630002199401c8181005203a407580df0a26198c07184ed0066171429b87790b7e00b40b880d2805b02ac000866500c6197c07080ad008a03e4044802d159900a600086650cc6018c05580e309da00e40c080330b8a197c0568029021a03845e285110a6e1de42df8171175a011407c808915a600b608e8052805300e45f980fb0a2213b429b877b0ef21bf42df802902e218cc5d180f9159500a6014802d150e06a45ba4033815a0044012c1110f79007e00080ab01620a9c0894007800202ac05682a103c5000603180f10f7a00042a98110800302ac0008039035602ac0568001007231bc0c7800503220a4c02e800b00ce03c41a38aed068a001c046828709b60534137803310ee1aa400f4001801602b407880ab000a040c01f888b095602c444483e9004a0224026844101e6030c03c838d000202ec44784230ea207c407a80f7016d00fe01280ab0112013400580f300f200be35480010f95009600580250002020407887bc804b02ac0178051004a012c003800501e202b405880ff022200cc5af8593078a21b40a680a301a100be05580f300f2000405580ad000a0d1c01280c308da0eb400580d901e202c42208d8900e20344016802f011e01ac13b812b0c360d2405082351b2a0482017c7c5015e00bc63a803f047a21b43548872815f0a6c3548873114e20d4120827280f302ac0568347004a002c34a80f10162110409b87c901fe04440198d89111221b40688079048209cc05740ed815606aa044c08901fa03b459e4113878a3622088c087001503f608680d7169103c6056801081db03c40444093843a1f9c04940d181fa034202ec0ed00ba046404f8b3e804b009408880d7021a2f82088cbdb01d22f52085c75d0bf1041e00280a7047103fe008823881fb03f4074810d160903f658880d71615038e07180fd021a035c60d40fd97e203a460340fb97762efc0748bb881a3034458940f181d22d0a076c9f913ea04344fd405b946e016c50e40eb978a037c5dd40e3984604bc60740e19822309406f8bfc81a72eb406f8ba4812f) (ReplayFast.packedGroup 2 0x5001a02fc008800d0002002400f8775000e02f42a78043010a000a004c00b003e003c006800100120c6c009801500ae0c5c049401580120c6c000800d001e0124009cd8d003e153c02187e7043a01a2008c01b0019003e00f859300aa0022006c7cd0012007c04340098f7a002c00080110012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20272 : (runProg 6 (evenMask 217) (s20272,get4 s20272 0) p20272).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [12] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [12] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  intro h8 h12 h60 h64 h72 h76 h80 h84 h98 h103
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u17 := (R (R (R (R Z3973 u8 8) u12 12) u72 72) u76 76)
  have u81 := (R (R (R (R Z3974 u8 8) u12 12) u72 72) u76 76)
  have u33 := (R (R (R (R Z3975 u8 8) u12 12) u72 72) u76 76)
  have u97 := (R (R (R (R Z3976 u8 8) u12 12) u72 72) u76 76)
  have u39 := (R (R (R (R (R Z4743 u8 8) u12 12) u72 72) u76 76) u103 103)
  have u124 := (R (R (R (R (R Z4748 u8 8) u12 12) u60 60) u72 72) u76 76)
  have good : Claims4 f s20272 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4837 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1205,Z6809,Z1205,Z1205⟩,⟨Z2152,(R Z7749 u98 98),Z2152,Z2152⟩,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z233 65),(R (R Z5000 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1407,(R Z6982 u98 98),Z1407,Z1407⟩,(R u45 Z2333 45),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z671,Z6004,Z671,Z671⟩,⟨(R u29 Z1567 29),Z7231,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2550 113),Z3495⟩,⟨⟨(R u84 Z1032 84),Z6452,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1863,Z7531,Z1863,Z1863⟩,Z2769,Z3799⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4900 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1255 29),Z6848,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2209,Z7804,Z2209,Z2209⟩,(R u124 Z2984 124)⟩,⟨⟨(R u39 Z320 39),(R (R Z5027 u12 12) u76 76),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z7039,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,(R u109 Z2365 109),(R Z3261 u128 128)⟩,⟨⟨Z776,Z6115,Z776,Z776⟩,⟨(R u80 Z1638 80),Z7309,(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u113 Z2604 113),Z3582⟩,⟨⟨(R u93 Z1083 93),Z6524,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1946,Z7576,Z1946,Z1946⟩,(R u39 Z2795 39),Z3868⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4928 u12 12) u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1323,Z6892,Z1323,Z1323⟩,Z2242,(R u124 Z3029 124)⟩,⟨⟨(R u65 Z452 65),Z5464,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1493 93),Z7099,(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2435,Z3324⟩,⟨⟨(R u84 Z921 84),Z6200,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1801,(R Z7355 u98 98),Z1801,Z1801⟩,(R u124 Z2659 124),Z3642⟩,⟨⟨Z1137,Z6592,Z1137,Z1137⟩,⟨(R u39 Z1990 39),(R Z7648 u98 98),(R u39 Z1990 39),(R u39 Z1990 39)⟩,(R Z2838 u103 103),(R (R (R (R Z4742 u8 8) u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R (R Z4968 u12 12) u76 76),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1359,Z6951,Z1359,Z1359⟩,(R u45 Z2312 45),(R u124 Z3092 124)⟩,⟨⟨(R Z536 u12 12),Z5704,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1528 93),Z7154,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2511 113),Z3427⟩,⟨⟨Z980,Z6368,Z980,Z980⟩,⟨Z1827,Z7504,Z1827,Z1827⟩,(R u113 Z2719 113),Z3735⟩,⟨⟨Z1169,Z6718,Z1169,Z1169⟩,⟨(R (R Z2079 u72 72) u103 103),Z7699,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,(R u64 Z2860 64),(R (R Z4780 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4852 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1226 u8 8) u20 20),Z6822,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2159,(R Z7757 u98 98),Z2159,Z2159⟩,(R u113 Z2939 113)⟩,⟨⟨Z267,(R (R Z5005 u12 12) u76 76),Z267,Z267⟩,⟨Z1411,(R Z6994 u98 98),Z1411,Z1411⟩,(R u45 Z2337 45),Z3183⟩,⟨⟨Z696,Z6020,Z696,Z696⟩,⟨(R u93 Z1581 93),(R Z7250 u98 98),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2557 113),Z3503⟩,⟨⟨(R u84 Z1036 84),Z6468,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1869,Z7537,Z1869,Z1869⟩,Z2774,Z3830⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4907 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1286 93),Z6857,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2220,Z7819,Z2220,Z2220⟩,(R u124 Z2988 124)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z5041 u12 12) u76 76),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z7059,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,(R u45 (R u39 Z2393 39) 45),(R u64 Z3268 64)⟩,⟨⟨(R u80 Z819 80),(R Z6132 u98 98),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1729,Z7313,Z1729,Z1729⟩,(R u113 Z2615 113),Z3594⟩,⟨⟨Z1107,(R Z6544 u98 98),Z1107,Z1107⟩,⟨(R Z1971 u98 98),(R Z7591 u98 98),(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R u39 Z2807 39),Z3879⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4936 u12 12) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1330,Z6903,Z1330,Z1330⟩,(R (R Z2267 u12 12) u60 60),(R u124 Z3033 124)⟩,⟨⟨(R Z483 u12 12),Z5528,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1499 93),Z7124,(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2472,Z3335⟩,⟨⟨(R u84 Z925 84),Z6244,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R (R Z1814 u97 97) u103 103),Z7364,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u84 Z2664 84),Z3679⟩,⟨⟨Z1143,Z6620,Z1143,Z1143⟩,⟨(R u39 Z2001 39),Z7654,(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u64 Z2845 64),(R (R (R (R Z4747 u8 8) u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R (R Z4978 u12 12) u76 76),(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1367,Z6957,Z1367,Z1367⟩,(R u109 Z2316 109),(R (R u124 Z3100 124) u128 128)⟩,⟨⟨(R Z559 u76 76),Z5812,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1532 93),Z7203,(R u93 Z1532 93),(R u93 Z1532 93)⟩,Z2522,Z3454⟩,⟨⟨(R u84 Z1018 84),Z6372,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1831,(R Z7512 u98 98),Z1831,Z1831⟩,Z2742,Z3741⟩,⟨⟨Z1180,Z6724,Z1180,Z1180⟩,⟨(R u45 Z2084 45),(R Z7733 u98 98),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2872,(R (R Z4802 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4859 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1234 84),Z6833,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R Z2186 u98 98),Z7774,(R Z2186 u98 98),(R Z2186 u98 98)⟩,(R Z2967 u60 60)⟩,⟨⟨Z293,(R (R Z5011 u12 12) u76 76),Z293,Z293⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z7002,(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,(R u109 Z2357 109),(R Z3208 u128 128)⟩,⟨⟨(R u80 Z712 80),(R Z6064 u98 98),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1591 93),Z7259,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2577 49),Z3531⟩,⟨⟨(R u84 Z1040 84),Z6484,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u109 Z1905 109),Z7542,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2778,Z3848⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4914 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1304 u81 81),Z6863,(R Z1304 u81 81),(R Z1304 u81 81)⟩,Z2230,Z2999⟩,⟨⟨Z406,(R (R Z5047 u12 12) u76 76),Z406,Z406⟩,⟨(R u93 Z1485 93),Z7084,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 (R u39 Z2397 39) 45),(R u64 Z3278 64)⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z6153,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R Z1736 u33 33),Z7323,(R Z1736 u33 33),(R Z1736 u33 33)⟩,Z2628,Z3615⟩,⟨⟨Z1116,(R Z6560 u98 98),Z1116,Z1116⟩,⟨(R Z1975 u98 98),Z7599,(R Z1975 u98 98),(R Z1975 u98 98)⟩,Z2820,(R (R (R (R Z4733 u8 8) u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4956 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1348,Z6913,Z1348,Z1348⟩,(R u124 Z2274 124),Z3044⟩,⟨⟨(R Z507 u76 76),Z5547,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1504 29),(R Z7131 u98 98),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R Z2482 u128 128),Z3355⟩,⟨⟨(R (R Z957 u17 17) u20 20),Z6260,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1819,Z7490,Z1819,Z1819⟩,(R u124 Z2671 124),Z3718⟩,⟨⟨Z1148,Z6660,Z1148,Z1148⟩,⟨(R u39 Z2032 39),Z7669,(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z2850,(R (R Z4758 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4987 u12 12) u76 76),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1380,Z6965,Z1380,Z1380⟩,(R u109 Z2321 109),(R (R u124 Z3104 124) u128 128)⟩,⟨⟨(R Z563 u76 76),Z5964,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1536 93),Z7207,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u49 Z2526 49),Z3462⟩,⟨⟨(R u84 Z1023 84),Z6416,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1835,Z7516,Z1835,Z1835⟩,Z2750,Z3763⟩,⟨⟨Z1193,Z6760,Z1193,Z1193⟩,⟨(R u109 Z2121 109),(R Z7738 u98 98),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z2887 u128 128),(R (R Z4814 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4874 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1242,(R Z6842 u98 98),Z1242,Z1242⟩,⟨Z2197,Z7783,Z2197,Z2197⟩,(R u124 Z2975 124)⟩,⟨⟨(R Z297 u72 72),(R (R Z5020 u12 12) u76 76),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u84 Z1441 84),Z7016,(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u109 Z2361 109),Z3237⟩,⟨⟨(R Z748 u16 16),Z6080,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1595 93),Z7274,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u49 Z2589 49),Z3547⟩,⟨⟨(R u93 Z1070 93),Z6504,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1925,Z7548,Z1925,Z1925⟩,Z2784,Z3856⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4922 u12 12) u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1316,Z6872,Z1316,Z1316⟩,Z2238,(R Z3021 u60 60)⟩,⟨⟨(R u65 Z440 65),(R (R Z5056 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1489 93),Z7088,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2412 109),Z3317⟩,⟨⟨(R (R Z905 u17 17) u20 20),Z6164,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨Z1773,Z7336,Z1773,Z1773⟩,(R Z2651 u20 20),Z3633⟩,⟨⟨Z1124,Z6578,Z1124,Z1124⟩,⟨(R u39 Z1983 39),(R Z7643 u98 98),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R Z2834 u103 103),(R (R (R (R Z4738 u8 8) u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4962 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1354,Z6926,Z1354,Z1354⟩,(R u124 Z2285 124),(R u124 Z3082 124)⟩,⟨⟨Z512,Z5670,Z512,Z512⟩,⟨(R u29 Z1508 29),Z7146,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3385⟩,⟨⟨(R u84 Z967 84),Z6276,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1823,Z7494,Z1823,Z1823⟩,(R u49 Z2682 49),Z3729⟩,⟨⟨Z1158,Z6680,Z1158,Z1158⟩,⟨Z2067,(R Z7690 u98 98),Z2067,Z2067⟩,Z2856,(R (R Z4766 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4993 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1400,Z6975,Z1400,Z1400⟩,(R u109 Z2328 109),(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5988,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1555 29),Z7213,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2530 49),Z3467⟩,⟨⟨(R u84 Z1028 84),Z6432,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1849,(R Z7524 u98 98),Z1849,Z1849⟩,Z2762,Z3793⟩,⟨⟨Z1198,Z6771,Z1198,Z1198⟩,⟨Z2138,(R Z7744 u98 98),Z2138,Z2138⟩,(R Z2891 u128 128),(R (R Z4822 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4848 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1210,Z6810,Z1210,Z1210⟩,⟨Z2154,(R Z7754 u98 98),Z2154,Z2154⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z239 65),(R (R Z5001 u12 12) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1408,Z6986,Z1408,Z1408⟩,(R u45 Z2334 45),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z693 u16 16),Z6008,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1568 29),Z7234,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2552 113),Z3498⟩,⟨⟨(R u84 Z1033 84),(R Z6456 u98 98),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z1865 u98 98),Z7532,(R Z1865 u98 98),(R Z1865 u98 98)⟩,Z2771,Z3800⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4903 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1261 29),Z6849,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2211,Z7805,Z2211,Z2211⟩,(R u124 Z2985 124)⟩,⟨⟨(R Z321 u8 8),(R (R Z5028 u12 12) u76 76),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u84 Z1450 84),Z7045,(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u45 Z2383 45),Z3263⟩,⟨⟨(R u80 Z806 80),Z6120,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u80 Z1640 80),(R Z7310 u98 98),(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u113 Z2612 113),Z3585⟩,⟨⟨(R Z1091 u81 81),Z6528,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1948,(R Z7588 u98 98),Z1948,Z1948⟩,Z2796,Z3874⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4930 u12 12) u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1327,Z6894,Z1327,Z1327⟩,Z2243,(R u124 Z3030 124)⟩,⟨⟨Z459,Z5521,Z459,Z459⟩,⟨(R u93 Z1495 93),Z7113,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u64 Z2452 64),Z3325⟩,⟨⟨(R u84 Z922 84),Z6204,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1811,(R Z7356 u98 98),Z1811,Z1811⟩,(R u84 Z2661 84),Z3647⟩,⟨⟨Z1138,Z6596,Z1138,Z1138⟩,⟨(R u39 Z1995 39),(R Z7650 u98 98),(R u39 Z1995 39),(R u39 Z1995 39)⟩,(R Z2839 u103 103),(R (R (R (R Z4744 u8 8) u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z4970 u12 12) u76 76),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1360,Z6952,Z1360,Z1360⟩,(R u109 Z2313 109),(R u124 Z3094 124)⟩,⟨⟨Z551,Z5707,Z551,Z551⟩,⟨(R u93 Z1529 93),Z7159,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2512 113),Z3430⟩,⟨⟨(R Z988 u81 81),Z6369,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1828,Z7505,Z1828,Z1828⟩,(R u113 Z2720 113),Z3737⟩,⟨⟨Z1172,Z6719,Z1172,Z1172⟩,⟨(R (R Z2080 u72 72) u103 103),Z7706,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,Z2867,(R (R Z4782 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4855 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1228 84),Z6823,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2172,Z7769,Z2172,Z2172⟩,Z2942⟩,⟨⟨Z281,(R (R Z5006 u12 12) u76 76),Z281,Z281⟩,⟨Z1413,(R Z6995 u98 98),Z1413,Z1413⟩,(R u45 Z2338 45),(R Z3205 u128 128)⟩,⟨⟨(R u80 Z708 80),Z6024,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1582 93),(R Z7251 u98 98),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R Z2574 u98 98),Z3505⟩,⟨⟨(R u84 Z1037 84),Z6472,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1870 u98 98),Z7539,(R Z1870 u98 98),(R Z1870 u98 98)⟩,Z2775,Z3837⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4909 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1287 93),Z6859,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2223,Z7821,Z2223,Z2223⟩,Z2989⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5043 u12 12) u76 76),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1477 29),Z7060,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u45 Z2394 45),(R u64 Z3272 64)⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z6136,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R Z1733 u33 33),Z7314,(R Z1733 u33 33),(R Z1733 u33 33)⟩,(R u113 Z2616 113),Z3595⟩,⟨⟨Z1108,(R Z6548 u98 98),Z1108,Z1108⟩,⟨(R Z1972 u98 98),(R Z7593 u98 98),(R Z1972 u98 98),(R Z1972 u98 98)⟩,Z2815,Z3881⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4952 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1336,Z6905,Z1336,Z1336⟩,(R (R Z2268 u12 12) u60 60),(R u124 Z3034 124)⟩,⟨⟨Z502,Z5530,Z502,Z502⟩,⟨(R u29 Z1501 29),(R Z7128 u98 98),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u80 Z2474 80),Z3351⟩,⟨⟨Z927,Z6248,Z927,Z927⟩,⟨(R Z1815 u97 97),Z7371,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u124 Z2665 124),Z3684⟩,⟨⟨Z1144,Z6632,Z1144,Z1144⟩,⟨(R u39 Z2003 39),Z7656,(R u39 Z2003 39),(R u39 Z2003 39)⟩,Z2847,(R (R (R (R Z4749 u8 8) u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),(R (R Z4979 u12 12) u76 76),(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1368,Z6959,Z1368,Z1368⟩,(R u109 Z2318 109),(R (R u124 Z3101 124) u128 128)⟩,⟨⟨(R Z560 u76 76),Z5874,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1533 93),Z7204,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2523 49),Z3455⟩,⟨⟨(R u84 Z1019 84),Z6404,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1832,Z7513,Z1832,Z1832⟩,Z2743,Z3756⟩,⟨⟨Z1181,Z6725,Z1181,Z1181⟩,⟨(R u45 Z2095 45),(R Z7734 u98 98),(R u45 Z2095 45),(R u45 Z2095 45)⟩,Z2873,(R (R Z4803 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4861 u8 8) u72 72),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1236,(R Z6839 u98 98),Z1236,Z1236⟩,⟨(R Z2187 u98 98),Z7776,(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R Z2970 u60 60)⟩,⟨⟨(R Z294 u72 72),(R (R Z5012 u12 12) u76 76),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),Z7003,(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,(R u109 Z2358 109),Z3209⟩,⟨⟨Z722,Z6068,Z722,Z722⟩,⟨(R u93 Z1592 93),Z7266,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2578 49),Z3540⟩,⟨⟨(R u84 Z1041 84),Z6488,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u109 Z1906 109),Z7543,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2780,Z3850⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4917 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1307,Z6865,Z1307,Z1307⟩,Z2235,Z3015⟩,⟨⟨(R u1 Z408 1),(R (R Z5049 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1486 93),(R Z7085 u98 98),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u45 Z2398 45),(R u64 Z3279 64)⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z6154,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R Z1737 u33 33),Z7332,(R Z1737 u33 33),(R Z1737 u33 33)⟩,Z2634,Z3618⟩,⟨⟨Z1117,(R Z6564 u98 98),Z1117,Z1117⟩,⟨(R Z1976 u98 98),Z7612,(R Z1976 u98 98),(R Z1976 u98 98)⟩,Z2822,(R (R (R (R Z4734 u8 8) u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4957 u12 12) u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1349,Z6918,Z1349,Z1349⟩,(R u124 Z2276 124),Z3051⟩,⟨⟨(R Z508 u76 76),Z5550,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1505 29),Z7137,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2490 49),Z3357⟩,⟨⟨(R (R Z958 u17 17) u20 20),Z6264,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨Z1820,(R Z7491 u98 98),Z1820,Z1820⟩,(R u124 (R u84 Z2672 84) 124),Z3719⟩,⟨⟨Z1149,Z6664,Z1149,Z1149⟩,⟨(R u39 Z2033 39),Z7671,(R u39 Z2033 39),(R u39 Z2033 39)⟩,(R u64 Z2851 64),(R (R Z4759 u8 8) u72 72)⟩⟩,⟨⟨⟨Z194,(R (R Z4989 u12 12) u76 76),Z194,Z194⟩,⟨Z1383,Z6966,Z1383,Z1383⟩,(R u109 Z2322 109),Z3105⟩,⟨⟨Z564,Z5968,Z564,Z564⟩,⟨Z1552,Z7208,Z1552,Z1552⟩,(R u49 Z2527 49),Z3463⟩,⟨⟨(R u84 Z1025 84),Z6420,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1836,Z7520,Z1836,Z1836⟩,Z2753,Z3765⟩,⟨⟨Z1195,Z6766,Z1195,Z1195⟩,⟨(R u109 Z2122 109),(R Z7739 u98 98),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z2888 u128 128),(R (R Z4815 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4875 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1245 84),(R Z6844 u98 98),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2198,Z7784,Z2198,Z2198⟩,(R u124 Z2976 124)⟩,⟨⟨(R Z299 u72 72),(R (R Z5022 u12 12) u76 76),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u124 Z1443 124),Z7017,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u109 Z2362 109),(R Z3258 u128 128)⟩,⟨⟨Z750,Z6081,Z750,Z750⟩,⟨Z1606,Z7279,Z1606,Z1606⟩,(R u49 Z2590 49),Z3566⟩,⟨⟨(R u93 Z1076 93),Z6512,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1936,Z7550,Z1936,Z1936⟩,Z2785,Z3857⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4923 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1319,Z6885,Z1319,Z1319⟩,Z2239,(R Z3023 u60 60)⟩,⟨⟨(R u65 Z441 65),Z5092,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1490 93),Z7089,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2420 109),Z3318⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z6184,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1774,Z7341,Z1774,Z1774⟩,(R (R Z2652 u20 20) u60 60),Z3637⟩,⟨⟨Z1133,Z6580,Z1133,Z1133⟩,⟨(R u39 Z1984 39),(R Z7644 u98 98),(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z2835,(R (R (R (R Z4739 u8 8) u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4964 u12 12) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1355,Z6946,Z1355,Z1355⟩,(R Z2290 u76 76),(R u124 Z3086 124)⟩,⟨⟨Z528,Z5671,Z528,Z528⟩,⟨(R u29 Z1509 29),Z7148,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2506 113),Z3410⟩,⟨⟨(R u84 Z969 84),Z6280,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1824,Z7497,Z1824,Z1824⟩,(R u113 Z2708 113),Z3730⟩,⟨⟨Z1161,Z6713,Z1161,Z1161⟩,⟨Z2070,(R Z7691 u98 98),Z2070,Z2070⟩,(R u64 Z2857 64),(R (R Z4767 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4995 u12 12) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1402,Z6976,Z1402,Z1402⟩,(R u45 Z2330 45),(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5992 u98 98),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1556 29),Z7223,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2531 49),Z3488⟩,⟨⟨(R u84 Z1029 84),Z6436,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1851,(R Z7525 u98 98),Z1851,Z1851⟩,Z2763,Z3794⟩,⟨⟨Z1199,Z6773,Z1199,Z1199⟩,⟨Z2145,(R Z7745 u98 98),Z2145,Z2145⟩,(R Z2892 u128 128),(R (R Z4824 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4849 u8 8) u72 72),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1216,(R Z6819 u98 98),Z1216,Z1216⟩,⟨Z2156,(R Z7755 u98 98),Z2156,Z2156⟩,(R u113 Z2933 113)⟩,⟨⟨Z247,(R (R Z5002 u12 12) u76 76),Z247,Z247⟩,⟨Z1409,Z6987,Z1409,Z1409⟩,(R u45 Z2335 45),Z3158⟩,⟨⟨(R Z694 u16 16),Z6012,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1569 29),(R Z7248 u98 98),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2553 113),Z3500⟩,⟨⟨(R u84 Z1034 84),Z6460,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1867 u98 98),Z7533,(R Z1867 u98 98),(R Z1867 u98 98)⟩,Z2772,Z3811⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4904 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1266 29),Z6850,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2212,Z7806,Z2212,Z2212⟩,(R u124 Z2986 124)⟩,⟨⟨Z340,(R (R Z5038 u12 12) u76 76),Z340,Z340⟩,⟨(R u124 Z1452 124),Z7049,(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u45 (R u39 Z2384 39) 45),(R u64 Z3266 64)⟩,⟨⟨(R u80 Z807 80),Z6124,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1654 u128 128),Z7311,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u113 Z2613 113),Z3589⟩,⟨⟨Z1095,(R Z6536 u98 98),Z1095,Z1095⟩,⟨Z1953,(R Z7589 u98 98),Z1953,Z1953⟩,(R u39 Z2797 39),Z3875⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4933 u12 12) u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1328,Z6895,Z1328,Z1328⟩,Z2244,(R u124 Z3031 124)⟩,⟨⟨Z469,Z5522,Z469,Z469⟩,⟨(R u93 Z1497 93),Z7115,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R Z2457 u16 16),Z3326⟩,⟨⟨(R u84 Z923 84),Z6212,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R Z1812 u97 97) u103 103),Z7362,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u124 Z2662 124),Z3649⟩,⟨⟨Z1140,Z6608,Z1140,Z1140⟩,⟨(R u39 Z1996 39),Z7652,(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z2840,(R (R (R (R Z4745 u8 8) u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4975 u12 12) u76 76),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1362,Z6953,Z1362,Z1362⟩,(R u109 Z2314 109),(R u124 Z3098 124)⟩,⟨⟨Z556,Z5748,Z556,Z556⟩,⟨(R u93 Z1530 93),Z7176,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2515 113),Z3451⟩,⟨⟨(R u84 Z1016 84),Z6370,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1829,Z7509,Z1829,Z1829⟩,Z2731,Z3738⟩,⟨⟨Z1175,(R Z6721 u98 98),Z1175,Z1175⟩,⟨(R (R Z2081 u72 72) u103 103),Z7712,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,Z2869,(R (R Z4783 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4857 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1229,(R Z6829 u98 98),Z1229,Z1229⟩,⟨Z2178,Z7770,Z2178,Z2178⟩,Z2946⟩,⟨⟨Z290,(R (R Z5008 u12 12) u76 76),Z290,Z290⟩,⟨Z1414,(R Z6996 u98 98),Z1414,Z1414⟩,(R u45 Z2339 45),(R Z3206 u128 128)⟩,⟨⟨(R u80 Z709 80),Z6052,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1583 93),Z7257,(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2575,Z3506⟩,⟨⟨(R u84 Z1038 84),Z6476,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1871,Z7540,Z1871,Z1871⟩,Z2776,Z3843⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4910 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1292 93),Z6860,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2224,Z2991⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z5045 u12 12) u76 76),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1483 29),Z7082,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u45 Z2395 45),(R u64 Z3273 64)⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z6144,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R Z1734 u33 33),Z7318,(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R u113 Z2617 113),Z3613⟩,⟨⟨Z1110,(R Z6552 u98 98),Z1110,Z1110⟩,⟨(R Z1973 u98 98),Z7597,(R Z1973 u98 98),(R Z1973 u98 98)⟩,Z2817,Z3884⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4953 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1343,Z6908,Z1343,Z1343⟩,Z2269,Z3037⟩,⟨⟨Z504,Z5531,Z504,Z504⟩,⟨(R u29 Z1502 29),(R Z7129 u98 98),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u80 Z2476 80),Z3352⟩,⟨⟨(R Z934 u81 81),Z6252,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1817 u97 97) u103 103),Z7377,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u124 Z2668 124),Z3710⟩,⟨⟨Z1145,Z6648,Z1145,Z1145⟩,⟨Z2030,Z7658,Z2030,Z2030⟩,(R u64 Z2848 64),(R (R (R (R Z4750 u8 8) u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z4980 u12 12) u76 76),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1369,Z6962,Z1369,Z1369⟩,(R u109 Z2319 109),(R u124 Z3102 124)⟩,⟨⟨(R Z561 u76 76),Z5956,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1534 93),(R Z7205 u98 98),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2524 49),Z3458⟩,⟨⟨(R u84 Z1020 84),Z6408,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1833,Z7514,Z1833,Z1833⟩,Z2744,Z3758⟩,⟨⟨Z1184,Z6726,Z1184,Z1184⟩,⟨(R u109 Z2110 109),(R Z7735 u98 98),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2876,(R (R Z4804 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4866 u8 8) u72 72),Z35,Z35⟩,⟨(R u84 Z1238 84),(R Z6840 u98 98),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R Z2188 u98 98),Z7777,(R Z2188 u98 98),(R Z2188 u98 98)⟩,(R Z2972 u60 60)⟩,⟨⟨(R Z295 u72 72),(R (R Z5015 u12 12) u76 76),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),Z7004,(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,(R u109 Z2359 109),Z3211⟩,⟨⟨Z724,Z6069,Z724,Z724⟩,⟨(R u93 Z1593 93),Z7268,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2579 49),Z3542⟩,⟨⟨(R u29 Z1044 29),(R Z6496 u98 98),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1920 u97 97) u103 103),Z7544,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,Z2782,Z3854⟩⟩,⟨⟨⟨Z88,(R (R Z4919 u12 12) u76 76),Z88,Z88⟩,⟨Z1309,Z6870,Z1309,Z1309⟩,Z2236,Z3018⟩,⟨⟨Z429,(R (R Z5052 u12 12) u76 76),Z429,Z429⟩,⟨(R u93 Z1487 93),Z7086,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u109 Z2409 109),(R u64 Z3280 64)⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z6156,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1765,(R Z7333 u98 98),Z1765,Z1765⟩,(R Z2649 u60 60),Z3620⟩,⟨⟨Z1119,Z6572,Z1119,Z1119⟩,⟨(R u39 Z1978 39),Z7614,(R u39 Z1978 39),(R u39 Z1978 39)⟩,Z2828,(R (R (R (R Z4736 u8 8) u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4959 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1351,Z6919,Z1351,Z1351⟩,(R u124 Z2280 124),(R u124 Z3080 124)⟩,⟨⟨(R Z509 u76 76),Z5618,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1506 29),Z7138,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2492 49),Z3359⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z6268,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1821,Z7492,Z1821,Z1821⟩,(R u84 Z2673 84),Z3725⟩,⟨⟨Z1154,Z6668,Z1154,Z1154⟩,⟨(R u39 Z2038 39),(R Z7688 u98 98),(R u39 Z2038 39),(R u39 Z2038 39)⟩,Z2852,(R (R Z4761 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4990 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1394,(R Z6972 u98 98),Z1394,Z1394⟩,(R u109 Z2323 109),(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5980,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1553,Z7209,Z1553,Z1553⟩,(R u49 Z2528 49),Z3464⟩,⟨⟨(R u84 Z1026 84),Z6424,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1837,(R Z7522 u98 98),Z1837,Z1837⟩,Z2754,Z3767⟩,⟨⟨Z1196,(R Z6769 u98 98),Z1196,Z1196⟩,⟨(R Z2133 u97 97),(R Z7741 u98 98),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2889,(R (R Z4816 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4888 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1251 u72 72),(R Z6845 u98 98),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2199,Z7785,Z2199,Z2199⟩,Z2978⟩,⟨⟨Z314,(R (R Z5023 u12 12) u76 76),Z314,Z314⟩,⟨(R u84 Z1444 84),Z7022,(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u109 Z2363 109),(R Z3259 u128 128)⟩,⟨⟨(R u80 Z755 80),Z6108,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u64 Z1624 64),Z7307,(R u64 Z1624 64),(R u64 Z1624 64)⟩,(R u49 Z2591 49),Z3572⟩,⟨⟨(R u93 Z1077 93),Z6516,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1937,Z7553,Z1937,Z1937⟩,Z2786,Z3861⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4924 u12 12) u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1321,Z6887,Z1321,Z1321⟩,Z2240,(R u124 Z3026 124)⟩,⟨⟨(R u65 Z446 65),Z5256,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1491 93),Z7092,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u109 Z2421 109),Z3319⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z6188,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R Z1789 u33 33),(R Z7353 u98 98),(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R (R Z2653 u20 20) u60 60),Z3639⟩,⟨⟨Z1134,Z6584,Z1134,Z1134⟩,⟨(R u39 Z1987 39),(R Z7645 u98 98),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R Z2836 u103 103),(R (R (R (R Z4740 u8 8) u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4965 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1356,(R Z6949 u98 98),Z1356,Z1356⟩,(R u45 Z2299 45),(R u124 Z3087 124)⟩,⟨⟨Z531,Z5676,Z531,Z531⟩,⟨(R u29 Z1510 29),Z7149,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2507 113),Z3417⟩,⟨⟨(R u84 Z971 84),Z6284,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1825,(R Z7502 u98 98),Z1825,Z1825⟩,(R u113 Z2713 113),Z3732⟩,⟨⟨Z1166,Z6714,Z1166,Z1166⟩,⟨Z2073,Z7697,Z2073,Z2073⟩,(R u64 Z2858 64),(R (R Z4773 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4996 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1403,Z6977,Z1403,Z1403⟩,(R u45 Z2331 45),(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5996,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1565 29),Z7229,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2532 49),Z3489⟩,⟨⟨(R u84 Z1030 84),Z6440,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1853,(R Z7527 u98 98),Z1853,Z1853⟩,Z2764,Z3795⟩,⟨⟨Z1201,Z6798,Z1201,Z1201⟩,⟨Z2150,(R Z7746 u98 98),Z2150,Z2150⟩,(R u49 Z2895 49),(R (R Z4825 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4850 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1224 u8 8) u20 20),Z6820,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2158,(R Z7756 u98 98),Z2158,Z2158⟩,(R u113 Z2934 113)⟩,⟨⟨Z266,(R (R Z5003 u12 12) u76 76),Z266,Z266⟩,⟨Z1410,(R Z6992 u98 98),Z1410,Z1410⟩,(R u45 Z2336 45),(R u64 Z3169 64)⟩,⟨⟨(R Z695 u16 16),Z6016,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1580 93),(R Z7249 u98 98),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2555 113),Z3501⟩,⟨⟨(R u84 Z1035 84),Z6464,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1868 u98 98),Z7535,(R Z1868 u98 98),(R Z1868 u98 98)⟩,Z2773,Z3823⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4906 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1281 93),Z6856,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2217,Z7818,Z2217,Z2217⟩,(R u124 Z2987 124)⟩,⟨⟨(R Z347 u72 72),(R (R Z5040 u12 12) u76 76),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z7054,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,(R u45 Z2385 45),(R u64 Z3267 64)⟩,⟨⟨(R u80 Z813 80),Z6128,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1723,Z7312,Z1723,Z1723⟩,(R u113 Z2614 113),Z3591⟩,⟨⟨Z1096,(R Z6540 u98 98),Z1096,Z1096⟩,⟨Z1966,(R Z7590 u98 98),Z1966,Z1966⟩,(R u39 Z2803 39),Z3877⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4935 u12 12) u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1329,Z6896,Z1329,Z1329⟩,(R (R Z2266 u12 12) u60 60),(R u124 Z3032 124)⟩,⟨⟨Z478,Z5523,Z478,Z478⟩,⟨(R u93 Z1498 93),Z7120,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u80 Z2470 80),Z3333⟩,⟨⟨(R u84 Z924 84),Z6218,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R (R Z1813 u97 97) u103 103),Z7363,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u124 (R u84 Z2663 84) 124),Z3675⟩,⟨⟨Z1142,Z6612,Z1142,Z1142⟩,⟨(R u39 Z1999 39),Z7653,(R u39 Z1999 39),(R u39 Z1999 39)⟩,Z2841,(R (R (R (R Z4746 u8 8) u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4977 u12 12) u76 76),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1364,Z6954,Z1364,Z1364⟩,(R u109 Z2315 109),(R (R u124 Z3099 124) u128 128)⟩,⟨⟨Z557,Z5757,Z557,Z557⟩,⟨(R u93 Z1531 93),Z7202,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3452⟩,⟨⟨(R u84 Z1017 84),Z6371,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1830,Z7510,Z1830,Z1830⟩,Z2734,Z3739⟩,⟨⟨Z1178,Z6722,Z1178,Z1178⟩,⟨Z2083,Z7714,Z2083,Z2083⟩,Z2870,(R (R Z4799 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4858 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1232 84),Z6831,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R Z2183 u98 98),Z7773,(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z2965⟩,⟨⟨Z291,(R (R Z5010 u12 12) u76 76),Z291,Z291⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z6997 u98 98),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,(R u109 Z2356 109),(R Z3207 u128 128)⟩,⟨⟨(R u80 Z710 80),(R Z6062 u98 98),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1590 93),Z7258,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2576 49),Z3528⟩,⟨⟨(R u84 Z1039 84),Z6480,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7541,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z2777,Z3847⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4912 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1293 93),Z6861,(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2225,Z2997⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z5046 u12 12) u76 76),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1484 93),Z7083,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u45 (R u39 Z2396 39) 45),(R u64 Z3274 64)⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z6148,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R Z1735 u33 33),Z7320,(R Z1735 u33 33),(R Z1735 u33 33)⟩,Z2626,Z3614⟩,⟨⟨Z1114,(R Z6556 u98 98),Z1114,Z1114⟩,⟨Z1974,Z7598,Z1974,Z1974⟩,Z2818,Z3885⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4954 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1347,Z6911,Z1347,Z1347⟩,(R u124 Z2271 124),Z3042⟩,⟨⟨(R Z506 u76 76),Z5544,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1503 29),(R Z7130 u98 98),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u80 Z2479 80),Z3353⟩,⟨⟨Z953,(R Z6256 u98 98),Z953,Z953⟩,⟨Z1818,Z7386,Z1818,Z1818⟩,(R u124 (R u84 Z2669 84) 124),Z3715⟩,⟨⟨Z1147,Z6656,Z1147,Z1147⟩,⟨(R u39 Z2031 39),Z7667,(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R u64 Z2849 64),(R (R Z4757 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4982 u12 12) u76 76),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1370,Z6964,Z1370,Z1370⟩,(R u109 Z2320 109),(R (R u124 Z3103 124) u128 128)⟩,⟨⟨(R Z562 u76 76),Z5960,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1535 93),Z7206,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2525 49),Z3460⟩,⟨⟨(R u84 Z1021 84),(R Z6412 u98 98),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1834,Z7515,Z1834,Z1834⟩,Z2748,Z3759⟩,⟨⟨Z1190,Z6729,Z1190,Z1190⟩,⟨(R u109 Z2115 109),(R Z7736 u98 98),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2882,(R (R Z4809 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4872 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1240 84),(R Z6841 u98 98),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2189,Z7782,Z2189,Z2189⟩,(R u124 Z2973 124)⟩,⟨⟨(R Z296 u72 72),(R (R Z5019 u12 12) u76 76),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1440,Z7011,Z1440,Z1440⟩,(R u109 Z2360 109),(R u64 Z3216 64)⟩,⟨⟨(R Z747 u16 16),Z6078,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1594 93),Z7272,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u49 Z2588 49),Z3545⟩,⟨⟨(R u29 Z1062 29),Z6500,(R u29 Z1062 29),(R u29 Z1062 29)⟩,⟨Z1924,Z7546,Z1924,Z1924⟩,Z2783,Z3855⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4920 u12 12) u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1310,Z6871,Z1310,Z1310⟩,Z2237,(R Z3020 u60 60)⟩,⟨⟨(R u65 Z434 65),(R (R Z5053 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1488 93),Z7087,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u109 Z2411 109),(R u64 Z3284 64)⟩,⟨⟨Z883,Z6160,Z883,Z883⟩,⟨(R u39 Z1770 39),Z7334,(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R (R Z2650 u20 20) u60 60),Z3632⟩,⟨⟨Z1120,Z6576,Z1120,Z1120⟩,⟨(R u39 Z1982 39),Z7641,(R u39 Z1982 39),(R u39 Z1982 39)⟩,Z2831,(R (R (R (R Z4737 u8 8) u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4960 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1353,Z6920,Z1353,Z1353⟩,(R u124 Z2282 124),(R u124 Z3081 124)⟩,⟨⟨(R Z511 u76 76),Z5621,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1507 29),Z7139,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2496 49),Z3366⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z6272,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1822,Z7493,Z1822,Z1822⟩,(R u124 (R u84 Z2674 84) 124),Z3726⟩,⟨⟨Z1155,Z6676,Z1155,Z1155⟩,⟨Z2042,(R Z7689 u98 98),Z2042,Z2042⟩,Z2853,(R (R Z4764 u8 8) u72 72)⟩⟩,⟨⟨⟨Z218,(R (R Z4991 u12 12) u76 76),Z218,Z218⟩,⟨Z1396,Z6973,Z1396,Z1396⟩,(R u109 Z2325 109),(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5984,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1554 29),Z7211,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2529 49),Z3465⟩,⟨⟨(R u84 Z1027 84),Z6428,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1838,(R Z7523 u98 98),Z1838,Z1838⟩,Z2755,Z3774⟩,⟨⟨Z1197,Z6770,Z1197,Z1197⟩,⟨Z2136,(R Z7742 u98 98),Z2136,Z2136⟩,(R Z2890 u128 128),(R (R Z4817 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z4899 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1254,(R Z6846 u98 98),Z1254,Z1254⟩,⟨Z2206,Z7797,Z2206,Z2206⟩,(R u124 Z2983 124)⟩,⟨⟨Z317,(R (R Z5025 u12 12) u76 76),Z317,Z317⟩,⟨(R u124 Z1446 124),Z7028,(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u109 Z2364 109),(R Z3260 u128 128)⟩,⟨⟨(R u80 Z756 80),Z6113,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R Z1627 u16 16),Z7308,(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u113 Z2602 113),Z3581⟩,⟨⟨(R u93 Z1082 93),Z6520,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1943,Z7567,Z1943,Z1943⟩,Z2787,Z3866⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4926 u12 12) u76 76),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1322,Z6889,Z1322,Z1322⟩,Z2241,(R u124 Z3028 124)⟩,⟨⟨(R u65 Z447 65),Z5434,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1492 93),Z7093,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u109 Z2424 109),Z3320⟩,⟨⟨(R u84 Z920 84),(R Z6196 u98 98),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1799,(R Z7354 u98 98),Z1799,Z1799⟩,(R (R Z2654 u20 20) u60 60),Z3641⟩,⟨⟨Z1135,Z6588,Z1135,Z1135⟩,⟨(R u39 Z1989 39),(R Z7646 u98 98),(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R Z2837 u103 103),(R (R (R (R Z4741 u8 8) u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨Z141,(R (R Z4967 u12 12) u76 76),Z141,Z141⟩,⟨Z1357,Z6950,Z1357,Z1357⟩,(R u45 Z2306 45),(R u124 Z3088 124)⟩,⟨⟨(R Z534 u12 12),Z5679,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1527 93),Z7152,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2508 113),Z3422⟩,⟨⟨(R u84 Z972 84),Z6288,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1826,Z7503,Z1826,Z1826⟩,(R u113 Z2714 113),Z3733⟩,⟨⟨Z1167,Z6715,Z1167,Z1167⟩,⟨(R (R Z2078 u72 72) u103 103),Z7698,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z2859,(R (R Z4775 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4998 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1406,Z6980,Z1406,Z1406⟩,(R u45 Z2332 45),(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6000,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1566 29),Z7230,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2549 113),Z3493⟩,⟨⟨(R u84 Z1031 84),Z6444,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1862,(R Z7529 u98 98),Z1862,Z1862⟩,Z2768,Z3797⟩,⟨⟨Z1203,(R Z6808 u98 98),Z1203,Z1203⟩,⟨Z2151,(R Z7748 u98 98),Z2151,Z2151⟩,Z2916,(R (R Z4828 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20272 ok20272)
