import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s32531 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249001705) (lf 828743699994705940) (lf 57349)) (node (lf 103914386137229) (lf 10940039198) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548467) (lf 9371909846634584522782) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 1130531059885998102) (lf 2056395) (lf 2056395))) (node (node (lf 110511187370119) (lf 3449251) (lf 7674674287159932289060) (lf 110511187370119)) (node (lf 8486322024707295297670) (lf 1144026468625399884) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663171) (lf 139649654702126) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 1130538758212337712) (lf 1925351) (lf 1925351))) (node (node (lf 11879440521) (lf 3473723) (lf 1062946276331012144) (lf 11879440521)) (node (lf 97318524510375) (lf 100065759117336) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898132620) (lf 9372026958916594040896) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040960235) (lf 1099008059705819244) (lf 16040960235) (lf 16040960235))) (node (node (lf 87421443301511) (lf 3342711) (lf 8781623070961850581072) (lf 87421443301511)) (node (lf 134702591025317) (lf 9371765730346996776988) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106488855) (lf 1153059502443986952) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303419363565) (lf 6493929530858903093260) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 1597579) (lf 1153056760913527000) (lf 7969732112650693017622) (lf 1597579)) (node (lf 8191210140077751713934) (lf 819750800632234030) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575917) (lf 7084369473998944649260) (lf 4362575917) (lf 4362575917)) (node (lf 1008927826794610844) (lf 137999715713060) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 11476787339) (lf 3277077) (lf 9076734923155465437220) (lf 11476787339)) (node (lf 12416589961) (lf 17046986878) (lf 12416589961) (lf 12416589961)) (node (lf 7047028807) (lf 8265042163909842763828) (lf 7047028807) (lf 7047028807)) (node (lf 7315693605) (lf 1153059505665212472) (lf 7315693605) (lf 7315693605))) (node (node (lf 12013707411) (lf 3211591) (lf 8781713125362212110384) (lf 12013707411)) (node (lf 62125695688749) (lf 7822338305145354944536) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843418185) (lf 139651667968076) (lf 62127843418185) (lf 62127843418185)) (node (lf 130307497500845) (lf 6493929528659879837704) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7896026205551489900678) (lf 878288798956634136) (lf 8781713147352444665944) (lf 7896026205551489900678)) (node (lf 93694038668630720082395158) (lf 112160655638556) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287348809) (lf 1130531059214909452) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445818464107210014928) (lf 1044912086343794700) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 10000343173) (lf 115457101795695841518534718) (lf 828744799506333718) (lf 10000343173)) (node (lf 319523) (lf 13087703092) (lf 319523) (lf 319523)) (node (lf 8523358271) (lf 112161729380396) (lf 8523358271) (lf 8523358271)) (node (lf 1826975) (lf 137999849930790) (lf 1826975) (lf 1826975))) (node (node (lf 11611119757) (lf 3309861) (lf 8707655927592038826022) (lf 11611119757)) (node (lf 15772016811) (lf 6346391613663047041048) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874249) (lf 7896107283534492270646) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986864231) (lf 140754333728838) (lf 7986864231) (lf 7986864231))) (node (node (lf 117108257235091) (lf 3318163) (lf 9445669815625443835960) (lf 117108257235091)) (node (lf 16174686383) (lf 7895918118056491204636) (lf 16174686383) (lf 16174686383)) (node (lf 14027432137) (lf 1130480481410842632) (lf 14027432137) (lf 14027432137)) (node (lf 16175194287) (lf 8560081958509419560968) (lf 16175194287) (lf 16175194287))) (node (node (lf 31337759285257) (lf 1080971123154092056) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772813337) (lf 7895990176750040891422) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564384969) (lf 1130531059349127182) (lf 14564384969) (lf 14564384969)) (node (lf 13724904574675183108148) (lf 8560027918612425900046) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 9597689991) (lf 17249067201) (lf 8707908120375079010326) (lf 9597689991)) (node (lf 15369412773) (lf 12886237248) (lf 15369412773) (lf 15369412773)) (node (lf 17114325151) (lf 7379562416274619760686) (lf 17114325151) (lf 17114325151)) (node (lf 1013431976714764496) (lf 1130504673351368752) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 11745222795) (lf 3211569) (lf 9076770953051996094502) (lf 11745222795)) (node (lf 6936768500368374268044) (lf 6715398552731947221016) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1925323) (lf 9371846814931498893376) (lf 1925323) (lf 1925323)) (node (lf 13282160193960349040712) (lf 1071975468972752984) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7822230218758660702340) (lf 3195245) (lf 1098992666072973382) (lf 7822230218758660702340)) (node (lf 16308936883) (lf 7527055294175667142684) (lf 16308936883) (lf 16308936883)) (node (lf 8929188018558074372242) (lf 936833943771676680) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856913457) (lf 1152996279988043784) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 828746454143238280) (lf 1008913529384468508) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416639129) (lf 8265006123018195828766) (lf 12416639129) (lf 12416639129)) (node (lf 778267) (lf 1062934734143586324) (lf 778267) (lf 778267)) (node (lf 16577880279) (lf 9076770939857856561166) (lf 16577880279) (lf 16577880279))))) (node (node (node (node (lf 9518673074317735018500) (lf 16577798329) (lf 972858889278636052) (lf 9518673074317735018500)) (node (lf 990895282651873428) (lf 878297596391964716) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564851) (lf 139648580960286) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 1130537656955863062) (lf 6510321749) (lf 6510321749))) (node (node (lf 13490004101) (lf 3211529) (lf 9445561718239270469668) (lf 13490004101)) (node (lf 15637733541) (lf 14228676692) (lf 15637733541) (lf 15637733541)) (node (lf 1459212463857270788) (lf 8264961099116549947444) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 1990891) (lf 138001057890360) (lf 1990891) (lf 1990891))) (node (node (lf 14026907785) (lf 3375425) (lf 7969930285327948841008) (lf 14026907785)) (node (lf 131403384971431) (lf 7896071238244798824472) (lf 131403384971431) (lf 131403384971431)) (node (lf 14966988943) (lf 8855392028460266979400) (lf 14966988943) (lf 14966988943)) (node (lf 16040943787) (lf 1153051255569743899) (lf 16040943787) (lf 16040943787))) (node (node (lf 118207768879239) (lf 3416479) (lf 8781695128555888640080) (lf 118207768879239)) (node (lf 9002857885867424759972) (lf 7896071240443822080028) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748119) (lf 738675560435449868) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507192074449) (lf 6789140486433576091660) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 1089541) (lf 1153056760108089528) (lf 9076536757075279380502) (lf 1089541)) (node (lf 4362330137) (lf 900827139535339566) (lf 4362330137) (lf 4362330137)) (node (lf 4094009373) (lf 100067101294636) (lf 4094009373) (lf 4094009373)) (node (lf 6510338079) (lf 1062939682415673380) (lf 6510338079) (lf 6510338079))) (node (node (lf 24740957888523) (lf 3375389) (lf 8781623046772594769956) (lf 24740957888523)) (node (lf 828759099600830600) (lf 6420169582758764707864) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535120453641) (lf 9371900851529957670964) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906709733) (lf 138003205521478) (lf 15906709733) (lf 15906709733))) (node (node (lf 7748434236364146507923) (lf 3342663) (lf 9445840948013237714992) (lf 7748434236364146507923)) (node (lf 11216124835161333678124) (lf 8265105198911463276568) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1513271053890756680) (lf 131955623329876) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1080994218401956012) (lf 7969669054559328321544) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 13745439023113) (lf 810737553325326360) (lf 9076870059731589120088) (lf 13745439023113)) (node (lf 101717107859607) (lf 9371900838335818137628) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332377) (lf 1098963530625744908) (lf 53332287332377) (lf 53332287332377)) (node (lf 1990771) (lf 8707836057283482812428) (lf 1990771) (lf 1990771)))) (node (node (node (lf 11074183301) (lf 9445881521099734106334) (lf 8781478923887937257494) (lf 11074183301)) (node (lf 1400995) (lf 900827140072210486) (lf 1400995) (lf 1400995)) (node (lf 4228243487) (lf 9371909854331165917228) (lf 4228243487) (lf 4228243487)) (node (lf 70925010280529) (lf 1130531060959739942) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 112710479093893) (lf 3227943) (lf 8707691956389057855526) (lf 112710479093893)) (node (lf 26941055082509) (lf 7895918115857467949080) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107132035209) (lf 112162400469046) (lf 128107132035209) (lf 128107132035209)) (node (lf 7986798631) (lf 1130531063778312272) (lf 7986798631) (lf 7986798631))) (node (node (lf 86321931657349) (lf 3490145) (lf 9445705844422462865464) (lf 86321931657349)) (node (lf 12953460909) (lf 9371657643955939688476) (lf 12953460909) (lf 12953460909)) (node (lf 132506252353737) (lf 1130484879457419272) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718439) (lf 7674674271766769500168) (lf 17114718439) (lf 17114718439))) (node (node (lf 5972893705) (lf 878288799225069596) (lf 5972893705) (lf 5972893705)) (node (lf 1405158271937331252) (lf 7527082316872943042590) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 15101272277) (lf 1153059502846640142) (lf 15101272277) (lf 15101272277)) (node (lf 134706483601589) (lf 7674674275065304383502) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 11208351879) (lf 17248952513) (lf 6789149506826970382372) (lf 11208351879)) (node (lf 125905692565637) (lf 918844286085726280) (lf 125905692565637) (lf 125905692565637)) (node (lf 4362543153) (lf 8265006131814288850990) (lf 4362543153) (lf 4362543153)) (node (lf 1153045214430691536) (lf 1130517867491098672) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 1171591) (lf 3391797) (lf 9445795906519405789222) (lf 1171591)) (node (lf 8707709974640019669132) (lf 8264925054926368129048) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388921869) (lf 9371864829330008408128) (lf 44535388921869) (lf 44535388921869)) (node (lf 132506789404873) (lf 1062977065811017832) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 30238650343447) (lf 3342703) (lf 1062968266563715142) (lf 30238650343447)) (node (lf 8929043885775664726162) (lf 95667980976156) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5973385237) (lf 1044920334828765192) (lf 5973385237) (lf 5973385237)) (node (lf 62129722695729) (lf 9445669789237164769288) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 972878684850651272) (lf 1144021518205829148) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12416622745) (lf 7896107270340352737310) (lf 12416622745) (lf 12416622745)) (node (lf 1827037) (lf 1130538756333289492) (lf 1827037) (lf 1827037)) (node (lf 17114783927) (lf 9445795893325266255886) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 1335429) (lf 17248985273) (lf 8707800032884510294036) (lf 1335429)) (node (lf 2080563215) (lf 918828892922937388) (lf 2080563215) (lf 2080563215)) (node (lf 1466539) (lf 95669054717996) (lf 1466539) (lf 1466539)) (node (lf 6241820701) (lf 1130494776941264932) (lf 6241820701) (lf 6241820701))) (node (node (lf 1253513) (lf 3326217) (lf 1062939679261245476) (lf 1253513)) (node (lf 12416508041) (lf 1080987066810892384) (lf 12416508041) (lf 12416508041)) (node (lf 1468229559387750471) (lf 7896071253637961613364) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1990819) (lf 1062950677531951160) (lf 1990819) (lf 1990819))) (node (node (lf 114358739894408) (lf 3522881) (lf 9445669811227397324848) (lf 114358739894408)) (node (lf 7010555477762724118670) (lf 9371810764144247308312) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130856783577290) (lf 123158724870216) (lf 130856783577290) (lf 130856783577290)) (node (lf 62129722466349) (lf 1153059509289091182) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118209782145171) (lf 3441023) (lf 8781713142954398154832) (lf 118209782145171)) (node (lf 9002857885867424645268) (lf 9371810766343270563868) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571222) (lf 792718755963994124) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 132507191877809) (lf 8560027917512914272268) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 73733) (lf 2089211) (lf 6789194535126662774806) (lf 73733)) (node (lf 6509797401) (lf 1080959579020197934) (lf 6509797401) (lf 6509797401)) (node (lf 12685058221) (lf 7896071249239915102252) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 1130537657895387172) (lf 15101321431) (lf 15101321431))) (node (node (lf 9887652997285959254020) (lf 3359007) (lf 8707908128071660404772) (lf 9887652997285959254020)) (node (lf 1044936280432230536) (lf 7379400274593406222360) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 5973352521) (lf 139650057355316) (lf 5973352521) (lf 5973352521)) (node (lf 15906676901) (lf 138004547862598) (lf 15906676901) (lf 15906676901))) (node (node (lf 46732801122323) (lf 3424599) (lf 1062950674377523256) (lf 46732801122323)) (node (lf 11879702701) (lf 131951596797976) (lf 11879702701) (lf 11879702701)) (node (lf 16174948557) (lf 131955757547606) (lf 16174948557) (lf 16174948557)) (node (lf 69826572574767) (lf 7674584199774221926408) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3825410071) (lf 878307490654584856) (lf 9076861061328427384936) (lf 3825410071)) (node (lf 135801968320663) (lf 123155772080156) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691792317210438467608) (lf 738675560569667598) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16443662547) (lf 6051198666989325418510) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 2617319431) (lf 9408965512754617893054) (lf 1044917583901933590) (lf 2617319431)) (node (lf 10773348927599370608674) (lf 13087719478) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953575599) (lf 139649520484396) (lf 12953575599) (lf 12953575599)) (node (lf 106390194929471084095537232) (lf 1071947981182058534) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 1171471) (lf 3375405) (lf 1062940778772873254) (lf 1171471)) (node (lf 90671650296583557193433100) (lf 6420241640352802766872) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 127557309112456) (lf 117659958689846) (lf 127557309112456) (lf 127557309112456)) (node (lf 15638257831) (lf 1130537660848177232) (lf 15638257831) (lf 15638257831))) (node (node (lf 117108257235077) (lf 3195235) (lf 9076861034940148318264) (lf 117108257235077)) (node (lf 16174817457) (lf 7527046286976412385308) (lf 16174817457) (lf 16174817457)) (node (lf 5839167571) (lf 747682759421771784) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762366017710) (lf 8781478916191355863048) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 101715094462613) (lf 878297595318222876) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719541) (lf 7379517371482252951582) (lf 106115288719541) (lf 106115288719541)) (node (lf 14564368537) (lf 792718756500865044) (lf 14564368537) (lf 14564368537)) (node (lf 1103514964915290292) (lf 1044913185855422478) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 9740205143286557491204) (lf 3162371) (lf 8560036937906308562980) (lf 9740205143286557491204)) (node (lf 10847144912193109418018) (lf 1080973869248479267) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 96718788228421268288241712) (lf 109962840309806) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 942183) (lf 1130531061630828592) (lf 942183) (lf 942183))) (node (node (lf 10671480971) (lf 3473719) (lf 7969822198936891752496) (lf 10671480971)) (node (lf 34637904994343) (lf 7379508360984463310872) (lf 34637904994343) (lf 34637904994343)) (node (lf 5436448781) (lf 116561118134336) (lf 5436448781) (lf 5436448781)) (node (lf 15638241481) (lf 1130534363923857512) (lf 15638241481) (lf 15638241481))) (node (node (lf 47832447049751) (lf 3482023) (lf 1153040260453302342) (lf 47832447049751)) (node (lf 29140480991253) (lf 7822230220953321111580) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269854716114) (lf 1130533257969762312) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 70926084153393) (lf 9076770936559321677832) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 221203) (lf 819744752982736926) (lf 221203) (lf 221203)) (node (lf 1581241) (lf 7896125284738862252062) (lf 1581241) (lf 1581241)) (node (lf 1810587) (lf 1130494776001740822) (lf 1810587) (lf 1810587)) (node (lf 140204310421687) (lf 6493992585651732906004) (lf 140204310421687) (lf 140204310421687))))) (node (node (node (node (lf 1335431) (lf 17248887001) (lf 6493992586751244533782) (lf 1335431)) (node (lf 855771350710796430) (lf 1080958479508570156) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 2056363) (lf 7822230229749414133804) (lf 2056363) (lf 2056363)) (node (lf 15101304989) (lf 1130504672546062372) (lf 15101304989) (lf 15101304989))) (node (node (lf 1006739467) (lf 3293453) (lf 8560226089090658467876) (lf 1006739467)) (node (lf 15637815461) (lf 15033983072) (lf 15637815461) (lf 15637815461)) (node (lf 1468229559387742214) (lf 9371810779537410097204) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 860261) (lf 1130534360702631992) (lf 860261) (lf 860261))) (node (node (lf 1204243) (lf 3227973) (lf 9076770958549554233392) (lf 1204243)) (node (lf 8781505959783715618958) (lf 8265042148516679974936) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130856783577230) (lf 116561923440716) (lf 130856783577230) (lf 130856783577230)) (node (lf 130307900154029) (lf 5534689829625983565832) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 6715326495144419672198) (lf 107214463729699) (lf 9445840965605423759440) (lf 6715326495144419672198)) (node (lf 65424767508519) (lf 9371846795140289593372) (lf 65424767508519) (lf 65424767508519)) (node (lf 1777753) (lf 137998105100300) (lf 1777753) (lf 1777753)) (node (lf 132507057660081) (lf 828739301948194828) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 2483200005) (lf 70927023792239) (lf 8707655918795945803798) (lf 2483200005)) (node (lf 1297089471254331416) (lf 864790095440904244) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1564735) (lf 9371810775139363586092) (lf 1564735) (lf 1564735)) (node (lf 1827031) (lf 792724804284579878) (lf 1827031) (lf 1827031))) (node (node (lf 13758472331) (lf 3178789) (lf 9445795905419894161444) (lf 13758472331)) (node (lf 11745468587) (lf 8264843990133075312664) (lf 11745468587) (lf 11745468587)) (node (lf 5973286921) (lf 7896071254737473241142) (lf 5973286921) (lf 5973286921)) (node (lf 7449944167) (lf 138005084799046) (lf 7449944167) (lf 7449944167))) (node (node (lf 46732801187861) (lf 3342681) (lf 7969930289725995352120) (lf 46732801187861)) (node (lf 1450159) (lf 6715326497336932417564) (lf 1450159) (lf 1450159)) (node (lf 1712329) (lf 139654083887216) (lf 1712329) (lf 1712329)) (node (lf 140203907735783) (lf 6789194527430081380360) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 48932092846103) (lf 954852741401444376) (lf 9445840980998586548332) (lf 48932092846103)) (node (lf 9076626847213796245654) (lf 7084324430306089467934) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441764505) (lf 1130504671069667342) (lf 119311441764505) (lf 119311441764505)) (node (lf 2007157) (lf 6789140487533087719438) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4764852231) (lf 70927023611969) (lf 8560226081394077073430) (lf 4764852231)) (node (lf 12148121765) (lf 1008911880586788928) (lf 12148121765) (lf 12148121765)) (node (lf 12819292319) (lf 7822239238048180518958) (lf 12819292319) (lf 12819292319)) (node (lf 141302345474265) (lf 1153059504457252902) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 1215988393071165446) (lf 3359023) (lf 9445669805729839185958) (lf 1215988393071165446)) (node (lf 130304007577765) (lf 7527046284777389129752) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663051) (lf 7822320312737077985344) (lf 1663051) (lf 1663051)) (node (lf 1108016365787996326) (lf 1130531064315183192) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 117110136348821) (lf 3228009) (lf 9445831945212029468728) (lf 117110136348821)) (node (lf 3691421747) (lf 8855211860285916020764) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 828747552714588168) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946257) (lf 1044909887320539144) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 101715094446217) (lf 918841536836894748) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288719513) (lf 7379562407478526738462) (lf 106115288719513) (lf 106115288719513)) (node (lf 14564270233) (lf 137998641971220) (lf 14564270233) (lf 14564270233)) (node (lf 69826975031351) (lf 9002947934765865107470) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1188989885655097348) (lf 3227907) (lf 7969786163542802956324) (lf 1188989885655097348)) (node (lf 11745419399) (lf 1008918479804039244) (lf 11745419399) (lf 11745419399)) (node (lf 1153027620231151800) (lf 9371900848231422787630) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925349) (lf 1071953478740197424) (lf 1925349) (lf 1925349))) (node (node (lf 11745353871) (lf 3277113) (lf 9445561724836340236336) (lf 11745353871)) (node (lf 61026049777679) (lf 7084369463003828371480) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323533) (lf 117660629778496) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175145161) (lf 1130538761970434152) (lf 16175145161) (lf 16175145161))) (node (node (lf 84023517546408279848181766) (lf 3162487) (lf 1153051255569743942) (lf 84023517546408279848181766)) (node (lf 64324987297813) (lf 7527091322972686172188) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653364884) (lf 1130537656016338952) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 111225898279995991999184944) (lf 9003074032256896827400) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1269899) (lf 963877533244899358) (lf 1269899) (lf 1269899)) (node (lf 516147) (lf 116558836432926) (lf 516147) (lf 516147)) (node (lf 1826971) (lf 85222218055702) (lf 1826971) (lf 1826971)) (node (lf 17249001717) (lf 8560027921910960783380) (lf 17249001717) (lf 17249001717)))))) (node (node (node (node (node (lf 155653) (lf 17249001689) (lf 7674674278363839266836) (lf 155653)) (node (lf 121506572181645) (lf 13087522846) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548459) (lf 123155906297886) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 1062934734277804054) (lf 1663131) (lf 1663131))) (node (node (lf 13490004103) (lf 3482023) (lf 7969822192339821985828) (lf 13490004103)) (node (lf 11879637157) (lf 963886881576763476) (lf 11879637157) (lf 11879637157)) (node (lf 1728707) (lf 7084369478396991160372) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 1153018272033013808) (lf 1990887) (lf 1990887))) (node (node (lf 14026924169) (lf 3506491) (lf 1098975073886847024) (lf 14026924169)) (node (lf 97318524477583) (lf 7379562404179991855128) (lf 97318524477583) (lf 97318524477583)) (node (lf 1062970472097464460) (lf 139650862661696) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15906726091) (lf 1130537662727225452) (lf 15906726091) (lf 15906726091))) (node (node (lf 100615985504407) (lf 3449251) (lf 9076770976141740277840) (lf 100615985504407)) (node (lf 134702591025301) (lf 7379562406379015110684) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426915254295) (lf 698136016963354636) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507192107217) (lf 6789077436038792790028) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 1335443) (lf 1153056760913526968) (lf 8560027923010472411158) (lf 1335443)) (node (lf 2080612377) (lf 864786796906020910) (lf 2080612377) (lf 2080612377)) (node (lf 4362575901) (lf 7379517379178834346028) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 1130522264732368932) (lf 1826911) (lf 1826911))) (node (node (lf 13624270987) (lf 3162391) (lf 9445669804630327558180) (lf 13624270987)) (node (lf 15637881009) (lf 17047249022) (lf 15637881009) (lf 15637881009)) (node (lf 4899528713) (lf 109963242962996) (lf 4899528713) (lf 4899528713)) (node (lf 958565) (lf 114359611818054) (lf 958565) (lf 958565))) (node (node (lf 14161191059) (lf 3227975) (lf 9076861030542101807152) (lf 14161191059)) (node (lf 62126769446959) (lf 112160387203096) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192781) (lf 8265105231896812109908) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080994218402152652) (lf 6789077433839769534472) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 7896026205551422750854) (lf 774708756306296856) (lf 9003074076237361938520) (lf 7896026205551422750854)) (node (lf 93696104730989123407855654) (lf 9371864809538799108124) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348761) (lf 1062934733606715404) (lf 53332287348761) (lf 53332287348761)) (node (lf 8892402629997261095088) (lf 1062926485121712140) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 11074084997) (lf 141304358953199) (lf 7674674279463350894614) (lf 11074084997)) (node (lf 417827) (lf 864791194952532022) (lf 417827) (lf 417827)) (node (lf 4228309039) (lf 116559775957036) (lf 4228309039) (lf 4228309039)) (node (lf 17114587295) (lf 1130517866820010022) (lf 17114587295) (lf 17114587295))) (node (node (lf 13758603405) (lf 3326245) (lf 9076590809066900946982) (lf 13758603405)) (node (lf 8633859947400709554314) (lf 6420178589958019465240) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745161) (lf 8265042165009354391606) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449927751) (lf 972891879123910736) (lf 7449927751) (lf 7449927751))) (node (node (lf 99516339626131) (lf 3375457) (lf 8560262128882793775160) (lf 99516339626131)) (node (lf 12953460909) (lf 8264852999531353325596) (lf 12953460909) (lf 12953460909)) (node (lf 132506252353741) (lf 698136016694919176) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114718443) (lf 8707655911099364409352) (lf 17114718443) (lf 17114718443))) (node (node (lf 48929945329673) (lf 10939990040) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953558553) (lf 8264925058224903012382) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311441666201) (lf 1062934733740933134) (lf 119311441666201) (lf 119311441666201)) (node (lf 1675403389523623988) (lf 9076536752677232869390) (lf 1675403389523623988) (lf 1675403389523623988)))) (node (node (node (lf 10134560903) (lf 141304358904001) (lf 9076861016248450646038) (lf 10134560903)) (node (lf 15369281669) (lf 13087801408) (lf 15369281669) (lf 15369281669)) (node (lf 1581121) (lf 7527136368864564609070) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942040) (lf 96767425691696) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1171595) (lf 3244337) (lf 9445705834526858215462) (lf 1171595)) (node (lf 8707709976289488486564) (lf 7084333434206809341976) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663115) (lf 7822338327135587500096) (lf 1663115) (lf 1663115)) (node (lf 1621353597059760200) (lf 1130537661385048152) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7822230220957683957892) (lf 3244397) (lf 1107999865461932102) (lf 7822230220957683957892)) (node (lf 12282388627) (lf 7822203199355556839452) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 1130517864806744072) (lf 1744981) (lf 1744981)) (node (lf 70926084202545) (lf 7969930263337716285448) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 972861642219094152) (lf 1080971123422527516) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953526453) (lf 8855301933377975222302) (lf 12953526453) (lf 12953526453)) (node (lf 679963) (lf 1130533258775068692) (lf 679963) (lf 679963)) (node (lf 16577880247) (lf 9445705821332718682126) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1106053) (lf 16577667257) (lf 1044916484390305812) (lf 1106053)) (node (lf 990895282651873420) (lf 864785697394393132) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564843) (lf 7527055302971760164908) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 1130538756467507222) (lf 6510321741) (lf 6510321741))) (node (node (lf 10268778629) (lf 3227913) (lf 936838887815823396) (lf 10268778629)) (node (lf 12416589991) (lf 1144030866671910996) (lf 12416589991) (lf 12416589991)) (node (lf 1459221259950292996) (lf 7379562419573154644020) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 1925315) (lf 1130522266074546232) (lf 1925315) (lf 1925315))) (node (node (lf 14027202701) (lf 3408193) (lf 8560226095687728234544) (lf 14027202701)) (node (lf 131403384971407) (lf 8265006119719660945432) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040730767) (lf 116561655005256) (lf 16040730767) (lf 16040730767)) (node (lf 9224444023324234301610) (lf 1153051255569866860) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 118209782161559) (lf 3359103) (lf 9003056057440805912656) (lf 118209782161559)) (node (lf 9002857885867424759956) (lf 8265006121918684200988) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415255) (lf 1130493675819008012) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507192074417) (lf 738667309400621068) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 872488965) (lf 1153055660596461752) (lf 9445471638550141501462) (lf 872488965)) (node (lf 6509813785) (lf 918829992434565166) (lf 6509813785) (lf 6509813785)) (node (lf 12953559221) (lf 7379562415175108132908) (lf 12953559221) (lf 12953559221)) (node (lf 8523604055) (lf 1062939680268189732) (lf 8523604055) (lf 8523604055))) (node (node (lf 42334217674763) (lf 3391773) (lf 9002983975657512042532) (lf 42334217674763)) (node (lf 1044936280432230564) (lf 6641530511643681980440) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 57730333745223) (lf 117659824472116) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443580645) (lf 127553751547974) (lf 16443580645) (lf 16443580645))) (node (node (lf 1220629) (lf 3490125) (lf 936849882932101176) (lf 1220629)) (node (lf 1369155862660497452) (lf 8855401009271242670104) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 12396716473473078755400) (lf 139652204838996) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1067481769849749676) (lf 8707538817509052563464) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 31337759301653) (lf 819744752580083736) (lf 9445804941206451241048) (lf 31337759301653)) (node (lf 135802102669463) (lf 8855401011470265925660) (lf 135802102669463) (lf 135802102669463)) (node (lf 48933972287513) (lf 1107970729880502284) (lf 48933972287513) (lf 48933972287513)) (node (lf 7986913395) (lf 8707908114877520871436) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1105927) (lf 9445881521099734106302) (lf 9445561710542689075222) (lf 1105927)) (node (lf 1466531) (lf 954870335600754742) (lf 1466531) (lf 1466531)) (node (lf 8523341871) (lf 123156845821996) (lf 8523341871) (lf 8523341871)) (node (lf 6510288977) (lf 1062940781927301158) (lf 6510288977) (lf 6510288977))) (node (node (lf 112711552835717) (lf 3260711) (lf 9445561719338782097446) (lf 112711552835717)) (node (lf 59926672416805) (lf 8264852997332330070040) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107668906121) (lf 8265096208204882935862) (lf 128107668906121) (lf 128107668906121)) (node (lf 6912794663) (lf 1062963871671484496) (lf 6912794663) (lf 6912794663))) (node (node (lf 99516339658901) (lf 3514795) (lf 8707908139066776682552) (lf 99516339658901)) (node (lf 132504104607917) (lf 6641602571436743295004) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101206729) (lf 1130485978969063432) (lf 15101206729) (lf 15101206729)) (node (lf 140203773452463) (lf 7969822176946659196936) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5973155865) (lf 774708756574732316) (lf 5973155865) (lf 5973155865)) (node (lf 1405154423445291032) (lf 8855247890182446678046) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 123709622493337) (lf 1130493676355878932) (lf 123709622493337) (lf 123709622493337)) (node (lf 16443547861) (lf 7969822180245194080270) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 11208417415) (lf 17248821441) (lf 747687702794911780) (lf 11208417415)) (node (lf 8412526040113556504708) (lf 918844288233209928) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 70922862534705) (lf 8855301942174068244526) (lf 70922862534705) (lf 70922862534705)) (node (lf 843877) (lf 972874286937866288) (lf 843877) (lf 843877))) (node (node (lf 11745353871) (lf 3359031) (lf 9076870032243798425638) (lf 11745353871)) (node (lf 8707709976289488437388) (lf 95667712540696) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551710733) (lf 7896161332227578953792) (lf 59928551710733) (lf 59928551710733)) (node (lf 1908967) (lf 1062977063663534184) (lf 1908967) (lf 1908967))) (node (node (lf 47830836387863) (lf 3375473) (lf 1071975465952673862) (lf 47830836387863)) (node (lf 1482805) (lf 9371729701549977747484) (lf 1482805) (lf 1482805)) (node (lf 64327403610133) (lf 1130531058946473992) (lf 64327403610133) (lf 64327403610133)) (node (lf 70926084186161) (lf 8560262102494514708488) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1269787) (lf 774708756708950046) (lf 1269787) (lf 1269787)) (node (lf 1515701) (lf 8855337962174994251806) (lf 1515701) (lf 1515701)) (node (lf 1810643) (lf 1153059503249293332) (lf 1810643) (lf 1810643)) (node (lf 16577781975) (lf 6493929535256949604372) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 1597573) (lf 16443580633) (lf 8707908119275567382548) (lf 1597573)) (node (lf 4228112399) (lf 918841537910636588) (lf 4228112399) (lf 4228112399)) (node (lf 1466523) (lf 7084360466799689891884) (lf 1466523) (lf 1466523)) (node (lf 6241755165) (lf 792723704772952100) (lf 6241755165) (lf 6241755165))) (node (node (lf 13490135177) (lf 3178765) (lf 1107975676206039076) (lf 13490135177)) (node (lf 15637880999) (lf 1080987068958376032) (lf 15637880999) (lf 15637880999)) (node (lf 1468220762355195910) (lf 8265006135112823734324) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 8929278100447367282850) (lf 1062950675384467512) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 114361021612172) (lf 3547567) (lf 8560262124484747264048) (lf 114361021612172)) (node (lf 8781505959783715651750) (lf 7527172385566955733016) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122059750981774) (lf 131954818023496) (lf 122059750981774) (lf 122059750981774)) (node (lf 13429734148749317144620) (lf 1130538762775740532) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 100615985488007) (lf 3473791) (lf 9003074071839315427408) (lf 100615985488007)) (node (lf 1499191) (lf 7527172387765978988572) (lf 1499191) (lf 1499191)) (node (lf 1108004270019068054) (lf 1130500272888872972) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 141303419347177) (lf 6789194529629104635916) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 1409392645) (lf 2056435) (lf 792716002487304214) (lf 1409392645)) (node (lf 6510092317) (lf 1080971124630487086) (lf 6510092317) (lf 6510092317)) (node (lf 12685058205) (lf 8265006130714777223212) (lf 12685058205) (lf 12685058205)) (node (lf 1843423) (lf 1130538757407031332) (lf 1843423) (lf 1843423))) (node (node (lf 9887797121270128132100) (lf 3490079) (lf 9003056033251550101540) (lf 9887797121270128132100)) (node (lf 1044936280432214152) (lf 7526974227183351070744) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 7047094345) (lf 7379562420672666271798) (lf 7047094345) (lf 7047094345)) (node (lf 16443547813) (lf 130852286480454) (lf 16443547813) (lf 16443547813))) (node (node (lf 29139004497941) (lf 3490135) (lf 1098979471933358136) (lf 29139004497941)) (node (lf 106114751783085) (lf 9372026936926361485336) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712333) (lf 139652339056726) (lf 1712333) (lf 1712333)) (node (lf 13503521126143666995246) (lf 8707601867903835865096) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 5972893719) (lf 900803493189935128) (lf 9076870070726705397868) (lf 5972893719)) (node (lf 7010591510958326464662) (lf 131951865233436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509781) (lf 747682759824424974) (lf 123709622509781) (lf 123709622509781)) (node (lf 16443662515) (lf 6051207674188580175886) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4764803079) (lf 2105473) (lf 1062931982679851030) (lf 4764803079)) (node (lf 10773348923200854310916) (lf 900827140743299136) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953575583) (lf 7084360467899201519662) (lf 12953575583) (lf 12953575583)) (node (lf 141302345490649) (lf 1130534359494672422) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 25840603750411) (lf 3391789) (lf 1153012772662460454) (lf 25840603750411)) (node (lf 90673421238059478307651620) (lf 6715389545532692463640) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 127557845983368) (lf 123157516910646) (lf 127557845983368) (lf 127557845983368)) (node (lf 16577847527) (lf 1130538760359821392) (lf 16577847527) (lf 16577847527))) (node (node (lf 117110136316053) (lf 3342691) (lf 9445795916415010439224) (lf 117110136316053)) (node (lf 1974449) (lf 7822194192156302082076) (lf 1974449) (lf 1974449)) (node (lf 5704933395) (lf 1130494775062216712) (lf 5704933395) (lf 5704933395)) (node (lf 1974385) (lf 9445561702846107680776) (lf 1974385) (lf 1974385))) (node (node (lf 119307280507029) (lf 878301993364799516) (lf 119307280507029) (lf 119307280507029)) (node (lf 101717107974297) (lf 7527091324072197799966) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101272265) (lf 1130500273425743892) (lf 15101272265) (lf 15101272265)) (node (lf 2023543) (lf 1062927584633339918) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1188989884648439812) (lf 3187075) (lf 6789194542823244169252) (lf 1188989884648439812)) (node (lf 10847144907794593103878) (lf 1080973874818842696) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 141300197695665) (lf 112161863598126) (lf 141300197695665) (lf 141300197695665)) (node (lf 942187) (lf 1062946279485440048) (lf 942187) (lf 942187))) (node (node (lf 11745222795) (lf 3506487) (lf 8707691961886615994416) (lf 11745222795)) (node (lf 26941189316623) (lf 8264952076524132401176) (lf 26941189316623) (lf 26941189316623)) (node (lf 7315496973) (lf 9371900858127027437632) (lf 7315496973) (lf 7315496973)) (node (lf 1908965) (lf 1099005862830047336) (lf 1908965) (lf 1908965))) (node (node (lf 84022336846697872777953286) (lf 3195253) (lf 1062977062656868422) (lf 84022336846697872777953286)) (node (lf 31339638464533) (lf 8264952078723155656732) (lf 31339638464533) (lf 31339638464533)) (node (lf 990910679573217428) (lf 1071941932593037320) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 62129454063665) (lf 9445705818034183798792) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1286299) (lf 864780749256523806) (lf 1286299) (lf 1286299)) (node (lf 12953526425) (lf 112160789856286) (lf 12953526425) (lf 12953526425)) (node (lf 1827027) (lf 792718756635082774) (lf 1827027) (lf 1827027)) (node (lf 140204310323383) (lf 6789140490831622602772) (lf 140204310323383) (lf 140204310323383))))) (node (node (node (node (lf 1597575) (lf 17248886969) (lf 6789140491931134230550) (lf 1597575)) (node (lf 999886538786652302) (lf 1080971124496269356) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9224227824150015983770) (lf 8264952087519248678956) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832804045) (lf 90164651393051) (lf 14832804045) (lf 14832804045))) (node (node (lf 2885804043) (lf 3162383) (lf 8707800041680603316260) (lf 2885804043)) (node (lf 12416491657) (lf 16107462768) (lf 12416491657) (lf 12416491657)) (node (lf 1646665) (lf 7527172400960118521908) (lf 1646665) (lf 1646665)) (node (lf 7047258149) (lf 1130537659237564472) (lf 7047258149) (lf 7047258149))) (node (node (lf 1543675923) (lf 3293509) (lf 9445705840024416354352) (lf 1543675923)) (node (lf 8781505959233624260750) (lf 8855337958876459368472) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130856783528078) (lf 117661435084876) (lf 130856783528078) (lf 130856783528078)) (node (lf 132507057823949) (lf 6789068426640514777096) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7895918115861830975622) (lf 734172511369134104) (lf 8707908156658962727000) (lf 7895918115861830975622)) (node (lf 65424767508503) (lf 7822338307344378200092) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287348821) (lf 936833944040112140) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303419314385) (lf 8707691942095406694412) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 172037) (lf 115457138711704186634747966) (lf 9002803823975835500566) (lf 172037)) (node (lf 1297089473536049176) (lf 878307492533633076) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 4362592311) (lf 7527172396562072010796) (lf 4362592311) (lf 4362592311)) (node (lf 17114587351) (lf 1130500274633703462) (lf 17114587351) (lf 17114587351))) (node (node (lf 10537246853) (lf 3195173) (lf 6789194543922755797030) (lf 10537246853)) (node (lf 11611234443) (lf 8855139800492854706200) (lf 11611234443) (lf 11611234443)) (node (lf 7047028745) (lf 8265006136212335362102) (lf 7047028745) (lf 7047028745)) (node (lf 7986815079) (lf 135250333057094) (lf 7986815079) (lf 7986815079))) (node (node (lf 83417800140907063963435012) (lf 3359067) (lf 8560226100085774745656) (lf 83417800140907063963435012)) (node (lf 16174686383) (lf 7084261378811794538524) (lf 16174686383) (lf 16174686383)) (node (lf 16175079633) (lf 138004279394331) (lf 16175079633) (lf 16175079633)) (node (lf 16175194343) (lf 792708305905909768) (lf 16175194343) (lf 16175194343))) (node (node (lf 1677893641) (lf 954870333587488792) (lf 1677893641) (lf 1677893641)) (node (lf 9076653869361651826838) (lf 7895981169550786134046) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509769) (lf 85221681184782) (lf 123709622509769) (lf 123709622509769)) (node (lf 1675403390463279188) (lf 738668408912248846) (lf 1675403390463279188) (lf 1675403390463279188)))) (node (node (node (lf 2617434119) (lf 70926084087873) (lf 9445669796933746163734) (lf 2617434119)) (node (lf 11611185285) (lf 1008913531800387648) (lf 11611185285) (lf 11611185285)) (node (lf 17114325175) (lf 7896026214343152943150) (lf 17114325175) (lf 17114325175)) (node (lf 141302345474257) (lf 828759092217905179) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1215997189164187654) (lf 3408175) (lf 8560262118987189125158) (lf 1215997189164187654)) (node (lf 130304812916909) (lf 8264916047727113371672) (lf 130304812916909) (lf 130304812916909)) (node (lf 1679563) (lf 7896107289032050409536) (lf 1679563) (lf 1679563)) (node (lf 1908841) (lf 1062968269717995608) (lf 1908841) (lf 1908841))) (node (node (lf 6641530511650192507012) (lf 3260777) (lf 972891874627551302) (lf 6641530511650192507012)) (node (lf 92487031301390908245950482) (lf 94568469331996) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16309215443) (lf 1130504670667014152) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946225) (lf 1062924286098456584) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 119307280490633) (lf 954870333855924252) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953526455) (lf 7527136360068471586846) (lf 12953526455) (lf 12953526455)) (node (lf 8265118743802991411352) (lf 1130522263658627092) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 13798732086116386390070) (lf 9076734911060837531662) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 10268778631) (lf 3260675) (lf 8560081973902582349860) (lf 10268778631)) (node (lf 15503581351) (lf 1080976073842098252) (lf 15503581351) (lf 15503581351)) (node (lf 1153027620231151792) (lf 117659421818926) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1990885) (lf 1098975076504469552) (lf 1990885) (lf 1990885))) (node (node (lf 9597722761) (lf 3359035) (lf 936845484885590064) (lf 9597722761)) (node (lf 91276186993368266130636814) (lf 7379517368183718068248) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1062970472298815690) (lf 9371909865326282195008) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1908937) (lf 1153059508886437992) (lf 1908937) (lf 1908937))) (node (node (lf 87421443301523) (lf 3252619) (lf 1153055653616320582) (lf 87421443301523)) (node (lf 93089501971846011145191444) (lf 7822239228152575868956) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1098999269854716052) (lf 1107970729612066824) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 111225898279995991998988336) (lf 9076861008551869251592) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1286173) (lf 1008895937332641822) (lf 1286173) (lf 1286173)) (node (lf 417835) (lf 8265105202209998159902) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 137998776188950) (lf 1728715) (lf 1728715)) (node (lf 16577896681) (lf 9445471637450629873684) (lf 16577896681) (lf 16577896681)))))) (node (node (node (node (node (lf 90119) (lf 17249001657) (lf 7969822183543728963604) (lf 90119)) (node (lf 846763051944411276) (lf 1144021518340046878) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548443) (lf 9371954882630858309662) (lf 1548443) (lf 1548443)) (node (lf 9224371956932425629850) (lf 1130533258909286422) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 10268778629) (lf 3547567) (lf 8560118002699601379364) (lf 10268778629)) (node (lf 12416508069) (lf 1008922877850550356) (lf 12416508069) (lf 12416508069)) (node (lf 5704884297) (lf 7379517383576880857140) (lf 5704884297) (lf 5704884297)) (node (lf 1892547) (lf 1153059505128341552) (lf 1892547) (lf 1892547))) (node (node (lf 14027202703) (lf 3522875) (lf 1107982273275805744) (lf 14027202703)) (node (lf 131403519221927) (lf 7527136356769936703512) (lf 131403519221927) (lf 131403519221927)) (node (lf 1062970472298815628) (lf 8855355999663247949896) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 15906726059) (lf 1108015261108060268) (lf 15906726059) (lf 15906726059))) (node (node (lf 118208171548823) (lf 3187075) (lf 9445705857616602398800) (lf 118208171548823)) (node (lf 134702322458773) (lf 7527136358968959959068) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 698139315498287116) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192107185) (lf 675616914617319436) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 1597587) (lf 1153056760913395896) (lf 8707601875600417259542) (lf 1597587)) (node (lf 4362330141) (lf 878307492130979886) (lf 4362330141) (lf 4362330141)) (node (lf 4094074925) (lf 8264961094718503436332) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 1044925283906158628) (lf 6510338135) (lf 6510338135))) (node (node (lf 7453250302387237781643) (lf 3277079) (lf 8560262117887677497380) (lf 7453250302387237781643)) (node (lf 15637815433) (lf 5829873772398985314328) (lf 15637815433) (lf 15637815433)) (node (lf 48933703852103) (lf 7822338320538517733428) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852564517) (lf 138002668585030) (lf 7852564517) (lf 7852564517))) (node (node (lf 12013723795) (lf 3260743) (lf 9445795912016963928112) (lf 12013723795)) (node (lf 62126769446957) (lf 8855392002071987912728) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192777) (lf 117661971955796) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080994218402152620) (lf 675614715594063880) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1253401) (lf 878296495538143256) (lf 9076861052532334362712) (lf 1253401)) (node (lf 93696104730989123407855638) (lf 7896161312436369653788) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106505241) (lf 1130533258238197772) (lf 48934106505241) (lf 48934106505241)) (node (lf 9445818464106941382832) (lf 8707800028486463782924) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 10000375941) (lf 141304358887647) (lf 7969822184643240591382) (lf 10000375941)) (node (lf 1351843) (lf 878307492667850806) (lf 1351843) (lf 1351843)) (node (lf 4228309023) (lf 8265105209906579554348) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 1130522264866586662) (lf 1843297) (lf 1843297))) (node (node (lf 13758734477) (lf 3162407) (lf 828753595599355942) (lf 13758734477)) (node (lf 1417261) (lf 7084261376612771282968) (lf 1417261) (lf 1417261)) (node (lf 128107668971721) (lf 8855337975369133785142) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449927719) (lf 1130522267685158992) (lf 7449927719) (lf 7449927719))) (node (node (lf 117108525670547) (lf 3408225) (lf 8707836081472738623544) (lf 117108525670547)) (node (lf 1450157) (lf 8855148809891132719132) (lf 1450157) (lf 1450157)) (node (lf 15101206733) (lf 1130481580922486792) (lf 15101206733) (lf 15101206733)) (node (lf 140203773485231) (lf 9445525674049088651272) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 48932092846101) (lf 13087473688) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953542169) (lf 95668115193886) (lf 35737953542169) (lf 35737953542169)) (node (lf 14564384921) (lf 1071941932995690510) (lf 14564384921) (lf 14564384921)) (node (lf 16443662549) (lf 7674593210272011567118) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 11208302727) (lf 141304358772929) (lf 9445795897723312766998) (lf 11208302727)) (node (lf 99517413499013) (lf 1144021520621748288) (lf 99517413499013) (lf 99517413499013)) (node (lf 35738222010417) (lf 7822284274044454305838) (lf 35738222010417) (lf 35738222010417)) (node (lf 1153045214564942032) (lf 138000521019440) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 10671480967) (lf 3309873) (lf 8707908129171172032550) (lf 10671480967)) (node (lf 8707655931444491223180) (lf 7379481339386699038744) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679437) (lf 7896125303430559924288) (lf 1679437) (lf 1679437)) (node (lf 1621357445551800392) (lf 1130538760896692312) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 7822230220957885309060) (lf 3309933) (lf 1153035862406725702) (lf 7822230220957885309060)) (node (lf 16308953267) (lf 7895990175650529263644) (lf 16308953267) (lf 16308953267)) (node (lf 5704933397) (lf 972862740790706184) (lf 5704933397) (lf 5704933397)) (node (lf 62129856716849) (lf 8560226073697495678984) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 972878684850667668) (lf 10940022812) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115288703129) (lf 105563719991326) (lf 106115288703129) (lf 106115288703129)) (node (lf 1007691) (lf 1071941933398343700) (lf 1007691) (lf 1007691)) (node (lf 17114783975) (lf 8707908115977032499214) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 1138821) (lf 17248985321) (lf 1062930883168223252) (lf 1138821)) (node (lf 8117414155484147122316) (lf 878307491996762156) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564827) (lf 7822203208151649861676) (lf 1564827) (lf 1564827)) (node (lf 6510321693) (lf 1153059503383511062) (lf 6510321693) (lf 6510321693))) (node (node (lf 110511187370117) (lf 3260681) (lf 972867685371658276) (lf 110511187370117)) (node (lf 11879637129) (lf 14362632278) (lf 11879637129) (lf 11879637129)) (node (lf 1459221260487163908) (lf 7527136372163099492404) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 1925283) (lf 1044936279022436408) (lf 1925283) (lf 1925283))) (node (node (lf 14027202697) (lf 3473729) (lf 8707800048277673082928) (lf 14027202697)) (node (lf 131404458746023) (lf 8855301930079440338968) (lf 131404458746023) (lf 131404458746023)) (node (lf 16040681615) (lf 117661166649416) (lf 16040681615) (lf 16040681615)) (node (lf 1941613) (lf 1153059509154873452) (lf 1941613) (lf 1941613))) (node (node (lf 100615985488019) (lf 3383707) (lf 9076843033735778336848) (lf 100615985488019)) (node (lf 9002839869819446395028) (lf 8855301932278463594524) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568621101266) (lf 747682759690207244) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 141303419363537) (lf 7674584201973245181964) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 1409359877) (lf 2056315) (lf 6494001593950499291158) (lf 1409359877)) (node (lf 6510092319) (lf 918841538044854318) (lf 6510092319) (lf 6510092319)) (node (lf 12953559213) (lf 7527136367765052981292) (lf 12953559213) (lf 12953559213)) (node (lf 6376054815) (lf 1130533259848810532) (lf 6376054815) (lf 6376054815))) (node (node (lf 42334217674757) (lf 3473693) (lf 9076770951952484466724) (lf 42334217674757)) (node (lf 1044931881714614408) (lf 6715317487938654404632) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 48933166964745) (lf 123157382692916) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241445) (lf 138004279394374) (lf 15638241445) (lf 15638241445))) (node (node (lf 29138736029715) (lf 3178833) (lf 972878680487936056) (lf 29138736029715)) (node (lf 1369155863667154990) (lf 117657945423896) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 14027432137) (lf 123159664394326) (lf 14027432137) (lf 14027432137)) (node (lf 1080994217999302828) (lf 8781325793804024987656) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 48929945346069) (lf 878301993096364056) (lf 9445831962804215513176) (lf 48929945346069)) (node (lf 135801968418967) (lf 117658213859356) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287234073) (lf 1153006726154289164) (lf 53332287234073) (lf 53332287234073)) (node (lf 7986896947) (lf 9076861010750892507148) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 1006706695) (lf 9445881521099733975230) (lf 936831191234428950) (lf 1006706695)) (node (lf 1351717) (lf 963877534855512118) (lf 1351717) (lf 1351717)) (node (lf 8523341855) (lf 131952938975276) (lf 8523341855) (lf 8523341855)) (node (lf 8657838169) (lf 1062940779779817510) (lf 8657838169) (lf 8657838169))) (node (node (lf 112711552966797) (lf 3309863) (lf 972868784883286054) (lf 112711552966797)) (node (lf 59926672416781) (lf 8855148807692109463576) (lf 59926672416781) (lf 59926672416781)) (node (lf 127557846040777) (lf 116560447045686) (lf 127557846040777) (lf 127557846040777)) (node (lf 16040927463) (lf 1130533262801600592) (lf 16040927463) (lf 16040927463))) (node (node (lf 117108525703317) (lf 3539297) (lf 8781695115361749106744) (lf 117108525703317)) (node (lf 16174686381) (lf 6715389547731715719196) (lf 16174686381) (lf 16174686381)) (node (lf 16174948553) (lf 738675560167014408) (lf 16174948553) (lf 16174948553)) (node (lf 16040911023) (lf 8560117987306438590472) (lf 16040911023) (lf 16040911023))) (node (node (lf 48932092846089) (lf 878296495806578716) (lf 48932092846089) (lf 48932092846089)) (node (lf 1405158271937331224) (lf 98966650126366) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 14564368585) (lf 747682760227078164) (lf 14564368585) (lf 14564368585)) (node (lf 16443547829) (lf 8707691943194918322190) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1122313) (lf 141303419248833) (lf 7674593222366639472676) (lf 1122313)) (node (lf 1368103) (lf 954873085252239432) (lf 1368103) (lf 1368103)) (node (lf 8657575993) (lf 105564793733166) (lf 8657575993) (lf 8657575993)) (node (lf 942181) (lf 1130522265537675312) (lf 942181) (lf 942181))) (node (node (lf 1302671) (lf 3408183) (lf 828759093157494832) (lf 1302671)) (node (lf 1433647) (lf 9371729699350954491928) (lf 1433647) (lf 1433647)) (node (lf 6241787981) (lf 8265096213702441074752) (lf 6241787981) (lf 6241787981)) (node (lf 16175145189) (lf 1130533264412213352) (lf 16175145189) (lf 16175145189))) (node (node (lf 47832447000599) (lf 3408241) (lf 1098997064119550022) (lf 47832447000599)) (node (lf 31339638579237) (lf 7084360458003596869660) (lf 31339638579237) (lf 31339638579237)) (node (lf 7852433429) (lf 1062934733338279944) (lf 7852433429) (lf 7852433429)) (node (lf 62129722499121) (lf 8707836055084459556872) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 237595) (lf 878296495940796446) (lf 237595) (lf 237595)) (node (lf 12416622745) (lf 109961766567966) (lf 12416622745) (lf 12416622745)) (node (lf 1810635) (lf 738675561106538518) (lf 1810635) (lf 1810635)) (node (lf 16577781943) (lf 7969669061156398088212) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1138823) (lf 16443580601) (lf 9076861015148939018260) (lf 1138823)) (node (lf 86441664369572064459407374) (lf 954870334929666092) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 2056371) (lf 7379508371979579588652) (lf 2056371) (lf 2056371)) (node (lf 15101305045) (lf 1130500274499485732) (lf 15101305045) (lf 15101305045))) (node (node (lf 1646729) (lf 3195149) (lf 1153011673150832676) (lf 1646729)) (node (lf 15637733513) (lf 15033172003) (lf 15637733513) (lf 15637733513)) (node (lf 1468229558448218118) (lf 8855301945472603127860) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 7315726437) (lf 1130533261190987832) (lf 7315726437) (lf 7315726437))) (node (node (lf 114361021612168) (lf 3178821) (lf 8707836077074692112432) (lf 114361021612168)) (node (lf 8781442908838841073806) (lf 7822320290746845429784) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130855844003982) (lf 9372026963314640552008) (lf 130855844003982) (lf 130855844003982)) (node (lf 110016382146554406048989228) (lf 1153059509691744372) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 118208171532423) (lf 3506559) (lf 9076861048134287851600) (lf 118208171532423)) (node (lf 31339772796967) (lf 7896107269240841109532) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568621101206) (lf 828747552983023628) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 132507057856721) (lf 792710504929165324) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 2483134469) (lf 2056427) (lf 7969786155846221561878) (lf 2483134469)) (node (lf 6510092313) (lf 11678277678) (lf 6510092313) (lf 6510092313)) (node (lf 12684992669) (lf 8855301941074556616748) (lf 12684992669) (lf 12684992669)) (node (lf 17114603743) (lf 1153011674963247140) (lf 17114603743) (lf 17114603743))) (node (node (lf 10537246859) (lf 3211553) (lf 9445777891021384646692) (lf 10537246859)) (node (lf 1400875) (lf 7822122132363240767512) (lf 1400875) (lf 1400875)) (node (lf 5436416009) (lf 7527136373262611120182) (lf 5436416009) (lf 5436416009)) (node (lf 1099008067021611172) (lf 138004682096710) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 46731190542357) (lf 3178841) (lf 1107986671322316856) (lf 46731190542357)) (node (lf 11879702701) (lf 139648178307096) (lf 11879702701) (lf 11879702701)) (node (lf 15101206729) (lf 131956428636256) (lf 15101206729) (lf 15101206729)) (node (lf 140203907735787) (lf 747672309632122888) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 31337759301641) (lf 900809545872900120) (lf 9445804952201567518828) (lf 31337759301641)) (node (lf 9076653869361651925158) (lf 9372026939125384740892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441764553) (lf 1130494775464869902) (lf 119311441764553) (lf 119311441764553)) (node (lf 16577880243) (lf 6125057700878335901710) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1543626759) (lf 70927023743073) (lf 1153003976569438230) (lf 1543626759)) (node (lf 10773348927598900822020) (lf 918841539252813888) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 17114341567) (lf 98967723868206) (lf 17114341567) (lf 17114341567)) (node (lf 141302345490641) (lf 1130537658029604902) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 25840603750407) (lf 3457325) (lf 7969930279830390702118) (lf 25840603750407)) (node (lf 90673421238059478307651596) (lf 7084324427007554584600) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1044953874766045320) (lf 131953610063926) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16040911015) (lf 1153059507275825232) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516339626117) (lf 3178857) (lf 9076870042139403075640) (lf 99516339626117)) (node (lf 16174817457) (lf 7895981168451274506268) (lf 16174817457) (lf 16174817457)) (node (lf 14430150867) (lf 792718755695558664) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946281) (lf 936823494653034504) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 101715094462601) (lf 864780749122306076) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416639157) (lf 8264961087021922041886) (lf 12416639157) (lf 12416639157)) (node (lf 123709622395033) (lf 1130504671472320532) (lf 123709622395033) (lf 123709622395033)) (node (lf 69826975260727) (lf 1152999578522927118) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 9740205143286557491204) (lf 3195139) (lf 792723699068698660) (lf 9740205143286557491204)) (node (lf 10847144912192639614982) (lf 13423370312) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 869299194305118384) (lf 7896161322331974303790) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13060808272824844976162) (lf 1062946277337956400) (lf 13060808272824844976162) (lf 13060808272824844976162))) (node (node (lf 10671480967) (lf 3178809) (lf 9002839867066505691184) (lf 10671480967)) (node (lf 61026184060967) (lf 8855247886883911794712) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939109294114947084) (lf 8265105220901695832128) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175145161) (lf 1130537662458789992) (lf 16175145161) (lf 16175145161))) (node (node (lf 84023517438318590189256710) (lf 3277173) (lf 1153049056546455622) (lf 84023517438318590189256710)) (node (lf 64325255864357) (lf 98966515908636) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834406036) (lf 1130534357481406472) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 70926083956785) (lf 8707908112678497615880) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1302683) (lf 878307491057238046) (lf 1302683) (lf 1302683)) (node (lf 1515673) (lf 7896161313535881281566) (lf 1515673) (lf 1515673)) (node (lf 1827019) (lf 1130500273559961622) (lf 1827019) (lf 1827019)) (node (lf 140204310192311) (lf 738671707447132180) (lf 140204310192311) (lf 140204310192311))))) (node (node (node (node (lf 1204363) (lf 17248755897) (lf 738672806958759958) (lf 1204363)) (node (lf 999903581552459926) (lf 11544059948) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1548349) (lf 8855247897879028072492) (lf 1548349) (lf 1548349)) (node (lf 14832803997) (lf 90170355925028) (lf 14832803997) (lf 14832803997))) (node (node (lf 9597722763) (lf 3244303) (lf 8781587017975575740452) (lf 9597722763)) (node (lf 15637880997) (lf 16107724912) (lf 15637880997) (lf 15637880997)) (node (lf 5436416071) (lf 7822320306140008218676) (lf 5436416071) (lf 5436416071)) (node (lf 7852630117) (lf 1130538758749208632) (lf 7852630117) (lf 7852630117))) (node (node (lf 82814444134824463330082835) (lf 3342661) (lf 8707908134668730171440) (lf 82814444134824463330082835)) (node (lf 1450033) (lf 109961363914776) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 123158993305676) (lf 1712209) (lf 1712209)) (node (lf 132507057823917) (lf 7969660047360073564168) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7896026205551489900690) (lf 878287699444989976) (lf 8781695132953935151192) (lf 7896026205551489900690)) (node (lf 65424633258023) (lf 7896125283639350624284) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106603593) (lf 972862741059141644) (lf 48934106603593) (lf 48934106603593)) (node (lf 141303419314353) (lf 9445561705045130936332) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 303109) (lf 115457138711704186634616894) (lf 9076590800270807924758) (lf 303109)) (node (lf 1297089473536032792) (lf 900818892459933748) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 4362592303) (lf 109962706092076) (lf 4362592303) (lf 4362592303)) (node (lf 14967038111) (lf 1130504672680280102) (lf 14967038111) (lf 14967038111))) (node (node (lf 11610988677) (lf 3227941) (lf 792724798580326438) (lf 11610988677)) (node (lf 15772000427) (lf 85772107743256) (lf 15772000427) (lf 15772000427)) (node (lf 57730333810761) (lf 8855301946572114755638) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047274567) (lf 138005219033158) (lf 7047274567) (lf 7047274567))) (node (node (lf 86321931657363) (lf 3391835) (lf 8707800052675719594040) (lf 86321931657363)) (node (lf 12953460911) (lf 7379409283991684235292) (lf 12953460911) (lf 12953460911)) (node (lf 1843409) (lf 129752774959212) (lf 1843409) (lf 1843409)) (node (lf 17114734831) (lf 7674638242969750470664) (lf 17114734831) (lf 17114734831))) (node (node (lf 3825410069) (lf 1008895936929988632) (lf 3825410069) (lf 3825410069)) (node (lf 1515577) (lf 8264916051025648255006) (lf 1515577) (lf 1515577)) (node (lf 15101272279) (lf 137998239318030) (lf 15101272279) (lf 15101272279)) (node (lf 1675403390463279156) (lf 7674584203072756809742) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 4764917767) (lf 17249067249) (lf 8707836062781040951318) (lf 4764917767)) (node (lf 15369347237) (lf 1080969474624847936) (lf 15369347237) (lf 15369347237)) (node (lf 12819226783) (lf 8264961095818015064110) (lf 12819226783) (lf 12819226783)) (node (lf 141302345441489) (lf 828759098861748272) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1215997190170861574) (lf 3457327) (lf 8707836071577133973542) (lf 1215997190170861574)) (node (lf 130304007577741) (lf 8855211858086892765208) (lf 130304007577741) (lf 130304007577741)) (node (lf 15772262603) (lf 8855337980866691924032) (lf 15772262603) (lf 15772262603)) (node (lf 13282160193960349040712) (lf 1062968267570511960) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7822122132367603810436) (lf 3309929) (lf 1044949469739221062) (lf 7822122132367603810436)) (node (lf 12282405043) (lf 9371720694350722990108) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 85221278531592) (lf 14430134419) (lf 14430134419)) (node (lf 70926084202601) (lf 1098953083654291464) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 119309428007061) (lf 963877533110681628) (lf 119309428007061) (lf 119309428007061)) (node (lf 12416639129) (lf 7822284265248361283614) (lf 12416639129) (lf 12416639129)) (node (lf 778315) (lf 1044920335634071572) (lf 778315) (lf 778315)) (node (lf 13798700558169410289718) (lf 8560262105793049591822) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1122439) (lf 3285391) (lf 9445525689442251440164) (lf 1122439)) (node (lf 12282290311) (lf 13691543628) (lf 12282290311) (lf 12282290311)) (node (lf 1153027620231119024) (lf 123156980039726) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1876163) (lf 1130537658700693552) (lf 1876163) (lf 1876163))) (node (node (lf 11879440525) (lf 3391803) (lf 972874282441424944) (lf 11879440525)) (node (lf 91277957943850287122169894) (lf 8264961083723387158552) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 990906280989769868) (lf 123158187999296) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1925227) (lf 1071986464089030764) (lf 1925227) (lf 1925227))) (node (node (lf 100615582834835) (lf 3277175) (lf 8560262142076933308496) (lf 100615582834835)) (node (lf 99517816152213) (lf 8264961085922410414108) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 1130538755527983112) (lf 1761367) (lf 1761367)) (node (lf 111225898279995991730552880) (lf 9445795890026731372552) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1946329101) (lf 1008913529518686238) (lf 1946329101) (lf 1946329101)) (node (lf 94905178124558540946620442) (lf 8855401012569777553438) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056403) (lf 1130522263792844822) (lf 2056403) (lf 2056403)) (node (lf 16577896665) (lf 6789194534027151147028) (lf 16577896665) (lf 16577896665)))))) (node (node (node (node (node (lf 155659) (lf 16577798361) (lf 936830091722801172) (lf 155659)) (node (lf 990878240020267148) (lf 783720904101576748) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 2056381) (lf 131951999451166) (lf 2056381) (lf 2056381)) (node (lf 1810525) (lf 1130534358420930582) (lf 1810525) (lf 1810525))) (node (node (lf 1122437) (lf 3178761) (lf 8707691955289546227748) (lf 1122437)) (node (lf 11208532105) (lf 1080980471888609364) (lf 11208532105) (lf 11208532105)) (node (lf 1459221260487196744) (lf 7896026217641687826484) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 1892515) (lf 101165472202808) (lf 1892515) (lf 1892515))) (node (node (lf 11879424137) (lf 3350935) (lf 1153018270220599344) (lf 11879424137)) (node (lf 131404458762415) (lf 7822284261949826400280) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040845521) (lf 112163608428616) (lf 16040845521) (lf 16040845521)) (node (lf 16040943819) (lf 1130538762238869612) (lf 16040943819) (lf 16040943819))) (node (node (lf 100615582834823) (lf 3219847) (lf 8707908152260916215888) (lf 100615582834823)) (node (lf 6936804533563976614036) (lf 7822284264148849655836) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151126) (lf 698140415009931276) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303419363561) (lf 7674521151578461880332) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 7158066364012550996100) (lf 1108019664322756792) (lf 8781388851895389683734) (lf 7158066364012550996100)) (node (lf 6509813789) (lf 900815593925050414) (lf 6509813789) (lf 6509813789)) (node (lf 4094074909) (lf 8855256905078282829868) (lf 4094074909) (lf 4094074909)) (node (lf 8523620447) (lf 1130531060825522212) (lf 8523620447) (lf 8523620447))) (node (node (lf 1155085) (lf 3326231) (lf 8707836070477622345764) (lf 1155085)) (node (lf 15637880969) (lf 6346382606463792283672) (lf 15637880969) (lf 15637880969)) (node (lf 57729796874311) (lf 112162266251316) (lf 57729796874311) (lf 57729796874311)) (node (lf 827429) (lf 118757658394694) (lf 827429) (lf 827429))) (node (node (lf 14161207443) (lf 3293511) (lf 9445804919216218685488) (lf 14161207443)) (node (lf 1369129474381430828) (lf 116558433779736) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1513271052884082760) (lf 123159530176596) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 8855504637150434525356) (lf 7674521149379438624776) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1677910037) (lf 878297595049787416) (lf 9445795934007196483672) (lf 1677910037)) (node (lf 93696104730988573316399126) (lf 116558702215196) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287332425) (lf 1071941932861472780) (lf 53332287332425) (lf 53332287332425)) (node (lf 9445818463007429755056) (lf 8560262104693537964044) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 11074117765) (lf 141304358887615) (lf 8707691947592964833302) (lf 11074117765)) (node (lf 1368227) (lf 900819991971561526) (lf 1368227) (lf 1368227)) (node (lf 8523341879) (lf 117659287601196) (lf 8523341879) (lf 8523341879)) (node (lf 6510338129) (lf 1044926383417786406) (lf 6510338129) (lf 6510338129))) (node (node (lf 95118293049477) (lf 3211559) (lf 7969822193439333613606) (lf 95118293049477)) (node (lf 59926403964965) (lf 7379409281792660979736) (lf 59926403964965) (lf 59926403964965)) (node (lf 119311039013001) (lf 109963377180726) (lf 119311039013001) (lf 119311039013001)) (node (lf 7986798663) (lf 1044949473161969744) (lf 7986798663) (lf 7986798663))) (node (node (lf 117110136283283) (lf 3473761) (lf 8781623057767711047736) (lf 117110136283283)) (node (lf 16174686381) (lf 86871887822876) (lf 16174686381) (lf 16174686381)) (node (lf 16174948557) (lf 698139315229851656) (lf 16174948557) (lf 16174948557)) (node (lf 16040943791) (lf 828737102924939272) (lf 16040943791) (lf 16040943791))) (node (node (lf 3825410057) (lf 734173611149213724) (lf 3825410057) (lf 3825410057)) (node (lf 11511056563710617616408) (lf 7084360459103108497438) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 123709622493385) (lf 1130534357884059662) (lf 123709622493385) (lf 123709622493385)) (node (lf 16443662517) (lf 828740401459822606) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 10134610055) (lf 17248952545) (lf 6494001601647080685604) (lf 10134610055)) (node (lf 125906229502117) (lf 918844280247222307) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362575929) (lf 7896071250339426730030) (lf 4362575929) (lf 4362575929)) (node (lf 1153045214564909264) (lf 936845489918836784) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 11745222791) (lf 3195187) (lf 9076861025044543668262) (lf 11745222791)) (node (lf 8707709976289488486540) (lf 7822203197156533583896) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436448843) (lf 112163071557696) (lf 5436448843) (lf 5436448843)) (node (lf 1621357445551784008) (lf 1153059507812696152) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 1237015) (lf 3285391) (lf 1044953867785797702) (lf 1237015)) (node (lf 16308920467) (lf 8855220867485170778140) (lf 16308920467) (lf 16308920467)) (node (lf 7852466261) (lf 1130522262853320712) (lf 7852466261) (lf 7852466261)) (node (lf 62129722695761) (lf 8707800026287440527368) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 972878684850667656) (lf 13087506460) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953526453) (lf 9371810767442782191646) (lf 12953526453) (lf 12953526453)) (node (lf 104576584825608356753915930) (lf 1130537656821645332) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114783959) (lf 9076861011850404134926) (lf 17114783959) (lf 17114783959))))) (node (node (node (node (lf 1204357) (lf 17248985305) (lf 8560226080294565445652) (lf 1204357)) (node (lf 1302559) (lf 900827139401121836) (lf 1302559) (lf 1302559)) (node (lf 2056383) (lf 8264925065921484406828) (lf 2056383) (lf 2056383)) (node (lf 6241820749) (lf 747687708499165220) (lf 6241820749) (lf 6241820749))) (node (node (lf 13490004101) (lf 3293449) (lf 1044925280483328036) (lf 13490004101)) (node (lf 15637815463) (lf 14362894422) (lf 15637815463) (lf 15637815463)) (node (lf 1459221260487196676) (lf 7822284277342989189172) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 1990851) (lf 1130531062167699512) (lf 1990851) (lf 1990851))) (node (node (lf 96766553849992) (lf 3506497) (lf 8781587024572645507120) (lf 96766553849992)) (node (lf 131403384938639) (lf 105563317338136) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040845455) (lf 8855446071655795523656) (lf 16040845455) (lf 16040845455)) (node (lf 62129722712109) (lf 1153052356893474926) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 118208171532435) (lf 3408255) (lf 9445777915210640457808) (lf 118208171532435)) (node (lf 9002857884217955877012) (lf 105563585773596) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 999917878962176150) (lf 1130494775330652172) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 141303419363505) (lf 7969732107153134878732) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 2483101701) (lf 1040507) (lf 747680006213517334) (lf 2483101701)) (node (lf 4362313753) (lf 1008901984982138926) (lf 4362313753) (lf 4362313753)) (node (lf 12953559197) (lf 7822284272944942678060) (lf 12953559197) (lf 12953559197)) (node (lf 8523603999) (lf 1071946881670430756) (lf 8523603999) (lf 8523603999))) (node (node (lf 42334217805837) (lf 3490077) (lf 9445705833427346587684) (lf 42334217805837)) (node (lf 1044936279761125512) (lf 7084252369413516525592) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57729259986953) (lf 131953475846196) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443613413) (lf 129752774836294) (lf 16443613413) (lf 16443613413))) (node (node (lf 46731190509587) (lf 3244369) (lf 1044936275599605816) (lf 46731190509587)) (node (lf 1369155863667154988) (lf 123155503644696) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 15101206733) (lf 9371954913417183887446) (lf 15101206733) (lf 15101206733)) (node (lf 1957999) (lf 738665110377365512) (lf 1957999) (lf 1957999))) (node (node (lf 1677910025) (lf 864780748853870616) (lf 8781713156148537688168) (lf 1677910025)) (node (lf 105015642742935) (lf 9371909845535072895004) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691760790363645214744) (lf 1153059502712422412) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16577896691) (lf 9445795892225754628108) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1543577607) (lf 9445881521099197104318) (lf 972859988790263830) (lf 1543577607)) (node (lf 55528894341157) (lf 12215148598) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575607) (lf 9372026947921477763116) (lf 12953575607) (lf 12953575607)) (node (lf 8657838161) (lf 1130533259983028262) (lf 8657838161) (lf 8657838161))) (node (node (lf 7527046286980775231620) (lf 3326247) (lf 1044926379994955814) (lf 7527046286980775231620)) (node (lf 59926403915789) (lf 86871619387416) (lf 59926403915789) (lf 59926403915789)) (node (lf 118761216090248) (lf 8265105215404137693238) (lf 118761216090248) (lf 118761216090248)) (node (lf 16577798375) (lf 1130534362313244752) (lf 16577798375) (lf 16577798375))) (node (node (lf 99516071190661) (lf 3162467) (lf 8781713129760258621496) (lf 99516071190661)) (node (lf 1581233) (lf 7084324429206577840156) (lf 1581233) (lf 1581233)) (node (lf 16175079633) (lf 1130493675550572552) (lf 16175079633) (lf 16175079633)) (node (lf 17114718383) (lf 8707691939896383438856) (lf 17114718383) (lf 17114718383))) (node (node (lf 84122774184073) (lf 783715955829489692) (lf 84122774184073) (lf 84122774184073)) (node (lf 1405158271937314840) (lf 7084369466302363254814) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 119311307448473) (lf 1130494775867523092) (lf 119311307448473) (lf 119311307448473)) (node (lf 16443416757) (lf 972855590743752718) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1188963496369373188) (lf 1157564758318907584) (lf 7969741127546529169444) (lf 1188963496369373188)) (node (lf 10846928735012479320070) (lf 963880284506996808) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8657575985) (lf 9371810776238875213870) (lf 8657575985) (lf 8657575985)) (node (lf 827427) (lf 1044931880975925296) (lf 827427) (lf 827427))) (node (node (lf 1433743) (lf 3424567) (lf 7674674293757002055728) (lf 1433743)) (node (lf 26941189349415) (lf 7084360455804573614104) (lf 26941189349415) (lf 26941189349415)) (node (lf 7315529805) (lf 8855392024062220468288) (lf 7315529805) (lf 7315529805)) (node (lf 16175145189) (lf 1071984265065775208) (lf 16175145189) (lf 16175145189))) (node (node (lf 30238650327059) (lf 3457393) (lf 1108004263508508742) (lf 30238650327059)) (node (lf 31339638579221) (lf 7527082315773431414812) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704738771093) (lf 1062924287105400840) (lf 134704738771093) (lf 134704738771093)) (node (lf 70926084153425) (lf 8781623031379431981064) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 253979) (lf 878297595452440606) (lf 253979) (lf 253979)) (node (lf 12953526425) (lf 7822338308443889827870) (lf 12953526425) (lf 12953526425)) (node (lf 2056413) (lf 1130493676490096662) (lf 2056413) (lf 2056413)) (node (lf 16577650871) (lf 6125057704176870785044) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 1204359) (lf 16443449529) (lf 6125057705276382412822) (lf 1204359)) (node (lf 105014031999119) (lf 1008913530458210348) (lf 105014031999119) (lf 105014031999119)) (node (lf 1400987) (lf 7527082324569524437036) (lf 1400987) (lf 1400987)) (node (lf 15101305037) (lf 828752501791981604) (lf 15101305037) (lf 15101305037))) (node (node (lf 13490135177) (lf 3244301) (lf 7969930278730879074340) (lf 13490135177)) (node (lf 11879620745) (lf 15033720928) (lf 11879620745) (lf 11879620745)) (node (lf 12027736550504451858438) (lf 105565196386356) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7852597349) (lf 1071957876786708536) (lf 7852597349) (lf 7852597349))) (node (node (lf 114361021595784) (lf 3195205) (lf 9002983982254581809200) (lf 114361021595784)) (node (lf 8781505959783715651726) (lf 7896107267041817853976) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071978771065159822) (lf 139651399532616) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 132507057873101) (lf 1153059509825962102) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 118209782210711) (lf 3539327) (lf 9445795929609149972560) (lf 118209782210711)) (node (lf 31339772698647) (lf 109961632350236) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108007568553951382) (lf 85221546967052) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303419347153) (lf 7969786150348663422988) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 106501) (lf 2089087) (lf 8560081966206000955414) (lf 106501)) (node (lf 1297071879068287000) (lf 819754099167117364) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 864795044384964764) (lf 105564659515436) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15101321375) (lf 1153059504323035172) (lf 15101321375) (lf 15101321375))) (node (node (lf 11610988683) (lf 3244321) (lf 9076861023945032040484) (lf 11610988683)) (node (lf 3154485291) (lf 7895909108658213191704) (lf 3154485291) (lf 3154485291)) (node (lf 7047159881) (lf 7822284278442500816950) (lf 7047159881) (lf 7047159881)) (node (lf 1892455) (lf 134150821412934) (lf 1892455) (lf 1892455))) (node (node (lf 46732801155093) (lf 3277145) (lf 1153022668267110456) (lf 46732801155093)) (node (lf 12953460911) (lf 6346391615862070296604) (lf 12953460911) (lf 12953460911)) (node (lf 16174948553) (lf 139653010145376) (lf 16174948553) (lf 16174948553)) (node (lf 16175194347) (lf 8707610875103090622472) (lf 16175194347) (lf 16175194347))) (node (node (lf 48929945346057) (lf 918841536568459288) (lf 9076897092324469669996) (lf 48929945346057)) (node (lf 9076653869361651925142) (lf 139648446742556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384981) (lf 792718756098211854) (lf 14564384981) (lf 14564384981)) (node (lf 9224480056519836713138) (lf 6493992582353198022670) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 2617368583) (lf 70927023743041) (lf 7969930271034297679894) (lf 2617368583)) (node (lf 88255274414894044026257412) (lf 954870336271843392) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819292335) (lf 7084369475098456277038) (lf 12819292335) (lf 12819292335)) (node (lf 123709890961617) (lf 1130538757541249062) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 9961448981879698046982) (lf 3506477) (lf 8560226090190170095654) (lf 9961448981879698046982)) (node (lf 97318390243469) (lf 7379472332187444281368) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044953874766045320) (lf 139650191573046) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16577781927) (lf 1044953871208480856) (lf 16577781927) (lf 16577781927))) (node (node (lf 117108525670533) (lf 3211625) (lf 9445804923614265196600) (lf 117108525670533)) (node (lf 1466419) (lf 8264916049926136627228) (lf 1466419) (lf 1466419)) (node (lf 16309199059) (lf 1130500272620437512) (lf 16309199059) (lf 16309199059)) (node (lf 70926084202605) (lf 972852292208869384) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 119307280507017) (lf 878307490923020316) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953526455) (lf 100066161770526) (lf 12953526455) (lf 12953526455)) (node (lf 15101272217) (lf 85222083837972) (lf 15101272217) (lf 15101272217)) (node (lf 69826975162423) (lf 7969930266636251168782) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 1188989885655097350) (lf 3219847) (lf 7674638258362913259556) (lf 1188989885655097350)) (node (lf 12282355879) (lf 1144024269602144328) (lf 12282355879) (lf 12282355879)) (node (lf 9445602264933595545776) (lf 116559910174766) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1892581) (lf 1130533260654116912) (lf 1892581) (lf 1892581))) (node (node (lf 11745222791) (lf 3211577) (lf 9076626843361478115376) (lf 11745222791)) (node (lf 61026184060943) (lf 98966247473176) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306960662733) (lf 8855401031261475225664) (lf 130306960662733) (lf 130306960662733)) (node (lf 1974505) (lf 1108013062084804712) (lf 1974505) (lf 1974505))) (node (node (lf 84023517546404981246148614) (lf 3342709) (lf 1108015258624950342) (lf 84023517546404981246148614)) (node (lf 64325255864341) (lf 7084369465202851627036) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098997070630109332) (lf 1098963530357309448) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 111225898279995991999184976) (lf 9445777875628221857800) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1269907) (lf 918841536971112478) (lf 1269907) (lf 1269907)) (node (lf 499763) (lf 8855392005370522796062) (lf 499763) (lf 499763)) (node (lf 2056415) (lf 1130504671606538262) (lf 2056415) (lf 2056415)) (node (lf 9372058511608756486326) (lf 7674584206371291693076) (lf 9372058511608756486326) (lf 9372058511608756486326))))) (node (node (node (node (lf 1335435) (lf 15638143161) (lf 7674584207470803320854) (lf 1335435)) (node (lf 999903581552459918) (lf 13087637548) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362575925) (lf 98967589650476) (lf 4362575925) (lf 4362575925)) (node (lf 14832738461) (lf 90168208441380) (lf 14832738461) (lf 14832738461))) (node (node (lf 13624254603) (lf 3424531) (lf 9002947946860493013028) (lf 13624254603)) (node (lf 15637717129) (lf 1144046259834699888) (lf 15637717129) (lf 15637717129)) (node (lf 5973286983) (lf 7896107282434980642868) (lf 5973286983) (lf 5973286983)) (node (lf 893029) (lf 1153022670079524920) (lf 893029) (lf 893029))) (node (node (lf 10134659219) (lf 3162439) (lf 8781695110963702595632) (lf 10134659219)) (node (lf 35737416622125) (lf 9371846792941266337816) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750395977) (lf 131955086458956) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057627309) (lf 6124994647185017716744) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7896026202252887867526) (lf 734173610880778264) (lf 9445777919608686968920) (lf 7896026202252887867526)) (node (lf 65424633159703) (lf 8855355975473992138780) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106603545) (lf 1044920335097200652) (lf 48934106603545) (lf 48934106603545)) (node (lf 141303419117745) (lf 972854491232124940) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 9463472261) (lf 115457138711704186097745982) (lf 9445525681745670045718) (lf 9463472261)) (node (lf 303139) (lf 12080930868) (lf 303139) (lf 303139)) (node (lf 4362592287) (lf 7822338316140471222316) (lf 4362592287) (lf 4362592287)) (node (lf 2089183) (lf 91269867552806) (lf 2089183) (lf 2089183))) (node (node (lf 13758472325) (lf 3260709) (lf 7969786164642314584102) (lf 13758472325)) (node (lf 11745452171) (lf 9371648634557661675544) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852041) (lf 105565330604086) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047274535) (lf 140747891277894) (lf 7047274535) (lf 7047274535))) (node (node (lf 99516071190675) (lf 3490139) (lf 8781587028970692018232) (lf 99516071190675)) (node (lf 132504104607919) (lf 7526983236581629083676) (lf 132504104607919) (lf 132504104607919)) (node (lf 1974481) (lf 698134917183275016) (lf 1974481) (lf 1974481)) (node (lf 140203907735727) (lf 7969786148149640167432) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5972893717) (lf 1008913529116033048) (lf 5972893717) (lf 5972893717)) (node (lf 35737953558581) (lf 94568603549726) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622509721) (lf 1044920335231418382) (lf 123709622509721) (lf 123709622509721)) (node (lf 1675403390463148084) (lf 7969732108252646506510) (lf 1675403390463148084) (lf 1675403390463148084)))) (node (node (node (lf 4765048839) (lf 17249067233) (lf 9445705825730765193238) (lf 4765048839)) (node (lf 12148056197) (lf 1080971125838446656) (lf 12148056197) (lf 12148056197)) (node (lf 17114325167) (lf 100067235512366) (lf 17114325167) (lf 17114325167)) (node (lf 9445746397716005191888) (lf 828759096714264624) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 10671480971) (lf 3178801) (lf 9002983976757023670310) (lf 10671480971)) (node (lf 130303739076749) (lf 94568200896536) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 109964048269376) (lf 13758980235) (lf 13758980235)) (node (lf 1621357445551800420) (lf 1130533263338471512) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 7822230220957885309074) (lf 3342697) (lf 1062963868517138502) (lf 7822230220957885309074)) (node (lf 12148170899) (lf 6715398554930970476572) (lf 12148170899) (lf 12148170899)) (node (lf 16309182611) (lf 137997836664840) (lf 16309182611) (lf 16309182611)) (node (lf 62129856913489) (lf 1107960283043250184) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 119309428007049) (lf 1008895937198424092) (lf 119309428007049) (lf 119309428007049)) (node (lf 1515703) (lf 7896071241543333707806) (lf 1515703) (lf 1515703)) (node (lf 1007711) (lf 1130531059751780372) (lf 1007711) (lf 1007711)) (node (lf 17114783987) (lf 8707836058382994440206) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 13490004103) (lf 3350935) (lf 828752496087728164) (lf 13490004103)) (node (lf 15503646887) (lf 13691805772) (lf 15503646887) (lf 15503646887)) (node (lf 1153027620096901296) (lf 131953073193006) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1876131) (lf 1107982275759226928) (lf 1876131) (lf 1876131))) (node (node (lf 14026924173) (lf 3440955) (lf 1044931877553094704) (lf 14026924173)) (node (lf 91277957943850287122169870) (lf 8855256894083166552088) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062963875027697804) (lf 131954281152576) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7449976939) (lf 1099008061853302892) (lf 7449976939) (lf 7449976939))) (node (node (lf 118207768879251) (lf 3309943) (lf 8707836094666878156880) (lf 118207768879251)) (node (lf 101716973625493) (lf 100066027552796) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426915254343) (lf 1153006725885853704) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507192107241) (lf 6051198665889813790732) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 85837127663780156267462668) (lf 1080971123556745246) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564861) (lf 117658348077086) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 1044920335768289302) (lf 1728667) (lf 1728667)) (node (lf 16577896633) (lf 7969786154746709934100) (lf 16577896633) (lf 16577896633)))))))
set_option maxRecDepth 524288 in
private def p32531 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x261c4b9930120da201c85092d5203e0a4c84088191026428c84f87ab0f761ef42b1836b06ee3fdc147811f03a641dc0b0846b0ed60114979832ea603014c0189300a4eb09040da839724ea01da980d2fb00e54bf61798272a5eb0ec497a901ea5ef426c845909725ee41b402981c925f94bfe49392ed04e54bf603b92fb91224be6483892924f94bde14986d1048e425c845805300da42040e680771122223c48389411252239497890a125ee407c1d88281051e0bb483b8469065a04543ad830f21394bde845909725eb160424952f3859a3e32978c6c70afe125a977c4610c860872967c7ab0fb94af692392ce82e709040d8839702e64af413a52ed92822332439c87312294bae3448750a5d31a54371528980d641b484586cb00c63cc4256804b03924a22973c6e325cb495c4aa52e385ea09ca2cac6a30ace12322c9c5930be61652970c56909194b7e027817782ee000c03a52dd873e4b3a96dc6990dc54b660db92d78b022c5a96ac6c70b0a125a969d2af00a62574968c0750777250444743b9877210241dd417580aa08440ba524b847e492a967c241257d4b36076819ca59709041cc82752593499c37252c784820bcc13980d7258b232444ec97b11394b0e007800b03314b06120827324e601d295fc6bf00b609d295ec8cb12ce22921c8c53d24990e361c8840107194aee31c858ca573185495bc6310cc14ad60c2863d0b214ace29d92b18c661992950c63f0e7a212290ac45f2429068620f8421183d06760d08017033948c63f4923092e3136c289472d823e056a394c5d3254115262a485d310ce199a2e3c6150b8e198233cc72d0cf21ca246ac97111a94abe35e86e2a55b0adc17f52ab8e021d42078c0f1004d4aa622c845d05014a9e22b83b2a54b047c0cd52a38cee19e43a852a190d6199a89fd13b227e1d5489e51d385fe20bc8e95293920e257a469d29311a54a7e371929d90e62552129c23f006a0b3c129510f823e0582886c6390c09442e886910f0eaa442a949c989131d05160a29292a5371b5c140523d88a248f2489c5e912254a663198661122717b4288466987e211f2333c6690bd2199a482c99707fa244c4825297874a4a564c888ef930623ba949c61d2381087e22e821e841707cc1055291908e11443a8528f8c6e19822abc5570f6d4a364c38972a517092415d8026a513125492f8076a4c7014c9315287873209d2942c45108e94a0e029802f24c54a06443887390e6247c24a527f80321a4a93ec6cb09290c1e18388470ea149ee02f8496a4f322fc4bac96712e949de12386d50d2549d613a9273a3aa221a938c1270b121582937c6330a2549b603988bb917649ae4c3888892b32564471c97b11c549a6370827324cf47544aa48df930a237a932d2571259498e24a926180e6497e48f8985110d497626084a71abd496e74d83731bcd496621e8470a4af261448f4cdd8be2180c27e4beb99ba2fac1148b1aa4ab08fc1294b3d97062cf41148ab08f6320cc3d852538d3212cc2455251912e22f2927c4db09f9493631986608f631ec4302524b86e61a6c01c8254a4931a6425b86e2a48f0f2c462898511e9491608f815ca487190c230884ea3b311648ec52418c3613f291fc45510621f7c430884c843b07d410e523d85720ccc18b48778c12169c328447f99fa34d442b8d3682cb138441a863f0e86213c205870a82bf057c007816488fb11fc1ff847c90eb002443b8874a47720c43ef884d0be61eda91cd1cb128547d619991f4a46f117c42852358ec21ae437252338d36094a918c45b10951d7635c875d0dc948960009224a45f1f3c413522d86ba0ed249bd22911ed21f64c289548b5f21f449b85ae90a320c44284dc792ce23e26e2cdc71b8a1812915d22912ad246e4a0891aa453261c45d52278242106a461c11f00920e140b0487f90fe230a052c1f90149489634c86e323fa1232911c967126d488630b84db0a5e13f290fc83105021b5436b8850a43b091c140521b823e06620abc157028a009a90cc14102a2009a104c61d0411485e30d8572843f19040fa80f9043d48260f99208a42b20c431f874f109d484e217847a912f25ec44b52118bb246fa903c1f3240d22864b388a092c725ec4b1520f930e245a906c48b12c625ec48c520b91562512499c98911a524c64a589329103220449852098c3e481e217820aa40b246c4a088c0a4071bec26b40cd8c3e0332900c18503cd212e418884aa3ff000434c848b0dc647f648b898712ad47ee3808724a3f30cdc8f951f792de1dea4c5c2b9062525be4c5898d12d5220e441896ea3eb10b423a51f387de11d28f8c3e5238d47be124824b083547b615c82e6a3bf10ec8ef48ab931222aa8f5c25908620b828f4c421187923a6485898911d1479e24084830c0947962a88586a3c710cc0a591c0a3c3082c103843302c1477e1ac83a4a3bb0f740f351db82a607a28ecc1f5030608728ebc8b923ab26144624911932e11c4442c8851221253e439894f0ce9474e41f899311bb25c446e48d9931a23628e8c11f004d473e0fa821e9163263445851cd932a22ce4a588b2a39726344c551c987c6471e2158474a38b10c417151c38cea25544c2894e819b07cc0668435041508260f9814d041147060f98208a37f025c0f444dd89ba13ea8dec70b082e18128ddc4e10a21) (ReplayFast.packedGroup 6 0x1284558c6bd25ce12421d7c2eb21164d0c02f906d26923cc403180591f7a4b341d49081075e0a3404380fb01da3e349528ff7037a4d1c558534b82f6009a9a4cf310006422c17581cf1fee075c9a59096a4cf12dc9a4501f87be067213ac6bf0482499c13a42eba03e4d0c02e908a85cb0b9420182eaa6ab17b428b52bf8e821e8a4afc2410d7e0e5c4af92bea67700ec99d49038bd223162f6851290fb1af4462887d255d22be45783fd1296240a9a9c36b02c1233e48388ce923f17ac2c648c58482231448f8275092e0e4c9a8c57d033d4d3e34c8002a4d3090417a876124d14d3638091baa53b1af494e534b89561af49a4c03b249247f499d53438006422c2509342a68f000c250908aa68b223c933d2670dc54d0e845800326831a6435e929ea67f091c9548218a67b203c23e49178076000c34c86bd122e1b8a98cc8751241245e4ab8987122e12342b687fd213d3cc6798800309764c6299dc69925c14ce612382ae92bf233c483895f24914cde35f92daa667090413a532384821afc9915319a1164c64493894112ba4cca98ccf3100a64c62999c00326531a6495752ff84824c5c17c92fea53701ac12383b125354c6600193158d7a1252989c581092d4b8e12092e2a5fb1afc0bc409f813e181297cd1fd255d4bb63808722a527224494986e0a5134a4c44852378e9e48da851c7690dc142769358074a13349cc0374c9f919e19d448389529303186c2ba497392fa259c465888e92d311ac1e6496183820ddc49c4519930e2582001d08b0006426428c881f212e12b41538f308a33422c28c8003093e425a3ddc1cb07991466840908b213225a479887bb054a41da28ac5150bea14623ddd0991026427c40c90a3100e42843dd8c9f20d91eee23587ab0d8e017c1cc888f118e233c4628987120e26144b9898111ea1f741e483cd0b0a0dac1bb81a5203e3fdc08f80410d4605842b187ba993f0a5484c49698946000a49cc399248e223a44dc98511351c56166869f09e61c5249ac8df0655229e365805f04820bd445348fb84824ca2453c6ff04e61cce39988cf120e25a2452c63f23cd15ee4c688fb07f90a06379869280070a0402590992116000c2bd806300ca407c83686cb103e202440a90972142427c2c092f10f560e7c84e4175958e05d4572457ba1320a04001908b1e62207c40d8809212e428c85093070afe247c4c28935262905e612092fc82ef1bfc389417588ba0862001d08b00964204001806300ca018480f906d1f7a0e5c365817702f2425c0dc817482f341b4840901f072e132c403857a82ef019483686cb2102018c80f839700c23ef402581a50102327c84b81758b02125c4928967114a08440bc4003a102422c0258f3125f2425c001906d02ea407c944909682eb16049764003a1023cc484592f9009601ac034901f1f7a422c84b85811e6207340bb90a11002428c49c800302ea193445393190b6124e62c081cd00e22244483893926254be6840804b25f201ac8368031038e4bea97cd0810096407c40388132142427c363858507364b543d5909c82ef0e6c0bb52ed8d964bb496bc3972605328602f8ca1260525fe3f783b88af70ee40d88afa85030a047989099054e1bec4bf45778aee17ac2bd497fa1164b5c14a906d210225fc97c9097054a4c848508801039641dc84090a308d611f4581532180be4c8297cc80721420a54836805f111e328697c88ce92ff42040d281d7039e425c14a906d12fe42840498ca092ff1b2c02f857f073225fc9784ca19fee425c84088010ff6428c333909f071a19341bb8ca092ff249c48f8941130a25fc49a87dd26261eac99952d78df64b5a99ac42d05c14cce84f880d21454c664838938a5af422c80f805d21024b5c0dc9097100e428414a931b20d94b5e80f908121160a54836839726322bec1dc88070fde4b5c84b5319a1020e5c365805d193e425c2c09319092d4cc6400847ca65f1fbc2c94c9fa102201c40985c503b6428484f838d1fee16141bb8c9ea5db4bb424b532d81b62274491532b8c3a081a558d08120ee11a45818475239210bc558872d03fa3fda994c273065a237e46f88c4a64f100c1885325889e0ecc200847491472614451466f8cde19ac991c39704e94276493909d0fb94c8697892ed111d4bee97d8074a63f136c28b488f8482223a98ec03100e91c5637f8714a6370e7c96a9319a6064bb69768926a62f1b0c24a5287930e245c2ca4281a50e0a0298ac1c9262719342d85287a50e422a988c05309294c3e3ef8692a60f014c97852f58c7e2142979c66b24c54a1e335930882ef06dc363817692a3261c4a88674a13b25044bf4979930a25e20bbc0530b02125c48f8925130a259c44388a502ed426e00e80ce91cb0904028888f8d924a1a03cc7010e4d01de03b800100f11d8e018848c8503422c140930120d90a0684d909925e61b44123908b00a61aa49839097039a01dc448888f120e250449488e525e2428440090a325ea0a0414786f705da41dc2358327065a0b143b191fb21394c1e8458031100e4c1a97ad2f125ea4282986c46907994c2e3659262a4d749ac48b42018402058a97bc0310b294bce1499080a137426c84c908b25e64bda984c03124c54c1e85093058d8e498a981c2410d9609d2979c053006201cc447894111ca224448389291112)) (q (ReplayFast.packedGroup 6 0x15c06c889d11924ccc83b86bf211d00ce8478fbb20d641d44d986bf25924b2a004c0330012000c1528295054e41a47dc907320fe015c24e91e08067002403180031f62075c9198119023e049c90f803305d60a447dc908520e64b0483f42eb80060aac2ed86451c3e0bac7e08fbb1f6a1dcc294cff51e610bae4508529125a475492b82eb211e3cc483842eba59641ac1759314a597015c97e52658d7e09ca450c9b30ee641c436592d71142328270fce1f20e93fce34c86e080670a8414681071f723fcc8348f890482015c04c803320fe4c64798521f80c63ec40eb9233024e047c0048003243e499414891dea4cb240c15585db0c66499283dd075094e41ea2edc9030bb6205c2bc5265903a199290fc2a123bf12cc8424fb180124b647d84ff5a4ca14a27d8c063012248cc08f80031fea3ec41489083243e3fca7fac003211a487c7fa4fb18006477c9658fb1243f192c0df921ea5b3002400191df00c60a84146908320d241fc3258ca1072602440cf921f023e06fc7f952d780ae0bcc962c273258a0372137d2c504dd4b4e2789252a59b20ac3d78828a5970bac7df907923c241ba963c05923c13fe67fc8f30a583016485ac6bd0ee642d295cc11f24654aa6379880710261edc34952a18be617ec289529188ae0ed2859c11910e92c6e8598b1a9fe302d40134fef90d611f27d8c2eb1fe23ec48f08feea4fb18dc8e752718c3210cc105526990be199a921c619040d48de06d92c504e5477e8ef908d094e42928f0cf310d960bcc7fcc929119e09ca7bfd24d0c664d52491c4b1093a4232004c0630006024491980250046049408f8127246e002449182951efe06f47f88fb11ff23fd402c87730d7a129c85ac4951ff7495c4aa86e49eff018c28a86d5052a48cc08f83bd000604ec7bf8741243a06345638ffb21672c0c83ec86908f93fee2368469045a41f44338b189eff0ef458d89b31c3e11a43b987750eda2c0c7fc90b521621c049488475239210b4578872506ee1abc8594e1f9f6e41ec02c93409c37495c4aa9328936741d43b9908e827704ec0014923877a000c15585150d9a248c37b88190de6201c409847d0f6e1a4c27087430a2618cc4d98e1f1ff606f470d8b029c3f193c23f4e1b800626cc58685210a4a2c145858b1f8c6625c24d9c46d08d2206483e4923877a47842349078801302440319233023e0464001831d06a60a941468339068a041c1a785150e5e04ec00481bd1fde3ec47fc8ff51efe015c35f8f310132248c494889d119e036499988a1841e0e4c0ce400993662c6c5728ad7160610f4236842100123fe47e09071211e3e4402b8f310066026498c4009856e26cc3b382d311a2472c46c82fd05fe015c35f80091e6224a44679333111e0e4c41d819d163e0dbe3208461239d00267fa8e1b1c3e3e2c2bd81fd006602641b78008827712cc24e908e801304ec450800895732c2c5658225157148de001864b0396166400188c509622c62919c19b033e116432091cea43f166400188c523be2c628fac80d08f9478683c8fbf00060aac83782f300ae145484686cd0d9623ec3ba876d215e429c35487010d26203440087b6a3bf12f4252908e918b493431988c482e71afc0b951bd80ae4b1a851c6bf2595428602892c0931b12bc969498983e647824c3c6bf24d1261634a90a293071afc9a2497d83ea4cfa4bdc6c325fd24e6028893892cf12b496c4961848e487a4a9c8352379252e02889608e2b1d6c38a494980a205e2337c05b0cdd250602f931a927f017c96b43078f1e0c1a49ec23f2465094611f825084af08fc12b4255847e09520ffc1ed03fd24ee1df91de842b07bc10a426f848209ba139c24104e509c61208270907720bc41d4841905e210241ec82f107920fe417883e925f12dc99d48fd929623f2495c94b1291241e4a5892a9123241c44849279282249a44cc941113104764c1811c91cf2624473487b931221ea2f3c98d0bcd23ae4c688ea9203259c4be48ff92f624ba45bc97b116d0d6e4c3835a912b261c44a4871930a21c233ac9530ce9179e49d85e691fb24fc2f348e7927a179a1fec8ff07f9227e48083fc90f723f41fe435b91ce0d6a08ec89f0239002643d800890f321e4004487190e2002284fc6890e49425e0f9932aa117016498b50818c324a3a2d9c5b3257141de02f9302a0db12b49834ff7848e4aa22abc8330aad094e35082529f7b120c9384f8d90624a82798c05f24f92ac622891f4825307dc09447b790661eda161c249058521264188848909b20c4426484f9062213a102c1f30409081e0f98206841b07cc106426b848a09aa385c8350e150da612583688ac3120c2b0421b83ea086a110c1f5044108660fa8218922f18fc91b48f99062490a1d7c6bf24cd0bae02c805f1f69085e208840b0769000e1d7849b2116000c10b857d0d322ac210bc00321161af49a783af09364d0c02f906d05d63cc414890810dc6256c4b388f9244a158c1469077011e4d240318469042e3fdc08f8161033e0dac1c983c8842f422c9a1805f20da3cc414690770522420423480030d7a3e3484b934f075e126c17586e312b6259c47c922515624d2412380591f7a018c2b68917037a427c85083cd0fb20e4c0ce864101f2085c90f933d16213e361d780030db6166426643af875e15f48458003269e) (ReplayFast.packedGroup 6 0xa7c85b92ab007a405412a8041023e0dac1ba81610ade46da955c03b06e6095294fcad7236245dc09d84cb01f6040c7d684ff232a13c424e86f71a0944362be8498a047016c1cb933295af2b5c8bb4b1b813248da56bc8b521ce256602f86bf0d32128494f48b5852a46c445a813b050e42dc4ac837506e646dc80a804103b615bc0b0811f20c645dc250805d2681256614a8959236122d609d88b515ae2b9640991b095af0dac4acc959050e42da4acc699078e45da45ac36b236e0a1c85b86a522ee42dc14a91b1078f00f425083c704a91b9e19589590dc905ce0bf8128827705cc85b91a501ba448c8bb80950dce0b1445a91b10d7a12ac04882870536439c8a88ad71fce040c8ca8773039604ea56bc05f01ba448c0bc82f31192238c2348326916b05cc43cc29f216d1b9e04a917702e642dc02191a501ba448c048829b053e45448d881cb08d212ac56b8b031636209c19086b315ca09ac22891c88dbb48a436e43c7a452255c957423d92ba1b9208dc5552219015604c82c9006a015411f811b03fa21e20b9c09102e508ee2f9866082e708ec83191a5047a46540d98172847b08ec831824d234a037489181091f5a0b9416481b3012a408c56b4173a34a12c411d906301ba08f407d8fe70422192c04a8172847b147412691231f5a0b9427f82c909e22b6211dd1a501ba448c031808725923eb407d81091fce4654258864b0dce454423481cb255622d447b823d047607ec10792d7202a073c1e352d7807a1a9c9708373123a21fc12a43c78e5a486c1b58393078d4aae01e86a7241e48a4970848d04aa40542b1836b2556443a373d1a5232a12c4373829121cd1b9e06e91230dce4b4e15391b0847b11a40e5823ca59303748918087007a1a9c8d282c924aa22f446088971236408c970848d091640542b184f1039e49148ca81fb020602c404c8fe6a047408c8d252c184ea22e2955c1cf03aa45441b99014a3bf24dc1e750b580ae0bcc35f88faa10b1a9c92a9205091941ee3659176a0e310b423a906b88160b9a492c905107521e6058889710f116be2d78924a0d30a3c8d85067a5424aea815c6410439408e24f917681bb0a948d8902301ba0a948d840dd851a439c06e9176a053052c813c433204b187c8e05023894245da282c03d091a09542b1935289ff13fc2f68504a0431b2c02f82f51ff12fae01d8beaa03b493c26d901b8bd2144280cc30f0daa487280bd0210b0240a2175c2eb0edd3fee02e931287b30f6423a4ff589ca1c8a7e1c05921160bdc9964fc185821a4a7ddd1fd0dc91b764ab86dc9f7317e430185129f6f1aa49764fb58d021c8a7d9c4e50cf13ec68fe86dc9f17114c23d45298c9614a270fc57102c1386e27792528a4f4bfc2934beb8ad212225f4c45b08352f46978857f26752c66201820a919f016c9914383870615c2373d2cb0ee647543734033872e00ca13ad2571e61002604a800884df190c8e741198d2a1d9c37040dd9c363cc2019c69904e9002608c80030122037401980091f660a54148828d1f823edc3b98fb71f7206c409dc4691635046601982950006002404880dd00660464148828d027609ba450c1470251176e34b86e28277000c02a85db027606c485a90848277084409d45dba0e608442ed426fa0ea09bc83f476f806e4b4a137c211036211a4563933d1605046680e8059051a4062019c009023200cc06e80911f6609bc3b781b3103e3efa3b7cfbb162e16144048fc284df3eec7da8fb31f720e5c0d88afb162e0ee42c088071f7d05d6351848c823300cc08c8009012203741538175265209bc15390691f62176e0d8813a84df01648f0931920e505d6153906b20ea41fc1798e1d203a08440d8817482330a94019c0331f6a04647e08fb7000603743b986bf1f763fec79841198066002406e8fb31f6a3eec15093428067037404880090232000c9958055042200cc09d921f05562fa40b68ca117a241c483383d70d7a1dcc5ec8495046a3fd209dd21f158d046606e80910012000c150813b2582041c08c417396324bf45634119a43e2b1c5f4816d023206c483441199942046404c8f8a82770a8480e9023202e406c02c897b1e6232843659027125226cc36988cf04e60bb41a9834f243e2fac3b787672056409442192aa81bb0374450800281bb037414a813a81bb000c06e849d20d503760b982a5054e002406e907f20e6387c2ed40dd800600240b982a526060e5c02a821101ba0bcc24e907481bb09bc06e4f918bea19920b9c0031f2200249648173054241ec96b86bf0d96423a7c8d06b094e41c20b9c00323be002496483970556015408382110232001c04c81731f2148de1799236a5af084496b5343a6323ee299fc81908f94cf62298218a65301649949016a033408c85a9018a05316148565021a04215fc814533b924a488c2d8532ba02e015c80e9329a3c24062960ce1f1f620e5c960531b88b20862960d2c11f621afc02b9333119a249c798821120394c661cb8ca0a62f0d7c094530791360362981c49d2039424e2c0858321254bfe47f89188dcf2554372c6e70cd61b9297ec63704354b9e26f80a4a5b338747108604a593408c253901ca5830844811521f8c82086a7d8c211202d387e108901a93670e5c1cc9028925b13c424548a1893a3eea2edc6cb25ad0bae8fe8ff28233))) (q (q (ReplayFast.packedGroup 6 0x4dbe30a85cb07214db60348026a6d71cc459e4ac7958e2c729b4c86908f54d964958650958f0694111822b158e4d929b3c0cd172d4d96688936522ee2e5a9b2c619172d4d8e1f3847ca3ef11545ecc86108f52cf68fb883e958f10b421a8b3d17b208bc1128ac697b32c0c1118bd8a6c318dc8ec535f91ba0bf29aec44f07b611e2923c45d248d4d0e20882e2a647102c171486588aa219423d530d82b24702981c33d258f114423d528388a20c5a93ec7d91079183e212860f015e497e09c81fea48f03ac93e51d187de471e1a7847ca36303ac18b5195926226528bbc0c1041545461709123857a1c8a873c44f07a2471a85bc44d042a20f40b387d3076d40be13b83109e3f1864105405ba05e016c02f805d1e3d016e8178f3500b63c92817c04f00a2014c817509d80a212b4365807524be125a80ac6a725fd3eb60e792a485474bec1ba82a29ef7070495588bb00ed3c1e01e92fb240a1652100c04502c607cc10186048277019c8e840dd81ba3dec0188f07027608048bb80dd1ef6142c8ca84a9236201ca783c13b040245dc06e8f7b0a164654254850d0a1e46c484e8f071e0a2224443920f2452495c798849521ce19ac1238069051e0a241499123216e454497f802f24aa09547d682c506e6027480a804509161394067820323ce18140918026a3731b2c13951b7a4da4bfa8d8c0dd26863dea84ec0dd1ef64d0c84e9176824304841b4509d81ba3dec01880dd1ef646c425786bd250242728d2c0692031427606e80731ef5418e34d802f1112221c91491d5127a09549328425056e418a84dc6bd250541a6017926d26b5418e35f805124ca4ccc1ac844305fe237444f4fe78062073484e859482eb15b40ba4ae58062263256bc93f072e491a3d9c3bb12ba08de35f86e2840303747bd92c71fce01340188073110e495c100823721cd0c362bd88d105a90c2601684b925c108de798917684034d748d8830904024d748d880dd1ef63f9c8349123009a2b5c85b802f26062224445920f245222dc97d91b7061a418c0da935f06d60dcc35390150f6608dc0af430d81ba3dec0e3830c8a0b1a9c282430d95ae42dc7f3813b0daa41a4891935d23624d7c1b99015023e01ac06e8f7b005e0134981888924524bec8db888d1b8e080440691b912d20e4c90e921b033e0c3431e91ce95af4d7414491b084034d748d880dd1ef63f9c0268201236e0c2406e8f7b00624c0c444922925f64c8a100c1a526ba46c47f39069224620548a88289216e4d7c06e8f7b00623f9c0269069224606949ae91b115ae01c44449229051242dc35392ff04023eb211bc1fb042211a411b4201a6ba46c410086a7264508061b580dd1ef600c47f3804d034a4d748d88ad700e2222c45b88892452483c246848b0ac6139457291a525c240540228289216e495416282012136058a572d35d15c92b5e06e8f7b0972204c8d247b381ba3dec01885630ade2b5c2464201a0d2448c9ae91b10402418c0d28fe703f6084411b846906130a4c8a84201834a4d748d880dd1ef63f9c834912302761b540268f071e0a01ac1499151261a487414482ed061a0c2485b802f00de2224445920f2452238c97d91b726be0dac1b9901503a6047c8d28469064e093c1648fad097212342b1820108361ecc1b4535f81ba3dec017804d00de222491492fb236e22346e3880d237211ac1e7530d872603747bd906922464d748d881a51fce0134018806f111a371c1499151034a4c32100c04504014d768bb86bd01ba3dec2579308a6b71a6c97f423d847a01ca9acc44f23e108f61dd823ca6af1af4257802f0d3646ca9a7c709058541a68348fe701ba3dec9a79357095e45da9abc0dd1ef6013414190b726a700bc039534f81ba3dec7f3804d22ee221c92b80dd1ef612bc98a53498d361ae43b086dd25fd4d1e015804d00e54d1608f837f02c14d0e0299176a67b00ac039529380561ae43af91b3a52601ca09dc13b236203747bd84bb23654cee272848aa65b187c27d51b3a36645da995c07326530eec4ae8ff2a36746cc09d91b10d7203749848f7a827703747bd9177094646cc8bb813b22464ca481090e6a65346cc8bb86c301ba3dec1449283216d4c8e14490b6a6271a9497f52e38d8a4b8a97dc37525f54c0e06e8f7b00e6128c8bb52fd8d4e122a97dc6a504a924b6353892ca5a700ac931529f86ba0eda151c937079504ee1519151253e0a3c87380dd1ef6014414c90b7005e45dc09d92faa59309d444352c7827645da94fc0dd038e3dea83dc6c500a20be4039927304e52b5e25c91a4827703742518f7a81bb45dc09d915125a62b5c09d915101ba448c148810901f6439c8ca8fe7094e4b1a7d8c773094e1b8256bcfad0276454406e912305360a9c14890b72362439c34d86bf25fe22e491491d512ae4b2c7f38103232a1dcc37084a722ed22d67d8848a90f3015c58d413b916a439c83d813b253e42da09dd2c910f22b5c8d880dd224604ec8ca92fd118e48a497f81091f594bfe01a82c924a94bf606e9123116a439c8bb805f02f2040c7f3413b827603748918775103246e2964d29f0d4e42da94fcad7053e46c243ccad7236222d4873929f20c6408c463922910f22b5c8d8813b007a09541ba8813236d4a7e56b91b101ba448c45a90e70276075c8bb805f253e3f9c0bc88c72452) (ReplayFast.packedGroup 6 0xa7c6aa437f880a105c17386030be250f41bf944b289a140ca288d8d1b06365c02b91e10942128c6cf829f1a7d5146166944ea89b1034202841705ce50f4a25831106fe180c2f8944d059a140ca27c4f3288d51366c68d831b120bcc1658a08a8970dfc202841705ce180c2f8850b0a02142ca2582cd2899512e2858d9b0eda512c6c482cb289b50fca23544b9b2e142c6cd81f703f20914013943f093a29ec5359449812a1be4268544783ee07e45088a13004d50fe27784f31b350dfe202841705ce50f40fb81f906fe009c202841705ce392c1228e291b460b2430185f1202a140c45c8a1123aa13c47658eaf0d96017ca1f437f880a105c173943d1c96368c30185f10a063abc01b86cb00be0dfc71482c90d4e284c92a84f111723b2c8ea943f82f2142c6e1437f9c963abc36580370cfa09ac1bf8ee9053e35b41c0c4a324c50dfe7258eaf00be1b2c250869906fe0e04493849487031b2c466895d25963ec46e181031d950dfe75784a10db6392c02f80371ada0ac41bf838100e6378477f8889241e05d2a1ec1f703f2091c013943f1b463abc01b943d1c520a1c1448d6d1dd2511625d94438d7a498aa1ec0370592283e5078ee90d4e00dc75782951ada128ca1e4a0f9d5e128449e8a0f118202541dd8d6d2883014c039543f8be2180c281943f28711b7636e893ca87f0b2c50f543d80a646daa1dc93d2452255c36f5439a8720b342798a12a87307dc0f98d971b121a7c14282870512365469f8d9f006212ec02987690d7a1b844ab895d241e0eec24680750ac606940e0815d1b0950de6d38da30d2a36446c68d9700be12844c34a0983ee07e45048a07004d50d61658d88a6231ae46cb84a1050e4c4469f52f18052010c0248d3f1b0a12ec370895d07764bc40e082851b294bc603a80531b2d16be2bf85af25e11c6e13b83dd05611c5e38b871b0d2550ce241858e8e0f20d43838604a86309241238310a85f063c0ca8026a8130e14a04542d857e0c5aa15c48109f550a622c863d032e0872a13c6250c4e33eaa12c45903060862a11c63d030a086aa10c63d030a0872a0fc459032608629fbc5b927ed50767b284a322b901e63c18078a837127425a8f46a72303a428a4ac7a7222fb456382291639506621980a71e3d470e8e186e0958f2b1c66f541786720452a0ac5bd07214e7e31885bd0cc1473622691cca7232b1c5f6939f27214ed6048835327694e469c88cdea8271fa422d94118c7e21329fec421063e4ff29c2c40307fe09e49c2540f81220d4c08b540d8a66493aa05c6af0e4a1a243e854098d6609aaa03c6390a35501622f83198fce18ec42643158632102c18a5403829a425a9f0c43327c1500642e87e71f194ffe3f38916a7fb0adc16a53fb83fe4fe60538110a7ef05342b953f590a64dea9f9c18903cd4fc6356826aa7df18648f1539f958e2fb49cf861927614fb60618206a7d30ce407f8316a73f4e7c66f53cf8bae4de2563d3cf158e4fa29f5c451062541f61f7907ca7d30fbc689907d86a241f28fcc45123f14f061f993c0a7a718bc22687d927a54f9e21583e508f14e0e19082b70e2202bc16a52eba0c208447f24d078e6231c6226862f107d2b1e9e78bed158e4bac683938307e610bc9f18c70a7cb138c05253e388a20cf423a4d07a6ee218468353e182960812683d3832412345c224862f1a0e30f29efc5231679341e6888d0710aa1c44291936aa5d74f3c2eb886b26f947c622891f08d071a0c97553dd889e11d29edc61907214f6615b830ca7af0ea4035921aa6d70c849b553d5885611e294ad29510814f4e0b88841239b473410a53cf97da4ddc43593cea7a315ec46882d2a79f2c741158d10a79b18649bd53cb87ce11e29bbc3f1238d227e22281ef07fa227c47788dd26ed4f26434935c8a7714ec9e3c5d70ccd177627a85dd0ca14f160778316a787100c1ff840104ee0c4c42183b4a78310bc23c5209818648229dfc451067e11ea8f8c33d23e14ef615b832105a94eee31a885f0cc54ee626d84faa76f14fc08a53b587ea1bdc15953b381220fa40f453b18bae0e429d3c61910be18d49d3539589c64e529d7c44110790f6622783d8a75b03bc188536390d24d8a563cac717d94eae8ca8586a7530f5c23a53a78a7a19929d2c5450c2e19829ccc0bd27314e8e15c833501de1d3c22f8316a743214c9be539f844a2e5a7bfc0ef1efd4e7612c8386a7371cc441f5399816e009a9cbc85f26f94e5607180a4a7270d1412c82a8a72308b4688538f84fa0eca563cac7045a3444563822526ce2e5a563cac719bd4e3694a883ca6f3219c9bc538b818a045a0a9c1530ae94d9e21a9366a70b039c18853798a9e199a9b3c61922ed2b1e2168ac706924d9c22a91f2a6ef0e8410882faa6cf345c563937926ee4e141a48ab118e211f4429862f089a1cc441f8993132a220c4958d11044e4d9c5cb938b0e1a0304838538b885a082423e8d1108ea113c205885315621d4c6838d0b0182148c305907105c21ddc32886b10db616642cd87231a1a024434081e70562062490e5367844e4d9a9c4c14b07154e1e12c8388a70b0fcc56352c7885a0ccc9635377958e4ddc4348d12a70734441138b96a70321a49bfc3f308f94df629e8666a6f714f49585379958e21ac9bbc3f326eb0d2423e53738b7e49329b8c1530715)) (q (ReplayFast.packedGroup 6 0x124709892d123a224403b8073034a07340db80511cba37cc9eb8e388d8319d473580871aaa12e4014812d082e10143ca86c100920b8470986a70dfa22249078fb309151bf673581c900ed1b0633a8e6b010e355425c80291ba2070c03b8889241e0c2433583811cc519d601486750d6e1b3473183811aaa010444c467580520044009812d082617fc56c80491c2608fc35388711cf2204c403881f255239ec73f8e5d0dfa1eac36092fb10fe19d256cc12d10e2226673c8dd1080a17e420685f1082617fc4098819100e207c73d85791d06213c73f8e5d071615b441c8377195121c60088013082617fc38092a886ff1b2c254926284a715fc84e41a98eaa1b7a096c12d1b2239cc1bf869f09e6094c16781a91c251a8648e889100ed06a60218d550052095c2458915123a475444880491ba2010c6aa81f500ee06940d481c11be639749618285072638e483b8e6284af128c73142538be2180c281812d1b2239cc2798405082e0b9c620412d86fe101420b82e70c0617c41298da30a061a846b68043286a0224757812d1b86040c76584f1093a30ea096ceaf008638a4353823f0082378401481f3013201640fe80b1010a224c44c8aa710e223040968256929f07d456346a184a60dfc0148da30d423ba425d894f24c63aba4a7c6bd1d5d1a8635088e389463aba350c6a11c52238c44392571d5e3cc41448e4a91c701cc0298eae8d43405446083bb1d5e014c2518072891f02640594253880a105c173837f04a61a8424782cd11c5123e01486030be234fc02180410a0650d46c4894f1b3e123c56c943f102636142f885ff1b3a15cc2b48c3e95b336142f885ff09921e246cb880d102636b46ce85730ed6127c2b48d08891f36146c484050be2104c2ff8da9071e15e4247494f8d3e1da449e922912ae365c25086bd0dc11a864a78d97129e0dfc251802915b2367c02980731112483c9148c0b1b121a845a84c0b805201246c2869f061205d46ce88131b512d46a1a92551b112b6602987690d2a12bc35e91b292cb1304755496389723a9a4a7c2cd080a105c17388e389e6180c2f8850318811ea6245926b00e51b9e3e3838a891f15b41bc8c1884a7094c1bf848f05da00a4373875b0f5234fc02194351b121a7c19592550df348a447046e7810e35ca247c25305da0dfc014848f286a1be43509255117a238c19587690eb61dac7778da71e1e3acc02991b7095a2064770448f882e1034129831306fe01241768029129e1b9c3ad8963091e2592519c3a9258525962518d9692c71d6c0398889110e222c907925711c60cac1668d850d3e0c240ba8d9d1b524c444098d9e8dcf0bb46d382cd05123bbc3b484bb0dcd254e0cc83a91bae0704743494f80a6365c75987a98eb6123e166848e8df350d46c48e2f0eb6123e19588e10a321c52129c37f080a105c17386f9286a123c3ad8a3304a635343d489651c1d1ea637c8a3304a63534202841705ce0dfc247875b286a00a43d4921d129e0a4c70b89531116238c234832e92a700a430185f90be217fc4a9807300a64b624a9c4a31c39253e0148d4d056638941d48ded009e253c25d8072929f1ae434a875b0c0617e42f885ff0776257437084af25b11ea635b86d11c3a38940298695095e46ca377d28900e5094e3778405082e0b9c1bf86f9091e1bfca1a875b0d42094c389c8bd12c61c4a377ca33080a105c173837f0df2123ca1a85f10bf2180c2ff89530052362469f86a124aa22e48ea86ef1b1a014497146ef8dfe1d6c6c486a1005249549148957117208fc0088013080a104c56c8d9f0da20a4c6ca8b51129e1ea434986ab0dde36a41c4837518392d463618d9695b31ae425d86e09467021c1bf4a0f85ee0caa247d4351c5e1a846d382531182246c6d380290c0607cc2f8850309e62d44245848f0e6635cc020808b1bca04d456c473389463aca37cc37f080a105c173860303e617c402485030df2369c6f284f3059a07f45a846f98be2180c281837f080a105c1738049008600a412f87330df1259617a86c500a20cac46f82728e670b340f984f30d3e1c546058b51182e259417a891b0916123c09c8dcd1a8e0a2425d8ddc8df31d6c37f80431a7e1a7c37c8d8d0512367c35c92f08df30bd436280510e6609ca1bfc405082e0b9c30181f7081a17c40fc837f141e09141269441004e140ca238efd059a50e46d38d971b1a50dc189875b05ea367c519829f0df234fc2518a289dfb17c43018503082e07cc2068da31dfa3abc99483131c960bd451680af13a14ca63618037050e0a246b68ee90946014c03987612651511e202841705ce283c0fc81f7048a009c33e826b03e610340fa89ed139a47241128a0c941f0dfc202841705ce07dc20681f928965144a1a8a0f0626091c50f8026941f50d4a2381f703f22824a26944f1dfa38a417a80351c96091c5078026a89b28240fb81f91b46369c3ad82f51b1a091c0138a1b0a7e50faa1ad44d286a368aa28c6030be2140aa26c2c9059a38a26e2cdc505ee0bcc7284dc58c0617e42f885ff1b660bd46e2544b880a105c17386030be239cca258d9086ff101420b82e70c0617c41bf8e731b225104a25c5031c260b3ca2754419b2239cc30181f70be207e412280270a0613cc34f80371cc650f4535848b012a24746aa8891288150f625084a31cde) (q (ReplayFast.packedGroup 6 0x29ac013804904ca377464d8133027201c493584889bdb014c254802b25e646da3d4c4b50f51373617086789b6701cc93992e29af7014484c92e28f534054902892c87031bbc6bd8d9f0f523bbc75586c31ad200ac1c04dad9b1a394471f88ff1b6535ee0fc81f7080a105c6bd82e1048a04b43ca86a90a66096c013868b0e453676234846f1d3d362636192629b0b015c91b4d7b825a1e542998678816749440594a45a3ae09ca3d4c12d0e021e0c3d48a450d521c924b1c4a312c5351e017802b1b11291609687a90dde023c6cf8d690056291471286a715b246dc0298eaa95b3128c7554a458e0229143588ad900f132a6024940895b307d42968ac68f5304b4377808f082e10141708ad91952367c3808a450f5207d42698ac69a7f014c930906c8f531ac4755802b0f524c1477b47a99d56014c01587830e021ff477986a30e4613943d44ca9811e1bbc0968701080a105c1708a4503f207dc122825b004e302e37d8a7495b3023c377812d0e02101420b82e1148a35a437d894e948b0914202840d082617fc5228d5d1ad2127c36682891aca0a7440c8807255235446ac83b508ee35fc4cc8d7a948b0914202840d082617fc25184b91d563a9c3668289053a206440392a91c7e3a1c1da84771d7e3aec4ccc39908d629124a9c4e50e551bbe37784bb113312846ae406f911201ba377c08f1132302c69f802b0dde510c01581f703ea3acc91a869912ae257490783bb091a01dc0398563034a014402786491c7e254c6fc46ef913232a46058d3f005607e40fb812d0d62091437781f30e022b6434c850b1b76026402693471112483c44a848d0916158c2728727058a096c12c80b1004e058c6eb812f0272266443a4ad991322b6469fc0311a7d302e44c8c0b1b1200bc69fd4431b2d302e04788990056302a654c6db187f07d4589c4d1158d26e6444920f0edd1bbe04788990ea61bbc4dc802b1626302ea2186db0c0617e42f885ff25b241a49a48051009a013c7598e3f1b7637e480c83a905652c4e36d86030be213f4268802b16263a8c35e805326552c4e12281f703e607e43b784f105d624745358b930d7a2244013825f00ee012464d81331bad26e63a98d970d7a014c018932a8ddf226409687830ea6023c30185f90be217fc37789b915b24b649a48eb295b300aca2149b99b12365c02993568ddf04b43c1808f1372369c6cb8031246a014c37749b98ea62b6475986bd13712b663a986b9137300ac34c8ff312ae257490783bb091a01dc0398563034a014c32481bb1bad259e30185f90a21226644c86030bf2259c288498780be261a4b3c1f5124314e456348ff81323f0a44cc12d11321e0469f86db011e180c2f888ff1ac213f43b984f109a2341244ccd3f011e35fc44c8d6111ff3574285934100b2350a44cc7710ede13c4293487380a6125a324c1f703e601240ae43838e0249da0efcebb1d7e1fe475b408f8c9239bc0ef83831cba023c6aa84c3039a01dc1dd895d1cc61af4924408f8c920e0c047852b848a091c155408f83be0e0c2958e5d080a103423a808e8a57192473781df096e253a047c1cb03ee07e404b852b011e009a295c1f303ea26744d0822513610eae29c811687070fd40ef81f703ea0e0c0cd8199075617fc2cc92ba8707077c6f9852b0b3207dc2f885ff03f20e0c6e885730ad206b44dd89b9004d0e0e0fb81f30be217fc0ae838302b514ae0ef86491cc637cc2cc8e6f0bf217fc35e84ab1ff6163c490920f0a56355426989668a5701044978dd083bf192473788ff0c9239bc2958699005239ac6c8860303e617c44398043008219d47098dd11cce13f43b784f1123a21fc12a924b1cba077c44c8133011e2e4a44cc08f162521ce3248e6f0a5600a46aa8873113201ca48cc6bb0dc522661dd895d0d321b8c35e8e6290e7014c731452b9cd6398c29586491cde128433a8d5500a61af434c8d91006e22642b1887309192266735852b0c9239bc6c888991cf6398c73584a10cea355402986bd006e01cc1dd895d0bb523fe2508e62913339bc34c8d91006e07dc0f98e630942205c72e86751aaa26340d281c102ba374233ac1f5098e2b1a295c12d0c9239bc0fc81f70a56009c33f868d080a105c12282e1048e38e435f8e671b22180c2f884fd09660bac3a987268a57399c3248e6f1b2204b430181f30be207d433e868b09fa13c44ec89f70a561d4c391452b8ede246447f84f10966089c29546499b2204b430181f70be207e433a8899004e398c56c8e6709fa13c424e8a6b0c9239ac26581168c931a2c35486490f261c8a324c5991cce17e42f88e830cbe192453c4ad99b2207e40fb86751132009c01b8e630d1604b43548417080a1e5456c8e6b093e302c1708e130e4e1a9c272848b122a247492b8891187e35548368c171cfe202472e4c3f83ea13245634c1780a62d42605ce631cd600dc24f8289053a0a7c71c8e5d1aaa017c3608b51839a01d256cc7951cc61a2c3548417080a103420984c5100e207c73f8e5d0e4a0b84144943d1c720ed41cc8a48913304b41228405082e0b8434686a90dee1c92438c399146d1bf64fd822514b11b0625c8889110e483c92b92f720da39ec3fd8e7e8d431dfc97646818d021caa33ac6751cd636440438d5509721b0473384f10dfa37440e186a117d51bf625c802903ea) (ReplayFast.packedGroup 6 0x1a9c24d92f903d6026c765812d1ada3abc2648ee9098e3b6c0388e290d4e00f424d81f703e6123497085631bc201040b1836b078d04b60388e29007a07ac24d809b1d963abc09684c528863ba2096c1eb09360dc4444920f110e495c757806d1db604b426943719d5e014c0388e29007a070c0f5412da5ee41b40964213839201d2038ceaf06e2010c6b681eb01363b2c02980711db6131477486bd06fe084c443437f83d60dc40218d6d00a600a40e1c49b00e501c61b880431ada014c0248de1005207ac24d81c300e20dc40f580430b32134c0248de10ad235b40e180530052126c444920f02ea0dfc77f437183d6126c04d8ecb06e23ba426484c51ada3b6c757803100a60a747488289039a01d49648e4a86ff1fec2d780dc86e309140f5809b1d9607dc2fc85f10bfe07e41b88d6d098e3b6c757837f1dfe15c42b383810c9202040e780271c0650cc4e6438181363b2c0f583711ada131c76d8eaf0d7a0e021bfc1eb01363b2c1b88d6d1d5e1af42638edb06fe0e069338de086ff07dc0f98385012e056a1b8ceaf0d7a0dc2109d25704250dc60f5849b261107ae0fa8ac703d6238c6b641eb83d6002c03080631b863abc250849f1dd23b6c14f8e0301363b2c1b881091b450dc671481f7080a07cc20983711bc2076c0ae815b0ade207c1c4437181363b2c02a810d1ce507ae75781eb1dd208fe0fa83808427128c24a41eb9d5e07d456381eb094635b20f5c09b1d960a940848078825b3bfc3fd8f0481371ea471486a7007a14742f8860309f60dfc6e1823f025a368c69e81eb03e607e452a8d6d096a01340398a2d1112222c162920f245222dc06792fd091a095402284ed09ce10946f0856506e204dc09c813110ea026c08a831d061a0b5410988d10472191c2f34a55882e10140f981f9007e041c17180ce945b1a9c507c03d24da49521bfc12d1b460dfc07e8e7286ff1ea4714812d1b46147420b8405063a0b8c07d8d6d141e07dc0fc81f51d5e12a4563837f1c96091c0348027008a13446f086a71ef60a4c748437f8f5238a40968da301f635b4017837e941f07cc2f881f9002650ac06747a9825a368c3d48e4b141e3abc52a80fb260235b23d4c7a9141f127475749b9836a01da3d4c51d0c0617e4289812d1b4614740fa80fb158e0a24268412d814e2c6c6e187a9141e26e47258069050604b2507ca2d096a35b24dcc7a9145a35b458d8dc30a3a029c4dc8ee9141e0a640964a0f80a209b4033829d141d26e65168d6d005601444dc80729a87173426a47a9945a35b40158b1b1a7a07ac71487a91dd2130434d8d431c960144949807320d2418a6a1ca2d1ada1ea477484c11636370c0538069025a0a2c74881c7137201da3d4ce29145a35b401584b50f5224b4739891d051e22447258c5b80a201ca516cb1b1b86029c51642eb89660baa5c9c04305d12c6e0688a558a3a3ee2516c061020204b24b2c4a912c928ae2508dba944f26bc11189f2921b2354486432b8df20caa507ce4b1c063abc7488ecb0d9612a493a4a098f2a144249ac2f5126a4b8a377c0790dde03a46a149cb873e316a377c0d1021d02a63f3858c80f302a404a80788913274411389ee811f00f435386ef202901e624485330152021c0fb81f900f219f433f802680f304b40548489082e07dc20281f9144e009c34580790f2a0a7c5c94079945607e40fb8a27004e1a2c09680a90912023c202840d139601e4393879714120a441438477141e326c1648e251c2e38d42508a2988d6294a507cd9d1419282620b81f3081a0c4c0818dc513a228240578a2c939728ac0fc81f7144e009c09680a90912023c20b8405058a0b84143829b141e391c75586cb00be272c2858b1b1b7d272e30185f91395283e20b840d14aa0c4c0818dc51452128471f8dbb1d664b2c3b088df141d295620b840d0f06142c1888a55094238fc6dd86bf10f12956202840d14e628a4191847514a528ae0fc81f7144e009c345812d0152122420b840503ea365c52a82e1053e28aa52ac1f50e4e1e54515c3811b3d289e09680a90912023c20b840503e6103412282470d1a0b8439380790f2a0c4c0818dc51412289c4e78a2b015e367c2508d96939b160454149cb8206146a377d205091512264b3808f0dde272c4e6848914a9326e30185f90be217fc6cb82c925b1295630185f90be217fc6cb92d91d564d6c460891b0edd273637789cd015127b604a894e891304b43808405082e272c17086a9091127ae346872a93971bbc0fc81f70c0617c427e82450152010c01389cb139b07d424e8095158d26fe4df89e1044627f24e5c0a9080a07cc20681f51b2e13c44ec89f703fa088c1128dd7136e29540ec84748ddf3a8c05489cb03ea1bba4e5cd9b0152023c20b81f7080a07cc0fc81f505c2000c16480870122272c01389ed139a088c4d249cb83e607d44f589cb0446268a5c9c2e10e4d1bbe14f80951d8e0e062508ac6815304b404786ef070202a435486030be213f4350896694cf1aa438084898efe1c92097c2891c7d02a630181f703e617c40fc8d9f1ad23b1c755802b0952014c2788c9b0592389412284fd09a22e4c5338a6b0152009c0248ddd025e2224039412fa41e21d409784889937367c6b48ec71d5613c402984a90056180c0fb81f30be207e46f68e25048a13f42688b931876))))) (q (q (q (ReplayFast.packedGroup 6 0x26c01f823c813701c403c80db0d52013404d88190e4613e409741df8c0617e46aa89cd0c0617e4030851a825f25940978e631cce39e471c8db700be12744bd412f92ca105c206831300f207dc20281f900da371401f847b054e36745118a25004d036e038877f0c0617e4504406d9aba35846b98d51093a4082026c0710c0617e406d804d03be28240388257009a036c03681df0d52180c2fc812f00d2146a097c079013604ba0efc6a90e021dfc3608079025f1c8c27c898680db01c406d804d12c601b409786c114ce1ffc03c412f809a258c0268733098a036c01884a31c7e35ec0e3881f1d0d013612b81df006213b4262804d00f2012c039888723aa04bc0348e3f25c6142c759412f8bf213b42f886030bfe01c406d825703be01346cb84c5006201e40258073111248a480a92d9110e47543248eb30c8e04ba026c07103e607e427c80ff019e36ec16f804d129d077e27680db0d42077c1448e1d098a095c123806d03ee101420681f903ea1a9c2d7804b009e009c6fc829308ea3a1c5638469038e3dec26789b103a6375a0efc4c509da3a8c350825700e2036c354840503e610340fc8e3f00a2259c12282df053a033c0188e8709ca01cc4448887241e475424592e3111e1a8c7598ebb1d6e077c380877f0d9a1ebc3fc877508d61a4c23b8a5e92cf13b471f80510d42095c4a7c5af1c391a8626284ed00f23374025807101b61aa46cb802b00e6221c8ea8fb900d238fc97186a11d651926360807889db00c4029825700e207cc0fc84ed129e259c27c80ff019e0b1416f8073110e495c516864892cf259c4a7c4ed00e2036c35487010efe1c8c471c0c50e49159600d927e89db01c406d894f09da159435487010efe1c8c2858cdc8acb1aa4380877f0c0617e42b244ed80a601cc443925723aa131406d88e309da498c33586c31b4e46dc144864891c701e403488e289db13b46e291b891c74c2c56c46c18032006c3548417081a1c043bf86cd0d26238c3a886c10a162782471c5f9081a104c2ff87df109a20343db46c18c0617e43608750898b13144714a338916481492a44c581b613144038e63094600c49828e7e898b131403684ce8d8303dc28944c59cc6128c06d88e3098a39ac0188e6300a61b0403948e39cc6128c4a747ff903e0b7c154425791c6095c4718e63001601e402288e31ba2011c709802900e2036c02987a91cba0a4c3ff8e391cf225944bd8db691c7002c03c8047008a00a406d80711466295458988e30526326c0298d3d1a8e070403a87a9110e495c3244d47801601e402280291b12379269ecd891d2d1ea63d481c125a2230264dcdd71c3a3a1c3538f7a91c7002c03c8a5511c530fe119822d15492c6e1138aae9627002c03c89870f2a13e405e867894ab01c452a80da946728cc005807900e2036c3ff8e3f094600a456ccd891ca1295600587ff00f128ce00580791466258c0388a5501b528ce1368a3301b529563ff8a5494b71b2c7fc4a5580520144039888723aa495c9718f311d6508f60058079008e08f2519c00b00f2011c036823c939b259428d4987894612d4751496580f2238e07f89668fff1aa4380877f0e46032c39247a98d4e4aaa11ec81f0551036e06d84bb15b2036e11e80db00da01c40f981f903ea3aac3d48e2505be011c06784f916251ea602985af008a37743538053006201cc7bd88891d1a483c0ba92e11de6205c76b45af8d4e00c40f981f900e628b444482c5241e4cec067438185be0ab211ec0db006208f41c0944300e207cc0fc8ea309f203fc0678dbb058a0b7c0268e1d00e622ec49e423d8a3a08f21c0c047008a07d41c0888900e601dc0298051009e06946eb8e1d1c7e37e434c8f7b14663a1a1c0d20f0d32510c6eb8e1d1ef605d44978e871d6e205c753423d80da30fa06dc0790096036c034823d0f520e0471c8d8d005601cc1dd895d0b5d0e0603c80db00d208f43d488e300ce012c35f8965005636446cb8d870702369c4c392750d2e36543ff8da892cb1afc03c804b00e6221c8ea926512ca0bd49318e6292cb1afc9318eb291c701e40258e6f1b3e391c777802b1b6508f606d850b00f2036c03488e3047a3aac6cf8e4700564c2a11ec8e3047a1af4984423d80f2012c7318ea30ee608f2471c9651d8e12bc75143819b3e361c6c68dab095e250211eceab1b2e3a8c01584c10479036e03c804b00e2180c2fc88e30d620e047558e631b76365c04c84bb268e221c44d80db05ee273475948ff8a661c8a1c0c079009623fc25786bd14aa01ac96986bd095e360c940838094ab12bc03c804b288a00ac6c88d8323c236324fec699091523fe0388e6f1b7e367c25188ff1dde238c35886030bf227364e687830a25273638086030bf21c8c299851291c701e40258d470f5201cc444922911c627324f0c279062127367558e63193624f470e48e39a8e1ea4a2180790096351c3d48073111248a47378e25202a367a3d4c4a309763aaa324cdb1211638ba323c6c525c609cc17c8db68b5f391c91a8e50870301dc9a383808acb1c8c296851289db36b471c4381835e361a0f5c1eb1d8d0c0e181851a86ff0dfc112822d13c10dfe4eb822714b50dc64fa89c9046627f20f5c49d1d5504b60ae838e813707dc0fc868b0d1a009a038c1eb01363b2c0968d6d1d5e132477480711c52) (ReplayFast.packedGroup 6 0xf5c23e4fad876a09b417e4f7b87f60db41684f0f888e1f6494b8a088f8b1f142ab43018602085a3e5c7cb10553c162aa92b4867f0cfc22884768f8717d427e47bf890615c23a5c047008a0e1a336c7c30cda1efa169c42105a51d163a2874a9dff1a6c12a47038e06146a374c38b00920e2229bc5370dd2134277ec5d909ad3bde0b6816917f53bce3578724857f0afc9f24eef8492091c1894ee9a1e641cc1678f929dc31ac43924df98bb237e276dc7d910811d363a3874d0d253b5e8e58c708327064c0c680269b0f20cc6c340a181424d3a765c55d0c09065e22c81969d8f0e1c359838a9c6b116471a4ec385560acc032921c89eb241c27a4ebf90a619d26bfc8531afd3aee35891fa9d6f098437982ae8af7112c46c857a9d67019c0cc4e9f88aa3a7a757c44b0e620bfa755c453239d3a9e3e687c71ae5253e696894f19a53a8e37b87a6980b11242258c049d3f218c6d84e978302487a748c55d0b2d3a362b2921c9d074c8c23b4e7f8a16473a73dc6d50ea139e62ad87e11ce71f1c5494e6f8dae20a2735c5c50b25399e2508f549cc70d741d94e5da3962822728c5e90bda146a725c6390a21213e4c78a0889db18fc2ff84ed109d37ce320821d1be6473a723c5c503cd099e13386029c7f126c3714e3980820e3271ac193271d38be3f486a09c5318ac6aa4e258b3e47920cbc7ef032e0eda70ec169074935a639e8d6882b318740ac4db38e7a36ca3eac7d50fae470a70bc85d1b612586321846112c1384e1af811f070d383e3fa88509c07108c2108b569bff1b4c3fb4df98dea13526f9c17b01e137b63e68261071937962e881e8898b23e439a84c485830b042704db18e7a36c26f0c277076937763e38d469baf17ac2fd85029b2b092c6ca4987830a261a6e8c60723c5371641a82bd0835370e21882670f9a0e222bdc57b05f936fe20483ff071536ee0c0934a9b6f0adc169426f88c203441374db390ba48c207ac59d23c903c607a80f09b6318fc42748d58e5e4bd2378c6f10f9a209a456c8d5115936b632191d89b5718843024da982860554013437d886210441be82e09b4f4a6c0f3496192c201a41374da38b82164a594c4110806105c6c84acb965205c45654d9f8822100c1c44d9d8cfe19f42088403057e0e2c1c480491b3704fc0134d9795fa333c0b58bd495270d843db4a9195222a4c349470b86c21f1c91d44e189c21c2a6cac35f004d1fce3e688228fe31fcc3f84d91a3de3f0420d4d8d887a10ec62e4d8786c2106a6c1c4810a21083600e819e82b30564106474b8e961a4a3f8c7f10d2535fe3f48f8c9af71fa448b4ad988662b626bbc26105651fb63f187ed0d2535ce39b873b0d2535b621991c09ad314dc3d24d6584b20aca6b0c44b26d51b0642b86c084af128412b4b5180a22d4260bc4ad182d34fe2568d3e878f1a9c1e34d5d8d7a3ec26acc4a126813556225939a8fff114c3ff47338c4a1cca6a8c6971231077e35281de9a9b15549fb4d4788664e22496c431270d0d6e01a892c83e300f4842417980ae05e208ec1f10239090e121835a945718bc5154a09888e28224e6c633139917fe31f85fe9a7b00f497e4cdd80be46e264dc339270905d625c92f6807700ec0ba4b3d80c63eb2589c43522ed2b6630e930c94b7017496a4a55885e08224c3c641130d104e35884129467114ca104a2d8c6e172c3314a2b889a20f2512c277254d2826315927c93db1f8c3f6871693c318d422d884c939b136c2978516930f117407c822092f703049f049678186500a4b2c7e9076d253e0cb931a8af7472c41f883b0bc20e761ce857a924310cc104489981da04423ffc34908f51f9632087af81da473a399c59b23c91bbe22b902e8d831104398832316791a8632184611099054e3e781528ceb1cf447c4649a39e2b1a18bc313062e02749b646038862180a323c43107d60964301d343270d17fe3a487e5109117e620583ff068e1c7c17345af8fce2122282c61f041513b63a18692898f1f9498744c588c2190c47c884d0e724c3a209c04705be09aa12bc0310d32263435e8699255e00c44ab8955241e495c246859f10e508fe7fb821c847b00bc34d898c83f3483c91485048237186c26d811a83d7018c08f81cf033d077e1bc825481b714b44b8404d893e4c6201fc03f03be3ee201fc03f009a036c6b281f51aba127c49041df807e013406d8d650dde07d407f8d610962133c56340db807e27b403e80790212036c75384b11d45036e24f849d1d8501b635380da80c3011c159403f809a07d4036803f00c222645634061807e01b40fa8061158e12cc2508ea280c300fc036810900f201840ef8e63094219d20efc06300ca08fc71f8d971bf2020e35f81de80c301840fa8a2b158d00fe01f804d1cde35a47558083021201e46cf806500c2018c7238dbf1bfe1b2c0efc099042246f2041c03f00da07d40f58ac680db01b4041412f80be296a06dc03d1465020e01f853909a101b6263806d010601e2036c6030bf203ec289403f809a10142068413007e0a244098295052620641c48d551aee35346bf8d5908ee0dd42358c96807f036c03886a9007e1c043608a6700f2012e0628722807f01340ef803f0016012c03e804d00e207cc0fc86ef1ae63544971806d118e13e491480cf058a0b7c6a6809b807a1a9c92a403f80f2)) (q (ReplayFast.packedGroup 6 0x21f26d4c62f216d0c5e777831699b318e42894b498dd64aa2536ca6d19b216a45814a6d8b5a169c583473b888e315a030c3eb00c11cde0fb91b88be703b408a406180c20d349fb426784ce272411889a084cf089c115899c84071aac133406180c21e3c3c385f30a7e045c08a80ed01d2038c2878da901762b6499c82b11aee469439b84d109062b1c1018a6d1691080e030878f0a7e04540768787022e17cc6d480bb01d2038c28788691aee4ce415891a50e6e120c21981f30e821cec10191e7271e4c6c5314da9958a439ca044a6d94da1fb63f7858c8e6f0d7439b8ea70fda35cc2af80269b2f112c4f7473b8f1e1e1c3c0880f10060e2c549835d0e7501861a9806097cf08ac4fa40618a7e045c28a80e301d203b443485f317ce1e4c03080c31589018648987c900c235b46d4867d0d161caa030c061019d2f9e29f938c96934f7458dcb1b09663daa59cc235133d1c5e11693288be70fb459c85f30f0e1e3c3a082b10e2e0aca5a0c18b265d2ce62f9878f0e6e1e1c3c0853f167203b407183e9056235946bb82b3234a097c1ae9359101e200c6a38117019e4ee42f587b724ee19147394b398be61e3c9db45f386a617ca340c429186d17ce1f6853f0d021bdc99c9237276a145407680ef0be61c5e1f681e903ce0e1494d88268be714fc37b87a30e1a4d2426d886910ba214c32285c51226144480e91e30be6029c59c8d971ce61c5a59ccc3f1672263c4998bbf17ca4ff45e24b3997ce08cc5a08b3914122d225f3cbdf179e28245f353498a7e031438f84fe9a174d249a54a83950634342cd8d0a950716842d38d248d030fb49fb868094db2a0c537859b14d909960a78265070d51066c180268d030fb437b93b504be14fc3d18d770e561a2c99c8515237603bc07480e30be61a040138d95027e05f40944a838b42169c5414173827e05ca739c37f13ea08cc4e44c018c4e18a43128c0093db18e42c747178e2e27b4739543f98ee166c63d543d97fe50e62cd8bf8a86f12847a35435894643fa9d4c4a3225d4afe9ee8f41a7523daa746cf4109423cea2fdc5fb0bda15d239dc7a3257e1cec39b8e8ca86310241ff8388a82f052c0f45411824605729ebc24527ad50268d282b0a50b17dc3008510914310ac9424681856201a43404159886605622acc5591141155e1b08556a7ef1bdc6b253dd8976128c8b353d784920b8a9eac4bb275312847ab539b8c161824671538f9cca355c9c48e70a71b1bdc3d1538980a63562340c2b10f461a0490e53878e1a00fa0b9c55d02e54e1635586ad07110e9e223938d074d4dc69b88b070b4633aa9b8c5a90b362c229b6d36d164e168c692536d8b52166c596536b8c1a182c3048b9aa6af10cc6ca838b071209146d4535586a604529a7d29b0b194ce61229338a68709149a140bf817e009a450c35f114127ae30d924e8f9319fc4f5417386be05ca340c6770d01155e3e48556a69727cc11389d4a69308b411989c6a68f18343048ba69b3701146cd5343848e0aa261fc22d1677089c5c74b1ba2b645f42578f62958b30fc58d8c3f158a08c459d4c3f846a30fa58dc22b16354d06211842116b52fa6418835d17d14cee3058bf2a657182c673450581861412994c22b135d4c6e11a822d15820c7c5614f979f2e0b3c83c43a388760e8a988d0f1218e0bd48a3530f8c16182468c530d8a7e030408b420d8bd604a200ac01504194c2e30e8b12a6130d14048810f0a16045a6cbc3e101221bac6cb530581da508a97ec0170016058a97cc0ed284918b631681710429234e9de88d31aa94bde0489416a5e710f43178857105e0c9420f82b71aaa263c4cb893324ea2214169836d08e14bc622c87e4a5db03b41b752e187fe213290cc5d1243207a296acbbd04462b6a3d7c64108a61eba969c35924e9365e13f82b095972b2c6cb4d4d8c3a35323d4c0310f514b4630e820aa5930f7c13b82170ddd4aae035921c824b049420d4ef7885e11549304acb9dee2b2a953c67d0e4537b61f58deca52f031c94ac14904090eb62308e2f0632067a092c3ad02491ed61b4841a862b09ac02481e8824b04943da836881ef03dc18a4611884e184292fc3f503cd1846308925e8193187c0a480c8861705f4185491192222822949c7cf26e14a260b88f0ea5030f8c9ea4edb888e3b6a93fc04905c103260648206a4fb087c6014c9f8482327c1385177a2ee32b23f0c7e10ab6163274bc0f11d2e009a93ac2b7084a21ea7c5c42f1f1519a61a886689c3b0d641e08e1ca4db19dc3588ec2a4cb0a544145263a3f61c04834526187e211e2928cd1d18961c4469a523b87be0ed291bc3f50dee0ac23f8c45b0c7e1fc43a188508fb724043ed523187820e92902c42d068647da3f8c63f0d261fc43a4885086cb0d941da51f38bd24d522afc55f0f6d47962238edb0fb205b494b51e1888e4a541d351c388ba03e4a1851b990660d9c20d51b7889e4ea276dc62b1db546ce1ef842d06864f728bbc3bf19a5426612d808b056542162e287ef10513eb61e28cfc86af0fec1ab8fac8197096c06582e4a0d319dc3a8506388a647ca817c16d1e1d34be3168d2e9c1f116c70742ff889e0f5c23b426f84de0bfa80cc35110a619a27e0cfc10ddd3fe61a88fc390d219a27e0c41114493ece22d87e910c25042185c3631449028618580a09f63) (q (ReplayFast.packedGroup 6 0x88c5c542f197c208bc5a142ef852e0a1c14d827100860bbc0318407081e10542d8869d03ae162c32583b508ea486c2508e891cca390475e8dd907320bc2177c40f082a0bbc1da85b103ae0674325869d89661284752464b8bee103c08191ce85df0bbc2d8c4a1096e3aa2177c4a11d123994720880309663b04752877108d6040c85a8dbc808709c414d8297050e0a7c20c8407081e10547478e491ce23ab402f86cb05de010c1c983991df2192c36983131de20bd497188cd124e44340f58ddf0b62200c3fe84771df63bd41c5846b06ee314a325c83310621fdc2c585b1893e3b62021ce491d5a41dc463806300be090474780430bee103c20a85b1076a1fbc24f849d1db23b240eb8103021237048e78da10336026401b90b28b63392475690771196371c7388469079a0f240d281cb037a0dac76c8ddf03d6047c2db816085df0a7c1438e491d5a0a5c14d8e8f1c0224fc1cb88cb1b8e39c4747846903620f32138c29f04e23ab4138829f05de0a1c13a8e4884e30bbc92b91d5053609c42d8864b1e6237ea325c6bf20463cc474445b1850e09c417792571be24d54720805d092909c61439355050e0a5c14d82ef0d3a4d244ad922304e21dbc461925723aa4b8c9998393122a4b2c41988310b621fdc3698f311d6916c62be858b092e3aa46de8eb50396142c2d8864b1d49245641988311d321b4c3fb857d092e3a22461c2ef0536230c13a8e8891870bbc8ea9257111e20b67988ebc8edf09c414382ef24ae12547204271924a0004143829705360bbc34e934912ae483c8ea8af900be2504461827105ea3ad4285882d0ede03ec6cc427180be2454203840f04e20e4c23a846919b6072c0de8ea91bb2162c0f548c3883220cc207883105da0c4c13886d307261fdc2c58699091a3aa42b1892f0b2a376475c81cf11852be6143829b052e0bbc34e92570086091457c8e4100b236d448a8407081e11d42348095158e294c06f819295f3390448a8407081e11d42348af91a7602545814d3b881e025c5638a531be5336e630809715c52496143829705360bbc34e934912b6371c92b892492834b2c02f8dbc924b245420a840f076a101c2fb88310bfa11d423489411c82395c4928af91966025c58887d9161217042c64cb3958e338458187d9030a336a57cc1bd1b9e07ac2be8490924b32cc1e681cb037a39144928dce9283017c75e839919660f340e581bd1d523764492c5c103d52456744805f1c7920b6721805f1d491a7671d8465a4ae3cc473242ef852e0a1c14f895505de39c499b8e3a85df255414d8297050e0a7c207841526923a3c7248ead00be0bbc3e9932112820e6444783b51db2380446681d7124e42242be81eb1bbe3a3c203840f08ea0bc623481bd15f10bbe14f828712aa4d2448a8ead05de04bc72442ef853e3be475682871c9234ec14d8e8f052e20d44198407081e20c412282ed05ea0bcc17882ef1de2370436987510a164c646508ec91c020e4c1ca87f726d2162c76c84cd08ca1a4c35886b31dda121c77a4465905a20c45298a7708d6119449244878d3a159c2778486993f0bd437f8c9e930b26142ed8f02a6ab1af435f8e40a6934cdc8c28e40a65f3ab42518d6aa59f1b2c0bc928da3ae026a93dc2cb24a93e3e1658f8ea41b1be419751fb82ba4f9c0b151ad90b24eba8c2c69909424aba8bdc42f0409434e2b386a30f81126602e85850931407624e84ef0d3e1254000848a88f710b41a5847a9fab02449aa4f73843a2b1a46fc0310d3e12320f8c807100207c446f829521a6438a46fc801100e19c646f8f731ec107c640088070ff607c490691850972127c8ab8f6122f60a7c15286a30ace40748ac803d06ea4bec45c88bf23aa25d43e0867102f2040c7ea5185a35a46148fd88df22e147ee14f82a5215e446c01e92fb117247548b886cb00be05e497191faa41b14748ab466f872e0f2c47a920d23aa19ba906c8f711ea4a348ea932ea3f73f8c8d5c50b2355455e8ab9165096245c28acd11b093e441a7b9c4b922e1237e24f84a31ee50ca602f82f525c6237c1945157a2ae12748c25157894a4d2280ed01d215d432e06184fe83e32004404880722921fec8ac81f11ea605d448e889100624e3c0398053226d07c6400880903e20a9487c50898d9649ea0f8c80110124e3c3fd880722924b3c379920d22a60a7c84486f7052a07c486582c523f6455c8109136a41b2004404920d10021fec404880722924b3c9c781f10596483614f90888e2b13cc01b920d0e294e3e4048801100e45249c6c49f226d4d2e24f912aa693127c8b2532f8f8219c481150b7a16e4422994d0a7228a468c98dc03d25f519b601e856706ea19b497d5279a4f20952968c37920054b3e2b39158a553216469c507f893e41fa869c49f21a54a6e24f8f3aa373127c7a350b78ed64612797c49f1e5d425621792d0a05f043423e4e83885a3a0a336d2790cd9407624f9094a02f42b480b92ce801b0034005808d24313bbe1ac902e9d4f14d49264343868610b41ec4e73864a11c260bc3bf08e1212e22f884a920b20bc15b89051aa928b622682148fff12eca1a4681805e305a316c4230d01157e222862c86170f7418541df8c2a28b201cc03903bd0afe21687fe81e703cc15f436786ce157a160c7470581105e20b803f0e1a1014173487d80be) (ReplayFast.packedGroup 6 0x3bea039ce711d1e20cc203840f106201cc70081b514b63be436b880308ee3bec235896907261fdc2e28b0e80e739c47478407081e20c40e3847508d20f341c991a51de21b0c439857d005a3be465987d90bb22c4202dc029051201ca016c83310621b5c1d887f68053010c014802d00b6354c72082571c8a01d44058e5680eb095c72288171caa12ec34c80311aa226344ab8955034a483c92b81a90076296c2b18dcf1be201249a2405b80ea010c02d802c853b358c25e8d6683531a6425d8762825f0b7c3954075805a12ec016933712ba0eec0188c5a805b00a414e80430059013e40e8ed8805b35ac7248ead265e4c02014c02d009e06a4724812f0052010c15882d71df2239446683bb00a24cbc018807485af1b7c0218031265e15b43fe8ed916a2222490782d91dda1a7c16b83091952377a16cc83505b21cac65484e517d6377a2b6c043265e00c436f88350c02101c2fb85ef082a09142b68eed05b2256c3c2872b0f323bc427e907b008e104c6e0838b00ce027408f94408adb3bd435180310dbe101c207841505ae15b41c5857902ea3b640e988031df64a040e3846d161d15e6028875c8adb1c3477a86010bde17f41358049008e377c2bc8da10a060ddc2b684f319490b5e018805105ae3684279848b0ebb24744488075838e01d236fc051008620cc41886770d621acc13182611dda3bd40188ead265e1b2c36f933307261fdc2be858b1db2073484e46df8062231c466920f077600ec46f80751bbe158c34ac1a5221d01ce021932f00e506a637582450d5a0a64097802d008620d4419840f082a1a4c0d48e4100621a5448a8807076a3af41cc8a508d2b1b7c34a4755945618bc8e646df9cca101c20788010df61b3623b8a291d811a5672080511d7a239446683bb00e506a62518c0a825f013c0168043048a35ac14c86ad0dd620d44198693025e35f40d48807122906a66ab8407081e200437d847714523602097cd53081e10543e98399076a2942027c043009e354c02dc9591abd013e9c484bb0d32013c1dd895d046e3902027c02d1c8201440e38032805b38f4744802d1d1e010c6ad80511ab100b60218d5b1d12128c71e82991cc200b4366804e805b398471e802d009f408474c402d8dee20d4418875105da04ba014c04311860a640148d5b1c7a3a3c6fb86bf09764b6c74486bf00a225544ae91d524ae0eec83b849702da00ca014c8c30532010c014892f005a3924700805111ca06d446683bb00624cbc03a402d918600a44978415081e0ecc016804f12b6016c72786950eaa1b7a02dc04f12b61aec497805111ca23348ea83bb12aa06a402d8e04809f24bc3a9804f09761b92027c95512ba47541dd88e51be2013c02dc1b5006500b601486bb118624bc3e98299082a103c1d9805b0eba0d1c4518df11ca6013c0da87910f1e1e147218e4f09821a54370882312ba32a41dd8dcf005a01d2451c05b00a212ec851475d80b6256c36f86951c0a1d7472746df89761aec36f88a300a2260a451c95d077625544518df1073606d466292df15fe160c2ec8e4480b71aec3a9895b1332393c6f88695009e06d425d86e300b625724ccc75312b61aec028888f23aa25543ae8e0509764ba24adc83512b51d760da80510eba223a497c299008635ac6a9892f1a95256e16c8ee0925f4b748ea8955008646146af475d919a016e1dd803389764c72014c8c30532105420783b3008600a4019932f0976010c3ae8d5e8067016c4cc892f1ad600cc6a9492f9332256c4974999906620c47008e0b1bf64d543fb857d092e4b948c2495b836a256c49f88cf1d59256e46683bb263924be7248df11c8206d434c8ae48053010c02d88c305321adc0148e491aa637c47208e57095e24bc44383bb24ae25747fd85db1c8a1ff472a492f836a12bc98e40298086230c14c80290da63be46be8e0b1d7a12bc46781b5119a0eec03b40298d6e010c02d88c30532105420783b30db200a41cb8d4b1c0237ec257929d125d250692b93148ebb010c24dc4a11ad500a635b933323aa25544658dc70cee0a6402188350eba24bc24d82ed06620cec392802912b635ac6ba8d7103531a540d440298d6e010c0148d6b25d235c2014c6770d6e06d4850802907951d7635b80431d5a3ad44a0875d0bb63b043fc8eb8928312ec6af449b8d6e4ccc8ea8955119a0eec4658dc70cee0a64021892f09361d4c1a3894112b646146b5495b808612bc997494180861b946b581b5079601d4014c36b005209aa497cd4b1c02381c257875d0bb638343fc8e08893724bc24d9318925f317c4978d751de212bc663492f9062335c3988cd49187010c15886eb118524962518d809187091420a840f0766010c15886ad118620d441984070bee17f43498597125e206437d8477124a25044ad8a491d1239944cc8ec09493128c6ad8d4b07321614526495b9afa128c75e49419aa6128c720492f922a1bec492c5f70bfa165c20a840f076620c45248a6f14ee1f6474e8e57072e382a48ac9151ace128c7544915893e12e46af48c3906a20cc2fb88310d9e1fdc349880728650bbe25b84b31d8909c674584ab1d11010e177804304e20a6c14b8287080e103c41893550b621a742508e891cca39046fd88cf0d3247544aa86df0ea61dc4760876f8cba11d4437464b958a2ae4178c2f10452)))) (q (q (ReplayFast.packedGroup 6 0x2a3c2c28f290a6e01cc7b7875106723cfc47f876b08d6067c8e88a5e8a6f009400d86a12826068a245c0a9093e12dc7ac880d0ce21ffc3268a9881531ffc054848b0b422a62245c5370d9a14dc3ea851d01521ffc544868b0cfa1c8c54e84830ae21874303857702563db453f8a9913ce1c442798625143e0d143238f3f14821dac213848a8d9b1b34544491d867223fe07792c891bf215453245378ac61f5429988fe81532a3c3ff85370faa4f547b588df0a6602a2336c66d153902a624186390b1a02a40f8891d090a29e453d8855150124765438a8510aa2a2a47fca89090a29fa46fc53727aa3dac3ff84830ae217a446f8a8e8a6f2a3c24f84b71eb23d743ff84830a6e15c42f488df8b1a02a40f888a3953a2a64336c855154514de24f84b71eb2159c3ff8a87150a16b44dd83f516823d1c525853714ae19b44514537893e12dc7ac885b077e07c47af87ab073214dc79a82891e5d19b624f84b71eb20a643368f2e9187120c95d48a38c72120c998858c911b18ec0544839896e3d623ffc8390ffd221e34592a6907314f437247ff8a7a1f563ea8f57093a3d8a3eac4b50946456a04bc6f50bb2025a3dfc45d239d1e1630b942a8cb718cc6c146558902120c32a865b0c091d8e16492ce8ebb475c97d4757896e45742cc9157101a07c48b0916306ea1c563d585368dcb12e437246ff8976399a372c4b1093e3d52370c34504b20b92054c48301511b7e04984ce8d9b186c3df46c38df6025e04b84d28d67196432991e68d2b120432080ed0a2519ae39e85108bb720c431a91e68b2b44642c290348af308ac1138aba8adb11a485a45378d4a00f493c90d28a4f0dac1e4449b81da2b1a24ac053141d124e21793be891b1ffc74643cb838a0f2a047c4f1011d122e0ff8487a41619421bfc6150cc10dc61bf837086131c04834872285d700f424642d79ff637da142c66110dd0466243920f12ae046213fc59523fa4922131c6f5099906a60299314825f20d441883051cf501d601881c7131901ce41c8757153d01763f28ac680b712ec2508d5e808749746b184af1d4900ee756849d1d9100a601d805b00520a240218d5f09763ab201dc05b00520a14144805d1d123ab4039803b00b63a9401482831cca0a2475688350ea61da475886b111fd01ce03a86e4807700a401d86b300b601cc75882891d5a0a0c732877300ba20d409784e509e21cac16f8d98825f1a640188fbb091501ce014828900b600ec3598ead050639943b9851d008620d430088330bde1c3427d84d109de29ac68292770f4500ee01d870d00e6017402d8029050a0a0c1448e891d5a39944c2807592ba0eec0e38076807701d4039805d00520a14141812f0d62098c1308e951cee3c0c4c2895712ba483c1dd81a9007626e403b85631bc61a54702412f80ea01cc02e805b00520a0c41a8e651d721dcc2ed803105d6255c6cc920f24a613940978eb080e7016c01482891d5a00a41448283050a016c02e86b700860914039827f0a3a20d44198407081e1aec35c82d706121ac43498e8909a23ad453987810d990c2674a80dd1e061b944ab895d241e0eec0ba89b91dbe0b6470242d780b600a41418e6484ff016c014828300ea1dcc732407580b600a41448eac80e701cc3b687671ce101ce335803109de149c245405d80b6010c6af405b85ae00a4021805b00ba359c03982891ad61af41418285230a255492b8ffb1a9601ac2f785fd048a01d493384d31a92012413f86b10d6635c46bc85710ace342424a882a84ff010c02d8029051235ac35e805d1ace0a149338d49009201d46b184d30d320b5c0398283230a255492b8ffb1a9601ac4ab920f106a20cc418824509260c246b8849514e6345453892770d2635d413f86d70dfe33143ea8d7c892b359c6b586bd1aae46144aa92571ff6352c9338d49023e358c26986990f1a35d484587151a8a350404e8a75004d0c263cb83088927356c6ab88351066101c20784771b0211ac5298e6f0d250c2641a8ee10e460b7c2728d41006e27f216bc04300b600a41448d6b0506355c039918512aa495c35e88350ea61da46b886b10e4613948ff931480bb01cc01482890086016c6b586bd0506355c34c805d124e25742ed86e11af21dc44078d8080bb00a41428283080e103c23a8245106620d416b804300520a0c142805b051235ac039805d1a960b646be83090d26355c6ad846914c50c2635e8d571ab6101c207883104fe1b546ba876108ea11a424883090fb232fa184cce10a6e340216cc58b0059017603980290512010c02d8d6b00ba4c5216bc0290512010c02d8d6b00e61af41418d570d621acc13182611af226144ab920f007635246ac86bd00ba48946a5856303a6443a03ac0290512010c02d8d6b0d3201cc35e82831aae1dcc6ae82eb12ae25546a0920f24ae407403a86b11ae101d635e8835262a40740008d7113fa0b7c4a9407380520a24021849b00b700a4144804327124cbc014828305124e2473882851d1e014c018805b110e223492b8dc700ea0b5c778908b00e6370216bc053106620c436a849509261b1c2be8ef9005a1fdc4018e0107263bec0da896880eb014c9c48029051200c402d888724ae22249078283050a39c47478043106a20cc203840f048a3b64269817520da3bd477c86b30ff21b5c34984771452) (ReplayFast.packedGroup 6 0x1bdc2bbca5f1d06286a0bbc67102b6146402f817700e60f2419487fb01ba223c4639229202a04247d445198ce2193403983c9052a0ca486e90e30ed611ac15382a508fa1bdc52f41778ce2193403983c9054e0a5414f832902ee431c83790dd21be438c34f83750a321dac45f857712ea19cc3de41778ce2193403983c9054e0a54152832902b6017c3658177118e05e4372875c82ef0a9c14f92290a3242bc0bb87d48a331be43ba85188fab429c3b58a9c82ef48a43a987890faa05dc45390a682ef48a437c81770a334c6c8a24177a4521be43528519059605da3ead0a90eea4682372c15b0d9619c40bc805f25c601cc1e482a70dee07c43728fcb0f33142c8a346e582b61b2c33881790c9a01cc1e482a7065211ac37246f98eea468a372c103205e3f7c3b58a5e8ce3193403983c9054e0a94878911b08fa11b4531464d80e60f241538295053e0a940ad880d100219348789079217e445c88c803d00be1b92326c07307920a9414a82a71002056c194829f101a19c4365864d00be1d7446392290df21a7c3ba8fbf210642ac85687ab0732142c64f90a88eeb0b2c04d475da5c609cc3ae888f2622142c7e5475da352142c7f046f9a14e03748a291a3007a1b963ae888e8c9b056c194807307920a7c14a82a7101a200433886cb02f2231c914932902b60ca403983c9053e0a54153880d100219c4366815b065201cc1e4829f052a0a9c40688010ce21b2c0bc88cb1202371c06880250036420c85590ad0732405c3d587dd0afa11a432692328d9b0b2c9674671a18e41bc86e90df21c21a9c01e927b06ea1eac366464d834a0f321e4c6710652056c0398091021214cc326853d07923f748cd8fa700b200dc16684f30132123c4db8a79112608ac9834671820601ca194c073021214cc0ad80730d1619f419788870ea61e643c187970792444c7d3919d233e19c48a1846b0e560b1419490db050e429490690148ce30a6c14890a521b60b2402f8934879312840ad432f8f2a221a196c267137d056e039868b0cfa056c8668291051a0a1c14a912d21fa42348b3803d0966456c19787d5117a225c0818109065a3f3c7cf87690592123c7fa9168865f01cc0ad90cd052a459c259915b050e423414690fd052244b43a9832d82123e7c23482c9241a4d6a0adc0730dca42340ad912d05420a9c87e916709661afc8ad810302123f3c7cf871302f10cae165928c82b70ef40ad87530dca4234353803d04da01cc1a990fd05560cac8b8846b065a2384914927b202a45a47cf87950ce10cb6197832d05920bcc7cf80fb1f9d0cae3a987870f2645ac8b482f505960cac93d415b8dca423401e80730df2456c2599167054a0a9c87e912d012211a40ad877522e207c4406916f22da0e641ba92fb126e0f220add12d21fa11a44e081bd14be40249bb880d02b650c48e447d5a6b604247cf46f98dca423435380730faa459c15282a721fa44b408181091f9e3e7c23482f305924bfc193c6f9064d0a8e1cc82a28fab01cc3ea810d21f91f56372908d00e6040c0848fcf1f3e4b2c389d1d726b51b96039829f052e459c87e84b30d7e456c08181091f9e21e47cf467181f61dfc28a464d8152043425091128917127488444839246000a1e7c2c91f5102a624e84a122f901ce039833f0dee1934039833f01521b94245880d10020f3c41b86710512120c3898375094645b2389c64d00e6128c846448380e60cfc05486e50916203440083cf106e19c4147871310c20a2444684830ffe11a451d941728621f941b847138c9a01cc351c4a321f9120e24187d5138919c63268073094645bc8b690cd0f5623941cc86c90fb6232a241c15b0dca01cc6cf84a302b60dac326807312c6009400d801322de45b484680310d461eac97d88bf12ea1f042b1815d08662fa40cf8713036a0e6c4d643cf80e60cfc2458801101a02a4372864d0ffe19c401884a322de45b424190cd05120f3c8464483a2da23941cc894b119640246e3815b06d60f24231886e82b70094009848302b605821e7d2fb06ea22fc6e3886f08c6071c1e7467189161ffc338886e8d9b22fc4ba87bc8ce30694039833f0916200440680a90dca1934231867107260f3447b88f52452475401884a322de45b447292fb219a0a2484646718152079c3d78073067e122c40080250036230c0d1448b8d9a19c4245866c8fab01cc37281c10c9a128c804448ba826294444687d50916009400d8393102a068c3898a8f02e2280a40ac45511f2190c73f47d58ce21b343ea885b14c51f5633880a90dca11b452f40a98d9a01cc19f881b07e219c405487d514be216454f47d590b6237a054c073067e206c1ef83f51012009400d888d0d42067c054871314a205a40b689f88e27193403984a3209d1b963268073094644b2366c7ff1531193625c80728c8f1a2c342867d0d1e2a442d689c0867f12e49ee4073891601cc19f879b0a6e3d022bbc69f007a0b2c389927a8a6f127c41c433f8ffe0cfc54c415b8ae218740ad433f80e61a1433e801b002614dc2d085a70b5a1bdc054882b23722a2454789c50f9e2d045208a51077e298c1a8923705664874135842d067d14de03986f71e81122e37287d481530fd44e240738152122c9ea87d51ed6203440a87fb0ce23d2c2998f711eae1a2c342867d004a006c39188c31eda)) (q (ReplayFast.packedGroup 6 0x3e4266853d0d2a0cac241c5d7080b120c2bb89c886570d242168864861f2a6416180f981f21a143458751080a19f424080ef120613f447184fa81f31a143458751080a120407c863301de144a139c02905c503e620286850d161d442668273061e2a6407c80ef158e132c08a833d0bb211e2187c27315321a143458751080a03e4077830f0656114419e9213158e099c1e6c09302290cae54c8ac70cc611e2187c4050d161a143a88273153203e4266886f103a114419e8ac7102a1764133427391462a64345867d0e461014283832b0b7221bc2668803101e207423184050d1619f439186850ea209cc8ae915f066e43ec3b48a9c84e71014250918d2276462c3d5868b080a1a143a880f905da009400d848104e6435c187827719b22a3c0d1858520b109ce36380250036017c1398399119623346e38901124e0f343ee8499034a15f40cd90588b734594250918e86571014342868b0ea20bb42668807103245948cc919709461b1c7b48295054a0a7c86c91110006017c19582728a0f149428f8a7a80b7016c99744058d161a143a8853d1532087c3ea84cd0d161a143a88507080a21e2283c6850d161d4439784cd0a0e087c299853d0a3a2a643b585990cda21e4203842f23ce1ed4310865104ce16e46004879a60620749f148398c4e18a450247b59286472c5018c71154503e6240864101f2144a266c68b0d0a1ed43a888390152087c1948a990a72133c266809308f210bc9f1881b260520e634586850f6a1d4410f883900e62b1a41cc6850d161ed43a88539099e024c10f83290659205621784748f6b0ca4347c2c315310dc6075836e85874bb41b882c308f3271411a8be685870dc4012886108aa3ecc418868b0d1e008490a826703e610bc909847906920f9c16187b486e31b3405492ed06e2140c3eaca03045a298a281c4550fa90dc628192ed0ba220c4322837108aa21841f98479080a188445247ff93fe089c4f145038eba4bb4322850306e21f6e43091d08f7b1ef4250941c8fab21849e047bd8dfe45723ccc4810f121dfc996479586aa4dfa3bac46106311d7629f875c8ed7182c53f475d890219ae31f866a8c9b19349d48f4c8e4f009400984350e4d1d5e240861f0a8e030c27e472781821be6985816104091b961aa93628a071a2c33e84810c3e030c2818b130e491b362ec86c28ce714cc08b46719d560cb2331c09309a1196e30f93ec8cab0d7422d89648c9b12eca1b46478a9a51222cac539099d15de24189f5045e26821c7c453279507761c781dd07111466345867d090213ec27e82dd0e4913de049941689e7189c8d6448fa4721942245c54d0dbd120e24189b10446275a241c229044a2672194d37906510f2630b852f24990cbe4f489c913ba4f4c4e943298c661a2c34284810a7a144c32d80ef24d21d420adc1f30c32176a054c07314e901e62ca90fc80e702a424f807300f202a404881cb138901e61948073053e056c19483c91d1201cc15290ed1d0e01e4054848120fe122c1979131091e0b947cc8a0d09e6120c5098a170a06169c30d8a14891f056c0848072865f056c19483c900e60a94876848b007a026c45e8897065e3a2474384e509f213dc7cc91e7091e14247e3448b8d1619f416282cb059244c47cc879509f21c9a241c65508f90ca60ad8079015201cc33e8013096e0ca40868103021243fc7e88fa10906433c1798327211e0a6c89781cb1362269c55888a104d50c9e16483272029120e7d090ff05220a1c897908f03960b244d889a5085a11d420582e08653024403942a3868648720adc0a902b6127c25b84b122b9056e03c80a900e6127c258829f09060a9415380912696072c4d8847d10a61d5a06bc35508f901e603c80a9096212dc24f8073054a04348ae407982b602a424f84b7096201cc03c80d7021211a40e590ff1f2a00dc406829f052a20048819075217a0a8c88240d788d243ea03cc0a9096212dc24f815b00f2457440d912a80f301cc00d810900f2035c05484b7093e43b41e490fe81af01cc0848103015212dc24f815b06520f247d08fd1006e026414d8291211e433c164901500ae0bcc45c88bd1136225c06b822501610f2615380728653042408184b7093e44bc7448f991f8e1e6c32a880d01220a7c14a88012266191c83f90c5226a4c4c19180570d9229120adc0a900e6056c15082a70652127c25b846f21fd056e054807302b64e342349159054a0ca624f84b722e905de30c866282b702a4039846d02b60a9424f846f21d9056e24f84b7225d02a60ad817700e602a41538329053e120c152848b093a0f248bf8519052a4354345867d0aee1b2c02f868b0d0a009400d809b11724754971827320ee24fc8c082ed0726415c3a8888d0122067a2bbc2c50e4914660ad81770dee02a21e4c15b02ee01cc0548295093a435402f82a706520a7c24182a509160b2c3ba88b923aa223c8c184690dee1c3440090b70aed0ca624e913882ef056c039832907920a7c14a82a70ce205dc863914521061dd4366805f11723f2c8ea92e30f3105de338864d00e60f24153829f054a0ca40ad851902ee429c857876b08d619cc3c488a7215119ce23e8a5e82ef056c28c805f0ce219341948177234e1dd436688b91fc6475497191aa82ef19c4326807307920a9c14f82a5065211ac0bb82cb0ed6) (q (ReplayFast.packedGroup 6 0xf1c760402d809a396400982471dce00a471b8ea106963a14203840f08ee20d420c88330bee17f4760849f02f200b42c686d707621a4c14a882b0d5e3bec78682e305960f1c61183bf185500b67738ec1093e05e4016926482f317dc2078f72809b3b9c75081791c1a013476041799d420d2c7428ee702f2233449388cb1b8e09b4203840f08ee106476083cb09023c4418982f5093e11a463043cb84da3b9c75080291c6e17dc20784150bfa3c5c1da858d073207ac6f583730795120602f86cb1d0a12041c984690f751206369883310621fdc2be8497095607c477d4179906a20c476086cb00be33740bc92e3111e0bb46e48f111e2e1b4c3a887530a163b542528528880b1284760434b821a3a841a582a51df610141468e58880b00a471b869b0d7e1b8c4ab89552452475492588cf1bd6383408f8063039e21f47604383900e3c5a1a5ced5054a12cc77d40bf802602e405f4333802602ec7f8432da6e20cb2197c0130d620e0a196cced19ea167c58540718a72135a010c021166e08c45604021844e08ac553401380e22a6401080130fa90b0e15c827280431904010427388ba46c2010c021090203b428d40738a4a123c6aa401b8c7a0c3a009c07115320b0c0098071153201cc3d788388027004c0388021247a0ccc075801b0b720cb2039c01306921014039885326fd01ce24184050f5e09cc0388a990a620d2c3ff848900e6250c8e585771aaa089c4f4427380e22a64298834b0ffe004c216834907b20084240851d0a4a2b1c0498e4b022e0cbc062822704e501ce0388a99080a1ebc28c80730ca2024c2cc8594880b01c42028a988b73004c1a5868b0cfa030490487270e461b82241c0d10a320d2c0388a99004212242dc820f044e176c29887ff090627a46aa8515132a147429c892b00e514c61a580130d1619f429845db802601c4010832d1ca22c4a2dcc7af1405122624487af13dd12261a5801300e22a64345867d041e08ac24489a70a63030490487230a6115de5028d5513dd14c6009834907de41c228cc01300e22a64303860d1626279a1e8c3d124590a8e3138d548037004c21691f900261a1400d82a286671144199898a88f7114c23d434b80260d2c7e1449381820b82245c53f0a29120e4f18855058627a223cc3371029004e0388a99002610163d78a0304562712054c44b1209004e1a78021002611448fc84032789004e8e880130d9a2064054401387de02441a786850cfa006c00982b3056209ac9ac921c865f27a44e88731065d0e0637b87a4865710bc1ec43298e223582139c9f70a4627fa133c095099d056e0148003059639a2038c02109020ca403886530cba144207cc41904e501c6010832909024dec32b901a804b219c3324021804a2a6401088670c66009454c80710c320cac3324071804a2a6403886170042150c3c28781256501c61958021004a2a64038886d0d0a006c133834b258e11ec227921d01f2101407d815b07021e9a0adc071004a2a64010815b065110160108025153221b423d834b081611f421682e10536045a133c02100e21a2c33e872b06a200840128a9910da0ca43d3815b8f16207c7f740f9890249ba038c071004a2a64241832880e3009454c80210a9e1a52012c021004a141c2024025804a01c4195869508f10096012876b0a3203e4313832b00421cbc13386950a622654495865102b601ca133c267004221a4249426780e20cac1334071804200943ae876b091601c4429879489170cac34a80210e82146407c86270e5e14c44ca892b0ca201cc2cc848a8a6331c46cb883e80e71944563859900e514661958695140608ac4e285190a3e2b1c04b80208a33009453f450790a64dda266c3e501ad10163ae8070865714fc010403184d60aca012c0210eba009480c8070804b009427280210ea61204018879906564cb43c08404893312647b040318042151c010802513ce1334a1584ff0bd200c43c385070f7a08c4119864501f6024433889b08a0f00843238a748063008401284cd09ca1d4c8cb91650d3e141c3c5918f0b721af445a8031007a3da414b80028a0f00940108ea3099b139401087530f021e0c3bf8405a2ca463c2dc86990d7a3fcc45a8955000225021d6c699007a22d2195c5310041099e34a8266861f03ac3df415b8b32098a07cc0210eba2a8a012c02500421d5c4f34071954621645314025804a147434a4025844e280a010c02101f220c4266802500360c3c31a807103ea118410e86b3075901c628e80710f0a056c2eb84050656146428389d88a33056c202851d0f0a146428389f68a33056c202851d0f0a088c4db85078a421b1a195c9e313fe088c4e041fd90be1992038c68b0cfa1c3439186170a3200fc2ed402181f2133401080710d1e056c241407181f211843218071099a009400d821d075a1a3a038c1fd065603e4266884500e2196434740719062479c0388577090213ec32e868e83fb0cac0fe449989423dda010c0f900421a3a0fec68b0cfa1c92010c7af0cda141c24c80f908aa0cac266868b0cfa0094009802123f61c949bd86170cae033c2bb8fa5202207f44ec89db090a1b1e3948ac6875b175c1d6466d90c203e22bbca9d143e1c4453f450781f2133416185c91531126624c80f889970d3c1f78814865703e4195849982b61a3a195c0f90d1e) (ReplayFast.packedGroup 6 0x11944aa404d896e39b201cc02d00da046434c881d1022013401c84bb054212dc6b340398d7e17dc20786e312ae257491483bb025e19247b98067054235e401c8d49023e074443e8d5e825f01449a9404d805a01b440e811905160a846a9804d047a390208cc02910623854239881d0f3e388c43788050c8a04bc14581191c2104be01484c30542353a08cc0291c660a846a781c900a22f44710406d825e00b413e806d0232056c30085f70936145a097c02d04fa01b40978e71103a3b2476c84bf054235aa097c02d00da08dc40e82a1025d09fe93a890a846f09fc734415b82b639c4734823704ff12f413f423782b639c40148e150d3638ec35f8811100a1b8c73e8e8112ae255491491d500724b746e98df5023e07441d8806310fa39920adc5f70bde20c4239878f02b5070611b86e30d76395a097c29d0982130c762411980da09f4016928502321e3c09741198bee103c7388e690232070432441198bee103c8d2811907523dca13fc81d1cd900ee34e803a8087010c7648d6b09523ab20e0c4c102eb0a446ab415b903a0a1208cce711cd2129c732408f8052023c0e08e2c811f0b2c1648da480db09f4014806d1c4e3b24353808f058a04646b584b5092a3ab208cc029058a389c353803d0522392492a88b91d5a127413a408f84fa01b4764840504fa01b408c802d1d92103c2fb8649158e00a4713808f1b4200f4418817502b63bc20bac781061e498a0adc0fb1ad63624756406d82320c740168029106a11dc001803d00da3b3c35c876102ea056c1d684e50e561abc768827f069505d60148003007a0b1449e922912ae1a7491a406d8052000c41a878105de358c25d806d058a19e477984e51da234f490789571aa22014769406d89761e040148003007a20d4036893d09ca2304391891b0d5e3b440ba834b903a3b12177c2ef0052106430084070bde13f46e642ef8832103c1a580fb05dd0d2e418834b24c5120640e8d6688ef12cc02ec40f00b90f2e18e83b180520ab21a5c831018a0c22177c2910621056e40e82ee823317bc30084fb063a09f4016802906961a7c1e586b5076211dc3b481190006056c01e943a823311dc01484b3070638c408c881d1c4511de0148419063a101c1718e271d920b2c2778c3b080b127475643b1802617bc30084fb0052106418e840705c620d441986b70d260ec47138ec9059613bc50843b1848e1aec35f83b11c8613bc53443cb902200b21d8c4b305de202c76943838ed21a7c01e82cb0db90d2e7668eed096620440098eed005220d441986b51e060d2c35b86bf0d26091c727434b805238b401e827f103a3b7a13ec81b005907061668d8a809b39140e48d52805b070477d8ec1005a09f440f8ee7095a013213ec1c11df63b04016827d1012207c78b857f1dcd09f60e08efb1d8200b40148e3705260a9c72c8d81211200bc494889118b5094e2bf8d0c83833b040e08d81095e00a484d8e36838300b412982910381094e150802c83833b0472c80291c6e3a1420281c11daa04246d792c1202907060148e370bee103c0478daf01f61922026c2a71b0100b6750802d1b02094c77d804d1d8200a471b869b005e12bc11e92af039a255c7739229069501360148e3704a63bec34d827d009a3a840168d811e2e1aec76084af047a4abc0d281b5038225547068deb24ae047c9a8887284a70e0c1d8882500260ec478b802d1b023a841c18ee7039a00a471b802f106a20cc35583cb0d261b4476082531cb10f2e1d88f17005a360475083831dce09f41238e59073212e452343b180263a840148e37106a20cc20384150d9e1bcc3fd81f10d263c541c4837514790e0e1c180131d4200a471b802d1b0200bc41a84150bfa204c78a92fb117247544728e59048e2d2213ecec1002609f4123802d1d4200a471b8835083220cc203841507623bec36886930d561aa49c2828f1e2a24947868e8505c60dd41658c1486970d2c12a43b1805238dc0168d811d42071c11e427d87263a840148e37005a3604017840f082a39641e583b4809b3a840148e37005a3604017804d07260ec413e8e5907973b0483b88c7119a48a41dd92fb0d023c5477387fb06963bfc77d427d84fa01321d8c40f082a0ed403583b6809b3a840168d810bee17f4026806b1d8238340da83b11e2e165c1cd8585124a33021d8cec11b0200a471b883510661b5c2b286f3047a3bea026cec1009a3c5c72c8ea1005a360441a86010bee20c436583b1119a337481182ed1c1a019c6e4894905f23a1478886d30ea21e4428943b19cb21b2c0268f171d4200a471b802d1b0200bc419883107761a0477387fd1e2a4bec45c91d519ba408c70680670b1637243fb82f90da63c42026ce591d4200b41cc8ec1124a3282016cea1081e1054016804d07960ec4403829507690f2e0148e3706ea204c78a43b1809a00b40148ea1080e105440983890026201c78b8835082a17f414a8b4910e23962026c02d005238dc7508efb009a3b041e3834b805238dc1ba87fd1e29013677d802d005238dc750834b080e103c23b84151e2e208c1d883b7009a075c0148e3706d60dcc6f580410ade443a1d8c0291c6e3a1420c8833080e0ec46f5804103b615bc1e5836b0fa20584357811f1e1a0b8c70682cb073630841e28ad2879700a40268e36876300a471b8373009b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a6c41983c7255e0dac4ab920f05d6158c0ec8de70ff21f4414686af038107662fb840f1ee6075608f81cf008207e20e8c0290c0217dc2f785fd25b21a640148e1903a2385403a828d1a9d074635e869900523864203840f063a4abc12b926712aa353c6e592571ff611d46f781cb08d2073c581404f8db6013a0e0cde31ba637a435d838280bf16c40174053a456492a021c02f0db600e401482af005e1b6c01c8029055600bc01c802d0bee103c2f78831082a010c02981d100be07543fc81c11cae373c35d9266838317bc20a8831081e17dc0e8805f00a6075435f81c1082a103c2f788310bee074402f87f9076a014c0ea83af03b212dc66341d987321fe46f441d5882a20c42f7840f0bee017c7458e451bb6492c45c91d503aa0e643fc8ee483ab391483b8ea883a317dc207821d0b622b1a0e0d2671ba9014e0148e110d7e386471185f7081e17bc418841512be37bc02f92671b95010e0178039005a00a42fb840f0bde20c420a80431c32388c7088053011e017c4af8dee80a700a470c8e111c46014c6f781b9072e4af2029c0291c62388c20a8407071218042fb840f0bde20c42fe805f0aea372c2b58c9d09564b62021c415007200b42fb840f0bde20c4021805f011e014a02fc1cf00bd014e01780390052105420383890b62328a021c039005e17dc2078f730bee17f42c7840f082a0ecc0148407071209c402180531c8a3aa46fe81b115ad014e25581cb1d7239046fd866f072e1674643404382ea12ac0ad402f8086014c152802e82eb3a2c1ba8ee282b73ae41ba8e88825f30645b880af194901566538c1f0e2232ba017c043005a014c01c802f051e01544068d7880ab354c0148d4f1ab620d44198407081e10543dc8375071201544008d7c80ab004c3e98399076a28dc02a402f808600b440c804300a600e41478029005e388c25c812f1c6200a470880511fce3862017c04300a600b401c828f005e2454097880103a205d47728e9d02b6395a0bac02f1002074420a840f076a00a4203838902ea3a2c7228375073232120bac175039a07041ba893883a33a6c7718e551e262d4493988e483833c1c72a4175805e3a6c71e8051250e2224109415ba5f622ec5a8412f8086203401640538086014c4198039106a004c9a1805480a7010c01c802d0052101c20a8053101a0e22029c02d0072010c40c8801101a014c2fe85ef0ae204bc0ad81c102ea11a474541c188d23a6a0bac567193a127c2348e8882b700a470a8e6d1cfa1c54740412f8bfa17bc2b8840f080e11d4647840f080e11d46458831193217dc20a85fd0b1a32442ce8ee50fb2320c14a923a80a720641b5880d011e01042f785fd1002014c0e7811f1c3d014e406840f080e11d42fb85ef106204bc4378661052a17f42fb8591082a103c1db815b080e11d4014805302ea388c6f78e11212611a44d98cb880a717f42fb8591082a103c1db8df70206014a0bac5fd0bee16441ba8ee31c1239547898469072e160c65c415b8052398470a83751cf904be2fb86010f0e1e6c288408f8052023c70c8e3106ee372a047d25b06ea0de46ea406d8052023c70a8d93059e39da02ac6eb0501014e20c840f06223a746dc8e8b1cc238f42c182f31395010e01c8043009e02447388e8f08d2103c20384750052389c20c85f70bde014c08481031b420b8410591cf05922d3c56a82231771014e7388e8f08d2103c20384750052389c20c86010bde3b2402980fb1b420b8427e82c909e230b2029c5f7081e00ec324404f80520aca021c029007200b402782af0bee103c0298f7300863a3a029c06b048e014c74740439d5a00a47138d6b005e20c425680431db21e7c32e880f10de3bd40e3846306ea477c97d4053802635ac75680530052389c2fb840f00b61ea46ef811f00aa36840228027013a192202ac0291c4e013402a81051d9101561ad926b2679013e01c802d009e015414685f7081e17bc418841500bf04340808353069e473c437939f0cc2067440183b480ab380401c8e8f0c0217dc20785ef082a0a341d98e49072e043408081071d9237041108da109fa08442788bd2809f00b401c80291c4e3a3c203840f082a3ab4027880f03ae077477a88030b8a38041ba8ef9076e16141cd8c86809f3ab40148e271d1e101c2f784150bfa3b6402781cf070e377c1b98573093e15a464e404f9db23ab42fb840f093e3dca01cc02d04fa01b401c804f1ad60a84756804f1ad639c402a80291c4e04241488da11c920b2402f809b11724754971850b1de10156738804f1ad600a47138419080e17dc20785ef1b8204246d082e10416473c16480550a7a017202ac0291c4e07540ec8e0100aa377a08cc053095a2f42027c8051df23ab402780291c4e00bc69f405d80424b545ab4039805a046401c805d00da09f40168805103a1a640e0895524ae04bc4168e56825f0f2c01481c112ae2554914812f1c424d6c0848d98825f495c09782751c8904be014857f21123844084935b1b1d01760168029100a0a4402e8d4f1afa357c34d86bb025e20749578d6712aa15fc92b849080bb00b40ad805c825f04bc6af415b898612bc40e8ea8825f12ac2404119903a16c2026c5f7081e192201cc02d0072013471d8175100a1a6440e8e811cda130c48c895524ae41b4732404d8d321afc40e804d0dc6) (ReplayFast.packedGroup 6 0x266c11989bc8033007c1f5852b0dee1bec12b868d0cfe0b74392841d07fe0dac12380110046091400c880d10020e34916815d0836158c19b90f521e611c472d90732176397c87b86a512121eac3e0897710fe094452782c70739006616e83ff0086091c00c802321f20cdc731922d0fde07c4403819b136a11cc0ee8396866f293c1e189c284af0b741ff8043048e09240d9d3ad04ad007e02180110032008c00f846507d610cc29581d90a0a1bdc40688130ff611cc12b8337238606643e4846922a6452482583af0366268a239c7c9223643e489281cb075e268a20dc43b087a106c8e18a2088cb010c19789c3046a2a5a1cfc1f5073d106e21f843b13e11056313883e87c720bc15b87310af50ece42c8aa0873f20c423091ee85c70b8c51b8a43078a26aa12bc257140e288c1928a3084af095c50583231431095e18f832114b9010e125824500860ffc1f183e7071247d41d94255882a095c12a903084af0e7c12b90ba882b43dc12b903c880b0fc418143e38086114c500804308aa2a840218451146a0f8c41781ef0086113c21c8a3f143a4b4c52743e3931e18bc0df83e3138608ac54b43e3a6fe4e044298d5515350f2e457860e878f18bc05443b387c614aa1d8c3af1439010e1f88a1d008611d21d7ca9b0e2229f2021c41d085610bc23e8a3f0a561bdc4f28a9b03da214c123824b10d621844008a97154248ec3138a4f06b202a451a8043044e2802188c0eb06210eb684390f305923e6a1d4c249049610b49eb938708350e6e68586fd13bd0e5e1cb8235046227521cbc9df045e296209dc617027506fe1a5832e837706ec0df81c903963c6a0ddc1bb1e9606f478e41bb838e06ec802438387060e5c0d781bb1fd90e5e1c18f1d034e3ca21c1c1bf039206cc78c4379838e06bc822434b90d64dda197c32f0022008c1a583790c32298411493db0b9205848e083ff0fca28021bcc34b06ef298411789e486e71864753435b9022203499c4305860a2a821a5c32f13850cee346867f019a10d439193d6866f091c1259290865f175c00880230722185430c816304f70fd413d431787ea02449a1430f8c624e92182c85715350b6e3ec82da86071bdc29542ef831625fa175c6330a6a197a171c2e307820efc4d742e393520f0c51c42dd8022008c125824507120e1c3e7815c8087010c8e142db86b248c216cc08b04b60aa206dc63901b5077631b81dc85af18d43f385bd123e4eea167c0ed243d07f631a81fc853b0c7c92c428b88a20cdc8e4413b8c6604ea142c3f108f10a0615c831123da0cbc170427d8c76212213dc09103d109d63a48743005d09c697d87ab117225e43ee425787360e5c8614255a07a0e6481642538bde094a046c63f247d02060468081004d094e391872505ba493a11ec2db23dd08de3f7818b1cd500ce34c80510f6600ca04ec09d008a004a110d1cf04270ffc10541f98fd227820eec617027715143324013802604ea006c01300190766009935683ab004c6ca41d1802648620e0c0131b35064e00981928353004c74b4179802636ea0bac0130fe1056e009874c82af004c3a240f1802635ca04dc01309d9023e00980f080eb004c6c8406d80262ca202fc0130989016e009831680a7004c263404f802650ba026c01302ad00f600993988073004c945402f80261a4a013c013004d00b631d85ae805300e4017802d007a1a7436d8029055e0434155403d805a00bc36d8039005217dc2078649055e0404155403b81fa082a016c03d005e1b6c01c8029056600f401d805f005a00a441a84190c02101c2fb8831009a39ec3c0878d05c6144c07d806d1879013602686010bee040c288403d851a00e4027803b005a00bc01e880f02f20b64014805b1d12388475c8ebd1bb2014c6a8405b8d3200a4957895712aa48a492b81a91a9e356c9258d48809f00b401c803d0052101c20a828d009e203c1c4404f807a00ec027802d007200bc01e803b101e1a6401486010bee17bc2fe805b1c324b6403a8d4e80b7016c0ad808f2712356a047c69906ea01d46bc405b95e2016c1e38e8880b7071c1e38d5e809f17dc20781d31ee500ee01786db00760a3402d403b805a00bc01e86db009e197401d404f880e00e42078475080e00e401e802d101e013c01786db0bee103c2f7809b011e076c01d81090206082c8e7864a8137013c017869d005a20c4437803d101e00a420a840700720e243cb80290832101c17185ef0212082c0368c13169608cc60d404f8072013c017405f8c0217dc02f83050605017e009802d007200bc01e8833106a091c13d869300be4a1436d8029101e101c20788310cba11d443787970d69017e13b91a5007200f40168601080e17dc20788310e821dbc2894043866e0cec437403d80be00bc01c802d008600a4711803d0d3620cc75483c7255e0dac0ba8957241e48a41758d3d0136158c3e886af1dbe0b2c70d87111cda07e4762404380be010c0178039005a07440e08e890d7a1a6c12b92af24ce356c4ab89551baa075492b82d683831a6c78381c103b2095c75c81dd007a1a6c419920f24520bac69e809b04aa158c1b587d10d5e3ac41658e1b0e22399475281f98f3e344a0ecc5f70bfa357c6bc87f90b1a094c6be41c19e0e1a6c0e08eb903b207764ab89190ff23af20ecd2d703b237620e0d2d71e0e)) (q (ReplayFast.packedGroup 6 0x6ca011c1852842508c011840907fe03948e0820d03510cde31e805f0436088405a804c860711544318302866715740c78143262d0cc639c802c865f084c04881e0842705f40c381a88407017c10940438636116430e8219239e06342fa81a90406010a18dc0e5283d0c5e22c902a8087010c84b430790d20e3a181c35524250c062a2928e85f317241bf42eba77a0ba623288d085bb024c0c292b5100a079a0cbc35d032d0b1e31b86190cc90afe3f392ba855b04ac0f4427581260442129c5d306e509462e9885f0fce4aec2f582ea849709dc1ef845725920c0418d42498976128c8ba42478a5e2c7a122c77d12de31c211ed4311cc5080e0d48b19014907f609e81a883a30cc437741c58dd609648e282030c060af43e3802e8383108473941bf8e021c0a008c011082d0276008809c8103004404041ad802209d20d4c011066502fe00880be80270044009400d802200320c9c01103a105e600881c082eb00440c9415d802206a20adc01102f1055e008817481e300440ad40b38022055a04dc01101e1023e008809a80bf004404740538022017a027c01100a50136008804e80870044026403d802200f2017c011005d009e00880268047081410383ff0bd2087200cc1ad038a40c2008c0110492008c12283050166057402192ed0c8a00441d980188367112c8e940b382ba008c54b861900860044123824b048a06fc059843307120aac1548303073e094440981b3251d057611e853d0046057411e861903f908f61298023008608f2150c73d0f49094e0088316836704240d9423d847a094a0d9c67f0d1a004419d872505ba151478f83b107fe06cc892415d80460574008833b00860b7400cc01914c10576011804300220c0c1fa8a61140208a44e1404b8c324dca021c01100860d4419d40238022012c0ae8317004505760088337008503e630a937a80970044123824502ba010c1508453058e10b415f85f701f2012c755879301f60ab20aec15d14c10a860088249048a4cd4021423d854227ec1298717045226f20eec4330a09043615b8eae80230d4c086823d069e214c16e81dd0cce4f34008423d821a14f41a781dd89262a5a01ac09900690436086823d069e0d4c346867f068a0ce4392812d027614cc343869103ba0e6c98292f901da4bb43fb849685c7030c30f864101da088211ec34f14c20d4c086823d05c64f3424a42e38d1a1a1c33f82470492091410780ed043e4bb43f2875107fe1c8c17183b101820ba2171d0e91fd246d402b86c505f24b1211ec34f021a0d4c34686870cfe091c11e80ed25da1f9422e8751068a1c941d8839521d23fa417c91b4847b0d3c171412d8a66432a086c34f14c20d4c11e849506a60434096885f04960914197843307d60d6c1c4423d8d1a1a1c076821f25da21bc3a8823c825b0d4c17180ed14c204b41b7886e85c72984096839a85431c5c59c425393e61c5c52c423d8a7a1452086c3530d1a19fc1508723069e0b8c1508107020204341a9868d0d0e19fc129924f23e61c94183823c8543041c08684ff069e0a84171c1f503e6129a150c345069e0d4c1d8849107fe1f9425383ff02020434219832f0a2a0244150810d048e092c42183b505c644f43f282470496210c04a82a1054a02441da8ac705c612cc8a54491820e0404086868d0d0e126c10591f3060e124224dc34f020204343468687093647bc1838514894f0244011449b881e00a43f280930045125e34686870c821a843a8931e892b28041168a968927298442d8a9a87670ecc54b44918bde17c48f7432f865e21ba012c6370a8600921d9c3b314c103de13c80f6891316ec95b44838de61f2a109c21b043217a4109419f801e002c0cf4481868a4e2a20bc1f7007a105a23cc859161d11de09581fe802300440df428588a20a121c7c42b071d11ce25986fe880b0f0477742a390aa0a8a1a8c35108090bbe1f082ee87a3113c1e8440787aa19521fcc62f145901b6205806c83f3217c0fc40f9880e03e21abc3f906ad1196417857a888b07bc97944238d5249b220dc3f71ef5054e2e8815284071aa4101441987da4a4a1d7c4451c390ea61f0908480db1064036405f90ba017a1cec5550b6a27b21cbc45510c20c621cac9cf144608cc0968a2e86ef0ffc3f24337885a10140254305886a124a16ec30514c1012e346867f04920914170804b27ad02ce1f581be806b00d4059925480470b7401189c70452266a16eca2713a907760ee8397135d0b1e1d4804284af16ec753415d825a2a5c11989e4825b279411789c313ca08945008463065e0fb412b85bf048a50840c294232862079c09687f90b2504b60818666804708bc112899e8023217c31a85d700224b8409640118022008c12285d70b920574163412d85ba0044011824b048a172440b812c858f202c3fe838c84af095c4f2822525da280212bc46304ae0ddc4e141b3848e092418e81b284af095c4f282c7044a2802163caa1151a18ac343869126c21fdc52787d926c2293c550842303da1a343438247279e491c18b8a9b146a1d441a288570e622874054839521d5095e231832f13ca1a34343869104ae0fb41128a8d154228049b09247279e1fdc5278a350ea22a6c3ec873122a9095e4f2822f1385007e076923280330c5c00f804300320cbc0ee4251901a204429541dd872e) (ReplayFast.packedGroup 6 0x19443ec84050a3e38940b08ad919e105860b08d431915010e22c91cf043217a402145cd9ff2180a103c04d1ff2509c1188b9104622e242d18ac50c161904076853f25e20b3c5bb816714121f642028991132a2db4440892b0e6619445c3851f0a261f3c32b86f50b9a350c0f585fa80870c6c021818d035226240878041040d1bfe9788cbe8dbb03a436e46fda5e22dda371c8551a3d1b66429877508fd1afe36c8c508d4b1c4467f404d809a087c352438186820e0235ec54d0d791a9635286bf159d1a9611686bf161e013435f82850d491b7603f81148db3216461b43818e820e0236bc22b0d8d1afe11a86be8d9f10d4060833523da1c8c21a82b901820b8235fc22b0d7d1b3607080e7004d12be07080e7095d1b1e5f2885918111b1631c87e101e11afe5f2804d050a1a7a0a2c42f212a05140d446b9845613ea359cbb710aa2eca262c4011bc10136026839709891a1e38886358a46177446b93bc898b01343d78635098a2c8a31ac4c504562fca262c04d0f5e131457584c509df08ac5e244c589de2cd42778687098a13bc35c852305461cc44c9888306662b7c35c852309de1acc343804d261618d429c834901821af604a81168d731a1c59884ef809a1ebc27786b68bbb182c49589070bb91ade1158c0889df08ac34384ef0c4e08ac359860b0d6e148c151873113262654441892b066619442d48bbf26162fe235bc22b0d0e301a359c04d0d5f1aac3d786a68d571ebc34f449386aa124a353cacf0d4b089c55e469f84561a761188b468d2b320442a8c7e8d271c445d94691885e4f22347c26d07a11a36225882f25a51a2e1a491b68d0f3fe40264685a21e0812340c4130f4519fe1a791b68cfb1cbc1c0467180d60662337c07d022916562ca85768cdb1c4456f465f8e222efa32ac34f239116d6074921c809b013432a82351645162e42d8d1e8ac717042b1435b8b6a0d6a1d9c00f076507161f581c4809b139402644a78eda162a248c3f524210d1e1a384a6821b0c8408642bf8b820afa012c6170049098e223826288ff15ac23f433190ba0cc216dc42b0921074615c81d084c705b416d404d8caa013428f8235163a013428e8655046608d4291822d04c62aec19b8acc8cab339c02686550a3e337a32ac605009a14741318655046219b4291865e8cdb0cdc5c6465f970a0cde31e80ed059e240c110818f01760cda32bcb0304622e0a131c5c104c51956582852316191926306860b16c1191e29c85148c87063c0ca81a88c3b0c7c56e43cb856e0f2a2fbc135191d0cce38885f6809b0ccc11a822d159e0ccc11a8aeb0c3a0ccc11a92ed01da1f94167809f07fe102c0c7819503524f94102804d0082044429c853f098e2cd431ac627164e2c7459884bf10ed1876199823504662af230dc04d04390a76210829c86670ccc302cb0f0c0708ac5f24333961e4bb407687e5059e0ffc2058439031e06541998603013e06a49959395041608140268041022214e45368d030c4e19444a191cb107e1cbc72846038ae22c3a199c2cf032a063c3f2840b07fe03b42b881a90ad64e5419946018a72158e2b187eb20cd027e30e863d013e02ec1104333809a08140208353021d080e31e8333040602ec05a805f009a086a101c63d066617f4101804d00be14c21e5c42903da0d641e545fd8866055410245f786421dea298d1cf081614c411045f59cf21f3401742ab903a20641554033897600ca2f8d34f13d9158e7dc85628bb71fac36c45638c72145448192a10ac5172e1ba92d08b730fbc15845b1836a415a2d7c63b1c1d14a631c8e0f0fea14a40d6459d95ea08ac5e54597a54639422cac6af0af5164e33b8fb48b1f011493f458da216162c8c387612321162e3ad8769231116160fb92268af74544172457784b2367c8f545758c162c8a0d5cfff21e206ac81a45638e0e1d42170c2e70d620b822adc6830ea2156c2b145739032200436892ab0b2515c61188b8e8adf169c68b456b8ad6216c954456b9a06215467f4569a5864912051c0a30c090ea637b83a88acf21743ba456583ee3b2a2b1c2bd05cd00e617382e5009200e21eac0672435065e1ea81968ab71c8438c802e8aab203c40e838a8a871104225873a814b06540268039014909a613482e489331fac2c9424984921262298c5ed014914ae2ad87b68a53156c95d44fd831213f228dc6090c162fba28ccac70a4a21da0a9c5550c36054a27fc51f10ed13f60bf802689f73024277c855180d13b60bf813d03c902062e1802701024fca26bc2e105ca1aa489144c7966a131642a8b308983189c1518525247221da25fd2390545058600b800b02c112f610f8c66895f0d8c01344ab8dae1fda253c6f707ea426224dc67b213d0916398824486ff172c1bf4497886a4a5a24ac7310365031e0a480c722f5124e4348f8a8923115443093ca890702bc9fe4465885e2f62229c86126fd105e22783d71029023e31f884d0fbe023a1efc86b02750ece0d49294876339e46f681ac873f09649da437786ee00ba046c08d0906023a1cdc64101da14cc98f439580be473a1c7c3390e350dde2ad8a9286e7136c2968e4a86b7155406d84db242e0274920435186ee082219dc14b02e64f840d4818900f6078a011c0232846052409e805e813f18f42aa861d03e6086c8e78221009a103c04f420d856e))) (q (q (ReplayFast.packedGroup 6 0x1dec3bc80d527a2148434d898280e3107c499887b06da0b4a019c0a5012235bc73a80711c560a641418eeb00663932038cd6f06ea3c04407880d00e23b7477584c31a210d2e7498c7d087e07bc20f845b06464964484890b11b2312c93a88d506ad0cb620f832324b2242c62592d319a5039e07380e105b30b6401343098a721b7215dc0910672043a037c87500dd04fe09f814f004d09d629c827484930aec9ca40a5814a0d2c59740a5814a2c3a0c7c249158d029659780a50a9e063c31b82eb90ce19940cac0ed1205063e433869e814b2c8c5878b2f05d616a49b3818f1576184c9b38abb03da18dc97680ed0a7a4bc40528b3305f22bfc2e68b2b105e2c943158a090aa2263c47384d90a25063e1758b2f0b524bb40c78b2f248e2baa0c7d3670b5218dc29e92f105f22c0405285cd0fca0ffc20492f1059e2cd41968b2c814b1f9420583ff0a7a03b41679247273e06540c785ed23e600f4052830917260442196c1670afa38a43ec819f1322265c92288ef110a24ec19683f708ce3c3a196c32324b20cb457b45a9961e4d9c2d4466d9586089455445a9959e089455e42eb965e16a45988b23161e491c56f8aeb0cda108419282b725da2cd439892f10fca2c041ff86bf0b9a0baa35fc0a7015e3c7c55e46b98d724ef22d4cb23165e16a435f8b31161e19e45678aeb0cda089455e86190a7a0e449bd939f1006037448e868a8d7f16a45988b0f0cf22b3c59a8aeb044a2af430c93f50cda2b3c42f81f9280a06745808b2d02e24192355c10b224916a659186ab16622c3c56f8acf0b5219b411284210c5e111455e88d328322bda30ec6bf0c3a2c3235fc32306422b5235ec71108891ae6486829c8d6f02bc46946ab966a217c587869f959e08949e68abc8c7b067481f461b8c7a186a337c0e90cdd1a460b2804e82af1fa40ab468b96021f64596420b886635b40a181a90415195e1df8aac8c0745f425c8f6482732abc583813915dd17f687784f11f2517ee7ce84f12281178e13683a28b9b2cd42d4cb3110ae2c3a2c5c58b19cd161e2c392ed060d168e2fe805e826b04d45b78137173504d6099813519490c1e0b08d210c4e0c1c0b0804d0dc608d4118822b0b4633945ed8b8525e232d4504840502da1f644c88c8d11022b647128ce28b471ebc2c3c22b02c22fca10cca0902da0862183c30702c23482183c3070ae2058442c822b10a6339c5f983551f150c1e11a8161060e3482249c99111023892183c57109260584115830717e5124e0b0804d0456168c2d48587092632322c3c4050b0e124c65a45a9809a058411585a317b62f242178355080a46dc5e945a399ca124c5f845878d22339a2b8c16104622e82183c30719cd058611a8160856b216c6984263843e32020b0c571056a098c0b0864525da11fa2b8c7af056b1a7c15a860302c2150e4298ef6868310bc9304333a8262f5a181c42f26050ad613186b902c1098e0b0885304c619d40b0826306660ad4181885304562b645ee834108f7121456343418dea0d4c6b442b584c60ccc1818161009a16a46bf819d056a08ac5e38bcf0782193c2d188530a7e3e34821880b20ad00ee6d883ff1f1a14fc39e863f0a2a46ec489804f0dda00ec3d2433384c63a7c56242b582da05ac5e74263809a0d04199849304c6150c6818cf915b233c465f816d0fb21ccc44089911db61cbc076848a84e705b43ec8e2484c7150c23d83410666124c0b0804d284e1afc67c8c971a0610942d1882f197e05b41e0826306b2111c3ec88ed11e623bc8f289310e5e161c2f1868d07fa31b415a82728a874bc419943418d3e1ebc2b84273868209ca23dc16110a60ccc23d8231171e4c2c6788543090a337a2a1c34d01821af2199c1610a0e1b5a0b0c23502c21ebc2a1416184560ccc5f2804d02c2173434f822b1d3e19e45df842f0456301c388886126ba06745eb816d20c917361158bfe8b3b21849bb43338666150e1158161097b4bb45f2433382c20ccc3554465885a47da199c4550692119217fc42d0692218417f432d877a4e720b0c23502c108663ec93aa82c3058468187af0d6d05862a181610c16013431382190bf6167432b8523065a168c328894323960a8c50485cc865b12f429186270c161914151873113262654441892b06661944618930b0659195e66a8cf714121f64202816d132232544408ad91c4a33ba2cec6270c16167429185a90b4608ac3288bcf1cba250a2fdc21925e2180a2d4c22b17bd16761158be28433150c0b0822b04321ebc313860b009a167429185a90b4619444a191cb0cad16a6026859d0b520a145e045a98a46189c30582a30e62264c4ca888312560ccc3288bbb0b524c2c5fa459d99aa2ff450487d9080a05b44c8859d11022b643998bf6843308ac2a18161009a1ebc2fd842f0c4e182c60385230d16168c328894323960a8c10c8bc48d17148c217862717761c446b082191781195e5048bd6882f0d3c20b45fb885e1a2a2a1c69f0a861ebc68145438a86168c312869f02c2182c3d78231171a148c32889432396282437e45cd843e315a2a1c04d0d5608c45c44219867a46da0b0cff902c2340a103c72f23e505862e6804d1ff2081c67c85a3284e182c076853f25e2087c3f282cf0a860ffc0b38903238207ac95c81150a2a1cbc3c5883f13222654440892b197e) (ReplayFast.packedGroup 6 0x21645db812916690e0611983c702522edc11983c70252017c0c28bad174e4be4167838116fd11160768641074d0f1e11a8b35046608d418acabd04062b645938b2d25e20b3c580868b02ce0c521dbc0ed07f506161f685d10122476a02fc5c500bd04a68f193e1017602d4094405f80be053c02f8185010a078a1d3c53312e10e060b3832d8fb20c5650491950e6502860fa883108c223e4350836f01424bba147c62f02e21f641d3426f87de16e415486f310320c5212ec53f0701074e0368312830f32a4413412d83d232a441540c98a9a3bf2011c34f19fa32b41378353065a0efc66992f1068a312c19c8c7d056e0f1459783bf19a60ef469a841f00460c7460181ef019234dc1e38d07088a18bc39881b3131e1c3406889330a6604b412e40c9868a008c22d87e9044a2ec4061861f12ce03241db85050cb605f40c384010806074c013923b09be4b9c1478105104e502c280432d868a0cb410f832d00460b8c20f826f063a31f492c890911b2472c4858c4b065a0d4c69a8bb103da4bb469b810d0d1a38a4068894e85070a0c60143b787c20edc200850484df32b41a9847f10a60c741a28339065a4bbc47c86a11c5e059c39787d31b1a312c63e8cd3056e24ec47888dd04dd0cb60118c03044a2ec4044c61f0471008e1a78cad067202241a9847f10de008c1a2843f24a23c2c7848fad08fe008c2618d371a6a33f463e844125e20cb21e3cd371a6a300c1e38c7c89d313a458d4125801e002c0d140a181420492044d2ed011221849bb808889d312c425b860281130224261802289b316ac2d28d22898733f41148c0289074e54013408981121e7421f86ed0d223e32044c53f087e1cf442e87a080ff022403f8026887f0d141a9867884e709cc8ca8eda883714e42b1440782fa0f721d5c32305f9086e04983aa82f30d241ec405fa84605cc02f412982b617ac2f4821d04361024072805f02f204a21fec08502b509ce315827287f714fc7ea43f781c250b2156c2ad03fd06be0d781c703623cb20d7cf51035e41221d7ca2b132223bc1d743dd812247721e6c42927050dee19093d886eb14cc08b866f017d092e077824a86e31bac017436da6be264a15dc62f1a5d0976231820f0c9608941928b73083602449fc4239818650320f2c4210d7105be16c808502dd074629f85f281ab037c048813f03c102b61a98077812248da011cd1d19fa02b493e80231a6900ce04881d0804702b40528023068a02440b78c02804702b4019883710de11fc052867924a202447be802303ca4d045d88c7d189602bc12e88d319a6188c8ec4023a4a202940fd8239116e222c03b8521180631f401186c10c5634b2056c033014a035469a80ad050610d424b80c1040a0aec09e86cc815b20dc437867924a202b206ac033014a34d406a8283018210d4102813d092e02441a5c345021e0924186c0e9004d035641b886f08fe19e4928822517620fd48a984670c5e035463e84451895035663e8c4b195a0354469430b8a720452182c62f089605c43ec8edb23c2264c1fd935e85df14e41e642e989d213ac36042d98fca0b3c205817b0302056c01e93948583110448841e583ca0b02109c3e10426079a169c359077e4a2212ec7310646215c12e42c190ae380c5e18bbd16862f54191873104b9079697888571c0611045e18bbd16860c8c3988711056e02bc0f288d311a218ac46c8bfb05fa09b4177425d856e0ba40f2c711090507461a2816f859e03b40bd8181007a043a098c01303cd00ce0198cfc823b1bcc12e82b280df1744a01814d0426079201cc09107ea3792019c0a5006601bc69b870d25da300c1418091068a10d40608205021e04f4074803880df01bc69b40e7866a09dc18581d107ba039a037c06f1a6903de2e891be80df4e8c1a2806f10a60fd463e80ab01ee0c8c60194130846334c391870110a600b4696817107ea023c1ff828301220d144bd8497018232b4087820504920efc009903080df01bc1fa8c0301ef0d141b792ef1b5a258407280df02f60b62037c0f700de0c8c63e406f844a0d140378bb108b61fa458980c10bd24c2442840f7868a31f419183f501ee334c2118723057a0a0c21a897b01820c141028cad049a04ac20f83bf06b20dec474925881ef02441a2845b0fd20a0c58980c10bd2043c08b850b10a100ce69b80331a6902ae23780f6809f02ac89240338066013c90a40ad86720fd4056912501ef11b487940ad864a312a055c46922a5013e01983711806312c052803301560c94928867906720fd48798225023a0efc1fa83390122117c077874f122e0b04056811505764fa407b87f9009e36745b9411d96fa02b61fa8339012203bc3a78917057603dc40181fd03d101be1fa90f31762334c1df806e815735ec019cc7d014a4bb46018033050601be656892107da349c2428d1100a3024c2ec9416806700cc66983bf189610841918d8d014a19e4928828303de0d6415b8a9501220fd47a78e93061a0ff444f80a7015a02ac028940300de349c2a9816f02620472141c2251761035605393e08067504c0528dad006601c61128c028067494433c80a500662ec465693e10426101a019c0a51b5a300c05288530fd20f841a58c7d014a214c3f480dd08b60c8c01988d507c2312c191843f03de107c15b807111b625b495682fd06ae)) (q (ReplayFast.packedGroup 6 0x2f941cd8711064a1aac8cb439b980e148c5f9435b829e008417ec51717c90b6e077810e83671304328402186d6008406bc28b06e502ee2c38ace80430dac0c780212052053c1b58bbf17e647c4197839b01ae2f5c603844305b602ea010c36b031e0b6c1f2814f06d647c483e8185073600845df8c07168e30240428625056e0c84214844b073a35543988ac703662fcc4c792110126150406888ab02564fea0c7c21f0251053e115822d06b6053c587405187da01420a7c4fb23c6052c56c820f06b6077417e822d19e2339c1978cbf07da053c27b8cf90a9a33fc42e80910dee12440c7454d8c52083c2918651128622c42af848501a22b1c29c890289f730fc1adc2db05fb08b411582fd161e0d6c56c82fd045a33c41ad82fd09f6053c197822d197e13bc67c44fb845a340a1adcc3f05fb0dac21583e706b60bf41f38ad90c52083c1b5814b20fa40a48f8832f24220e6c0108ac70b4213ec0398cd509de34a227dcd2b090a348217ec42b06d60f9c17e835ba7c60dca17ed07d044e06145d3836b23e20e6c010822709f64d6418e8bb70a320adc5d9836b0736112401086291aaa1cc44c889930366220446e821105fa0d6c3994537873a2e8228cc22716b513ee1138b7f044e2edc277c1710659138e6e89346899b33e40b88cbe8983250c8e583d397ae30245048bfe865f0f4c197448f8de635da23ccccd141234aa19ac33519e111762db922e881b337c42c8d16867f2edc42c8b8e866b216469542c388f22cd215cd2bf067e14da140c8130719097e12f8e3883eb045427c810e81d703ac22e81f5066a0ae421882c3018a361c14043738042103c094848f0dca10341138373157a15f456c936d091e0dcc16d84c70982133490486250aea19442918b30899b0b6c2638943239613347148b30899b0b6c59a44c1a4122c8a247c373081a11861168b0e881b2b3c1b9c22b0b9a0dcc16d9209060d0dce11a822b0c8a0c540b08bda82f304a456741538df60aca08dc461161d01ee603885b17c9008601084e302522ffc1158227165a2eb41f291d10caa1024030cd470122203ca0b402189c6103c094802100c2139402683e5085601ec0bc834902a64dd203dc4e5009a0f9403d811b044e2ecc272804d07ca01ec08d8227072e2d6c272804d00f6089c3598449073a2eda0a9c091091e15cc6b2411b8856139402683e502360d2423a840908aa1064042813189862b1a08dc397177e046c21c8654823713ec60380bb873a3022030c4e520fa0132010c4e300c202ec01040db81d2038c27740bb844e02ec5d083e500f502ee0b984c080ff15bc695407b82e6052c9f080b5017606a427e807b03c1008603084e3081e04a401086e504560e5c26340218dca08ac0269209044e008455a811b081a1952010c22b009a48241138397157e15e46838995125622cc4c988dd0c5210ac28c804d0a6618e490485790456089c55f80db06e60344071810d07f200840b38349018a156c08b86d31d2201fa030c4e3081e04a42ee8bf307ca05cc2158061072e054c0988085158d13061a7854c810b13ec6038c0909822fe2030c4cd06aa11d42058061010a01ec01380bf2729187e04e81e68bbb138c094804d2412173634e8ace89ef24842cc84f71505170e1168bf28b53151c26d866a8ac718fc288456184da02b22acd4090f49154e73c885d0fce0cc401687350bea00bc37688208a9b02441ba45018c1a2d1a271c4e302522ffc1168cf889df021401344e38252138c277822d0a02145e1198b468a03053c02644ef845a08cc0ee8b4689c704a45f284e3009a089c0a78b8e89c704a45f282270a01130e2e286c2874f18e41d3440f98aa0e6e1cd8129081e0b6c1f68c81178a089c5b49029029629548bd86e512f6053c1978c73287e029c63f8695182231ec62f87110a4628242ee8994891f02449c9432f82960cbc9f040c98dea032219dc7350be9053e2e2833a81af0f9426180d68263024c1f2848f01b6170c0a780e30261123e2e191be881f2f141168c6c87372bac09484ee862b07743254265864a2b420c0c62510aa06042478a088303148c2228c628253060409487af18d904a63d78128811717640459202825304a40c08c9682534bb40c083150f5e04a41f6805f076e103c5c88cfb1a020994222839b030a33a421480af0e2233cc2cd856b0c69103e1db805f284e0fb406a812903ea19140c280ed0c821f941678265088a10241ff840f02f6154c2a6851d07fa1d2c06784e30a2e1a0c2b08daa8aa70edc2b5454da736112c2a68553132a24ac328859b19de338c1ce8c2e8aa70a8c5048cbc8a9b112c67b8ce5073a30c2298c44b171a2d3c5c2852d90aa0e761908552862b06041ce87af0a5a2c4423c852d062a2c42296c3070a0307745c7439d830208c43d78b0e87371ebc61c435b8fa61a3a08dc11b005214b41ad839c87031cbc1cd40a1886e02820c0c501070208cc5ba815d81da19043f282cf07fe05ec0c081a9076614c40ae43fd8fca102c1678899272a0ff2280d2ed0702153428045538c4e1cc438893de8a9b08cc1c082e316e914061838af689d7024c6fc41478ab2051c093898089bf021c08b44c38122018206ad42507a6060c18d80d487034bb41c0446190b62cc21e3c2a319aa28245d5426588621f9416c840904c90e0611a82330702) (q (ReplayFast.packedGroup 6 0xadc0398495158e034404985d90a72084c088417d80ee482466484ef1a41053603b808b24120e92045c07720fa01dc010814d04121f6c11383f3268e2e845db8bb3174e014490885d9012615040f3817d0116058a028c44d089e18a45cb852500e601445b48943067a4f8c45891cb0802100c6d4841501a21cbc941420980ee1f6c0d9c227175a2dfc5db84ef174d063e1138b74829b01dc3ed814d00ee0fcc06b8021031e2fb490885d90126079c0be816317e61504045418f81ae01dc0a68021010a0cf49bf809104ee09ba0a6c07701ae00840a68bed0fb64d1c6038c010a4a06ca0a6c3f32422176404992fd03ce04c608f81a280ef01dc61b818f00ee04c401c8cf08263035c0988209090a0fea098c07719fe063c0a68d4d00ee33c406b83330b4e04c2199c077031e05346a6833319e105360c783a30073053401c43a380ee33e403b8cf100ee166c67f833381ae01dc10486a5079a19e42918485158e09fe2ec853922fd082603b83cd19cd01de11680768317059c0c2407781ae01dc5df41838316477203bc22d00ee060c2e281858122497a0c1c02101ae01dc0c78bcd02fe06240d494030b8a2fe40c186c317d9060e0c1807701ae059c0c5818509fe177c2f0862704122f5c604843b06b250049ff8c07178a09fc0e04209877e2f5a0c2c0d712862534475888517ae10ec1ac83bf03820e842b08c0683070f3406b85c280ef08b406b8bff031e01dc10483ff0306385c06b8c07031e01dc0a6802101ae060c3128185079a4cec29183a30b4212445634077845a035c5ff8183030a0f3406b851b077a50e406b802100ee147c1fd407790ba18943288bcd128625344758885066621742108359077e092c14e831d178a1cfc42580770fa6178a1dec18301ae50e41e681850c4a035c28d802107360e8e2108651179a301c4a3894d064a1c4444188850ef61cbc12583bd17ad092e21d8c16830b0f341d24183831e035c010822d04960f94037842118122ffc5e683d317ae26441ac83bf030a1f64477831d03060e8a037c3e100dd0f96125822d079a035c60080210a7e0f9406b8bf317f213fc1fdc097158d0f964a191cb1812110420a872f04c5092e116818f01ae0f34322824b029a425c437867907ca2fca125c22d01ae30041e68bf90496035c28d80d7073619442cd8bfe8497250c26091cb180e302422084f3054610543e98bc50e5e092a1e6c089031d02160428bc484c70d4c131940e871f02441c743cb8b422ffa1dec45b0fd24bd21d2c0d717e50dee06b8bbe86b7109434380a704ea11ea1a8c60f115a0f32156c22d168d063e0c780d716760bf2131d3b50dee1a020c7c0d7045a145a0c0c359077e3c3a06bd2ed01ae17440a78181185211140c0818f04c6035c2e8814f0466087c6648c5f08960e7466a907d197d098e06b85d106a2053c5bf418f8302035c2e8814f19ad06060c0818f079608cc06b8351260a2d520c7c4450302098c313818f088e035c2e882ad03da08cc10f837b0d1a263c41e87d31e0a0d6a1bdd30518f50ab60c080d706a24c145d642638302098c9828c4884c7035c0c082ad074a098c1bd907d1a050e9606b818104660ab61a89305175d060606b835103022d6c11987af186d06061568a09131e20bc06b835103020bb409483590886109493a82c103da0e9483e8b8e874b035c1a8818108860bb40948359055a28244c7882f24ea07b421282c1088a1ebc29842ad98a2035c1a88181055a0dec83e82331a050dee1768129084a0d64221844504661ebc30681ed19d2340405787110a460f341bd88d70bca13d2156c351176d060610f8c11043e11143248b690466060483e8c6c8303098c504818f0466109410f8359132223bc4c788ab0fb2111c06b85d1088a0b3c3d7816718c606041d280af01260ef415643dd87e602448e8834f1b4e09ba1e5cc47146630da1e3c41f030906066378c6b18c216840c040d782ba035a1adccf9065b0c5468d418384da01da06bd2ed03060cb411980d70f5e4c1467540d7865a08cc0c1835b0f5e07b40108c8f043e4bc46328cb701ae213a1adc7af19e50cb60c18ba9260a2e9419687af170d0cb60108b7116a6109410f92f116c62dec160c31f030b0efc1604183888a4dac0c182330f5e061218acc7b188e112c83e839d1a6106160108185062a20bc196821f0fca4c14978843919ca30c463383cb19710cb6094898719210c560c2930519f506160f686250b361544681882f031e4bc41678167065a32d4610860f115222ac2f3894509ce19420c1c7af25e2087c222936b030603b43f2930508722ebc5ce8b5516ca0e741fd8baa8307063c312859b01da1f94167843902ce0c541ad8909128619441968b4d0a3a06142918fd5084a33545c6818316cd0d6e2be91cb141210545af872f09160f1a18ac59b0c4a2e8c5ae8b8117222dac1df829d121e24ac32884ff0a3a148c5cc84eb176906162128b61170a2de40c1c31f077e49620a7c18307b9035e617868d196d014632888770b362e52010c0210c1a18243058051030a0774028814f0c8a192c1b580d6830b161c5598ad91641053e1b5831500a30614271802180a200842c3814f159e01441b58315843e0dca010c36b00a20dcc0108645043e0c52028c36b031e053c1ad8ad920520144214cac717e612145fc43e5980e) (ReplayFast.packedGroup 6 0x2dc5918179016e00440428b3500a602dc008844d15d62b7c2968b30810b02b40bc80bb00a602dc00891b32616047459a80b701ee18a40ad8e290a4626540429364815b014c11380ac82f33fe405d415b95fe13bc592411d95da2b842778ae681cb004458740ad802202b205dc011016e118402940ad816e2af2042c04d26d9014e00880b7159e1ebc042821f25da004405b8179016e013416792f102ce014a042c011017501fe56a8233154d014e5808b35161e0604596401180a600341a4801100e70fcc2ec82ef00fe086a008c011044e00340298349085a114c83e91f920c62b1c0428053001a0d24216845320c6024460485d100a641f40068349085a418c03b91f907e6004430681e7032606240398c0680a70044113800d068a00340b7805317c9026e218841880a708cc008401d85b202f41fe4011801a00741a6801101224c3201ec34d00a60dbc97780e501be1c740bd815b007a09a2008c01d001a191429f8077069a02441cf80ad068e0fd408e866f09023f541318011004e064c287809b234a143431087e30f620d9a063c64d08d2123200ec00d003a0d2421680c717660074006842d06920824063c091018208140638249821e086609e821580ee0c32104c249001a0074216834920c6114c10c8b470c520fcc23a84390a46182c5db82a3132a22cc49580770ca21664048818504f6059c08f821504120344563810f0b4202f427e8bac849300340488ba1048b14cc240421996d2003400e842d23f1007600e800d092e030421a8205027a02441a5800c8413086c184803c803b2e3c00e82ac83e30c8c1e341b3887a0eaa01dc85d0075063e3158218830f046c597417f883e092a0bec5ad09b1058e29e85f282c314e419b4153885e4f8a0a8c0e9074d050631482ba81ef15d405240e186d60dca06bc1a5060d02de0d28586816b13940b04077816e0922028c1a50ae100ce2ec82dc806317a448f401d8066003606b800d003a089c5df401d801a01dc0288a5516b5003600e822700a201dc83e80310b9e024c1f980f702820384006801d14aa2ecc05a87db176d02d62268537016a2da2070c541099d00c603b907d00ee1f6c00e822700a201dc04883ef23a200841a7826f0ba20614035819301ae00c41ff8401003a29545cb815105661b6c37986eb03e21f1401780e1176629542928bb716d20c84122415185120ae200ec07720fa0072070c74707ed02d619e86cd0615023629989ea803b007403b8455011a014200ec0d7180e01dc0288a5501ae1404010801d23a20d3c1f7809104de17440c2827b07ba01ac05a815305662b1c375921d046e3024039c3cb00e502d61448186803b02d41ff805100ee035c010833d23a20fbc0488c9b04de064c2e8818504ee0074070942d0346054415986f30d8905462e882890d860ae456340b580ee014406b8021006347e48e8834f07de024433f826f0ba2061413d806b02a205040d1921d0ae619dc018407380e62f12046c3f310c21744046405180a2310c05a8051189a01440b1862902fa01dc1f9842f27c648240bf8c410a46063c2d38c3d0c5201dc1f9842f27c648246208523031e166c2cc8503012648440f38149188e13f40718600831f182432884bf182105fe028817d00ee140c628417d80a214640b1c05106f502d683e80768117022c7cb82cd1f1d022e85383cf2229014603b907d00a1020630f81e880ff024c30f91be80a3014469480d700ee022c281805107e6482421793e3031e058c695405180a2022c03b83f300fe48440a4813d012610bc9f18599004205f404080b5240e17ac2f485f102fd05f6028808b00ee482403f859b085e0fcc9f1832d00ee0fcc9088149027a10bc9f1850302f905fe8e8834f04dd05f6699808101c6106a03fc05101ae05fc69480d700ee022c2818051241210bc1f993e302fe063c03f8163889a34641ce8c768117022c0b18227174d022e028817d00ee035c01083f302fe024c045921082ff169c563416381ae2fe406b807702fa01442d38bed01260fcc90880210117022c0bf81630092054e1a7815282fb05f40288227174e166c5d6417d80a2035ca1e405180ee06cc0be805100420fcc2e2841723a20d3c048826f04f60f742b981870565063e5f98c090c4e063a0d9c05100ee008411b85c507e647441a7809104de061413d817f02c60114024810f056603bc2b9414d86420f8a045c3f31c8d01ce3138073158d014603b907d00ee0144281808b00ee01440d98d391a6234a4277841719a9022e0d986290116182c29186511286472c03b805102fa053420b827f041211e213fc077062a34ca104c0770042035c314817d0a46182c32884cb087247441a7809104de09b420b894311b2082415b832105f603441ad420998be13bc64041b380a2022c03b80d70a0630040be818e829b014403b85030042035c0458bcd00a201dc0be814d081d05f621791f8829b00842248caf073a32c2028c02100ee022c272867901ae05f40a680511f660822028c227174e089c3498bb303660fcc113860b0a462edc13f8050829b05343128bfe829b2d1c30584e5073605345fc418f89ca30241cd8c0706522f120bec18f17990536243860e811701dc83e8077011648240a68d1b00ee48249878d1900ee140c03b920901ae05f4195831d067a34843148d1f18e6))))) (q (q (q (ReplayFast.packedGroup 6 0x33fc67e854b1a0600cc5f280e7132a199c4298e2918e202dc6364033801a0074587811b19fe33f42a58637248e171c6368cf10e6209cc37f401d801a046c67f8cfd0a96175407586670bd6185c30c8853171e02d45f2924718da00cc67c83fd003a4bb40538c370c5a00e4681862b11a502d60068cfd0baa03ac05a811d19f102d60068cfd0baa152c33380b510be340a05ac00d19fa152c2ea866710a6046c67f80eb01ce26546838c71016a31b208ec00d0bd633f42a5890304a216ec4f692bb01a203b4681866702ce1f4c5f288530ea9046e006854919f903de6788089090a339a075c00d1d4e33f2073c00d19fa152c0738b0f04462e3c30c85d32499039e0068cfd0a9622cc04985d501ce0fe406888c481cf15f40b391dd099903864198835005d037e1ff906a81af003463e40cb801a34d2038c31d075a0b2c1668f8880ab031433940518022003402a828325da0034028875300aa008c23f8cad176201c40068d2d1a6e18ac20f8753088a05bc10f8d1d24a2312c35b8c7c80a3003402a8d35001a01545d8853f044a014460140558bae4e5c00dc0cb0bae035c00d805501be32c4604814f248e039466b8c811a420efc1a880af0e2234ac0f2885303bd037e065822501ad01569e78d388037032c06b85d701be215c02a822519562ffc0a7924701ca334463d8d1b077e02bc00d405590ae10842eb93cf0c560894319853d07920e441bf860700aa039c1928857078e03ac0a78cc9199a0d4462f4055858a2f340708055248e02bc4698c5481c30f2465340dfa79e34c421085d7279e08949be8853180e32bc0a7924719aa0b0463f40d7976e2eb42eb80e101ae037c5a340e18a7a4f3c5ba8bb301ce175c1e48b690d7a2e8206fc14f248e037a065c0cb01c20894623801d17fd039e07792f681c3038462880cb01c200741128c0881c3038406585d701ce14f40ca839081cf175c1e485d701ce175c1128bcd26de0e4430380eb97e6215c315882f03da2f145fc8e290aa2263c4ca88fd11560ba430840e78a7a0e44077890281c34f3c07080e7003a313a073c5d7279e039c9d0801d0bae053c9e78c2703160602073c01d1839038606593cf044a301a065c0cb01c200745aa40e18bae053c07080d681cb185c18040e1a48e037c00e8b5c81bf2dd442b8b7f03e22da206bd3cf1765032e5d68b47279e2dd40658b5b17662edc42b82d301ce2dfa065d3cf0bae2dd45ad8bb3176e2da442b8323078e2dfc319853d07220dfc2f585ed0bde09ec0488345080e080408b40b78e5e14f47bf40b581de081a00ec53d003902b60068c02812f003469b408d801a312a042c4e9097612d4301407f801a344203dc00d22ed014e1f683611bb900ee0728ce6807333fc61b871119cd00860068cac80371c440f2401199fa003601c8011046608b411a808d00a600342208085154a006c48491cb0702105200dc0110466021411a808d045a2a9403d8ab700362aa40108aab2852025c556803900a6118c14e817f00fe0c8c01d8aba810b00e40448052801b02340088235001901ee01c8011046a118c05680848077151c062871f069a17e408980cb01be186a008c011011a00ec3d7801104620234587403b83f600ea008c03900f62e3c00886ae80f701ec01c801100a60b8c30240218072004401080e0812f0f1432b408d80720042006cb3525da023411a800d010b00e40088084811b4bb401c80110c0a003690287af10c2003203dc03900f5003622a83410072003401d407ba412014a026c063033500e62838097009a214c322847f0072023418c83ff0db201ec28282270169025e02686450072023436c807b187e013401c808d012e1714322847f10a60c6420583f5030a09ec2768189029207f4241408d856a33e2026c08d009a02dc1618231067d013605b808d05861b5c06b808d05c60132046c85301ae0ea429f885306a60fd437b80910119035e01c80b719f2216469940bb8a0a192a05bcebf016e00e4116940117fd02de01c940119f100e62838038807702dc3534039807600e405a864508fe089c976807a816b2e3c42d8bb28077141c01d40a1827200f42fb408d8ab23f5201dc03b00720cfc04682310585023601d8039067e0edc11386c680a303b47ea403d826604dc5c3403b807600f41078039158900f62d480390076214c0288675159d00ee01d822d00722cec01dc853242a214c01c803b00720bf201dc129007a0dac0504039816a030c0468039007602d4904811b0c8a11fc05d80e10afa214c06b822b00f5035e9778e2f0cb6067c88740b5807200ec05a80d7098d02d601d80390a86025e2c580b5023500e601d8853007247442b540398112140c01c803b012e0574116807a812f00ec07585d919e2166c29c80f7018210d424b809704e903de2c58679186e1a94327917e81d700ec976807b045a00ec66f858b01cb121467840978432081201dc03b012e039490482c305c61b5a072c0970076035c7fc82c2812f00ec04b907d045a057436340978112025c01c907d0076339c2068485066902ee429921510a60c0c12e856a815b0044056812915ee008602980eb004102b6976805305c61ebc072801108c608cc97882cf02ce02b205bc22b0b9902b65578abf03022ab2042cb0f045a2b3a029c0bb0b3a004402680b7165a02ec05682850022) (ReplayFast.packedGroup 6 0x13540428024842f1344134802483df0ae401241d3890a0092054c62f03de1cc468380a90642264c46e835681cb1d4c04f4025804a1ebc563402599be2b1c01280e51a2501fe09d80a4804b01fc5638867004a074c29d80a483a701fc5638867045e2e5c2a782c683a30e0c05241998c7601ac4b085f1024e06620b8c0430c950326225836d1081031e0b8814e813f0744008809f0236032c37b83f506a6024406480c700fd074604f811b20fa032a04fc21703a602b40d280cb045a027c124835302fe0744010853f029e0d6400883c301da0dbc04b867d23c907460ee8283012a0742141c1df15b205e4242807e813f074c04f80ac845b085c0e980ad0506214c0bf8011034a027c0a7816d080a1f64116802102f22b64124421783a61ebc05641d38196074c334820283a7074c101c2290039074e43480ca8167117c05981d2836f18fc26d85330bfe16d428941b5843219e40274197886607cc1ae8be90fea16bc10b86d50e1217d407a83888117022c0e5819682cf0cf40c5816680eb038403a418b90d63ec20b3c3d704ee062c3e98451067a46dc23e93250806214c9e181670dde0c4404b80d10eaa02b20d5d11d0eb2447a0c5c3db0315065e0388ee88317115c26293e282c308a4050c043015900660d580191fd606e47fe403d814200f45b640018d920002096c12d209e44b40da8f56825b04b482081b71e8d04b60dc81cd1e49044e89584a31e9102d61e183c50315027e02f930500861ebc00680cb0a7e092407682cf0c86044a02fc7af04064c141244043843e0a0c07687af04a2035c02f80110ea620dc42b873110de449c3418043025a4c143d780110ea6017c1288857106e21bc06b8731224e1a0c0768043025a0924076809f05c605840bc81df090a02d2096c17f106e053c6ff87d92251010e02f87af284a010c124405f85061d4c3d7883710de00442208857068a0234210800d063a0ce41f580d7032e05fc1f1890903820f0c08d815d0126017c2ec86fb259a20a409684ab055d065e19c80d70e6200341f587af0022215c1a2808d063a065c22c835d01aa053c71a862b041a092406891cf0bd2082a141d2ed012d09fe89f827f229e1d9c8a6427fa27e09fc3af914a84ff1d6489f4275a0863d240db9138816b039405a427384e62cfc1178bda847717ac11d426988e609a201dcac70a4200ec117822317c509ce1148223170909c65d18b9d173609cc5bc417d82fa01fa137c19d1d66157415f42698f7a12d424e8f5884c717b47c840ab8c2e1f0c9d2404f8156013a12ed3ef03ba029205bc0b701ce0c8c0fe41ed83da0c84100425180220c8c06b42498022067c117811a816f0c8419280b682bb03943a982490f5e4bc49768077059e11140ae930508fe21bc10c867900a209448d393b303d612e47be425183ae3df425191788497092c94d8f3e849712e435140e5a5da345c03f818f0e624bc416781670c6e092c1288afb014a185c2a280e5273e0be42cc8b17162a3b6c3ec862b0aa24eaa128c25d04a2345c42b807f031e4bc421e832323d2098c2388909198e0f8c61e426384a24bc41e18cc684bb01fc9b38b97045e09463d78cde8497092403f418f8f5e0924923818f04964bb412e8c7915ce319463a825125e23162128c85708820f0c5048997110a08bc0e0825116c5097631b853d05f109469b38c0c8497063c923853d0b6631da0c7c249031e092c12880a50c2e15149cf4251803a491c128822f16d109460c7824b0c325052125d24718f5063e976801d0492491c575859f0aa2491c6408857031e491c9788c5e849314f40ca93b0848b14f42ea86de846b153c61a422d8c56124c9d7418981f602020bdc65f17e505be5ac8693173d05060c485ab02f503d6130837680ef0d14119816f00ee026e0568011044a067a03bc09b069210b41fa8475081601dc2e2818504f6163c27e409b8f5e02b41a1817f069210b41fa847508aa050403982330f5e08b404b8235029e0d2423e88531456265445989911102263c455842d08ea10240b8855f158e034407a819f03be05e4309809101361744087802103d2029c2138476846b1f640a74233892e0244060843504920812118c4a70b1a1d943b991ae845b0244122402386c20fb4373400187321eac13887dd000225ca006c00d0045029600680a48233003408c422b801a0bc2113c00d159508660069250841300346024207801a333a100c00d15b507f60068c0e83e300345e141ed801a2ba20efc00d1a39067e0068bb08327003462e418b801a32220c4c00d198506060068cba82ff0034669417b801a332a0bcc00d1a4d056e0068c44829f00346964137801a2c2a099c00d15e504a60068c92823b003457e411b801a2cba07bc00d184903ae0068bbc81cf003461940b7801a31a205ac00d1a1d005e00580170df100ee5c68229168900ce00e8229045e2d1a00ec00d19fa00cc00e85bd19f100e61a284de803b003467e801d17ca18dc01985990bae17245878cf10aa214f40ca92f125da199465f8d0310a6063a00ec00d006633f42eb8b0f007200340198cfd003a337c2e480f68067003467e853d001a33f43198661001a007466f8cfd0c2e185401d401d801a33f400e854b023a122200ec00d19fa174c67c8033097a003400e8b0f19fa03ac30c803984462e3a019c00d0236)) (q (ReplayFast.packedGroup 6 0x16f40ca8665101e207440c87530fca09bc17c82cf003e0d1433c80a525e203b4072872f042e041c14b800903d608bc110943104e205bc0b291930b9604ba003c421056e1cc4417843d0382242448591cb11b20534499883b1aaa04340d986c90bc2015c120933310f6231c46487ad113a0364003809904860794168824f0e1e254200fc01f02b90056006826f25e203b416780950496044400a801f8df606ea00ac345003e005406742bf8a7a0032019c34f006505be0b78b5b0e222e82097cfa503a604ba15dcbf9044608a45c3409d81f60272119c2332212066479f42b982863d4a157c1b9055e032a15ac0770c950abe10c8679016e4492047cdb3011e032a156d13b027244aa09bc1ad023a45ca016c02d025204da151c13922010a76056816902fd0a3690480c109ad0a1670986708507046c0cf82230141048634481211b8909f688381431e8909d67b4814322c906d60da811a84df03b412341ab8c3a06ac5714269966a099608d885f00fd0986014856483030ffc9934129805a06041e0812884bf18c42de87ec849716ec0e742358b7e4802119c0e300be3cf2085c8010109041600686190c6e042c0828220837700340dd815c84631cc4182422b8aae0e2ca088a9283d3089456041d9980e08945d940d5823a457a006c0e508c60354006822b008607640f4422b81ca035400681e3815a118c04d8229065e046a072c34f0039035606a80a18142027a06ac34f01aa078c0068345041e08c411580e50196086400e823303ca029c04d93e104520292119c00d069e0074107817f0786046c04d93e123c603f4085890284630d14046421d91a2472c683809681ab0d3c006821d01aa40a404d422b8672035a06ac04301aa027a10ec00d023608740ee8248843b0d5490480cb033e010c105c223015907a604f80d50491078e1a981b883b3116418d820b0bd208748e7818d01fa168a0e7cea70a6a240a012c4bb004906b625b8024833312d40124197896600920c7c5a5004905ce256802482c312a40124155894a00920a1c4a3004904e62508024823b127c0124119893a0092055c545015502f611a80e6802f10d400b403d807a04e201cc0bd007103d63bf8fb68017002c1d940b5831e010a02fc4b10049004616b8010805b02d408e4011a7fe017c1cb809b072e0044016805f015a03d40068233023103d61cb801101ea017c09fc0ad023308a408d40f58b8a024404680f5030605fa07ac0d7063e02441fa85c5034a00b400687e701ea0efc01040f5a1e243dc79c811921d9038e25c802480bf010c2b380ca805b0fac3f380f504fa18ec42883ff00be10241c5880d1d8e0e1c2aa840b27fe0b5c01680e31cf20e5c09f9027028600bc27082590cf1050e2d784990332176a09fc171019503d602f83b0805b017c42e802d0632078c6df40e380be17149d9405f80be130c16b805f0b82154c06580430fce1bc473c85c10a5206b43f3864704de368a02fd3ff00bd036e0b0827480bf036c16b839700be192c0f480e30a6603d440c87e700622c4c42e867904c903d609f80e305ae017c06d81e910ba032c01283970c96050c05b86790432447425d8f430212040c07a4143872e0b5c0f4885d01b6017c3258433027e03041be8dc304b215ea09fc0e305ae017c06d81e9072e14cc052843f020a042c11580f58fce117473c814302aa26242f68031101e501c3a48743035a03d435a40e39cf218ec09f80e30e921d0c0d685f502e6098435a8197055e04044b8843e832f0a3410b41738fce04fc07187490e8617d473c81ad03d2117406d80f50d6a211c2118d77253e065c12f924481c71f9c09f80db05ae07a431d839710a216bc20483ff02e6203c374805f0a2a4e4407181d90c9505ce02f8827070a145404283d502021264761413f85ae07a442e80250c760e5c3f3880d103204fc4288409286224b406580b7053e0a64125413f9cf208c206dce79039e036c1189391027e038c28a40db82e6171473c87e7104e1f340d6851501b602120e7c2d700ee17140f4885d004a39e431d87e70a6619e413288270f9a06b4428840b09c200bc24c81cf0571099673c863b0fce08c4428840907fe102c9c284e106e108c637981ac83d339e43f3802d063210241ff81ad270a1fca0f1c331067507462d580248377152c33141b98046032a03cc0790b0215fc81e41b7a06601e42c19104836b0f7c052417b82f6301a0d5c61d04c9066e118858d035616343af87672241027604e81ba824f07a40dd80a48247048c09381e303a105860b081cd0b61044e0898024830f020408b41658a4200920b0cf6303723c9a00fc00b001e007c0cd402380461d4c28383f502c1052e0ce8227206d014e0ce82272071008e0c38077030e06d43a988530a0e11fc13482830bfe008c33c8165036e014c0a58ded005d06de283808f8086026a011c1b70122008c14e8eb7011e0a140d6429d8a66136c2b142858fbe1f1ca1882991045008e048853309b618fc24789710a22023c07480e3035a0ffc09f802285071d4c4298507282611fa134c75310a6141c90a847e830f1d4c283816182c2061a116c229015905860b0801c836b1d4c283801d036a05840c341b58ea6214c0068507003a010c04d8077011206d201ec1a5007904ce16482cd2121044ea0d8112823b04741df8132810b) (q (ReplayFast.packedGroup 6 0x72067c6ad000e033c8d9807720e2030414140d5844e04b408e8f28819f1bac06780570569033e003843501822c4c08b810f01be0b9c2f4850b057a00bc01187df10a102fe003811481770e3459e823c813f1f8c1b240719ff21bdc011885d00e1024e0038a25095e3f0203dc057027d01be02b8007044e18f2025c1b90cf20864025402380ae001c00e80ad017601bc04f807b0ea6008c114886f023601dc046832507ea43e2037c09b017e02240ef806f02f2074c00380930bb2084c10d40bf8236007405ec0570459026e02b809a8177015c00e81e300ae026c04f875310de015c056801d000e08a40ee811b12f619e410c83e9009d02d68bd9095221d012615482b100924fc2050c1c906f1026629786172562214c26d863302a2095c13080be8037006c13a408b8cf2007a041c2b9226d01e609680b501b605840d88f4a80e3001c29f82a080cb01e40db405980b243c40e48f3880b3071c0e58f3e80af083c97880a08087164c0824037854a0a541894035806a00dc02f80d4806f45fc08c9168806b024401a8007021213243c4829f05ca14f402b8101052a032c0218103054e0164052803703d9015e01a87890a7a06e4084829f0206207c14a800700e2206402b405980e2072c080808b01f9015e06c9124806b14e402c8103021a00d402b8fe502723f4a02bc00700ca02ec08480570536020c7d591730ec642c2041c13925963e8c389909080cb0a8c88e40578206075c03280bb00ae018c08482f3017a3eac8b9914b01321b2c23481bd237a23ec809820f0082486c952858904be020a05ec1d700ca018c0848139226215b40de8771201a45e4020865d010502ee872813921a1020e0038083020e03cc9f1802702e2047c1024083810602dc0b886e1261610d434240838086001c838805d22f6105c90d405d833e0174111832103e100de003803680cb14cc052403783024f8c05d403580b204340eb828700ca001c14386d505220424081869902723f4c8808fa3212204cc898803701324d6c01a8469117a22fc2728327112e371c05282ed016206f476181fb201a021c1c985270e59019629e80bc80b30424081805900ca1b544be8095010641840488287017a033c0d882912295020e09c80071fa6414c10880911f46440414382e502662b040d88291226101660848103012a001c02c81391fa644047d190d10106414a02cc007223a3eac7f2917325d6439404c86cb2379015e02b813900b23f9202bcfd300ae4342073c007022d02f68588007223a03ac081810901ce3f947d582e50086087c16480cb03fa0bcc17b90e5235e1e34148847d009e02f2075cf75028645ca073d0b1000e447408181091f560b94164820101d6017411492eb01ce018c8bd842f236e486a088c11122e604648c34111832e04e48af410d826e466c09c9168821745140718f4e820f100c1ff83130a160602000cfc91f8a3f640008fda820b0ffc9914101a202047488a40fda14e45a47ef92cf21b903960e5911481b343a47f48faf21720bcc234832680e34324898908721e63f3403892ce819f15140524085810a038c0a1915a810b3d5408e8f6280673cf40a190fa802b50c432a400d84324172004c1d31a35001e1a7801d001202140038bff04520052004c0cf001a4de4067800d07220d140728679019e00349ed853d0066036400a8007069e17ac30a800901fa04040b2827282030054003834f22fe074415d40fd801a14f406781cf25760404085400981ca033c00693db0011039600680cf061d00ce067800d0c6205dc01940d9869e0074067800d27b6001c0ec40cf8b7a0032042c353010902d6827905702c23ca2019c015000e00ca057c81f0501021600a8085069e080a042c34f010a02bc05a801d000e2f341a28c07019e18ac00a800d063a11040d08857078a11c4484853d27b64f348e5881d103238a441f8bc50e5e03bc4e6867904fd033e0068007274e302205ac007168d02be1a7801d010a003405781f9000e0d140068c07168e2efc60481dd24e2108442b862b02f6029c4698339178902be1f5857d002a06940038345033a2d1c5eb81dd078605b40bd8679208d0216072822f002b00540069221002a003407e8246803704640cc8f60802b003405285d7002a003412e80a5048a02441a9843f0012007a00ac00d002a07e40528015001a175c0728091001a060c9ed801a802b02941fa801480cf04940a481e080973df40a19178802b003405285d7002a0294048800d000e079c093811f0346019c15f88c4802b029415f8014803f007c7ad811d1ed9007e071814322d100561a28353001a19e404885bf0c6215f419c804b278e08ec2f88245010a0a64400880d002a037400f8f6701c645fa00fc01f03323cdc79980011ef1007e0cc8f4e802b0d4c004c007068a03940bd822502dd001e0068637000e153c1754007802a0024003800d069e0d1468f861325e2007c59880910bae09ec1fa82350c5a04ac62680af03fe22a48e582bf278e49a44298d311a72282466a401f801208bc072401584de0032004c00706a62ecc00686370c32041416390811032085c08081070441001e97682bf001a001c1298014800f0afc006801f04de029497880b501ca083c1a2831d0012199c8408853045e2d6c5bf8bb70786001a004c2bf01da145400682bf0c6e) (ReplayFast.packedGroup 6 0x1024030845322f6470421793e3001601dc0068071000e024410b82b301fe165c135400f802a046c03d800708a6025c00383d9083a01dc0b3844f07c201c40dc80cb00ae02b4046804701ae18bc15b873101521f4c064826d001d005600a811b001a001c1fa8091056209b400f809b08a601dc03880cb00ae02b40bf8097029e011c11880d6803f026c003800d07ea0244158826d08a647c403881b900ae02b40bf8097029e00841ac828e802b046c009c5c5001a024426981ee801f003400380910b7100360078015036a005400f800d05120a54149800f0da201c40dc8057000e00c4904842f02a60a3423e921d0ae6086433c806b002500c60168223033d00b602b80ac802b007c011800f002a00b40068295052601c40dc80570df60044113819d0062410200ac035003e0054011800d05120a4c007807100ae00dc21981dd050a029410c8679003e003414a800f00e206e402b80110027089c0094037801e092201ac01f002a008c00682950de61b44038800727464874034810f018a0714391863f037d005600682890526001c23e880d002900c6791817300a9007e0068277003e00d403880cb016e003414a800f000e00dc0b88031055d00de00682950526003c0388007103221bc02c8264806b0034144803500f6007e9bb8819003e105c0068277052a0a4c00780710196015c00380592366017200fc00f023500669d18022801f00640778019001e0f8437d801f1032204c003847d001e08dc0068289052a01c40dc80cb003609f407f80b7006a15dc028401f801e0f840068019052a1bec0038189022e01c403b85330432022a00cc071000e024408a86fb00ee14cc02582190cf2206400f400f801a1b4402b8007001e006440c880d100209ec0c286f3023e01ac0d1921d08a247e420084030a5600dc02280f100b500de00686d1003220640c2806b243a001c14a82da80334744007c02300324854006801904f2003c02b8819030a04c413d4019801e00341498077052a1b4490e806b003220640f3401980e2032c05b81b9000e01e481f400f8022008a006c00d001e0a7c00c9205013600d60388007086a030406684d68033003c14f800d00e20064011842d000e0a340488282803346cc011400d801a4ddc00782a70032003404386fb00e206e40658007006a024c1dc80b7055e201c8838533223605548884035801e024400c800d010e001c01b81910fde00d436692c8806f0064006800f012201c40658057000e2cf402681f706c600dc1ff8457055e40940b8403780ae003c15380910032003437586f3053e01c41da809f0ff602ec01a807500da10dc01b865b14ce013a01ac0710196001c157808902e10066006800f01221bac15386f300e206e40658057000e00640118837002209a40378227033a02dc825845f01661c2c0944019a6ee0036007807d01221bec1538071000e2064040800d2412054c0a282190cf2029406b803502f2074488a90dd05ea4682006c00f054e20040408083101a206403e80910dd61bec37980710196015c003886f106e00441348227033a012405b80b306ce06a422f801900190126003825500ca081a006c801101a2064038849b0f8a1edc0be8dd70019006602b800f054e20040408083012201c44378011033a089c41b826903e6206403e86eb0df61bcc2008411003206a4047849b1b0e00b40249046811f01c4065800701660da405b815904aa050481a40198822100407080710196001c2c28737003202cc05b4083812201c402b83b9082e21bc22d8011076a0d8c0264081833e003c04880710196015c0b8820b036901ee047802280f3015c05680c702fd015602a881b103e417a02ad04b10324112024c0710372001c82590311f06206416690450df6063c0ad4013a0ca3cac40d8819208e073482e400f801e004c40d9376808f01c4065808d0642035a018c0710372001c06181170a8209f2009c00f003a0fd403d400f802600c400382a9001e1aa4375804705be0b6a023c071000e126c0598022802700c40118031001e011c9c986a900e206e402b86fb0022004c391868900ee055c08d802d033a089c0418f2310320282023c031000e003c03880cb0cf202dc37d867300e206e400384f9003620641194031800e0aa4007807108fa00c475d8ee10e0a4fac43080710cf2001c0fa8ebb08fa1c3436d80cb101a1bec40c8049008e147408b8081046607b404e81ae8093001c038867903ea482406580570a660dd408b8413010208cc21590e706be051c0f68765071615a406d404780e206e406580570eee25ac0568ed7012d00c6003847d0552003c02b807705be096c8d986fb1032200408b810f0a66085428480a5024e048c08f859101420352007c0070552001c0248055001d004e0668071019600440288170801f001c009933f0092003c017c1dd0135004e37d8049001e077435680710196001c2998117022a011c05c808101de03a41ba81d5049211f42158801101a1bac1c5822b028e004c01784dd046600c40f6817d00f1003e02486ad000e09ac00783748093001c06c847d00e2033c10c88011032037409380490df60dac14583d10216037c07583991e6e038c86e40eb80e2032c07b83210325037e8608f4301ca24e206cc071019e086406c88190df6007a06cc0cf00e2013e10c8007009e)))) (q (q (ReplayFast.packedGroup 5 0x156131800480a74f6c0024051a79a0012027c0f90009013609d80048097490c0024049918a0012023d24d0009011632980048087172400240378b7a001201ac633000900c630a8004805f219c002402d8c6e0012015c52f0009009e4358004804b199c00240238cca0012010c6590009006630c8004802f175c0024015966200140528617047200140528545000e008408b8099000a06d40528545000e008408b80c5022a03440b1813b01de00644298017002a099459a8731166a18ac1068ad503d22d6a00fc01f0009008600280a5003f151430b8633281a03ec4b84019836a2adc58482251591005e3368ae2802b1d4c05280c50355004e9bc80048023174c002400f8a7a0012006d04d02724162005d367000b01c40098015001e10b4002845102ce002c0f980c1241200348bd400b8062002a002c0d7001e001400a80130016069403881b90196015c0038209015a008404b8d071322265447788b3044646cc0cf817f053a03048bd8359075e0f041fc801707421f4c3eb80d3243609b46c283f104a9003609086ce800b004c00282ff001d0016009800708ca004c9d1801100e2032c128800b034a00540948057033a089c00680710372032c003806f029640c440e8811100a40ec81e86970d7605c400390350026002c002930b02f90016003801301823e040fd82c5012a38fc790895712ba00ac44a83bb016200140e1401587d6004c12c801f0182026c1f3800721ce01c48e48019002a004c006825900863b0a00fc019002610c403880070b2a0b9200cc013000e03148f5840b239200ba00ac28b0032004e007801302ce002c0d2801502a60a0a00ac3f1001f003c00e4013801e007400580570026082c0cf401381ae48240ef802d000e10bc8db817f000e01c49048219037219e4065808d06424494430842f236e002c0d28057043a05a481c92c3002601c40658321056e002c0d280b5014e0b5421280208027001c0389209043219e402b800b034a10bc8db805315b20f9c0bc90f301ca17040e9400f817a002e08d800f01120fd4003800d01220ac403880cb002a01dc33c819b0432003c0058057003e0e3c13c80230026117c03383f7004e04f413d89171006485200fc00b00e2032c05b85390049005603b80710cf20864397800b001a06e40658007002a0fd487980910566007c12682170a3a1dec4b68933003a023406b84671b6d0056038800b0196005405b401f801600563a780228017003c0389209085e029403b82190cf20fcc9f1800b003e00540ed8047004b0034003911d004a3d0a00fc00f241202940038072802b0034086400b885e0fcc003937f102a) (ReplayFast.packedGroup 4 0x5607d805a802704640cc8f3a8007065c08c900a8003003c0238031001e000402480628003004c007802500a600540c7805f00c2012440688011036015c14f80030062019c00040578026003c0128053002a017c03280e7013a036a029c061001e001c04880651036061a018c00f004a03ec02b801301220054018805301da009c035406d87d6057a030c00f00c1012600780d10091019e0078065052a0182032c00f017d018e7e781191fad00c6007803080b3074c5e9404f8232416a022c04f034a011402c805d805a0654011405980a20134139805100cd011600387af00b20672020cb3d03d6010422c818d072900fe032900e807313c400640299f0e04647c24021805e003c33c803900ba206410b80450086005c00386790016164c013934d0e4601b4010902b243e0ffc20580fb05c10086358804500422074021800710a600a4031803f055501b6052806b84e6019e0e982ba807f19ec3868007007e087c11f8ff708463ef48e780a302e900ee01d827280cb04e4803405d80c203d402e406180ca0182023c08500be021403381191ead00c6018804680d3080c0bd406783320212032c06500be04748ae4065835a0186030915b027245f2030c119032e459a002c07f0009017694c800480b749bc00240598316001202bc0ab0009)) (q (ReplayFast.packedGroup 3 0x4c02c8bf88027001c167400d802e02940b58007062e004402184288017003c00b80070022009405281b1001a009c009802f004204441678069001600ea009c035042e029402a802300b6006407d82cf005200e41394007801e004c01b8007167a00b40204007800e004c00b80a5004e0044021801b004a206414f8015015e012c01f803d026a17ec23785fc807f400c08c90008037005c0528011006e06f400188190089005640c80550029004e00882171032006c0898027002611ac00e4027804e471a019c04f20a900c6006819702324142001c003007d009601282ac8027003c00380130065009608c8197225d) (q (ReplayFast.packedGroup 2 0x2c004800f000e207c0088017008601b4001400b800e207402840038062069c0014009800e00dc00b901e800f001c0158007001220640264009842e007c003c0110016003c0038009103200cc006846d004e0072006d04302324102004c037001a004402180091a49003600b80a50022010c0b5816d001a) (ReplayFast.packedGroup 0 0x800f0006099a000c0010007001c40e8017000a001c007881d00ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32531 : (runProg 6 (evenMask 217) (s32531,get4 s32531 0) p32531).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 53] [60] 0 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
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
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [60] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6655 := (m.poolC false [51, 53] [60] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6679 := (m.poolC false [53, 57] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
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
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h34 h62 h72 h80 h84 h98 h99 h103 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s32531 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3083 124),(R Z7239 u99 99),(R u1 Z3 1)⟩,⟨Z714,(R (R Z4246 u62 62) u126 126),Z714,Z714⟩,⟨(R u93 Z1485 93),Z5302,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),Z6272,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z176,Z3333,Z7514,Z176⟩,⟨Z988,Z4620,Z988,Z988⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5586 u62 62) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2511 113),Z6488,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u72 Z385 72),Z3594,(R Z7655 u99 99),(R u72 Z385 72)⟩,⟨Z1175,(R (R Z5000 u62 62) u126 126),Z1175,Z1175⟩,⟨Z1974,Z5749,Z1974,Z1974⟩,⟨(R u113 Z2708 113),Z6679,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z543,Z3857,Z7799,Z543⟩,⟨Z1348,Z5137,Z1348,Z1348⟩,⟨Z2198,Z6028,Z2198,Z2198⟩,⟨Z2868,Z6920,Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u124 Z3099 124),Z7313,(R u65 Z30 65)⟩,⟨Z776,Z4374,Z776,Z776⟩,⟨(R u29 Z1502 29),Z5443,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2381 u126 126),(R Z6368 u99 99),(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R u65 Z232 65),Z3417,Z7544,(R u65 Z232 65)⟩,⟨(R u84 Z1032 84),(R (R Z4730 u62 62) u126 126),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u34 Z1821 34),Z5612,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u49 Z2529 49),Z6532,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3644,Z7678,(R u65 Z440 65)⟩,⟨Z1205,Z5022,Z1205,Z1205⟩,⟨Z2042,(R (R Z5816 u62 62) u126 126),Z2042,Z2042⟩,⟨Z2779,Z6767,Z2779,Z2779⟩⟩,⟨⟨Z563,Z4056,Z7823,Z563⟩,⟨Z1381,(R (R Z5163 u62 62) u126 126),Z1381,Z1381⟩,⟨Z2247,Z6080,Z2247,Z2247⟩,⟨Z2887,(R Z7003 u99 99),Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3237,(R Z7344 u99 99),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4464 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1557 29),(R (R Z5479 u62 62) u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6416 u99 99),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u72 Z287 72),Z3495,Z7573,(R u72 Z287 72)⟩,⟨(R u93 Z1083 93),Z4922,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1837,Z5666,Z1837,Z1837⟩,⟨(R u49 Z2586 49),(R Z6600 u99 99),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z489,Z3756,Z7711,Z489⟩,⟨(R u72 Z1237 72),Z5067,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u72 Z2069 72),Z5956,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u103 Z2823 103),Z6823,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z579,Z4108,Z579,Z579⟩,⟨Z1416,Z5229,Z1416,Z1416⟩,⟨(R u124 Z2276 124),Z6148,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z2970 u60 60),Z7089,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u124 Z3297 124),Z7383,(R u65 Z115 65)⟩,⟨(R u84 Z924 84),(R (R Z4546 u62 62) u126 126),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1595 93),Z5532,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2483 u80 80),Z6452,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u72 Z329 72),Z3546,Z7616,(R u72 Z329 72)⟩,⟨Z1142,Z4967,Z1142,Z1142⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5716,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2651 u20 20),Z6638,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z509,Z3811,(R Z7773 u99 99),Z509⟩,⟨(R u93 Z1287 93),Z5106,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2133,Z5998,Z2133,Z2133⟩,⟨Z2847,(R Z6855 u99 99),Z2847,Z2847⟩⟩,⟨⟨(R Z612 u80 80),Z4172,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u124 Z1449 124),Z5263,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2305 45),Z6214,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z3028 124),Z7156,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R u124 Z3087 124),(R Z7258 u99 99),(R (R u1 Z18 1) u33 33)⟩,⟨(R Z720 u80 80),Z4316,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1489 93),(R (R Z5312 u62 62) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2330 45),Z6284,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u72 Z180 72),Z3352,Z7521,(R u72 Z180 72)⟩,⟨(R u84 Z1019 84),(R (R Z4668 u62 62) u126 126),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5593,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u113 Z2515 113),(R Z6500 u99 99),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u72 Z392 72),Z3614,Z7660,(R u72 Z392 72)⟩,⟨Z1187,Z5006,Z1187,Z1187⟩,⟨(R u103 Z2012 103),Z5770,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u113 Z2720 113),Z6685,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z547,Z3875,Z7804,Z547⟩,⟨Z1355,Z5142,Z1355,Z1355⟩,⟨Z2219,Z6046,Z2219,Z2219⟩,⟨Z2872,Z6948,Z2872,Z2872⟩⟩⟩,⟨⟨⟨Z35,(R u124 Z3103 124),Z7318,Z35⟩,⟨(R u16 Z783 16),Z4384,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u29 Z1508 29),(R (R Z5452 u62 62) u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2386 45),Z6382,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z255,Z3451,Z7548,Z255⟩,⟨(R u84 Z1036 84),Z4907,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1825,Z5637,Z1825,Z1825⟩,⟨(R u113 Z2549 113),(R Z6576 u99 99),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z455,Z3651,Z7687,Z455⟩,⟨(R Z1223 u20 20),Z5042,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R (R Z2055 u8 8) u39 39),(R (R Z5848 u62 62) u126 126),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R Z2784 u126 126),Z6772,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z567,Z4070,Z7828,Z567⟩,⟨Z1394,Z5177,Z1394,Z1394⟩,⟨Z2255,Z6090,Z2255,Z2255⟩,⟨Z2893,Z7017,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3258,Z7349,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4476,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1567 29),Z5498,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2452,Z6428,Z2452,Z2452⟩⟩,⟨⟨Z291,Z3501,Z7583,Z291⟩,⟨Z1107,Z4931,Z1107,Z1107⟩,⟨Z1863,(R (R Z5678 u62 62) u126 126),Z1863,Z1863⟩,⟨(R u49 Z2590 49),Z6608,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z496,Z3762,Z7717,Z496⟩,⟨(R u72 Z1241 72),Z5072,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2073,Z5964,Z2073,Z2073⟩,⟨(R u103 Z2830 103),Z6831,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u16 Z583 16),Z4124,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R (R Z1435 u20 20) u60 60),Z5238,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u124 Z2280 124),Z6168,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z2982,Z7120,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u124 Z3308 124),Z7490,(R u65 Z126 65)⟩,⟨Z928,Z4554,Z928,Z928⟩,⟨(R u16 Z1623 16),Z5537,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R Z2487 u80 80),Z6464,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3564,Z7626,(R u103 (R u72 Z333 72) 103)⟩,⟨Z1146,Z4974,Z1146,Z1146⟩,⟨Z1928,Z5724,Z1928,Z1928⟩,⟨Z2660,Z6654,Z2660,Z2660⟩⟩,⟨⟨Z518,Z3825,(R Z7777 u99 99),Z518⟩,⟨Z1304,(R (R Z5113 u62 62) u126 126),Z1304,Z1304⟩,⟨(R u34 Z2151 34),Z6006,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨Z2853,Z6862,Z2853,Z2853⟩⟩,⟨⟨(R Z617 u80 80),Z4188,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u84 Z1453 84),Z5271,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2313 109),Z6228,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3032 124),Z7166,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z3091 124),Z7267,(R u65 Z22 65)⟩,⟨(R u16 Z729 16),Z4334,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1493 93),(R (R Z5429 u62 62) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2336 45),Z6352,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u84 (R u72 Z184 72) 84),Z3359,(R Z7534 u99 99),(R u84 (R u72 Z184 72) 84)⟩,⟨(R u84 Z1023 84),Z4694,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R (R Z1786 u33 33) u39 39),Z5602,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u113 Z2519 113),Z6514,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3619,Z7666,(R (R u72 Z401 72) u80 80)⟩,⟨Z1195,Z5011,Z1195,Z1195⟩,⟨(R u103 (R Z2024 u99 99) 103),(R (R Z5781 u62 62) u126 126),(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨Z2750,Z6700,Z2750,Z2750⟩⟩,⟨⟨Z554,Z3883,Z7808,Z554⟩,⟨Z1359,Z5147,Z1359,Z1359⟩,⟨Z2238,Z6054,Z2238,Z2238⟩,⟨Z2876,Z6953,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R u109 (R u93 Z3147 93) 109),Z7332,(R u34 (R u1 Z39 1) 34)⟩,⟨(R u16 Z790 16),Z4406,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1531 93),Z5458,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2409 109),Z6392,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z268 u8 8),Z3460,Z7552,(R Z268 u8 8)⟩,⟨(R u84 Z1040 84),Z4911,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u34 Z1829 34),(R (R Z5652 u62 62) u126 126),(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u113 Z2555 113),(R Z6584 u99 99),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z469,Z3719,(R Z7700 u99 99),Z469⟩,⟨(R u84 Z1228 84),(R (R Z5052 u62 62) u126 126),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 Z2059 103),(R (R Z5858 u62 62) u126 126),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2796,Z6798,Z2796,Z2796⟩⟩,⟨⟨(R u16 Z571 16),Z4080,Z7835,(R u16 Z571 16)⟩,⟨Z1406,(R (R Z5185 u62 62) u126 126),Z1406,Z1406⟩,⟨(R Z2267 u60 60),Z6114,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u113 Z2927 113),Z7039,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3263,(R Z7364 u99 99),(R u1 Z91 1)⟩,⟨(R Z905 u20 20),(R (R Z4508 u62 62) u126 126),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1581 93),(R (R Z5508 u62 62) u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2456,Z6434,Z2456,Z2456⟩⟩,⟨⟨Z300,Z3527,(R Z7600 u99 99),Z300⟩,⟨Z1116,Z4952,Z1116,Z1116⟩,⟨(R (R Z1867 u98 98) u99 99),(R (R Z5696 u62 62) u126 126),(R (R Z1867 u98 98) u99 99),(R (R Z1867 u98 98) u99 99)⟩,⟨(R u113 Z2605 113),Z6620,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z500,Z3767,Z7725,Z500⟩,⟨(R u84 Z1245 84),Z5093,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u45 Z2084 45),Z5978,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2835,Z6835,Z2835,Z2835⟩⟩,⟨⟨Z594,Z4136,Z594,Z594⟩,⟨Z1440,Z5248,Z1440,Z1440⟩,⟨(R u124 Z2284 124),Z6186,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R Z2997 u126 126),(R Z7139 u99 99),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3317,Z7495,(R Z163 u8 8)⟩,⟨(R Z958 u20 20),Z4573,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1628,(R (R Z5549 u62 62) u126 126),Z1628,Z1628⟩,⟨(R u49 Z2496 49),Z6472,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3577,Z7636,(R u103 Z341 103)⟩,⟨Z1153,Z4981,Z1153,Z1153⟩,⟨(R u34 Z1937 34),(R (R Z5736 u62 62) u126 126),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u124 Z2668 124),Z6660,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z531,Z3830,(R Z7781 u99 99),Z531⟩,⟨Z1315,Z5120,Z1315,Z1315⟩,⟨(R Z2183 u98 98),Z6012,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2858,Z6867,Z2858,Z2858⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4206,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5279,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2317 109),Z6244,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3038,Z7203,Z3038,Z3038⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u124 Z3095 124),Z7308,(R u65 Z26 65)⟩,⟨(R Z771 u80 80),Z4354,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1497 93),Z5436,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2359 109),Z6360,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3378,Z7540,(R u1 Z195 1)⟩,⟨(R u84 Z1028 84),(R (R Z4704 u62 62) u126 126),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R (R Z1791 u33 33) u39 39),Z5607,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u49 (R u34 Z2525 34) 49),Z6520,(R u49 (R u34 Z2525 34) 49),(R u49 (R u34 Z2525 34) 49)⟩⟩,⟨⟨Z406,Z3635,Z7671,Z406⟩,⟨Z1199,Z5016,Z1199,Z1199⟩,⟨(R u103 (R Z2028 u99 99) 103),(R (R Z5800 u62 62) u126 126),(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨Z2770,Z6748,Z2770,Z2770⟩⟩,⟨⟨Z559,Z3922,Z7817,Z559⟩,⟨Z1369,Z5156,Z1369,Z1369⟩,⟨Z2242,(R Z6068 u99 99),Z2242,Z2242⟩,⟨Z2882,(R Z6983 u99 99),Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3216,Z7338,(R u1 Z43 1)⟩,⟨(R u16 (R Z799 u8 8) 16),Z4426,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1553,Z5463,Z1553,Z1553⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6402,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u72 Z277 72),Z3488,Z7560,(R u72 Z277 72)⟩,⟨(R u93 Z1070 93),Z4916,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u34 Z1833 34),Z5657,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u49 Z2576 49),(R Z6592 u99 99),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z478,Z3732,Z7705,Z478⟩,⟨(R u84 (R u72 Z1233 72) 84),Z5061,(R u84 (R u72 Z1233 72) 84),(R u84 (R u72 Z1233 72) 84)⟩,⟨(R u103 (R u72 Z2063 72) 103),(R (R Z5871 u62 62) u126 126),(R u103 (R u72 Z2063 72) 103),(R u103 (R u72 Z2063 72) 103)⟩,⟨Z2818,Z6818,Z2818,Z2818⟩⟩,⟨⟨Z575,Z4094,Z7848,Z575⟩,⟨Z1410,Z5211,Z1410,Z1410⟩,⟨Z2272,Z6128,Z2272,Z2272⟩,⟨Z2946,Z7084,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3274,Z7371,(R u1 Z101 1)⟩,⟨(R u84 Z920 84),Z4534,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1591 93),Z5525,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2473,Z6448,Z2473,Z2473⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3536,Z7611,(R (R Z322 u8 8) u39 39)⟩,⟨Z1134,Z4957,Z1134,Z1134⟩,⟨Z1871,Z5710,Z1871,Z1871⟩,⟨(R Z2626 u99 99),Z6632,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z504,Z3795,Z7731,Z504⟩,⟨(R u29 Z1255 29),Z5098,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2116 109),Z5986,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2843,(R Z6850 u99 99),Z2843,Z2843⟩⟩,⟨⟨Z605,Z4156,Z605,Z605⟩,⟨Z1445,Z5258,Z1445,Z1445⟩,⟨(R u124 Z2288 124),(R Z6200 u99 99),(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨Z3018,Z7149,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3321,Z7505,(R (R Z167 u8 8) u20 20)⟩,⟨(R u84 Z968 84),Z4604,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1655 u80 80),Z5571,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2507 113),Z6478,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3585,Z7642,(R u103 Z346 103)⟩,⟨Z1167,Z4991,Z1167,Z1167⟩,⟨Z1966,(R (R Z5741 u62 62) u126 126),Z1966,Z1966⟩,⟨(R u84 Z2673 84),Z6668,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z537,Z3850,(R Z7790 u99 99),Z537⟩,⟨Z1327,Z5129,Z1327,Z1327⟩,⟨(R Z2187 u98 98),Z6020,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2862,Z6875,Z2862,Z2862⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4232,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1473 29),(R (R Z5296 u62 62) u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2321 109),(R Z6258 u99 99),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3079 124),Z7209,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z3084 124),Z7240,(R u1 Z5 1)⟩,⟨Z715,(R (R Z4248 u62 62) u126 126),Z715,Z715⟩,⟨(R u93 Z1486 93),(R (R Z5305 u62 62) u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),Z6274,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3335,Z7515,(R u84 Z177 84)⟩,⟨(R u84 Z1016 84),Z4652,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5587,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2512 113),Z6490,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u72 Z386 72),Z3595,(R Z7657 u99 99),(R u72 Z386 72)⟩,⟨Z1180,Z5002,Z1180,Z1180⟩,⟨(R Z1975 u98 98),(R (R Z5752 u62 62) u126 126),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u113 Z2713 113),Z6680,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z544,Z3861,Z7801,Z544⟩,⟨Z1349,Z5138,Z1349,Z1349⟩,⟨Z2199,Z6030,Z2199,Z2199⟩,⟨Z2869,Z6921,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 Z3100 124),Z7314,(R u65 Z31 65)⟩,⟨(R u16 Z778 16),Z4378,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u29 Z1503 29),Z5444,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2382,Z6376,Z2382,Z2382⟩⟩,⟨⟨(R u65 Z233 65),Z3422,Z7545,(R u65 Z233 65)⟩,⟨(R u84 Z1033 84),(R (R Z4732 u62 62) u126 126),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u34 Z1822 34),(R (R Z5615 u62 62) u126 126),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u49 (R u34 Z2530 34) 49),(R Z6570 u99 99),(R u49 (R u34 Z2530 34) 49),(R u49 (R u34 Z2530 34) 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3645,Z7680,(R u65 Z441 65)⟩,⟨Z1210,(R (R Z5027 u62 62) u126 126),Z1210,Z1210⟩,⟨Z2044,Z5838,Z2044,Z2044⟩,⟨(R Z2781 u126 126),Z6768,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z564,Z4062,Z7824,Z564⟩,⟨Z1382,Z5164,Z1382,Z1382⟩,⟨Z2249,Z6082,Z2249,Z2249⟩,⟨Z2889,(R Z7004 u99 99),Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3242,Z7345,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4470,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1564 29),(R (R Z5492 u62 62) u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2424 109),Z6420,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u72 Z288 72),Z3496,Z7576,(R u72 Z288 72)⟩,⟨Z1091,Z4923,Z1091,Z1091⟩,⟨Z1838,Z5667,Z1838,Z1838⟩,⟨(R u49 Z2587 49),Z6602,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z491,Z3758,Z7712,Z491⟩,⟨(R u84 Z1238 84),Z5068,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2070,Z5958,Z2070,Z2070⟩,⟨(R u103 Z2827 103),Z6824,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z580,(R (R Z4114 u62 62) u126 126),Z580,Z580⟩,⟨Z1419,Z5230,Z1419,Z1419⟩,⟨Z2277,Z6150,Z2277,Z2277⟩,⟨(R (R Z2972 u60 60) u62 62),Z7093,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3299,Z7390,(R u65 Z116 65)⟩,⟨(R u84 Z925 84),(R (R Z4548 u62 62) u126 126),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1606,Z5533,Z1606,Z1606⟩,⟨(R Z2484 u80 80),(R Z6458 u99 99),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3547,Z7617,(R u103 (R u72 Z330 72) 103)⟩,⟨Z1143,Z4968,Z1143,Z1143⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5718,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6644,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z510,Z3813,(R Z7774 u99 99),Z510⟩,⟨(R u93 Z1292 93),Z5108,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2136,Z6000,Z2136,Z2136⟩,⟨Z2849,Z6856,Z2849,Z2849⟩⟩,⟨⟨(R Z613 u80 80),Z4176,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u84 Z1450 84),Z5264,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2308 45),Z6216,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 Z3029 124),Z7157,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3088 124),(R Z7259 u99 99),(R u65 Z19 65)⟩,⟨(R Z721 u80 80),Z4326,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1490 93),Z5422,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),Z6288,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u84 Z181 84),Z3353,(R Z7531 u99 99),(R u84 Z181 84)⟩,⟨(R u84 Z1020 84),Z4672,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u34 (R Z1735 u33 33) 34),Z5598,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u113 Z2516 113),Z6508,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u72 Z395 72),Z3615,Z7661,(R u72 Z395 72)⟩,⟨Z1190,Z5007,Z1190,Z1190⟩,⟨(R u103 Z2013 103),(R (R Z5772 u62 62) u126 126),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2731,Z6687,Z2731,Z2731⟩⟩,⟨⟨Z548,Z3880,Z7805,Z548⟩,⟨Z1356,Z5143,Z1356,Z1356⟩,⟨Z2225,Z6048,Z2225,Z2225⟩,⟨Z2873,(R Z6950 u99 99),Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u124 Z3104 124),Z7319,(R u1 Z36 1)⟩,⟨(R u16 Z784 16),Z4386,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1527 93),Z5454,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2394 45),Z6383,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z257,Z3452,Z7549,Z257⟩,⟨(R u84 Z1037 84),Z4908,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1826,(R (R Z5641 u62 62) u126 126),Z1826,Z1826⟩,⟨(R u113 Z2550 113),(R Z6578 u99 99),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z459,Z3677,(R Z7697 u99 99),Z459⟩,⟨(R (R Z1224 u8 8) u20 20),Z5043,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R Z2056 u8 8),(R (R Z5852 u62 62) u126 126),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R Z2785 u126 126),Z6774,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z568,Z4074,Z7829,Z568⟩,⟨Z1396,Z5179,Z1396,Z1396⟩,⟨Z2257,Z6094,Z2257,Z2257⟩,⟨(R u49 Z2895 49),Z7022,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨Z88,Z3259,Z7352,Z88⟩,⟨(R u113 (R u65 Z876 65) 113),Z4488,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1568 29),(R (R Z5501 u62 62) u126 126),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u16 Z2453 16),Z6430,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z292,Z3503,Z7587,Z292⟩,⟨Z1108,Z4932,Z1108,Z1108⟩,⟨Z1864,Z5688,Z1864,Z1864⟩,⟨(R u49 Z2591 49),Z6610,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z497,Z3763,Z7718,Z497⟩,⟨Z1242,Z5089,Z1242,Z1242⟩,⟨(R u72 Z2074 72),Z5968,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2831,Z6832,Z2831,Z2831⟩⟩,⟨⟨(R u16 Z584 16),Z4130,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5243,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2281,Z6180,Z2281,Z2281⟩,⟨(R u124 Z2986 124),Z7121,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u124 Z3309 124),(R Z7492 u99 99),(R u65 Z128 65)⟩,⟨Z934,Z4556,Z934,Z934⟩,⟨Z1624,Z5538,Z1624,Z1624⟩,⟨(R u49 Z2490 49),Z6466,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u72 Z334 72),Z3572,Z7628,(R u72 Z334 72)⟩,⟨Z1147,(R (R Z4977 u62 62) u126 126),Z1147,Z1147⟩,⟨Z1934,Z5732,Z1934,Z1934⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6655,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z519,Z3826,(R Z7778 u99 99),Z519⟩,⟨Z1307,Z5114,Z1307,Z1307⟩,⟨Z2152,Z6008,Z2152,Z2152⟩,⟨Z2855,Z6863,Z2855,Z2855⟩⟩,⟨⟨Z618,Z4194,Z618,Z618⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5273,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2314 109),Z6232,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3033 124),Z7176,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 Z3092 124),Z7278,(R u65 Z23 65)⟩,⟨(R u16 Z732 16),Z4336,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u93 Z1494 93),Z5432,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2338 45),Z6354,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u72 Z185 72),Z3372,(R Z7537 u99 99),(R u72 Z185 72)⟩,⟨(R u84 Z1024 84),Z4696,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R (R Z1787 u33 33) u39 39),Z5603,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u113 Z2521 113),Z6515,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z3620,Z7667,(R (R u72 Z403 72) u80 80)⟩,⟨Z1196,Z5012,Z1196,Z1196⟩,⟨(R u103 (R Z2025 u99 99) 103),(R (R Z5784 u62 62) u126 126),(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨(R Z2756 u62 62),Z6704,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z555,Z3884,Z7809,Z555⟩,⟨Z1360,Z5148,Z1360,Z1360⟩,⟨(R Z2239 u99 99),Z6056,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z2877,Z6971,Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u109 (R u93 Z3150 93) 109),(R Z7334 u99 99),(R u1 Z40 1)⟩,⟨(R u16 Z793 16),Z4408,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1532 93),Z5459,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6396,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R Z270 u8 8),Z3465,Z7554,(R Z270 u8 8)⟩,⟨(R u84 Z1041 84),Z4912,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u34 Z1830 34),Z5653,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u113 Z2557 113),(R Z6586 u99 99),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z471,Z3722,(R Z7702 u99 99),Z471⟩,⟨Z1229,Z5053,Z1229,Z1229⟩,⟨(R u103 (R u72 Z2060 72) 103),(R (R Z5862 u62 62) u126 126),(R u103 (R u72 Z2060 72) 103),(R u103 (R u72 Z2060 72) 103)⟩,⟨(R Z2810 u39 39),Z6801,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u16 Z572 16),Z4081,Z7844,(R u16 Z572 16)⟩,⟨Z1407,(R (R Z5188 u62 62) u126 126),Z1407,Z1407⟩,⟨Z2269,Z6118,Z2269,Z2269⟩,⟨(R u113 Z2928 113),Z7054,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3264,(R Z7365 u99 99),(R u1 Z92 1)⟩,⟨(R Z906 u20 20),Z4516,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1582 93),Z5510,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2467,Z6436,Z2467,Z2467⟩⟩,⟨⟨Z314,Z3528,(R Z7604 u99 99),Z314⟩,⟨Z1117,Z4954,Z1117,Z1117⟩,⟨(R (R Z1868 u98 98) u99 99),(R (R Z5700 u62 62) u126 126),(R (R Z1868 u98 98) u99 99),(R (R Z1868 u98 98) u99 99)⟩,⟨(R u113 Z2612 113),Z6624,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z501,Z3774,Z7726,Z501⟩,⟨(R u84 (R u72 Z1246 72) 84),Z5095,(R u84 (R u72 Z1246 72) 84),(R u84 (R u72 Z1246 72) 84)⟩,⟨(R u45 Z2090 45),Z5980,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2840,Z6838,Z2840,Z2840⟩⟩,⟨⟨Z595,Z4144,Z595,Z595⟩,⟨Z1442,Z5249,Z1442,Z1442⟩,⟨(R u124 Z2285 124),Z6188,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z2999,(R Z7140 u99 99),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3318,Z7501,(R (R Z164 u8 8) u20 20)⟩,⟨(R Z959 u20 20),Z4576,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1650,(R (R Z5557 u62 62) u126 126),Z1650,Z1650⟩,⟨(R u49 Z2499 49),Z6474,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3578,Z7638,(R u103 Z342 103)⟩,⟨Z1154,Z4986,Z1154,Z1154⟩,⟨(R u34 Z1943 34),Z5737,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6662,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z533,Z3843,(R Z7782 u99 99),Z533⟩,⟨Z1321,Z5122,Z1321,Z1321⟩,⟨(R Z2184 u98 98),Z6014,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2859,Z6868,Z2859,Z2859⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4210,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u124 Z1458 124),(R (R Z5283 u62 62) u126 126),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2318 109),Z6246,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3043,Z7204,Z3043,Z3043⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u124 Z3096 124),Z7309,(R u65 Z27 65)⟩,⟨(R Z772 u80 80),Z4356,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1499 93),Z5438,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2360 109),(R Z6365 u99 99),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3382,Z7541,(R u1 Z206 1)⟩,⟨(R u84 Z1029 84),(R (R Z4714 u62 62) u126 126),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1818,Z5608,Z1818,Z1818⟩,⟨(R u49 Z2526 49),Z6524,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3639,Z7672,(R u1 Z408 1)⟩,⟨Z1200,Z5017,Z1200,Z1200⟩,⟨(R u103 (R Z2029 u99 99) 103),(R (R Z5805 u62 62) u126 126),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2772,Z6753,Z2772,Z2772⟩⟩,⟨⟨Z560,Z4050,Z7818,Z560⟩,⟨Z1370,Z5158,Z1370,Z1370⟩,⟨Z2243,Z6070,Z2243,Z2243⟩,⟨Z2883,Z6987,Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3233,Z7340,(R u34 (R u1 Z44 1) 34)⟩,⟨(R u16 (R Z802 u8 8) 16),Z4428,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u29 Z1554 29),Z5464,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2420 109),Z6404,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u72 Z284 72),Z3489,Z7567,(R u72 Z284 72)⟩,⟨(R u93 Z1076 93),Z4917,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u34 Z1834 34),Z5658,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u49 Z2577 49),(R Z6594 u99 99),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z480,Z3733,Z7706,Z480⟩,⟨(R u84 Z1234 84),Z5062,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u103 Z2064 103),Z5930,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2819 103),(R Z6820 u99 99),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u16 Z576 16),Z4096,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1411,Z5216,Z1411,Z1411⟩,⟨Z2273,(R Z6134 u99 99),Z2273,Z2273⟩,⟨(R (R Z2967 u60 60) u62 62),(R Z7086 u99 99),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3284,Z7376,(R u1 Z102 1)⟩,⟨(R u84 Z921 84),Z4536,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1592 93),Z5526,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2475,Z6449,Z2475,Z2475⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3538,Z7612,(R (R Z323 u8 8) u39 39)⟩,⟨Z1136,Z4961,Z1136,Z1136⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5711,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2628,Z6634,Z2628,Z2628⟩⟩,⟨⟨Z506,Z3797,(R Z7769 u99 99),Z506⟩,⟨Z1278,(R (R Z5100 u62 62) u126 126),Z1278,Z1278⟩,⟨(R u109 Z2121 109),Z5988,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2844,(R Z6851 u99 99),Z2844,Z2844⟩⟩,⟨⟨Z606,Z4164,Z606,Z606⟩,⟨(R u124 Z1446 124),Z5259,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2290,Z6208,Z2290,Z2290⟩,⟨(R Z3021 u60 60),Z7150,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3323,Z7506,(R u72 Z172 72)⟩,⟨(R u84 Z969 84),Z4608,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1656 u80 80),(R (R Z5575 u62 62) u126 126),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2508 113),Z6482,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u72 Z380 72),Z3589,(R Z7652 u99 99),(R u72 Z380 72)⟩,⟨Z1169,Z4992,Z1169,Z1169⟩,⟨(R Z1971 u98 98),Z5742,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6672,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z539,Z3854,(R Z7795 u99 99),Z539⟩,⟨Z1328,Z5131,Z1328,Z1328⟩,⟨(R Z2188 u98 98),Z6022,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2864,Z6876,Z2864,Z2864⟩⟩,⟨⟨Z671,Z4234,Z671,Z671⟩,⟨(R u29 Z1477 29),Z5298,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),(R Z6260 u99 99),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3080 124),Z7214,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u124 Z3085 124),Z7241,(R u1 Z8 1)⟩,⟨(R Z718 u80 80),Z4252,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1487 93),Z5306,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2328 109),Z6276,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u72 Z178 72),Z3339,Z7516,(R u72 Z178 72)⟩,⟨(R u84 Z1017 84),Z4656,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u34 Z1723 34),Z5588,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u113 Z2513 113),Z6492,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u72 Z389 72),Z3596,(R Z7658 u99 99),(R u72 Z389 72)⟩,⟨Z1181,Z5003,Z1181,Z1181⟩,⟨(R Z1976 u98 98),Z5757,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u113 Z2714 113),Z6682,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z545,Z3866,Z7802,Z545⟩,⟨Z1353,Z5139,Z1353,Z1353⟩,⟨Z2209,Z6034,Z2209,Z2209⟩,⟨Z2870,(R Z6923 u99 99),Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u124 Z3101 124),Z7315,(R u65 Z32 65)⟩,⟨(R u16 Z780 16),Z4380,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1505 29),Z5449,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),Z6378,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z244,Z3427,Z7546,Z244⟩,⟨(R u84 Z1034 84),Z4904,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1823,Z5618,Z1823,Z1823⟩,⟨(R u49 Z2531 49),(R Z6572 u99 99),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3647,Z7681,(R u65 Z446 65)⟩,⟨Z1216,Z5038,Z1216,Z1216⟩,⟨Z2047,(R (R Z5841 u62 62) u126 126),Z2047,Z2047⟩,⟨(R Z2782 u126 126),(R Z6770 u99 99),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z565,Z4064,Z7825,Z565⟩,⟨Z1383,Z5172,Z1383,Z1383⟩,⟨Z2251,Z6084,Z2251,Z2251⟩,⟨Z2891,Z7011,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3245,Z7346,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4472,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1565 29),Z5494,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2435,Z6424,Z2435,Z2435⟩⟩,⟨⟨(R u72 Z289 72),Z3498,(R Z7579 u99 99),(R u72 Z289 72)⟩,⟨Z1095,Z4926,Z1095,Z1095⟩,⟨Z1861,Z5668,Z1861,Z1861⟩,⟨(R u49 Z2588 49),Z6604,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z492,Z3759,Z7713,Z492⟩,⟨(R u84 (R u72 Z1239 72) 84),Z5069,(R u84 (R u72 Z1239 72) 84),(R u84 (R u72 Z1239 72) 84)⟩,⟨(R u72 Z2071 72),Z5960,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2828,Z6828,Z2828,Z2828⟩⟩,⟨⟨Z581,(R (R Z4116 u62 62) u126 126),Z581,Z581⟩,⟨Z1425,(R (R Z5233 u62 62) u126 126),Z1425,Z1425⟩,⟨(R u124 Z2278 124),Z6154,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z2975 124),Z7099,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3300,Z7391,(R u65 Z117 65)⟩,⟨Z926,Z4552,Z926,Z926⟩,⟨Z1617,Z5535,Z1617,Z1617⟩,⟨(R Z2485 u80 80),(R Z6460 u99 99),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u72 Z331 72),Z3550,Z7618,(R u72 Z331 72)⟩,⟨Z1144,Z4969,Z1144,Z1144⟩,⟨Z1924,Z5719,Z1924,Z1924⟩,⟨(R (R Z2653 u20 20) u60 60),Z6648,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z511,Z3816,(R Z7775 u99 99),Z511⟩,⟨(R u93 Z1293 93),Z5109,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u34 Z2145 34),Z6002,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z2850,Z6857,Z2850,Z2850⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4182 u62 62) u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1451,(R (R Z5266 u62 62) u126 126),Z1451,Z1451⟩,⟨(R u45 Z2309 45),Z6218,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 Z3030 124),Z7158,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z3089 124),(R Z7260 u99 99),(R u65 Z20 65)⟩,⟨Z722,Z4328,Z722,Z722⟩,⟨(R u93 Z1491 93),Z5424,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2333 45),Z6292,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z182,Z3355,(R Z7532 u99 99),Z182⟩,⟨(R u84 Z1021 84),(R (R Z4686 u62 62) u126 126),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5599,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u113 Z2517 113),Z6510,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u72 Z398 72),Z3617,Z7662,(R u72 Z398 72)⟩,⟨Z1192,Z5008,Z1192,Z1192⟩,⟨(R u103 Z2019 103),(R (R Z5777 u62 62) u126 126),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2734,Z6688,Z2734,Z2734⟩⟩,⟨⟨Z550,Z3881,Z7806,Z550⟩,⟨Z1357,Z5144,Z1357,Z1357⟩,⟨(R Z2236 u99 99),Z6050,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z2874,Z6951,Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3105,Z7320,(R u1 Z37 1)⟩,⟨(R u16 Z787 16),Z4388,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1528 93),Z5455,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2395 45),Z6384,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z266,Z3455,Z7550,Z266⟩,⟨(R u84 Z1038 84),Z4909,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1827,(R (R Z5645 u62 62) u126 126),Z1827,Z1827⟩,⟨(R u113 Z2552 113),(R Z6580 u99 99),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z462,Z3689,(R Z7698 u99 99),Z462⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R Z5045 u62 62) u126 126),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u103 Z2057 103),(R (R Z5855 u62 62) u126 126),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R Z2786 u126 126),Z6775,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z569,Z4076,Z7831,Z569⟩,⟨Z1402,(R (R Z5181 u62 62) u126 126),Z1402,Z1402⟩,⟨Z2260,Z6098,Z2260,Z2260⟩,⟨(R u49 Z2908 49),Z7029,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3260,(R Z7362 u99 99),(R u1 Z89 1)⟩,⟨Z883,Z4492,Z883,Z883⟩,⟨(R u29 Z1569 29),(R (R Z5504 u62 62) u126 126),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u16 Z2454 16),Z6431,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨Z293,Z3505,(R Z7598 u99 99),Z293⟩,⟨Z1111,Z4933,Z1111,Z1111⟩,⟨(R (R Z1865 u98 98) u99 99),(R (R Z5691 u62 62) u126 126),(R (R Z1865 u98 98) u99 99),(R (R Z1865 u98 98) u99 99)⟩,⟨(R u113 Z2602 113),Z6612,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z498,Z3764,Z7719,Z498⟩,⟨(R u72 Z1243 72),Z5090,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u72 Z2075 72),Z5974,(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨(R u103 Z2832 103),Z6833,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z585,Z4132,Z585,Z585⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z5245 u62 62) u126 126),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u124 Z2282 124),Z6182,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u124 Z2987 124),Z7123,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨Z141,Z3310,Z7493,Z141⟩,⟨Z936,Z4564,Z936,Z936⟩,⟨(R u16 Z1625 16),(R (R Z5540 u62 62) u126 126),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2492 49),Z6468,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z3574,(R Z7634 u99 99),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1148,Z4978,Z1148,Z1148⟩,⟨(R u34 Z1935 34),Z5733,(R u34 Z1935 34),(R u34 Z1935 34)⟩,⟨(R u124 Z2665 124),Z6656,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z522,Z3827,(R Z7779 u99 99),Z522⟩,⟨Z1309,Z5116,Z1309,Z1309⟩,⟨(R u34 Z2156 34),Z6010,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2856,Z6864,Z2856,Z2856⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4196,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u124 Z1455 124),(R (R Z5275 u62 62) u126 126),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2315 109),Z6238,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3034 124),Z7181,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z3093 124),Z7285,(R u65 Z24 65)⟩,⟨Z750,Z4344,Z750,Z750⟩,⟨(R u93 Z1495 93),Z5433,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2356 109),Z6356,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),Z3373,(R Z7538 u99 99),(R u84 (R u72 Z186 72) 84)⟩,⟨(R u84 Z1025 84),(R (R Z4701 u62 62) u126 126),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R (R Z1788 u33 33) u39 39),Z5604,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u49 Z2523 49),Z6516,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z3632,Z7668,(R (R u72 Z404 72) u80 80)⟩,⟨Z1197,Z5014,Z1197,Z1197⟩,⟨(R u103 (R Z2026 u99 99) 103),Z5785,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨Z2757,Z6708,Z2757,Z2757⟩⟩,⟨⟨Z556,Z3885,Z7810,Z556⟩,⟨Z1362,Z5151,Z1362,Z1362⟩,⟨(R Z2240 u99 99),Z6058,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z2878,(R Z6973 u99 99),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u109 (R u93 Z3151 93) 109),Z7336,(R u1 Z41 1)⟩,⟨(R u16 Z796 16),(R (R Z4414 u62 62) u126 126),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1534 93),Z5460,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2411 109),Z6398,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u72 Z275 72),Z3470,Z7556,(R u72 Z275 72)⟩,⟨Z1042,Z4914,Z1042,Z1042⟩,⟨(R u34 Z1831 34),Z5654,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R Z2574 u98 98),(R Z6588 u99 99),(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨Z472,Z3725,(R Z7703 u99 99),Z472⟩,⟨(R u72 Z1230 72),(R (R Z5056 u62 62) u126 126),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u103 Z2061 103),(R (R Z5864 u62 62) u126 126),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2815,(R Z6809 u99 99),Z2815,Z2815⟩⟩,⟨⟨Z573,Z4082,Z7845,Z573⟩,⟨Z1408,Z5189,Z1408,Z1408⟩,⟨Z2270,Z6120,Z2270,Z2270⟩,⟨(R u113 Z2934 113),Z7082,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3272,(R Z7369 u99 99),(R u1 Z99 1)⟩,⟨(R Z907 u20 20),Z4520,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1583 93),(R (R Z5519 u62 62) u126 126),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2469,Z6440,Z2469,Z2469⟩⟩,⟨⟨Z317,Z3531,Z7605,Z317⟩,⟨Z1119,Z4955,Z1119,Z1119⟩,⟨(R Z1869 u99 99),(R (R Z5703 u62 62) u126 126),(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u113 Z2614 113),Z6628,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z502,Z3793,Z7728,Z502⟩,⟨(R u72 Z1247 72),Z5096,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u109 Z2110 109),Z5982,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2841,(R Z6848 u99 99),Z2841,Z2841⟩⟩,⟨⟨Z599,Z4146,Z599,Z599⟩,⟨(R u124 Z1443 124),Z5253,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2286,Z6192,Z2286,Z2286⟩,⟨Z3012,(R Z7144 u99 99),Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3319,(R Z7503 u99 99),(R Z165 u20 20)⟩,⟨(R Z960 u20 20),(R (R Z4584 u62 62) u126 126),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1653 u80 80),Z5566,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6475,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3581,Z7640,(R u103 Z344 103)⟩,⟨Z1155,Z4987,Z1155,Z1155⟩,⟨Z1948,Z5738,Z1948,Z1948⟩,⟨(R u124 Z2671 124),Z6664,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z534,Z3847,(R Z7786 u99 99),Z534⟩,⟨Z1322,(R (R Z5125 u62 62) u126 126),Z1322,Z1322⟩,⟨Z2185,Z6016,Z2185,Z2185⟩,⟨Z2860,Z6869,Z2860,Z2860⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4212,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5292,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2319 109),Z6248,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3044,(R Z7206 u99 99),Z3044,Z3044⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u124 Z3097 124),(R Z7311 u99 99),(R u65 Z28 65)⟩,⟨(R Z773 u80 80),(R (R Z4362 u62 62) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1500,Z5439,Z1500,Z1500⟩,⟨(R u109 Z2362 109),(R Z6366 u99 99),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3385,Z7542,(R u65 Z221 65)⟩,⟨(R u84 Z1030 84),(R (R Z4716 u62 62) u126 126),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u34 Z1819 34),Z5610,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u49 Z2527 49),Z6528,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z429,Z3641,Z7673,Z429⟩,⟨Z1201,(R (R Z5019 u62 62) u126 126),Z1201,Z1201⟩,⟨Z2030,(R (R Z5809 u62 62) u126 126),Z2030,Z2030⟩,⟨Z2773,Z6757,Z2773,Z2773⟩⟩,⟨⟨Z561,Z4052,Z7819,Z561⟩,⟨Z1375,Z5159,Z1375,Z1375⟩,⟨Z2244,Z6074,Z2244,Z2244⟩,⟨Z2884,Z6991,Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3234,Z7341,(R u34 (R u1 Z45 1) 34)⟩,⟨(R u16 (R Z803 u8 8) 16),Z4430,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u29 Z1555 29),(R (R Z5471 u62 62) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2421 109),Z6408,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u72 Z285 72),Z3491,(R Z7569 u99 99),(R u72 Z285 72)⟩,⟨(R u93 Z1077 93),(R (R Z4919 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1835,Z5659,Z1835,Z1835⟩,⟨(R u49 Z2578 49),(R Z6596 u99 99),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z486,Z3735,Z7707,Z486⟩,⟨(R u72 Z1235 72),Z5063,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u103 (R u72 Z2065 72) 103),Z5935,(R u103 (R u72 Z2065 72) 103),(R u103 (R u72 Z2065 72) 103)⟩,⟨(R u103 Z2821 103),Z6821,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u16 Z577 16),Z4102,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1413,Z5217,Z1413,Z1413⟩,⟨(R u124 Z2274 124),(R Z6136 u99 99),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R (R Z2968 u60 60) u62 62),Z7087,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u124 Z3295 124),Z7378,(R u1 Z103 1)⟩,⟨(R u84 Z922 84),Z4538,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1593 93),Z5527,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2478,Z6450,Z2478,Z2478⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3540,Z7613,(R (R Z325 u8 8) u39 39)⟩,⟨Z1137,Z4962,Z1137,Z1137⟩,⟨(R u109 Z1905 109),Z5713,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2649 u60 60),Z6635,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z507,Z3799,(R Z7770 u99 99),Z507⟩,⟨(R u93 Z1281 93),Z5101,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),(R Z5994 u99 99),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2845,(R Z6853 u99 99),Z2845,Z2845⟩⟩,⟨⟨Z607,Z4168,Z607,Z607⟩,⟨(R u84 Z1447 84),Z5261,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2303 45),Z6210,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3023 u60 60),Z7152,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u84 (R u72 Z173 72) 84),Z3324,Z7511,(R u84 (R u72 Z173 72) 84)⟩,⟨(R u84 Z970 84),(R (R Z4614 u62 62) u126 126),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1657 u80 80),(R (R Z5579 u62 62) u126 126),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2509 113),Z6484,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u72 Z382 72),Z3591,(R Z7653 u99 99),(R u72 Z382 72)⟩,⟨Z1170,Z4997,Z1170,Z1170⟩,⟨(R Z1972 u98 98),(R (R Z5745 u62 62) u126 126),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2681,Z6674,Z2681,Z2681⟩⟩,⟨⟨Z541,Z3855,Z7797,Z541⟩,⟨Z1341,Z5133,Z1341,Z1341⟩,⟨Z2189,Z6024,Z2189,Z2189⟩,⟨Z2865,Z6877,Z2865,Z2865⟩⟩,⟨⟨(R u16 Z682 16),Z4236,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1483 29),Z5299,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2323 109),Z6268,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3081 124),Z7227,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u124 Z3086 124),(R Z7257 u99 99),(R u1 Z12 1)⟩,⟨(R Z719 u80 80),Z4314,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1488 93),(R (R Z5308 u62 62) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2329,Z6280,Z2329,Z2329⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),Z3351,Z7517,(R u84 (R u72 Z179 72) 84)⟩,⟨(R u84 Z1018 84),Z4660,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u34 (R Z1733 u33 33) 34),Z5592,(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R u113 Z2514 113),(R Z6498 u99 99),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u72 Z391 72),Z3613,(R Z7659 u99 99),(R u72 Z391 72)⟩,⟨Z1183,Z5005,Z1183,Z1183⟩,⟨(R u103 Z2011 103),(R (R Z5759 u62 62) u126 126),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u113 Z2719 113),Z6684,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z546,Z3868,Z7803,Z546⟩,⟨Z1354,Z5141,Z1354,Z1354⟩,⟨Z2212,Z6038,Z2212,Z2212⟩,⟨Z2871,Z6924,Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u124 Z3102 124),Z7316,(R u65 Z34 65)⟩,⟨(R u16 Z781 16),Z4382,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u29 Z1506 29),Z5450,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2385 45),Z6380,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z247,Z3430,Z7547,Z247⟩,⟨(R u84 Z1035 84),Z4906,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1824,(R (R Z5623 u62 62) u126 126),Z1824,Z1824⟩,⟨(R u49 (R u34 Z2532 34) 49),(R Z6574 u99 99),(R u49 (R u34 Z2532 34) 49),(R u49 (R u34 Z2532 34) 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3649,Z7684,(R u65 Z447 65)⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z5040 u62 62) u126 126),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R Z5845 u62 62) u126 126),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2783,Z6771,Z2783,Z2783⟩⟩,⟨⟨(R u16 Z566 16),Z4068,Z7826,(R u16 Z566 16)⟩,⟨Z1386,(R (R Z5176 u62 62) u126 126),Z1386,Z1386⟩,⟨Z2253,Z6086,Z2253,Z2253⟩,⟨Z2892,Z7016,Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3246,Z7348,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4474,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1566 29),(R (R Z5497 u62 62) u126 126),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u16 Z2444 16),Z6426,(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨Z290,Z3500,Z7581,Z290⟩,⟨Z1102,Z4927,Z1102,Z1102⟩,⟨Z1862,(R (R Z5670 u62 62) u126 126),Z1862,Z1862⟩,⟨(R u49 Z2589 49),Z6606,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z495,Z3761,Z7714,Z495⟩,⟨(R u84 Z1240 84),(R (R Z5071 u62 62) u126 126),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u72 Z2072 72),Z5962,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R u103 Z2829 103),(R Z6830 u99 99),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u16 Z582 16),Z4122,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1434 u20 20),Z5236,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2279,Z6156,Z2279,Z2279⟩,⟨(R u124 Z2976 124),(R Z7119 u99 99),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u124 Z3307 124),Z7489,(R u65 Z125 65)⟩,⟨Z927,Z4553,Z927,Z927⟩,⟨(R u16 Z1618 16),Z5536,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R Z2486 u80 80),Z6462,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u72 Z332 72),Z3555,Z7625,(R u72 Z332 72)⟩,⟨Z1145,Z4972,Z1145,Z1145⟩,⟨(R u34 Z1925 34),(R (R Z5723 u62 62) u126 126),(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R (R Z2654 u20 20) u60 60),Z6652,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z512,Z3823,(R Z7776 u99 99),Z512⟩,⟨(R u93 Z1299 93),Z5111,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u34 Z2150 34),Z6004,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z2852,Z6858,Z2852,Z2852⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4184 u62 62) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u124 Z1452 124),Z5267,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2312 45),Z6224,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3031 124),Z7165,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z3090 124),Z7266,(R u65 Z21 65)⟩,⟨Z724,Z4332,Z724,Z724⟩,⟨(R u93 Z1492 93),Z5426,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2334 45),Z6350,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u84 Z183 84),Z3357,(R Z7533 u99 99),(R u84 Z183 84)⟩,⟨(R u84 Z1022 84),(R (R Z4688 u62 62) u126 126),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u34 (R Z1737 u33 33) 34),Z5601,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u113 Z2518 113),Z6512,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z3618,Z7663,(R (R u72 Z400 72) u80 80)⟩,⟨Z1193,(R (R Z5010 u62 62) u126 126),Z1193,Z1193⟩,⟨(R u103 Z2023 103),Z5779,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2738,Z6698,Z2738,Z2738⟩⟩,⟨⟨Z551,Z3882,Z7807,Z551⟩,⟨Z1358,(R (R Z5146 u62 62) u126 126),Z1358,Z1358⟩,⟨(R Z2237 u99 99),Z6052,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z2875,Z6952,Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u45 (R u29 Z3121 29) 45),(R Z7323 u99 99),(R u1 Z38 1)⟩,⟨(R u16 Z789 16),Z4402,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1529 93),Z5457,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2398 45),Z6386,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z267,Z3456,Z7551,Z267⟩,⟨(R u84 Z1039 84),Z4910,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1828,(R (R Z5648 u62 62) u126 126),Z1828,Z1828⟩,⟨(R u113 Z2553 113),(R Z6582 u99 99),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z466,Z3691,(R Z7699 u99 99),Z466⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R Z5049 u62 62) u126 126),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u103 Z2058 103),Z5856,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2787,(R Z6797 u99 99),Z2787,Z2787⟩⟩,⟨⟨(R u16 Z570 16),Z4078,Z7833,(R u16 Z570 16)⟩,⟨Z1403,Z5182,Z1403,Z1403⟩,⟨(R Z2266 u60 60),Z6100,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u113 Z2921 113),Z7030,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3261,(R Z7363 u99 99),(R u1 Z90 1)⟩,⟨Z901,(R (R Z4506 u62 62) u126 126),Z901,Z901⟩,⟨(R u93 Z1580 93),Z5505,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u16 Z2455 16),Z6432,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z298,Z3506,(R Z7599 u99 99),Z298⟩,⟨Z1114,(R (R Z4935 u62 62) u126 126),Z1114,Z1114⟩,⟨(R (R Z1866 u98 98) u99 99),Z5693,(R (R Z1866 u98 98) u99 99),(R (R Z1866 u98 98) u99 99)⟩,⟨(R u113 Z2603 113),Z6616,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z499,Z3765,Z7723,Z499⟩,⟨(R u84 (R u72 Z1244 72) 84),Z5091,(R u84 (R u72 Z1244 72) 84),(R u84 (R u72 Z1244 72) 84)⟩,⟨(R u72 Z2076 72),Z5976,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u103 Z2833 103),Z6834,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z593,Z4134,Z593,Z593⟩,⟨(R (R Z1439 u20 20) u60 60),Z5247,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2283,Z6184,Z2283,Z2283⟩,⟨(R u124 Z2988 124),(R Z7138 u99 99),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R Z3314 u126 126),Z7494,(R (R Z162 u8 8) u20 20)⟩,⟨(R Z957 u20 20),Z4568,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u16 Z1626 16),Z5541,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u49 Z2494 49),Z6470,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3575,Z7635,(R u103 (R u72 Z336 72) 103)⟩,⟨Z1149,Z4980,Z1149,Z1149⟩,⟨(R u34 Z1936 34),Z5734,(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R u84 Z2667 84),Z6658,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z524,Z3829,(R Z7780 u99 99),Z524⟩,⟨Z1310,Z5118,Z1310,Z1310⟩,⟨Z2178,Z6011,Z2178,Z2178⟩,⟨Z2857,Z6865,Z2857,Z2857⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4200,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u84 Z1456 84),Z5278,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2316 109),Z6240,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3035 124),Z7202,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 Z3094 124),Z7307,(R u65 Z25 65)⟩,⟨Z767,Z4352,Z767,Z767⟩,⟨(R u93 Z1496 93),Z5434,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2357 109),Z6358,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3375,Z7539,(R u84 Z187 84)⟩,⟨(R u84 Z1027 84),(R (R Z4702 u62 62) u126 126),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1789 u33 33),(R (R Z5606 u62 62) u126 126),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2524 49),Z6518,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z3633,Z7670,(R (R u72 Z405 72) u80 80)⟩,⟨Z1198,Z5015,Z1198,Z1198⟩,⟨(R u103 Z2027 103),(R (R Z5788 u62 62) u126 126),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2763,Z6712,Z2763,Z2763⟩⟩,⟨⟨Z557,Z3886,Z7811,Z557⟩,⟨Z1368,(R (R Z5155 u62 62) u126 126),Z1368,Z1368⟩,⟨(R Z2241 u99 99),(R Z6066 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z2880,Z6975,Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3211,Z7337,(R u34 (R u1 Z42 1) 34)⟩,⟨(R u16 (R Z798 u8 8) 16),Z4422,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R Z1552 u126 126),(R (R Z5462 u62 62) u126 126),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2412 109),Z6400,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u72 Z276 72),Z3471,Z7559,(R u72 Z276 72)⟩,⟨(R u29 Z1044 29),Z4915,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u34 Z1832 34),Z5656,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨Z2575,(R Z6590 u99 99),Z2575,Z2575⟩⟩,⟨⟨Z475,Z3729,(R Z7704 u99 99),Z475⟩,⟨(R u84 Z1232 84),Z5058,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u103 Z2062 103),(R (R Z5868 u62 62) u126 126),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u103 Z2816 103),Z6813,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z574,Z4088,Z7846,Z574⟩,⟨Z1409,(R (R Z5192 u62 62) u126 126),Z1409,Z1409⟩,⟨(R u124 Z2271 124),Z6122,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z2942,Z7083,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3273,Z7370,(R u1 Z100 1)⟩,⟨Z908,Z4528,Z908,Z908⟩,⟨(R u93 Z1590 93),Z5521,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2472,Z6444,Z2472,Z2472⟩⟩,⟨⟨(R Z321 u8 8),Z3533,Z7606,(R Z321 u8 8)⟩,⟨Z1133,Z4956,Z1133,Z1133⟩,⟨(R Z1870 u98 98),(R (R Z5707 u62 62) u126 126),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u113 Z2616 113),Z6630,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z503,Z3794,Z7729,Z503⟩,⟨Z1254,Z5097,Z1254,Z1254⟩,⟨(R u109 Z2115 109),Z5984,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2842,(R Z6849 u99 99),Z2842,Z2842⟩⟩,⟨⟨Z600,Z4148,Z600,Z600⟩,⟨(R u84 Z1444 84),(R (R Z5256 u62 62) u126 126),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u124 Z2287 124),(R Z6198 u99 99),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3017,Z7145,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3320,Z7504,(R (R Z166 u8 8) u20 20)⟩,⟨(R u84 Z967 84),Z4588,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1654,(R (R Z5570 u62 62) u126 126),Z1654,Z1654⟩,⟨(R u113 Z2506 113),Z6476,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3582,Z7641,(R u103 Z345 103)⟩,⟨Z1158,(R (R Z4989 u62 62) u126 126),Z1158,Z1158⟩,⟨Z1964,Z5739,Z1964,Z1964⟩,⟨(R u124 (R u84 Z2672 84) 124),Z6666,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z536,Z3849,(R Z7789 u99 99),Z536⟩,⟨Z1323,Z5127,Z1323,Z1323⟩,⟨(R Z2186 u98 98),Z6018,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2861,Z6873,Z2861,Z2861⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4220,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1469 29),Z5294,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2320 109),Z6252,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3051,Z7207,Z3051,Z3051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u124 Z3098 124),Z7312,(R u65 Z29 65)⟩,⟨(R Z774 u80 80),(R (R Z4364 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z5441 u62 62) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2364 109),(R Z6367 u99 99),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3405,Z7543,(R u65 Z227 65)⟩,⟨(R u84 Z1031 84),Z4720,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u34 Z1820 34),Z5611,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u49 (R u34 Z2528 34) 49),Z6530,(R u49 (R u34 Z2528 34) 49),(R u49 (R u34 Z2528 34) 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3642,Z7674,(R u65 Z434 65)⟩,⟨Z1203,Z5020,Z1203,Z1203⟩,⟨Z2041,(R (R Z5812 u62 62) u126 126),Z2041,Z2041⟩,⟨Z2776,Z6766,Z2776,Z2776⟩⟩,⟨⟨Z562,Z4054,Z7822,Z562⟩,⟨Z1380,Z5161,Z1380,Z1380⟩,⟨Z2246,Z6078,Z2246,Z2246⟩,⟨Z2886,(R Z7002 u99 99),Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3235,Z7342,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4462 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1556 29),Z5474,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6414 u99 99),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u72 Z286 72),Z3493,Z7571,(R u72 Z286 72)⟩,⟨(R u93 Z1082 93),Z4920,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1836,(R (R Z5661 u62 62) u126 126),Z1836,Z1836⟩,⟨(R u49 Z2579 49),(R Z6598 u99 99),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z488,Z3739,Z7708,Z488⟩,⟨Z1236,Z5064,Z1236,Z1236⟩,⟨(R u103 (R u72 Z2066 72) 103),Z5954,(R u103 (R u72 Z2066 72) 103),(R u103 (R u72 Z2066 72) 103)⟩,⟨Z2822,Z6822,Z2822,Z2822⟩⟩,⟨⟨(R u16 Z578 16),Z4104,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1414,(R (R Z5220 u62 62) u126 126),Z1414,Z1414⟩,⟨Z2275,Z6146,Z2275,Z2275⟩,⟨(R (R Z2969 u60 60) u62 62),Z7088,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u124 Z3296 124),Z7382,(R u1 Z104 1)⟩,⟨(R u84 Z923 84),Z4540,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1594 93),(R (R Z5530 u62 62) u126 126),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2482,Z6451,Z2482,Z2482⟩⟩,⟨⟨(R u72 Z328 72),Z3545,Z7615,(R u72 Z328 72)⟩,⟨Z1140,(R (R Z4964 u62 62) u126 126),Z1140,Z1140⟩,⟨(R u109 Z1906 109),(R (R Z5715 u62 62) u126 126),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6636,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z508,Z3800,(R Z7771 u99 99),Z508⟩,⟨(R u93 Z1286 93),Z5103,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2128 109),(R Z5996 u99 99),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2846,(R Z6854 u99 99),Z2846,Z2846⟩⟩,⟨⟨Z611,Z4170,Z611,Z611⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5262,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u45 Z2304 45),Z6212,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u124 Z3026 124),Z7153,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3328,(R Z7513 u99 99),(R u72 Z174 72)⟩,⟨(R u84 Z971 84),(R (R Z4616 u62 62) u126 126),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1658 u80 80),(R (R Z5582 u62 62) u126 126),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2510 113),Z6486,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u72 Z383 72),Z3593,(R Z7654 u99 99),(R u72 Z383 72)⟩,⟨Z1172,Z4998,Z1172,Z1172⟩,⟨(R Z1973 u98 98),(R (R Z5748 u62 62) u126 126),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u49 Z2682 49),Z6678,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z542,Z3856,Z7798,Z542⟩,⟨Z1347,(R (R Z5136 u62 62) u126 126),Z1347,Z1347⟩,⟨Z2197,Z6026,Z2197,Z2197⟩,⟨Z2867,Z6903,Z2867,Z2867⟩⟩,⟨⟨Z696,Z4240,Z696,Z696⟩,⟨(R u93 Z1484 93),(R (R Z5301 u62 62) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),Z6270,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3082 124),Z7231,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32531 ok32531)
